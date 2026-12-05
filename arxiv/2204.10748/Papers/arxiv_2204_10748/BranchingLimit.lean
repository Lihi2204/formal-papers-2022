/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, P. Collet, S. Méléard,
   "Large population limit of the spectrum of killed birth-and-death processes",
   arXiv:2204.10748, https://arxiv.org/abs/2204.10748, DOI:
   https://doi.org/10.1016/j.jfa.2023.110092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2204_10748.BranchingOperator
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions

import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spectral Theory of $\mathcal{M}_0$ and Convergence $\mathcal{L}_K \to \mathcal{M}_0$

This module completes Section 6 and Section 3.1 of Chazottes–Collet–Méléard (arXiv:2204.10748)
for the limiting branching operator $\mathcal{M}_0$:

* Completeness of `{eigenvectorM0 m}` in $\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$ via analytic power
  series (`eq_zero_of_forall_inner_eigenvectorM0_eq_zero`) and the orthonormal Hilbert basis
  `m0HilbertBasis`;
* Essential self-adjointness / self-adjointness of `opM0` (`isSelfAdjoint_opM0`), unitary
  diagonalization (`opM0_eq_unitaryConj_lpDiagonalOp`), nonnegativity of `-opM0`, compact resolvent
  (`hasCompactResolvent_opM0`), exact spectrum $\sigma(\mathcal{M}_0) = -S_2$
  (`opM0_spectrum_eq`), simplicity of eigenvalues (`opM0_eigenspace_finrank_le_one`,
  `opM0_eigenspace_finrank_eq_one`), maximal domain characterization (`mem_opM0_domain_iff`,
  `opM0_apply`), and spectral separation (`opM0_spectrum_gap`);
* Convergence of the scaled birth and death rates (`tendsto_lambdaRate_atTop`,
  `tendsto_muRate_atTop`) and strong convergence $\mathcal{L}_K u \to \mathcal{M}_0 u$ on
  $c_{00}$ (`tendsto_calLK_c00_to_opM0`, `tendsto_calLKOnCore_atTop`).

## Main declarations

* `Papers.«arxiv-2204.10748».BirthDeathRates.eq_zero_of_forall_inner_eigenvectorM0_eq_zero`,
  `m0HilbertBasis`: eigenbasis completeness in $\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$.
* `Papers.«arxiv-2204.10748».BirthDeathRates.isSelfAdjoint_opM0`,
  `opM0_eq_unitaryConj_lpDiagonalOp`, `hasCompactResolvent_opM0`, `opM0_spectrum_eq`,
  `opM0_eigenspace_finrank_le_one`, `opM0_eigenspace_finrank_eq_one`, `mem_opM0_domain_iff`,
  `opM0_apply`, `opM0_spectrum_gap`: Section 6 spectral theorem for $\mathcal{M}_0$.
* `Papers.«arxiv-2204.10748».BirthDeathRates.tendsto_lambdaRate_atTop`,
  `tendsto_muRate_atTop`, `formalLKExpr`, `calLKOnCore`, `tendsto_formalLKExpr_atTop`,
  `tendsto_calLK_c00_to_opM0`, `tendsto_calLKOnCore_atTop`: Section 3.1 convergence on $c_{00}$.

## Source correspondence

* `\label{specdeux}`: `BirthDeathRates.eq_zero_of_forall_inner_eigenvectorM0_eq_zero`,
  `BirthDeathRates.m0HilbertBasis`, `BirthDeathRates.isSelfAdjoint_opM0`,
  `BirthDeathRates.opM0_eq_unitaryConj_lpDiagonalOp`, `BirthDeathRates.hasCompactResolvent_opM0`,
  `BirthDeathRates.opM0_spectrum_eq`, `BirthDeathRates.opM0_eigenspace_finrank_le_one`,
  `BirthDeathRates.opM0_eigenspace_finrank_eq_one`, `BirthDeathRates.mem_opM0_domain_iff`,
  `BirthDeathRates.opM0_apply`, `BirthDeathRates.opM0_spectrum_gap`.
* `\label{convM0}`: `BirthDeathRates.tendsto_lambdaRate_atTop`,
  `BirthDeathRates.tendsto_muRate_atTop`, `BirthDeathRates.formalLKExpr`,
  `BirthDeathRates.calLKOnCore`, `BirthDeathRates.tendsto_formalLKExpr_atTop`,
  `BirthDeathRates.tendsto_calLK_c00_to_opM0`, `BirthDeathRates.tendsto_calLKOnCore_atTop`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2204_10748

/-! ### Private `ℕ+`, decay, and `ℓ²` helpers -/

section Helpers

private lemma pnat_one_lt_add_one (k : ℕ+) : (1 : ℕ+) < k + 1 := Nat.lt_add_of_pos_left k.pos

private lemma pnat_sub_one_val {n : ℕ+} (hn : (1 : ℕ+) < n) :
    ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - 1 := by rw [PNat.sub_coe]; simp [hn]

private lemma pnat_add_one_sub_one (k : ℕ+) : k + 1 - 1 = k :=
  PNat.eq (by rw [pnat_sub_one_val (pnat_one_lt_add_one k)]; change (k : ℕ) + 1 - 1 = _; omega)

private lemma pnat_sub_one_add_one {n : ℕ+} (hn : (1 : ℕ+) < n) : n - 1 + 1 = n :=
  PNat.eq (by
    change ((n - 1 : ℕ+) : ℕ) + 1 = (n : ℕ)
    rw [pnat_sub_one_val hn]; have : 1 < (n : ℕ) := hn; omega)

private lemma pnat_add_one_coe_real (n : ℕ+) : (((n + 1 : ℕ+) : ℕ) : ℝ) = (n : ℝ) + 1 := by
  push_cast; rfl

private lemma pnat_sub_one_coe_real {n : ℕ+} (hn : (1 : ℕ+) < n) :
    (((n - 1 : ℕ+) : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [pnat_sub_one_val hn, Nat.cast_sub n.pos, Nat.cast_one]

private def natEquivPNat : ℕ ≃ ℕ+ where
  toFun k := ⟨k + 1, Nat.succ_pos k⟩
  invFun n := (n : ℕ) - 1
  left_inv k := by simp
  right_inv n := PNat.eq (by change (n : ℕ) - 1 + 1 = (n : ℕ); have := n.pos; omega)

private lemma exists_pow_mul_pow_le {s ρ : ℝ} (hs : 0 < s) (hsρ : s < ρ) :
    ∀ k : ℕ, ∃ C > 0, ∀ n : ℕ, (n : ℝ) ^ k * s ^ n ≤ C * ρ ^ n
  | 0 => ⟨1, one_pos, fun n ↦ by simpa using pow_le_pow_left₀ hs.le hsρ.le n⟩
  | k + 1 => by
      let m : ℝ := (s + ρ) / 2
      have hsm : s < m := by dsimp [m]; linarith
      have hmρ : m < ρ := by dsimp [m]; linarith
      have hm0 : 0 < m := hs.trans hsm
      obtain ⟨C₁, hC₁, h1⟩ := exists_pow_mul_pow_le hs hsm k
      let ε : ℝ := ρ / m - 1
      have hε : 0 < ε := sub_pos.mpr ((one_lt_div hm0).mpr hmρ)
      refine ⟨C₁ * ε⁻¹, mul_pos hC₁ (inv_pos.mpr hε), fun n ↦ ?_⟩
      have hbern : (n : ℝ) * m ^ n ≤ ε⁻¹ * ρ ^ n := by
        have hpow : 1 + (n : ℝ) * ε ≤ (ρ / m) ^ n := by
          simpa only [show 1 + ε = ρ / m by dsimp [ε]; ring] using
            one_add_mul_le_pow (by linarith : -2 ≤ ε) n
        rw [div_pow] at hpow
        have hmul : (n : ℝ) * ε * m ^ n ≤ ρ ^ n := (le_div_iff₀ (pow_pos hm0 n)).mp (by linarith)
        calc (n : ℝ) * m ^ n = ε⁻¹ * ((n : ℝ) * ε * m ^ n) := by field_simp [hε.ne']
          _ ≤ ε⁻¹ * ρ ^ n := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hε.le)
      have hstep := mul_le_mul_of_nonneg_left (h1 n) (Nat.cast_nonneg n)
      have hstep2 := mul_le_mul_of_nonneg_left hbern hC₁.le
      rw [pow_succ']; linarith

private lemma exists_abs_eval_mul_pow_le (P : ℝ[X]) {s ρ : ℝ} (hs : 0 < s) (hsρ : s < ρ) :
    ∃ C > 0, ∀ n : ℕ+, |P.eval (n : ℝ)| * s ^ (n : ℕ) ≤ C * ρ ^ (n : ℕ) := by
  let M : ℝ := (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
  obtain ⟨C₀, hC₀, hpow⟩ := exists_pow_mul_pow_le hs hsρ P.natDegree
  refine ⟨M * C₀, mul_pos hM hC₀, fun n ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have heval : |P.eval (n : ℝ)| ≤ M * (n : ℝ) ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum (g := fun j ↦
        |P.coeff j| * (n : ℝ) ^ P.natDegree) fun j hj ↦ ?_).trans ?_
    · rw [abs_mul, abs_of_nonneg (a := (n : ℝ) ^ j) (pow_nonneg (Nat.cast_nonneg _) j)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hn1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (abs_nonneg _)
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (pow_nonneg (Nat.cast_nonneg _) _)
  have h1 := mul_le_mul_of_nonneg_right heval (pow_nonneg hs.le (n : ℕ))
  have h2 := mul_le_mul_of_nonneg_left (hpow n) hM.le
  linarith

private lemma rpow_div_two_eq_sqrt_pow {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    r ^ ((n : ℝ) / 2) = Real.sqrt r ^ n := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]; ring_nf

private lemma lp_norm_sq_eq_tsum (u : l2Seq) : ‖u‖ ^ 2 = ∑' n : ℕ+, ‖u n‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u

private lemma lp_summable_norm_sq (u : l2Seq) : Summable fun n : ℕ+ ↦ ‖u n‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp u)

private lemma lp_inner_eq_tsum_star (u v : l2Seq) :
    ⟪u, v⟫_ℂ = ∑' n : ℕ+, star (u n) * v n := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun _ ↦ by rw [RCLike.inner_apply, starRingEnd_apply]; ring

private lemma linearPMap_adjoint_neg (T : l2Seq →ₗ.[ℂ] l2Seq) : (-T)† = -T† := by
  have h1 : (-1 : ℂ) • T = -T := LinearPMap.ext rfl fun _ _ _ ↦ neg_one_smul ℂ _
  have h2 : starRingEnd ℂ (-1 : ℂ) • T† = -T† :=
    LinearPMap.ext rfl fun _ _ _ ↦ by simp [LinearPMap.smul_apply]
  exact h1 ▸ h2 ▸ LinearPMap.adjoint_smul T (neg_ne_zero.mpr one_ne_zero : (-1 : ℂ) ≠ 0)

end Helpers

namespace BirthDeathRates

variable (R : BirthDeathRates)

/-! ### 1. Completeness via Analytic Power Series and `m0HilbertBasis` -/

section Completeness

/-- Completeness of the eigenfamily `{eigenvectorM0 m}` in $\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$:
any vector orthogonal to every `eigenvectorM0 m` vanishes identically (`\label{specdeux}`). -/
theorem eq_zero_of_forall_inner_eigenvectorM0_eq_zero {u : l2Seq}
    (hu : ∀ m : ℕ+, ⟪u, R.eigenvectorM0 m⟫_ℂ = 0) : u = 0 := by
  set r := derivWithin R.d (Set.Ici 0) 0 / derivWithin R.b (Set.Ici 0) 0
  have hr0 : 0 < r := div_pos R.derivWithin_d_zero_pos R.derivWithin_b_zero_pos
  have hr1 : r < 1 := (div_lt_one R.derivWithin_b_zero_pos).mpr R.d_deriv0_lt_b_deriv0
  have hs0 : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hs1 : Real.sqrt r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hr0.le hr1
  let ρ : ℝ := (Real.sqrt r + 1) / 2
  have hsρ : Real.sqrt r < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hρ0 : 0 < ρ := hs0.trans hsρ
  let a : ℕ → ℂ := fun n ↦
    if h : 0 < n then
      star (u ⟨n, h⟩) * ((Real.sqrt (n : ℝ) * r ^ ((n : ℝ) / 2) : ℝ) : ℂ)
    else 0
  obtain ⟨K₀, hK₀, hpow1⟩ := exists_pow_mul_pow_le hs0 hsρ 1
  let C : ℝ := (‖u‖ + 1) * K₀
  have hC : 0 < C := by positivity
  have ha_bd : ∀ n : ℕ, ‖a n‖ ≤ C * ρ ^ n := fun n ↦ by
    by_cases h : 0 < n
    · simp only [a, h, ↓reduceDIte, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        rpow_div_two_eq_sqrt_pow hr0.le, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (pow_nonneg hs0.le _)]
      have hu_le : ‖u ⟨n, h⟩‖ ≤ ‖u‖ + 1 :=
        (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u ⟨n, h⟩).trans (by linarith)
      have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
        nlinarith⟩
      have h1 : Real.sqrt (n : ℝ) * Real.sqrt r ^ n ≤ K₀ * ρ ^ n :=
        (mul_le_mul_of_nonneg_right hsq_le (pow_nonneg hs0.le _)).trans
          (by simpa only [pow_one] using hpow1 n)
      calc ‖u ⟨n, h⟩‖ * (Real.sqrt (n : ℝ) * Real.sqrt r ^ n)
          ≤ (‖u‖ + 1) * (K₀ * ρ ^ n) := mul_le_mul hu_le h1 (by positivity) (by positivity)
        _ = C * ρ ^ n := by dsimp [C]; ring
    · simp only [a, h, ↓reduceDIte, norm_zero]; exact mul_nonneg hC.le (pow_nonneg hρ0.le n)
  have hmoment_poly : ∀ P : ℝ[X], ∑' n : ℕ, a n * ((P.eval (n : ℝ) : ℝ) : ℂ) = 0 := fun P ↦ by
    let d := P.natDegree
    obtain ⟨c, hc⟩ := R.exists_poly_eq_sum_orthoPolyM0 d P le_rfl
    have hP_sum : ∀ P₀ : ℝ[X], Summable fun n : ℕ ↦ a n * ((P₀.eval (n : ℝ) : ℝ) : ℂ) :=
      fun P₀ ↦ by
        obtain ⟨D, hD, hbd⟩ := exists_abs_eval_mul_pow_le P₀ hρ0 (by linarith : ρ < (ρ + 1) / 2)
        refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (C * D) * ((ρ + 1) / 2) ^ n)
          ((summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left _) fun n ↦ ?_
        by_cases hn : 0 < n
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := mul_le_mul_of_nonneg_right (ha_bd n) (abs_nonneg (P₀.eval (n : ℝ)))
          have hbd_n : |P₀.eval (n : ℝ)| * ρ ^ n ≤ D * ((ρ + 1) / 2) ^ n := hbd ⟨n, hn⟩
          have h2 := mul_le_mul_of_nonneg_left hbd_n hC.le
          linarith
        · simp only [a, hn, ↓reduceDIte, zero_mul, norm_zero]; positivity
    have horth : ∀ m : ℕ+, ∑' n : ℕ, a n * (((R.orthoPolyM0 m).eval (n : ℝ) : ℝ) : ℂ) = 0 :=
      fun m ↦ by
        rw [(hP_sum (R.orthoPolyM0 m)).tsum_eq_zero_add, show a 0 = 0 by simp [a], zero_mul,
          zero_add]
        have hinner := hu m
        rw [lp_inner_eq_tsum_star, ← natEquivPNat.tsum_eq] at hinner
        rw [← hinner]
        refine tsum_congr fun k ↦ ?_
        have hk : 0 < k + 1 := Nat.succ_pos k
        have heq_pnat : (⟨k + 1, hk⟩ : ℕ+) = natEquivPNat k := rfl
        have heq_real : ((k + 1 : ℕ) : ℝ) = ((natEquivPNat k : ℕ) : ℝ) := rfl
        simp only [a, hk, ↓reduceDIte, heq_pnat, heq_real, R.eigenvectorM0_apply]
        change star (u (natEquivPNat k)) *
            ((Real.sqrt ((natEquivPNat k : ℕ) : ℝ) *
              r ^ (((natEquivPNat k : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
            (((R.orthoPolyM0 m).eval ((natEquivPNat k : ℕ) : ℝ) : ℝ) : ℂ) =
          star (u (natEquivPNat k)) *
            ((Real.sqrt ((natEquivPNat k : ℕ) : ℝ) *
              r ^ (((natEquivPNat k : ℕ) : ℝ) / 2) *
              (R.orthoPolyM0 m).eval ((natEquivPNat k : ℕ) : ℝ) : ℝ) : ℂ)
        push_cast; ring
    have hlin : (fun n : ℕ ↦ a n * ((P.eval (n : ℝ) : ℝ) : ℂ)) =
        fun n : ℕ ↦ ∑ j : Fin (d + 1),
          (c j : ℂ) * (a n * (((R.orthoPolyM0 (natEquivPNat j.1)).eval (n : ℝ) : ℝ) : ℂ)) := by
      ext n
      have hev : P.eval (n : ℝ) =
          ∑ j : Fin (d + 1), c j * (R.orthoPolyM0 (natEquivPNat j.1)).eval (n : ℝ) := by
        conv_lhs => rw [hc]
        rw [Polynomial.eval_finsetSum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [eval_mul, eval_C]; rfl
      rw [hev]; push_cast; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, Summable.tsum_finsetSum
      (fun j _ ↦ (hP_sum (R.orthoPolyM0 (natEquivPNat j.1))).mul_left _)]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [tsum_mul_left, horth (natEquivPNat j.1), mul_zero]
  have hchoose : ∀ k : ℕ, ∑' n : ℕ, a n * ((n.choose k : ℕ) : ℂ) = 0 := fun k ↦ by
    have hfac : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    refine (mul_eq_zero.mp ?_).resolve_left hfac
    rw [← tsum_mul_left, ← hmoment_poly (descPochhammer ℝ k)]
    refine tsum_congr fun n ↦ ?_
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; ring
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  let Rrad : ℝ≥0 := ⟨ρ⁻¹, (inv_pos.mpr hρ0).le⟩
  have hR_le : (Rrad : ℝ≥0∞) ≤ p.radius := p.le_radius_of_bound C fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_norm, show (Rrad : ℝ) = ρ⁻¹ from rfl, inv_pow]
    calc ‖a n‖ * (ρ ^ n)⁻¹
        ≤ (C * ρ ^ n) * (ρ ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_right (ha_bd n) (inv_nonneg.mpr (pow_nonneg hρ0.le n))
      _ = C := mul_inv_cancel_right₀ (pow_ne_zero n hρ0.ne') C
  have hR_pos : (0 : ℝ≥0∞) < (Rrad : ℝ≥0∞) := ENNReal.coe_pos.mpr (inv_pos.mpr hρ0)
  have hp_ball : HasFPowerSeriesOnBall p.sum p 0 (Rrad : ℝ≥0∞) :=
    (p.hasFPowerSeriesOnBall (hR_pos.trans_le hR_le)).mono hR_pos hR_le
  have hanal : AnalyticOnNhd ℂ p.sum (Metric.ball (0 : ℂ) ρ⁻¹) := by
    have heball : Metric.eball (0 : ℂ) (Rrad : ℝ≥0∞) = Metric.ball (0 : ℂ) ρ⁻¹ := by
      ext z
      rw [Metric.mem_eball, Metric.mem_ball, edist_lt_coe, ← NNReal.coe_lt_coe, coe_nndist]
      rfl
    exact heball ▸ hp_ball.analyticOnNhd
  have h1_lt : (1 : ℝ) < ρ⁻¹ := (one_lt_inv₀ hρ0).mpr hρ1
  have hzero_ball : ∀ z ∈ Metric.ball (1 : ℂ) (ρ⁻¹ - 1), p.sum z = 0 := fun z hz ↦ by
    set w : ℂ := z - 1
    have hw_lt : ‖w‖ < ρ⁻¹ - 1 := by simpa [Metric.mem_ball, dist_eq_norm, w] using hz
    have h1w : ρ * (1 + ‖w‖) < 1 := by
      calc ρ * (1 + ‖w‖) < ρ * ρ⁻¹ := mul_lt_mul_of_pos_left (by linarith) hρ0
        _ = 1 := mul_inv_cancel₀ hρ0.ne'
    have hsum_prod : Summable (Function.uncurry fun n k : ℕ ↦
        a n * ((n.choose k : ℕ) : ℂ) * w ^ k) := by
      refine Summable.of_norm ?_
      rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
      refine ⟨fun n ↦ summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_, ?_⟩
      · simp [Nat.choose_eq_zero_of_lt (show n < k by rw [Finset.mem_range] at hk; omega)]
      · have hinner : ∀ n : ℕ,
            (∑' k : ℕ, ‖a n * ((n.choose k : ℕ) : ℂ) * w ^ k‖) = ‖a n‖ * (1 + ‖w‖) ^ n :=
          fun n ↦ by
            rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
              simp [Nat.choose_eq_zero_of_lt (show n < k by rw [Finset.mem_range] at hk; omega)],
              add_comm 1 ‖w‖, add_pow, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by
              rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, one_pow, mul_one]; ring
        refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          ((summable_geometric_of_lt_one (by positivity) h1w).mul_left C)
        dsimp only [Function.uncurry_apply_pair]
        rw [hinner n]
        calc ‖a n‖ * (1 + ‖w‖) ^ n
            ≤ (C * ρ ^ n) * (1 + ‖w‖) ^ n :=
              mul_le_mul_of_nonneg_right (ha_bd n) (pow_nonneg (by positivity) n)
          _ = C * (ρ * (1 + ‖w‖)) ^ n := by rw [mul_pow]; ring
    have hsum_z : p.sum z = ∑' n : ℕ, a n * z ^ n := by
      change FormalMultilinearSeries.ofScalarsSum a z = _
      rw [FormalMultilinearSeries.ofScalars_sum_eq]; simp [smul_eq_mul]
    have hbin : ∀ n : ℕ, a n * z ^ n = ∑' k : ℕ, a n * ((n.choose k : ℕ) : ℂ) * w ^ k :=
      fun n ↦ by
        rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
          simp [Nat.choose_eq_zero_of_lt (show n < k by rw [Finset.mem_range] at hk; omega)],
          show z = w + 1 by dsimp [w]; ring, add_pow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one]; ring
    rw [hsum_z]; simp_rw [hbin]
    rw [← hsum_prod.tsum_comm' (fun n ↦ hsum_prod.prod_factor n)
      (fun k ↦ hsum_prod.prod_symm.prod_factor k)]
    simpa only [tsum_mul_right, hchoose, zero_mul] using (tsum_zero : ∑' _ : ℕ, (0 : ℂ) = 0)
  have hev1 : p.sum =ᶠ[𝓝 (1 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (sub_pos.mpr h1_lt)] with z hz
    exact hzero_ball z hz
  have hzero_all : Set.EqOn p.sum 0 (Metric.ball (0 : ℂ) ρ⁻¹) :=
    hanal.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) ρ⁻¹).isPreconnected
      (by simpa [Metric.mem_ball, dist_zero_right] using h1_lt) hev1
  have hev0 : p.sum =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hρ0)] with z hz
    exact hzero_all hz
  have ha0 : a = 0 := (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp
    (hp_ball.hasFPowerSeriesAt.eq_zero_of_eventually hev0)
  ext n
  have han : a (n : ℕ) = 0 := congrFun ha0 (n : ℕ)
  simp only [a, n.pos, ↓reduceDIte] at han
  have hw_ne : ((Real.sqrt (n : ℝ) * r ^ ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.pos))
      (Real.rpow_pos_of_pos hr0 _)).ne'
  exact star_eq_zero.mp ((mul_eq_zero.mp han).resolve_right hw_ne)

private lemma orthogonal_span_normEigenvectorM0_eq_bot :
    (Submodule.span ℂ (Set.range R.normEigenvectorM0))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu
  refine R.eq_zero_of_forall_inner_eigenvectorM0_eq_zero fun m ↦ ?_
  have h0 : ⟪R.normEigenvectorM0 m, u⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ u).mp hu _ (Submodule.subset_span ⟨m, rfl⟩)
  rw [R.normEigenvectorM0_def, inner_smul_left] at h0
  have hinv_ne : starRingEnd ℂ ((‖R.eigenvectorM0 m‖ : ℂ)⁻¹) ≠ 0 := by
    simp [norm_ne_zero_iff.mpr (R.eigenvectorM0_ne_zero m)]
  exact inner_eq_zero_symm.mp ((mul_eq_zero.mp h0).resolve_left hinv_ne)

/-- Orthonormal Hilbert basis of $\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$ formed by the normalized
eigenvectors of $\mathcal{M}_0$ (`\label{specdeux}`). -/
def m0HilbertBasis : HilbertBasis ℕ+ ℂ l2Seq :=
  HilbertBasis.mkOfOrthogonalEqBot R.orthonormal_normEigenvectorM0
    R.orthogonal_span_normEigenvectorM0_eq_bot

@[simp, grind =]
lemma m0HilbertBasis_apply (m : ℕ+) : R.m0HilbertBasis m = R.normEigenvectorM0 m := by
  change (HilbertBasis.mkOfOrthogonalEqBot R.orthonormal_normEigenvectorM0
    R.orthogonal_span_normEigenvectorM0_eq_bot) m = R.normEigenvectorM0 m
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot R.orthonormal_normEigenvectorM0
    R.orthogonal_span_normEigenvectorM0_eq_bot) m

end Completeness

/-! ### 2. Full Spectral Theorem for $\mathcal{M}_0$ (`\label{specdeux}`) -/

section SpectralTheorem

/-- Theorem `\label{specdeux}` (self-adjointness): the closure `opM0` is self-adjoint on
$\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$. -/
theorem isSelfAdjoint_opM0 : IsSelfAdjoint R.opM0 := by
  let T : l2Seq →ₗ.[ℂ] l2Seq := -R.opM0Core
  have hTd : Dense (T.domain : Set l2Seq) := R.opM0Core_denseDomain
  have hTsym : T.IsFormalAdjoint T := fun x y ↦ by
    change ⟪-R.opM0Core x, (y : l2Seq)⟫_ℂ = ⟪(x : l2Seq), -R.opM0Core y⟫_ℂ
    rw [inner_neg_left, inner_neg_right, R.opM0Core_isFormalAdjoint x y]
  have hdenseM0 : Dense (R.opM0.domain : Set l2Seq) := by
    rw [R.opM0_def]; exact LinearPMap.dense_closure_domain R.opM0Core_denseDomain
  have hTesa : T.IsEssentiallySelfAdjoint := by
    rw [LinearPMap.isEssentiallySelfAdjoint_iff_forall_adjoint_add_self_eq_zero_of_isNonnegative
      hTd hTsym R.neg_opM0Core_isNonnegative]
    intro y hy
    have hadj_eq : T† = -R.opM0† := by
      dsimp only [T]
      rw [linearPMap_adjoint_neg, R.opM0_def,
        R.opM0Core_isClosable.adjoint_closure R.opM0Core_denseDomain]
    have hy_mem : (y : l2Seq) ∈ R.opM0†.domain := hadj_eq.le.1 y.2
    have hy_neg : T† y = -R.opM0† ⟨(y : l2Seq), hy_mem⟩ := hadj_eq.le.2 rfl
    have hTy_eq : R.opM0† ⟨(y : l2Seq), hy_mem⟩ = (y : l2Seq) := by
      rw [hy_neg, neg_add_eq_sub, sub_eq_zero] at hy
      exact hy.symm
    refine R.eq_zero_of_forall_inner_eigenvectorM0_eq_zero fun m ↦ ?_
    have hpair := LinearPMap.adjoint_isFormalAdjoint hdenseM0 ⟨(y : l2Seq), hy_mem⟩
      ⟨R.eigenvectorM0 m, R.eigenvectorM0_mem_opM0_domain m⟩
    rw [hTy_eq, R.opM0_eigenvectorM0 m, inner_smul_right] at hpair
    have hcomb : (((1 + (m : ℝ) * R.rate2 : ℝ) : ℂ)) * ⟪(y : l2Seq), R.eigenvectorM0 m⟫_ℂ = 0 := by
      push_cast; linear_combination hpair
    have hne : (((1 + (m : ℝ) * R.rate2 : ℝ) : ℂ)) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      have hmr : 0 < (m : ℝ) * R.rate2 := mul_pos (Nat.cast_pos.mpr m.pos) R.rate2_pos
      linarith
    exact (mul_eq_zero.mp hcomb).resolve_left hne
  have hTadj_sa : IsSelfAdjoint T† := hTesa.isSelfAdjoint_adjoint
  have hadj_sa : IsSelfAdjoint R.opM0Core† := by
    have h1 : T† = -R.opM0Core† := linearPMap_adjoint_neg R.opM0Core
    rw [h1, LinearPMap.isSelfAdjoint_def, linearPMap_adjoint_neg] at hTadj_sa
    exact LinearPMap.isSelfAdjoint_def.mpr (neg_inj.mp hTadj_sa)
  rw [R.opM0_def]
  exact (LinearPMap.isSelfAdjoint_closure_iff_isSelfAdjoint_adjoint
    R.opM0Core_denseDomain R.opM0Core_isFormalAdjoint).mpr hadj_sa

/-- Theorem `\label{specdeux}` (unitary diagonalization): `opM0` is unitarily equivalent via
`m0HilbertBasis` to the discrete diagonal operator with eigenvalues $-m (b'(0) - d'(0))$. -/
theorem opM0_eq_unitaryConj_lpDiagonalOp :
    R.opM0 =
      LinearPMap.unitaryConj R.m0HilbertBasis.repr.symm
        (MeasureTheory.lpDiagonalOp (fun m : ℕ+ ↦ (-((m : ℝ) * R.rate2) : ℂ))) := by
  let Λ : ℕ+ → ℂ := fun m ↦ (-((m : ℝ) * R.rate2) : ℂ)
  let D : l2Seq →ₗ.[ℂ] l2Seq :=
    LinearPMap.unitaryConj R.m0HilbertBasis.repr.symm (MeasureTheory.lpDiagonalOp Λ)
  have hDsa : IsSelfAdjoint D :=
    (MeasureTheory.isSelfAdjoint_unitaryConj_lpDiagonalOp_iff Λ
      R.m0HilbertBasis.repr.symm).mpr fun m ↦ by simp [Λ]
  have hcoord : ∀ (x : R.opM0.domain) (m : ℕ+),
      (R.m0HilbertBasis.repr (R.opM0 x)) m = Λ m * (R.m0HilbertBasis.repr (x : l2Seq)) m := by
    intro x m
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, R.m0HilbertBasis_apply,
      ← R.opM0_isFormalAdjoint ⟨R.normEigenvectorM0 m, R.normEigenvectorM0_mem_opM0_domain m⟩ x,
      R.opM0_normEigenvectorM0 m, inner_smul_left]
    simp [Λ, Complex.conj_ofReal]
  have hdom : R.opM0.domain ≤ D.domain := fun x hx ↦ by
    rw [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
      MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff,
      show (fun m : ℕ+ ↦ Λ m * (R.m0HilbertBasis.repr x) m) =
        (R.m0HilbertBasis.repr (R.opM0 ⟨x, hx⟩) : ℕ+ → ℂ) from
        funext fun m ↦ (hcoord ⟨x, hx⟩ m).symm]
    exact lp.memℓp _
  refine R.isSelfAdjoint_opM0.eq_of_le hDsa ⟨hdom, fun x y hxy ↦ ?_⟩
  rw [← (Subtype.ext hxy : (⟨(x : l2Seq), hdom x.2⟩ : D.domain) = y), LinearPMap.unitaryConj_apply]
  apply R.m0HilbertBasis.repr.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext m; rw [MeasureTheory.lpDiagonalOp_apply]; exact hcoord x m

/-- `-opM0` is nonnegative on `opM0.domain`. -/
theorem neg_opM0_isNonnegative : (-R.opM0).IsNonnegative := by
  intro x
  let U := R.m0HilbertBasis.repr.symm
  let Λ : ℕ+ → ℂ := fun m ↦ (-((m : ℝ) * R.rate2) : ℂ)
  have heq : R.opM0 = LinearPMap.unitaryConj U (MeasureTheory.lpDiagonalOp Λ) :=
    R.opM0_eq_unitaryConj_lpDiagonalOp
  have hx_mem : (x : l2Seq) ∈ (LinearPMap.unitaryConj U (MeasureTheory.lpDiagonalOp Λ)).domain :=
    heq.le.1 x.2
  let y : (MeasureTheory.lpDiagonalOp Λ).domain :=
    ⟨U.symm (x : l2Seq), LinearPMap.mem_unitaryConj_domain_iff.mp hx_mem⟩
  have hval : R.opM0 ⟨(x : l2Seq), x.2⟩ =
      LinearPMap.unitaryConj U (MeasureTheory.lpDiagonalOp Λ) ⟨(x : l2Seq), hx_mem⟩ :=
    heq.le.2 (y := ⟨(x : l2Seq), hx_mem⟩) rfl
  have hinner : ⟪(x : l2Seq), (-R.opM0) x⟫_ℂ =
      -⟪(y : l2Seq), MeasureTheory.lpDiagonalOp Λ y⟫_ℂ := by
    change ⟪(x : l2Seq), -R.opM0 ⟨(x : l2Seq), x.2⟩⟫_ℂ = _
    rw [hval, inner_neg_right, LinearPMap.unitaryConj_apply,
      ← U.inner_map_map (y : l2Seq), LinearIsometryEquiv.apply_symm_apply]
  change 0 * ‖(x : l2Seq)‖ ^ 2 ≤ (⟪(x : l2Seq), (-R.opM0) x⟫_ℂ).re
  rw [zero_mul, hinner, Complex.neg_re, lp_inner_eq_tsum_star]
  have hsum : Summable fun m : ℕ+ ↦ star ((y : l2Seq) m) * (MeasureTheory.lpDiagonalOp Λ y) m := by
    have hcauchy : Summable fun m : ℕ+ ↦ ‖(y : l2Seq) m‖ * ‖(MeasureTheory.lpDiagonalOp Λ y) m‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun m ↦ by
          have := sq_nonneg (‖(y : l2Seq) m‖ - ‖(MeasureTheory.lpDiagonalOp Λ y) m‖)
          change _ ≤ (‖(y : l2Seq) m‖ ^ 2 + ‖(MeasureTheory.lpDiagonalOp Λ y) m‖ ^ 2) / 2
          linarith)
        (((lp_summable_norm_sq (y : l2Seq)).add
          (lp_summable_norm_sq (MeasureTheory.lpDiagonalOp Λ y))).div_const 2)
    exact Summable.of_norm_bounded hcauchy fun m ↦ by rw [norm_mul, norm_star]
  rw [Complex.re_tsum hsum, ← tsum_neg]
  refine tsum_nonneg fun m ↦ ?_
  rw [MeasureTheory.lpDiagonalOp_apply]; dsimp only [Λ]
  have hself : (star ((y : l2Seq) m) * (y : l2Seq) m).re = ‖(y : l2Seq) m‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hterm : star ((y : l2Seq) m) * (-(((m : ℝ) : ℂ) * (R.rate2 : ℂ)) * (y : l2Seq) m) =
      -(((m : ℝ) * R.rate2 : ℝ) : ℂ) * (star ((y : l2Seq) m) * (y : l2Seq) m) := by
    push_cast; ring
  rw [hterm, neg_mul, Complex.neg_re, neg_neg, Complex.re_ofReal_mul, hself]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) R.rate2_pos.le) (sq_nonneg _)

/-- Theorem `\label{specdeux}` (compact resolvent): `opM0` has compact resolvent. -/
theorem hasCompactResolvent_opM0 : R.opM0.HasCompactResolvent := by
  let Λ : ℕ+ → ℂ := fun m ↦ (-((m : ℝ) * R.rate2) : ℂ)
  let D : l2Seq →ₗ.[ℂ] l2Seq := MeasureTheory.lpDiagonalOp Λ
  let U : l2Seq ≃ₗᵢ[ℂ] l2Seq := R.m0HilbertBasis.repr.symm
  have hDreal : ∀ m : ℕ+, (Λ m).im = 0 := fun _ ↦ by simp [Λ]
  have hI_D : Complex.I ∈ D.resolventSet :=
    MeasureTheory.lpDiagonalOp_mem_resolventSet hDreal (by simp)
  rw [R.isSelfAdjoint_opM0.hasCompactResolvent_iff_isCompactOperator_resolvent (z := Complex.I)
    (by simp)]
  have hres_eq : (R.opM0.resolvent Complex.I : l2Seq → l2Seq) =
      (U : l2Seq →L[ℂ] l2Seq) ∘ (D.resolvent Complex.I ∘ (U.symm : l2Seq →L[ℂ] l2Seq)) := by
    rw [R.opM0_eq_unitaryConj_lpDiagonalOp, LinearPMap.resolvent_unitaryConj U hI_D]
    ext f; simp [ContinuousLinearMap.comp_apply]
  rw [hres_eq]
  suffices hcompD : IsCompactOperator (D.resolvent Complex.I) from
    (hcompD.comp_clm (U.symm : l2Seq →L[ℂ] l2Seq)).clm_comp (U : l2Seq →L[ℂ] l2Seq)
  let coeff : ℕ+ → ℂ := fun m ↦ (Complex.I - Λ m)⁻¹
  have hcoeff_bd : ∀ m : ℕ+, ‖coeff m‖ ≤ ((m : ℝ) * R.rate2)⁻¹ := fun m ↦ by
    dsimp only [coeff, Λ]; rw [norm_inv, sub_neg_eq_add]
    refine inv_anti₀ (mul_pos (Nat.cast_pos.mpr m.pos) R.rate2_pos) ?_
    simpa using Complex.re_le_norm (Complex.I + ((m : ℝ) * R.rate2 : ℂ))
  let F : ℕ → l2Seq →L[ℂ] l2Seq := fun N ↦
    ∑ k ∈ Finset.range N,
      (coeff (natEquivPNat k) •
        ContinuousLinearMap.smulRight
          (lp.evalCLM (𝕜 := ℂ) (fun _ : ℕ+ ↦ ℂ) 2 (natEquivPNat k))
          (lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 (natEquivPNat k) (1 : ℂ)))
  have hF_sum : ∀ (N : ℕ) (f : l2Seq), F N f = ∑ k ∈ Finset.range N,
      (coeff (natEquivPNat k) * f (natEquivPNat k)) •
        lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 (natEquivPNat k) (1 : ℂ) := fun N f ↦ by
    dsimp only [F]; rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply, mul_smul]
    rfl
  have hF_apply : ∀ (N : ℕ) (f : l2Seq) (m : ℕ+),
      F N f m = if (m : ℕ) ≤ N then coeff m * f m else 0 := fun N f m ↦ by
    rw [hF_sum]
    have hev : ∀ s : Finset ℕ, (∑ k ∈ s,
        (coeff (natEquivPNat k) * f (natEquivPNat k)) •
          lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 (natEquivPNat k) (1 : ℂ)) m =
        ∑ k ∈ s, ((coeff (natEquivPNat k) * f (natEquivPNat k)) •
          lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 (natEquivPNat k) (1 : ℂ)) m :=
      fun s ↦ Finset.induction_on s (by simp) fun a s ha ih ↦ by
        rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]
    rw [hev]
    by_cases hm : (m : ℕ) ≤ N
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single ((m : ℕ) - 1)]
      · have hinv : natEquivPNat ((m : ℕ) - 1) = m := natEquivPNat.right_inv m
        rw [hinv, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_self, mul_one]
      · intro k _ hk
        have hne : m ≠ natEquivPNat k := fun heq ↦ hk (by
          have : (m : ℕ) = k + 1 := congrArg PNat.val heq; omega)
        simp [lp.single_apply, hne]
      · intro habs; exact absurd (Finset.mem_range.mpr (by have := m.pos; omega)) habs
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : m ≠ natEquivPNat k := fun heq ↦ by
        have hlt := Finset.mem_range.mp hk
        have : (m : ℕ) = k + 1 := congrArg PNat.val heq; omega
      simp [lp.single_apply, hne]
  have hF_comp : ∀ N : ℕ, IsCompactOperator (F N) := fun N ↦ by
    change F N ∈ compactOperator (RingHom.id ℂ) l2Seq l2Seq
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    change IsCompactOperator _
    have hcomp_eval : IsCompactOperator
        (lp.evalCLM (𝕜 := ℂ) (fun _ : ℕ+ ↦ ℂ) 2 (natEquivPNat k)) :=
      isCompactOperator_of_locallyCompactSpace_dom _
    exact hcomp_eval.clm_comp (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 (natEquivPNat k) (1 : ℂ)))
  have hF_tend : Tendsto F atTop (𝓝 (D.resolvent Complex.I)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) * R.rate2)⁻¹)
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · refine ContinuousLinearMap.opNorm_le_bound _
        (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg (N + 1)) R.rate2_pos.le)) fun f ↦ ?_
      have hsq : ‖(F N - D.resolvent Complex.I) f‖ ^ 2 ≤
          ((((N + 1 : ℕ) : ℝ) * R.rate2)⁻¹ * ‖f‖) ^ 2 := by
        rw [mul_pow, lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum, ← tsum_mul_left]
        refine (lp_summable_norm_sq _).tsum_le_tsum (fun m ↦ ?_)
          ((lp_summable_norm_sq f).mul_left _)
        rw [FunLike.coe_sub, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply, hF_apply N f m,
          MeasureTheory.lpDiagonalOp_resolvent_apply hDreal (by simp) f m]
        change ‖(if (m : ℕ) ≤ N then coeff m * f m else 0) - coeff m * f m‖ ^ 2 ≤
          (((N + 1 : ℕ) : ℝ) * R.rate2)⁻¹ ^ 2 * ‖f m‖ ^ 2
        by_cases hm : (m : ℕ) ≤ N
        · simp only [hm, ↓reduceIte, sub_self, norm_zero, zero_pow two_ne_zero]
          exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
        · simp only [hm, ↓reduceIte, zero_sub, norm_neg, norm_mul, mul_pow]
          have hm_gt : N + 1 ≤ (m : ℕ) := by omega
          have h1 : ‖coeff m‖ ≤ (((N + 1 : ℕ) : ℝ) * R.rate2)⁻¹ :=
            (hcoeff_bd m).trans (inv_anti₀
              (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos N)) R.rate2_pos)
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_gt) R.rate2_pos.le))
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _)
      nlinarith [norm_nonneg ((F N - D.resolvent Complex.I) f),
        mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg (N + 1)) R.rate2_pos.le))
          (norm_nonneg f)]
    · exact tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const R.rate2_pos)
  exact isCompactOperator_of_tendsto hF_tend (Eventually.of_forall hF_comp)

/-- Theorem `\label{specdeux}` (exact spectrum): $\sigma(\mathcal{M}_0) = -S_2$. -/
theorem opM0_spectrum_eq :
    R.opM0.spectrum = (fun x : ℝ ↦ (-x : ℂ)) '' R.setS2 := by
  let Λ : ℕ+ → ℂ := fun m ↦ (-((m : ℝ) * R.rate2) : ℂ)
  let D : l2Seq →ₗ.[ℂ] l2Seq := MeasureTheory.lpDiagonalOp Λ
  rw [R.opM0_eq_unitaryConj_lpDiagonalOp, LinearPMap.spectrum_unitaryConj]
  ext z; simp only [Set.mem_image, R.mem_setS2]
  constructor
  · intro hz; by_contra hnot
    have hne : ∀ m : ℕ+, z ≠ Λ m := fun m hm ↦
      hnot ⟨(m : ℝ) * R.rate2, ⟨m, rfl⟩, by simpa [Λ] using hm.symm⟩
    let N : ℕ := Nat.ceil ((‖z‖ + 1) / R.rate2)
    let S : Finset ℕ+ := (Finset.range N).image natEquivPNat
    let δ : ℝ := if hS : S.Nonempty then min 1 (S.inf' hS fun m ↦ ‖z - Λ m‖) else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; split_ifs with hS
      · exact lt_min one_pos ((Finset.lt_inf'_iff _).mpr fun m _ ↦
          norm_pos_iff.mpr (sub_ne_zero.mpr (hne m)))
      · exact one_pos
    have hδ_le : ∀ m : ℕ+, δ ≤ ‖z - Λ m‖ := fun m ↦ by
      by_cases hm : (m : ℕ) ≤ N
      · have hmS : m ∈ S := Finset.mem_image.mpr
          ⟨(m : ℕ) - 1, Finset.mem_range.mpr (by have := m.pos; omega), natEquivPNat.right_inv m⟩
        have hS : S.Nonempty := ⟨m, hmS⟩
        simp only [δ, hS, ↓reduceDIte]
        exact (min_le_right _ _).trans (Finset.inf'_le (fun k ↦ ‖z - Λ k‖) hmS)
      · have h3 : ‖z‖ + 1 ≤ (m : ℝ) * R.rate2 := (div_le_iff₀ R.rate2_pos).mp <|
          (Nat.le_ceil _).trans (by exact_mod_cast (not_le.mp hm).le)
        have hnorm : ‖Λ m‖ = (m : ℝ) * R.rate2 := by
          have hcast : Λ m = -(((m : ℝ) * R.rate2 : ℝ) : ℂ) := by dsimp [Λ]; push_cast; rfl
          rw [hcast, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) R.rate2_pos.le)]
        have h1_le : 1 ≤ ‖z - Λ m‖ := by
          have hrev := norm_sub_norm_le (Λ m) z; rw [norm_sub_rev] at hrev; linarith
        dsimp only [δ]; split_ifs <;> [exact (min_le_left _ _).trans h1_le; exact h1_le]
    have hDsa : IsSelfAdjoint D :=
      (MeasureTheory.isSelfAdjoint_lpDiagonalOp_iff Λ).mpr fun m ↦ by simp [Λ]
    have hres : z ∈ D.resolventSet := hDsa.mem_resolventSet_of_norm_le hδ_pos fun f ↦ by
      have hsq : (δ * ‖(f : l2Seq)‖) ^ 2 ≤ ‖z • (f : l2Seq) - D f‖ ^ 2 := by
        rw [mul_pow, lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum, ← tsum_mul_left]
        refine ((lp_summable_norm_sq (f : l2Seq)).mul_left _).tsum_le_tsum (fun m ↦ ?_)
          (lp_summable_norm_sq _)
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          MeasureTheory.lpDiagonalOp_apply, ← sub_mul, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ_pos.le (hδ_le m) 2) (sq_nonneg _)
      nlinarith [mul_nonneg hδ_pos.le (norm_nonneg (f : l2Seq)),
        norm_nonneg (z • (f : l2Seq) - D f)]
    exact (D.mem_spectrum_iff z).mp hz hres
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    rw [LinearPMap.mem_spectrum_iff]; intro hres
    have hcast : (-(((m : ℝ) * R.rate2 : ℝ) : ℂ)) = Λ m := by dsimp [Λ]; push_cast; rfl
    rw [hcast] at hres
    have h0 := LinearPMap.eq_zero_of_apply_eq_smul hres _ (MeasureTheory.lpDiagonalOp_single Λ m 1)
    have hval := congrArg (fun x : D.domain ↦ (x : l2Seq) m) h0
    simp at hval

private lemma inner_m0HilbertBasis_eq_zero_of_mem_ker {μ : ℂ}
    {u : R.opM0.domain} (hu : u ∈ LinearMap.ker (R.opM0.smulSub μ)) {m : ℕ+}
    (hne : μ ≠ (-((m : ℝ) * R.rate2) : ℂ)) :
    ⟪R.m0HilbertBasis m, (u : l2Seq)⟫_ℂ = 0 := by
  rw [LinearMap.mem_ker, LinearPMap.smulSub_apply] at hu
  have hmu : R.opM0 u = μ • (u : l2Seq) := (sub_eq_zero.mp hu).symm
  have h1 : ⟪R.m0HilbertBasis m, R.opM0 u⟫_ℂ = μ * ⟪R.m0HilbertBasis m, (u : l2Seq)⟫_ℂ := by
    rw [hmu, inner_smul_right]
  have h2 : ⟪R.m0HilbertBasis m, R.opM0 u⟫_ℂ =
      (-((m : ℝ) * R.rate2) : ℂ) * ⟪R.m0HilbertBasis m, (u : l2Seq)⟫_ℂ := by
    rw [R.m0HilbertBasis_apply, ← R.opM0_isFormalAdjoint
      ⟨R.normEigenvectorM0 m, R.normEigenvectorM0_mem_opM0_domain m⟩ u,
      R.opM0_normEigenvectorM0 m, inner_smul_left]
    simp only [map_neg, map_mul, Complex.conj_ofReal]
  have hcomb : (μ - (-((m : ℝ) * R.rate2) : ℂ)) * ⟪R.m0HilbertBasis m, (u : l2Seq)⟫_ℂ = 0 := by
    linear_combination h1.symm.trans h2
  exact (mul_eq_zero.mp hcomb).resolve_left (sub_ne_zero.mpr hne)

private lemma ker_smulSub_le_span_singleton (m₀ : ℕ+) :
    LinearMap.ker (R.opM0.smulSub (-((m₀ : ℝ) * R.rate2) : ℂ)) ≤
      Submodule.span ℂ
        ({(⟨R.normEigenvectorM0 m₀, R.normEigenvectorM0_mem_opM0_domain m₀⟩ : R.opM0.domain)} :
          Set R.opM0.domain) := by
  intro u hu
  refine Submodule.mem_span_singleton.mpr ⟨⟪R.m0HilbertBasis m₀, (u : l2Seq)⟫_ℂ, ?_⟩
  apply Subtype.ext; apply R.m0HilbertBasis.repr.injective; ext m
  rw [Submodule.coe_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  change ⟪R.m0HilbertBasis m₀, (u : l2Seq)⟫_ℂ * ⟪R.m0HilbertBasis m, R.normEigenvectorM0 m₀⟫_ℂ =
    ⟪R.m0HilbertBasis m, (u : l2Seq)⟫_ℂ
  by_cases hm : m = m₀
  · subst hm
    rw [R.m0HilbertBasis_apply, inner_self_eq_norm_sq_to_K, R.norm_normEigenvectorM0]; simp
  · have hne : (-((m₀ : ℝ) * R.rate2) : ℂ) ≠ (-((m : ℝ) * R.rate2) : ℂ) := fun heq ↦ by
      have hre := congrArg Complex.re heq
      simp only [Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
      exact hm <| PNat.coe_injective <| Nat.cast_injective <|
        mul_right_cancel₀ R.rate2_pos.ne' (neg_inj.mp hre).symm
    rw [R.inner_m0HilbertBasis_eq_zero_of_mem_ker hu hne, R.m0HilbertBasis_apply m,
      R.orthonormal_normEigenvectorM0.2 hm, mul_zero]

/-- Theorem `\label{specdeux}` (simplicity of eigenvalues): every eigenspace of `opM0` has
dimension at most $1$. -/
theorem opM0_eigenspace_finrank_le_one (μ : ℂ) :
    Module.finrank ℂ (LinearMap.ker (R.opM0.smulSub μ)) ≤ 1 := by
  by_cases hex : ∃ m₀ : ℕ+, μ = (-((m₀ : ℝ) * R.rate2) : ℂ)
  · obtain ⟨m₀, rfl⟩ := hex
    let e : R.opM0.domain := ⟨R.normEigenvectorM0 m₀, R.normEigenvectorM0_mem_opM0_domain m₀⟩
    exact (Submodule.finrank_mono (R.ker_smulSub_le_span_singleton m₀)).trans
      (by simpa using finrank_span_le_card (R := ℂ) ({e} : Set R.opM0.domain))
  · push Not at hex
    have hbot : LinearMap.ker (R.opM0.smulSub μ) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun u hu ↦ by
        apply Subtype.ext; apply R.m0HilbertBasis.repr.injective; ext m
        rw [Submodule.coe_zero, map_zero, lp.coeFn_zero, Pi.zero_apply,
          HilbertBasis.repr_apply_apply]
        exact R.inner_m0HilbertBasis_eq_zero_of_mem_ker hu (hex m)
    rw [hbot, finrank_bot]; exact Nat.zero_le 1

/-- Every eigenvalue $-m (b'(0) - d'(0))$ of `opM0` is strictly simple (dimension $1$). -/
theorem opM0_eigenspace_finrank_eq_one (m : ℕ+) :
    Module.finrank ℂ (LinearMap.ker (R.opM0.smulSub (-((m : ℝ) * R.rate2) : ℂ))) = 1 := by
  refine le_antisymm (R.opM0_eigenspace_finrank_le_one _) ?_
  let K := LinearMap.ker (R.opM0.smulSub (-((m : ℝ) * R.rate2) : ℂ))
  let e : R.opM0.domain := ⟨R.normEigenvectorM0 m, R.normEigenvectorM0_mem_opM0_domain m⟩
  have he_mem : e ∈ K := by
    rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, R.opM0_normEigenvectorM0 m, sub_self]
  have he_ne : (⟨e, he_mem⟩ : K) ≠ 0 := fun h0 ↦ by
    have hnorm := congrArg (fun x : K ↦ ‖(x.1 : l2Seq)‖) h0
    simp [e, R.norm_normEigenvectorM0] at hnorm
  have hnt : Nontrivial K := ⟨⟨e, he_mem⟩, 0, he_ne⟩
  have hle := R.ker_smulSub_le_span_singleton m
  have hfin : FiniteDimensional ℂ K :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact Module.finrank_pos

private lemma inner_single_opM0Core (v : l2Seq) (n : ℕ+) :
    ⟪v, R.opM0Core ⟨lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 n 1,
        R.single_mem_opM0Core_domain n 1⟩⟫_ℂ =
      star (R.formalM0 (fun m ↦ v m) n) := by
  set aOff : ℕ+ → ℝ := fun k ↦
    Real.sqrt (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 *
      (k : ℝ) * ((k : ℝ) + 1))
  set aDiag : ℕ+ → ℝ := fun k ↦
    (k : ℝ) * (derivWithin R.b (Set.Ici 0) 0 + derivWithin R.d (Set.Ici 0) 0)
  have haOff_sub : ∀ {k : ℕ+} (hk : (1 : ℕ+) < k),
      aOff (k - 1) = Real.sqrt (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 *
        (k : ℝ) * ((k : ℝ) - 1)) := fun {k} hk ↦ by
    dsimp only [aOff]; rw [pnat_sub_one_coe_real hk]; congr 1; ring
  have hsingle : ∀ m : ℕ+,
      (R.opM0Core ⟨lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 n 1,
          R.single_mem_opM0Core_domain n 1⟩ : l2Seq) m =
        (if m = n + 1 then (aOff n : ℂ) else 0) +
          (if 1 < n ∧ m = n - 1 then (aOff (n - 1) : ℂ) else 0) -
          (if m = n then (aDiag n : ℂ) else 0) := fun m ↦ by
    rw [R.opM0Core_apply, R.formalM0_def]
    have h1 : lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 n (1 : ℂ) (m + 1) =
        if 1 < n ∧ m = n - 1 then 1 else 0 := by
      rw [lp.single_apply]
      by_cases hcond : 1 < n ∧ m = n - 1
      · have heq_idx : m + 1 = n := by rw [hcond.2, pnat_sub_one_add_one hcond.1]
        rw [heq_idx, Pi.single_eq_same]
        simp [hcond]
      · simp only [hcond, ↓reduceIte]
        rw [Pi.single_eq_of_ne]
        intro heq; apply hcond
        have hlt : (1 : ℕ+) < n := heq ▸ pnat_one_lt_add_one m
        exact ⟨hlt, by rw [← heq, pnat_add_one_sub_one]⟩
    have h2 : (if 1 < m then (Real.sqrt (derivWithin R.b (Set.Ici 0) 0 *
          derivWithin R.d (Set.Ici 0) 0 * (m : ℝ) * ((m : ℝ) - 1)) : ℂ) *
            lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 n 1 (m - 1) else 0) =
        if m = n + 1 then (aOff n : ℂ) else 0 := by
      by_cases hm : m = n + 1
      · subst hm
        have hlt := pnat_one_lt_add_one n
        simp only [hlt, ↓reduceIte]
        rw [← haOff_sub hlt, pnat_add_one_sub_one, lp.single_apply_self, mul_one]
      · simp only [hm, ↓reduceIte]
        split_ifs with h1m
        · rw [lp.single_apply, Pi.single_eq_of_ne, mul_zero]
          exact fun heq ↦ hm (by rw [← heq, pnat_sub_one_add_one h1m])
        · rfl
    have h3 : lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 n (1 : ℂ) m = if m = n then 1 else 0 := by
      rw [lp.single_apply]
      by_cases hm : m = n
      · simp [hm]
      · simp [hm]
    rw [h1, h2, h3]
    change (aOff m : ℂ) * (if 1 < n ∧ m = n - 1 then 1 else 0) +
        (if m = n + 1 then (aOff n : ℂ) else 0) -
        (aDiag m : ℂ) * (if m = n then 1 else 0) =
      (if m = n + 1 then (aOff n : ℂ) else 0) +
        (if 1 < n ∧ m = n - 1 then (aOff (n - 1) : ℂ) else 0) -
        (if m = n then (aDiag n : ℂ) else 0)
    have ht_first : (aOff m : ℂ) * (if 1 < n ∧ m = n - 1 then 1 else 0) =
        if 1 < n ∧ m = n - 1 then (aOff (n - 1) : ℂ) else 0 := by
      by_cases hc : 1 < n ∧ m = n - 1
      · simp [hc]
      · simp [hc]
    have ht_third : (aDiag m : ℂ) * (if m = n then 1 else 0) =
        if m = n then (aDiag n : ℂ) else 0 := by
      by_cases hc : m = n
      · subst hc; simp
      · simp [hc]
    rw [ht_first, ht_third]; ring
  rw [lp_inner_eq_tsum_star]
  have hsum1 : Summable fun m : ℕ+ ↦ star (v m) * (if m = n + 1 then (aOff n : ℂ) else 0) :=
    summable_of_ne_finset_zero (s := {n + 1}) fun m hm ↦ by
      have hne : m ≠ n + 1 := Finset.notMem_singleton.mp hm
      simp [hne]
  have hsum2 : Summable fun m : ℕ+ ↦
      star (v m) * (if 1 < n ∧ m = n - 1 then (aOff (n - 1) : ℂ) else 0) :=
    summable_of_ne_finset_zero (s := {n - 1}) fun m hm ↦ by
      have hne : m ≠ n - 1 := Finset.notMem_singleton.mp hm
      simp [hne]
  have hsum3 : Summable fun m : ℕ+ ↦ star (v m) * (if m = n then (aDiag n : ℂ) else 0) :=
    summable_of_ne_finset_zero (s := {n}) fun m hm ↦ by
      have hne : m ≠ n := Finset.notMem_singleton.mp hm
      simp [hne]
  have hrew : (fun m : ℕ+ ↦ star (v m) *
        (R.opM0Core ⟨lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 n 1,
          R.single_mem_opM0Core_domain n 1⟩ : l2Seq) m) =
      fun m : ℕ+ ↦
        (star (v m) * (if m = n + 1 then (aOff n : ℂ) else 0) +
          star (v m) * (if 1 < n ∧ m = n - 1 then (aOff (n - 1) : ℂ) else 0)) -
          star (v m) * (if m = n then (aDiag n : ℂ) else 0) := by
    ext m; rw [hsingle m]; ring
  have ht1 : (∑' m : ℕ+, star (v m) * (if m = n + 1 then (aOff n : ℂ) else 0)) =
      star (v (n + 1)) * (aOff n : ℂ) := by
    rw [tsum_eq_single (n + 1) (fun m hm ↦ by simp [hm])]; simp
  have ht3 : (∑' m : ℕ+, star (v m) * (if m = n then (aDiag n : ℂ) else 0)) =
      star (v n) * (aDiag n : ℂ) := by
    rw [tsum_eq_single n (fun m hm ↦ by simp [hm])]; simp
  rw [hrew, (hsum1.add hsum2).tsum_sub hsum3, hsum1.tsum_add hsum2, ht1, ht3, R.formalM0_def]
  by_cases h1n : (1 : ℕ+) < n
  · have ht2 : (∑' m : ℕ+, star (v m) *
        (if 1 < n ∧ m = n - 1 then (aOff (n - 1) : ℂ) else 0)) =
        star (v (n - 1)) * (aOff (n - 1) : ℂ) := by
      rw [tsum_eq_single (n - 1) (fun m hm ↦ by simp [hm])]; simp [h1n]
    rw [ht2]
    simp only [h1n, ↓reduceIte, haOff_sub h1n, aOff, aDiag,
      map_sub, map_add, map_mul, Complex.star_def, Complex.conj_ofReal]; ring
  · have ht2 : (∑' m : ℕ+, star (v m) *
        (if 1 < n ∧ m = n - 1 then (aOff (n - 1) : ℂ) else 0)) = 0 := by
      simpa only [h1n, false_and, ↓reduceIte, mul_zero] using (tsum_zero : ∑' _ : ℕ+, (0 : ℂ) = 0)
    rw [ht2]
    simp only [h1n, ↓reduceIte, add_zero, aOff, aDiag,
      map_sub, map_mul, Complex.star_def, Complex.conj_ofReal]; ring

private lemma opM0_eq_adjoint_opM0Core : R.opM0 = R.opM0Core† := by
  rw [← LinearPMap.isSelfAdjoint_def.mp R.isSelfAdjoint_opM0, R.opM0_def,
    R.opM0Core_isClosable.adjoint_closure R.opM0Core_denseDomain]

/-- Pointwise evaluation of `opM0` on its maximal domain agrees with `formalM0`. -/
theorem opM0_apply (v : R.opM0.domain) (n : ℕ+) :
    (R.opM0 v : l2Seq) n = R.formalM0 (fun m ↦ (v : l2Seq) m) n := by
  have heq_adj := R.opM0_eq_adjoint_opM0Core
  have hv_adj : (v : l2Seq) ∈ R.opM0Core†.domain := heq_adj.le.1 v.2
  have hval : R.opM0 v = R.opM0Core† ⟨(v : l2Seq), hv_adj⟩ := heq_adj.le.2 rfl
  have hpair := LinearPMap.adjoint_isFormalAdjoint R.opM0Core_denseDomain ⟨(v : l2Seq), hv_adj⟩
    ⟨lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 n 1, R.single_mem_opM0Core_domain n 1⟩
  rw [← hval, lp_inner_eq_tsum_star, R.inner_single_opM0Core (v : l2Seq) n,
    tsum_eq_single n (fun m hm ↦ by simp [lp.single_apply, hm])] at hpair
  simp only [lp.single_apply_self, mul_one] at hpair
  exact star_injective hpair

/-- Maximal domain characterization of `opM0`: $v \in \mathcal{D}(\mathcal{M}_0)$ if and only if
the formal sequence $\mathcal{M}_0 v$ belongs to $\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$. -/
theorem mem_opM0_domain_iff (v : l2Seq) :
    v ∈ R.opM0.domain ↔ Memℓp (R.formalM0 (fun m ↦ v m)) 2 := by
  constructor
  · intro hv
    have heq : R.formalM0 (fun m ↦ v m) = ((R.opM0 ⟨v, hv⟩ : l2Seq) : ℕ+ → ℂ) :=
      funext fun n ↦ (R.opM0_apply ⟨v, hv⟩ n).symm
    rw [heq]; exact lp.memℓp _
  · intro hmem
    rw [R.opM0_eq_adjoint_opM0Core]
    let w : l2Seq := ⟨R.formalM0 (fun m ↦ v m), hmem⟩
    refine LinearPMap.mem_adjoint_domain_of_exists _ ⟨w, fun u ↦ ?_⟩
    have hu_fin : (Function.support ((u : l2Seq) : ℕ+ → ℂ)).Finite :=
      (R.mem_opM0Core_domain_iff (u : l2Seq)).mp u.2
    let S : Finset ℕ+ := hu_fin.toFinset
    have hu_val : (u : l2Seq) = ∑ n ∈ S,
        ((u : l2Seq) n) • lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 n (1 : ℂ) := by
      ext m
      have hev : ∀ s : Finset ℕ+, (∑ n ∈ s,
          ((u : l2Seq) n) • lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 n (1 : ℂ)) m =
          ∑ n ∈ s, (((u : l2Seq) n) • lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 n (1 : ℂ)) m :=
        fun s ↦ Finset.induction_on s (by simp) fun a s ha ih ↦ by
          rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]
      rw [hev]
      by_cases hm : (u : l2Seq) m = 0
      · rw [hm]; symm
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hne : m ≠ n := fun h ↦ hu_fin.mem_toFinset.mp hn (h ▸ hm)
        simp [lp.single_apply, hne]
      · rw [Finset.sum_eq_single m]
        · simp
        · intro n _ hnm; simp [lp.single_apply, Ne.symm hnm]
        · intro habs; exact absurd (hu_fin.mem_toFinset.mpr hm) habs
    have hu_sum : u = ∑ n ∈ S,
        ((u : l2Seq) n) •
          (⟨lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 n 1, R.single_mem_opM0Core_domain n 1⟩ :
            R.opM0Core.domain) := by
      apply Subtype.ext
      refine hu_val.trans ?_
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hop_sum : R.opM0Core u = ∑ n ∈ S,
        ((u : l2Seq) n) •
          R.opM0Core ⟨lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 n 1, R.single_mem_opM0Core_domain n 1⟩ := by
      conv_lhs => rw [hu_sum]
      change R.opM0Core.toFun (∑ n ∈ S, _) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun n _ ↦ R.opM0Core.map_smul _ _
    conv_lhs => rw [hu_val]
    rw [hop_sum, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_smul_right, inner_smul_right]
    congr 1
    rw [R.inner_single_opM0Core v n, lp_inner_eq_tsum_star,
      tsum_eq_single n (fun m hm ↦ by simp [lp.single_apply, hm])]
    simp [w]

/-- Spectral separation: distinct eigenvalues of `opM0` are separated by at least `R.rate2 > 0`. -/
theorem opM0_spectrum_gap {μ₁ μ₂ : ℂ} (h₁ : μ₁ ∈ R.opM0.spectrum)
    (h₂ : μ₂ ∈ R.opM0.spectrum) (hne : μ₁ ≠ μ₂) :
    R.rate2 ≤ ‖μ₁ - μ₂‖ := by
  simp only [R.opM0_spectrum_eq, Set.mem_image, R.mem_setS2] at h₁ h₂
  rcases h₁ with ⟨_, ⟨m₁, rfl⟩, rfl⟩
  rcases h₂ with ⟨_, ⟨m₂, rfl⟩, rfl⟩
  have hm_ne : (m₁ : ℕ) ≠ (m₂ : ℕ) := fun h ↦ hne (by rw [PNat.coe_injective h])
  rw [show (-(((m₁ : ℝ) * R.rate2 : ℝ) : ℂ)) - (-(((m₂ : ℝ) * R.rate2 : ℝ) : ℂ)) =
      ((((m₂ : ℝ) - (m₁ : ℝ)) * R.rate2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos R.rate2_pos]
  have hge1 : (1 : ℝ) ≤ |(m₂ : ℝ) - (m₁ : ℝ)| := by
    rcases lt_or_gt_of_ne hm_ne with h | h
    · have hcast : ((m₁ : ℕ) : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [le_abs_self ((m₂ : ℝ) - (m₁ : ℝ))]
    · have hcast : ((m₂ : ℕ) : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_sub_comm]; linarith [le_abs_self ((m₁ : ℝ) - (m₂ : ℝ))]
  nlinarith [R.rate2_pos]

end SpectralTheorem

/-! ### 3. Convergence of Scaled Rates and $\mathcal{L}_K \to \mathcal{M}_0$ on $c_{00}$ -/

section ConvergenceM0

private lemma tendsto_scaled_rate {f : ℝ → ℝ} (hcont : ContinuousOn (slope0 f) (Set.Ici 0))
    (n : ℕ+) :
    Tendsto (fun K : ℕ+ ↦ (K : ℝ) * f ((n : ℝ) / (K : ℝ))) atTop
      (𝓝 (derivWithin f (Set.Ici 0) 0 * (n : ℝ))) := by
  have hK_nat : Tendsto (fun K : ℕ+ ↦ (K : ℕ)) atTop atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr
      ⟨⟨N + 1, Nat.succ_pos N⟩, fun K (hK : N + 1 ≤ (K : ℕ)) ↦ by omega⟩
  have hK : Tendsto (fun K : ℕ+ ↦ (K : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK_nat
  have hdiv : Tendsto (fun K : ℕ+ ↦ (n : ℝ) / (K : ℝ)) atTop (𝓝[Set.Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_const_nhds.div_atTop hK)
      (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hc0 : Tendsto (slope0 f) (𝓝[Set.Ici 0] 0) (𝓝 (derivWithin f (Set.Ici 0) 0)) := by
    have h1 := (hcont 0 (Set.mem_Ici.mpr le_rfl)).tendsto
    rwa [slope0_zero] at h1
  refine ((hc0.comp hdiv).mul_const (n : ℝ)).congr fun K ↦ ?_
  dsimp only [Function.comp_apply]
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr n.pos).ne'
  have hK0 : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr K.pos).ne'
  rw [slope0_of_ne_zero _ (div_pos (Nat.cast_pos.mpr n.pos) (Nat.cast_pos.mpr K.pos)).ne']
  field_simp [hn0, hK0]

/-- Pointwise convergence $\lim_{K \to \infty} \lambda_n^{(K)} = b'(0) n$ (`\label{convM0}`). -/
theorem tendsto_lambdaRate_atTop (n : ℕ+) :
    Tendsto (fun K : ℕ+ ↦ R.lambdaRate K n) atTop (𝓝 (derivWithin R.b (Set.Ici 0) 0 * (n : ℝ))) :=
  (tendsto_scaled_rate R.continuousOn_slope_b n).congr fun K ↦ (R.lambdaRate_def K n).symm

/-- Pointwise convergence $\lim_{K \to \infty} \mu_n^{(K)} = d'(0) n$ (`\label{convM0}`). -/
theorem tendsto_muRate_atTop (n : ℕ+) :
    Tendsto (fun K : ℕ+ ↦ R.muRate K n) atTop (𝓝 (derivWithin R.d (Set.Ici 0) 0 * (n : ℝ))) :=
  (tendsto_scaled_rate R.continuousOn_slope_d n).congr fun K ↦ (R.muRate_def K n).symm

/-- Formal expression for the symmetric rescaled generator $\mathcal{L}_K$ acting on sequences
indexed by $\mathbb{Z}_{>0}$. -/
def formalLKExpr (K : ℕ+) (v : ℕ+ → ℂ) (n : ℕ+) : ℂ :=
  (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) * v (n + 1) +
    (if 1 < n then (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) * v (n - 1) else 0) -
    ((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * v n

lemma formalLKExpr_def (K : ℕ+) (v : ℕ+ → ℂ) (n : ℕ+) :
    R.formalLKExpr K v n =
      (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) * v (n + 1) +
        (if 1 < n then
          (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) * v (n - 1)
        else 0) -
        ((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * v n := by rfl

/-- Action of the formal operator $\mathcal{L}_K$ on a finitely supported vector
`u ∈ opM0Core.domain`, valued in `l2Seq`. -/
def calLKOnCore (K : ℕ+) (u : R.opM0Core.domain) : l2Seq :=
  ⟨R.formalLKExpr K (fun n ↦ (u : l2Seq) n), by
    have hu_fin : (Function.support ((u : l2Seq) : ℕ+ → ℂ)).Finite :=
      (R.mem_opM0Core_domain_iff (u : l2Seq)).mp u.2
    have hsupp : (Function.support (R.formalLKExpr K (fun n ↦ (u : l2Seq) n))).Finite := by
      refine ((hu_fin.union (hu_fin.image (· + 1))).union (hu_fin.image (· - 1))).subset
        fun n hn ↦ ?_
      rw [Function.mem_support] at hn; by_contra hnot
      have h1 : (u : l2Seq) n = 0 := by by_contra hne; exact hnot (Or.inl (Or.inl hne))
      have h2 : (u : l2Seq) (n + 1) = 0 := by
        by_contra hne; exact hnot (Or.inr ⟨n + 1, hne, pnat_add_one_sub_one n⟩)
      have h3 : (1 : ℕ+) < n → (u : l2Seq) (n - 1) = 0 := fun hlt ↦ by
        by_contra hne; exact hnot (Or.inl (Or.inr ⟨n - 1, hne, pnat_sub_one_add_one hlt⟩))
      apply hn; rw [formalLKExpr, h1, h2]
      by_cases hlt : (1 : ℕ+) < n <;> simp [hlt, h3]
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    exact summable_of_ne_finset_zero (s := hsupp.toFinset) fun n hn ↦ by
      have h0 : R.formalLKExpr K (fun m ↦ (u : l2Seq) m) n = 0 := by
        by_contra hne; exact hn (hsupp.mem_toFinset.mpr hne)
      simp [h0]⟩

@[simp, grind =]
lemma calLKOnCore_apply (K : ℕ+) (u : R.opM0Core.domain) (n : ℕ+) :
    R.calLKOnCore K u n = R.formalLKExpr K (fun m ↦ (u : l2Seq) m) n := by rfl

/-- Coordinatewise convergence of `formalLKExpr` to `formalM0` as $K \to \infty$. -/
theorem tendsto_formalLKExpr_atTop (v : ℕ+ → ℂ) (n : ℕ+) :
    Tendsto (fun K : ℕ+ ↦ R.formalLKExpr K v n) atTop (𝓝 (R.formalM0 v n)) := by
  simp_rw [R.formalLKExpr_def, R.formalM0_def]
  have ht1 : Tendsto (fun K : ℕ+ ↦
      (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) * v (n + 1)) atTop
      (𝓝 ((Real.sqrt (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 *
        (n : ℝ) * ((n : ℝ) + 1)) : ℂ) * v (n + 1))) := by
    have hprod := (R.tendsto_lambdaRate_atTop n).mul (R.tendsto_muRate_atTop (n + 1))
    rw [show derivWithin R.b (Set.Ici 0) 0 * (n : ℝ) *
        (derivWithin R.d (Set.Ici 0) 0 * (((n + 1 : ℕ+) : ℕ) : ℝ)) =
        derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 *
          (n : ℝ) * ((n : ℝ) + 1) by rw [pnat_add_one_coe_real]; ring] at hprod
    exact ((Complex.continuous_ofReal.tendsto _).comp
      ((Real.continuous_sqrt.tendsto _).comp hprod)).mul_const _
  have ht2 : Tendsto (fun K : ℕ+ ↦
      if 1 < n then (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) * v (n - 1) else 0)
      atTop (𝓝 (if 1 < n then
        (Real.sqrt (derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 *
          (n : ℝ) * ((n : ℝ) - 1)) : ℂ) * v (n - 1) else 0)) := by
    by_cases h1n : (1 : ℕ+) < n
    · simp only [h1n, ↓reduceIte]
      have hprod := (R.tendsto_lambdaRate_atTop (n - 1)).mul (R.tendsto_muRate_atTop n)
      rw [show derivWithin R.b (Set.Ici 0) 0 * (((n - 1 : ℕ+) : ℕ) : ℝ) *
          (derivWithin R.d (Set.Ici 0) 0 * (n : ℝ)) =
          derivWithin R.b (Set.Ici 0) 0 * derivWithin R.d (Set.Ici 0) 0 *
            (n : ℝ) * ((n : ℝ) - 1) by rw [pnat_sub_one_coe_real h1n]; ring] at hprod
      exact ((Complex.continuous_ofReal.tendsto _).comp
        ((Real.continuous_sqrt.tendsto _).comp hprod)).mul_const _
    · simp only [h1n, ↓reduceIte]; exact tendsto_const_nhds
  have ht3 : Tendsto (fun K : ℕ+ ↦ ((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * v n) atTop
      (𝓝 ((((n : ℝ) * (derivWithin R.b (Set.Ici 0) 0 + derivWithin R.d (Set.Ici 0) 0) : ℝ) : ℂ) *
        v n)) := by
    have hadd := (R.tendsto_lambdaRate_atTop n).add (R.tendsto_muRate_atTop n)
    rw [show derivWithin R.b (Set.Ici 0) 0 * (n : ℝ) + derivWithin R.d (Set.Ici 0) 0 * (n : ℝ) =
        (n : ℝ) * (derivWithin R.b (Set.Ici 0) 0 + derivWithin R.d (Set.Ici 0) 0) by ring] at hadd
    exact ((Complex.continuous_ofReal.tendsto _).comp hadd).mul_const _
  exact (ht1.add ht2).sub ht3

/-- `opM0Core` is a restriction of its closure `opM0`. -/
lemma opM0Core_le_opM0 : R.opM0Core ≤ R.opM0 := R.opM0_def ▸ R.opM0Core.le_closure

private lemma tendsto_finset_sum_zero {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert x t hx ih =>
    simp_rw [Finset.sum_insert hx]
    simpa only [add_zero] using (hf x (Finset.mem_insert_self x t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Proposition `\label{convM0}`: for every $u \in c_{00}$,
$\|\mathcal{L}_K u - \mathcal{M}_0 u\|_{\ell^2} \to 0$ as $K \to \infty$. -/
theorem tendsto_calLK_c00_to_opM0 (u : R.opM0Core.domain) :
    Tendsto (fun K : ℕ+ ↦
      ‖R.calLKOnCore K u - R.opM0 ⟨(u : l2Seq), R.opM0Core_le_opM0.1 u.2⟩‖) atTop (𝓝 0) := by
  have hu_fin : (Function.support ((u : l2Seq) : ℕ+ → ℂ)).Finite :=
    (R.mem_opM0Core_domain_iff (u : l2Seq)).mp u.2
  let S : Finset ℕ+ := hu_fin.toFinset ∪ hu_fin.toFinset.image (· + 1) ∪
    hu_fin.toFinset.image (· - 1)
  have hvanish : ∀ (K : ℕ+) (n : ℕ+), n ∉ S →
      (R.calLKOnCore K u - R.opM0 ⟨(u : l2Seq), R.opM0Core_le_opM0.1 u.2⟩) n = 0 := by
    intro K n hn
    have h1 : (u : l2Seq) n = 0 := by
      by_contra hne
      exact hn (Finset.mem_union_left _ (Finset.mem_union_left _ (hu_fin.mem_toFinset.mpr hne)))
    have h2 : (u : l2Seq) (n + 1) = 0 := by
      by_contra hne
      exact hn (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨n + 1, hu_fin.mem_toFinset.mpr hne, pnat_add_one_sub_one n⟩))
    have h3 : (1 : ℕ+) < n → (u : l2Seq) (n - 1) = 0 := fun hlt ↦ by
      by_contra hne
      exact hn (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨n - 1, hu_fin.mem_toFinset.mpr hne, pnat_sub_one_add_one hlt⟩)))
    rw [lp.coeFn_sub, Pi.sub_apply, calLKOnCore_apply, R.opM0_apply, formalLKExpr_def,
      R.formalM0_def, h1, h2]
    by_cases hlt : (1 : ℕ+) < n <;> simp [hlt, h3]
  have hsq : Tendsto (fun K : ℕ+ ↦
      ‖R.calLKOnCore K u - R.opM0 ⟨(u : l2Seq), R.opM0Core_le_opM0.1 u.2⟩‖ ^ 2) atTop
      (𝓝 0) := by
    have hsum : Tendsto (fun K : ℕ+ ↦
        ∑ n ∈ S, ‖R.formalLKExpr K (fun m ↦ (u : l2Seq) m) n -
          R.formalM0 (fun m ↦ (u : l2Seq) m) n‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_finset_sum_zero S fun n _ ↦ ?_
      have ht := tendsto_iff_norm_sub_tendsto_zero.mp
        (R.tendsto_formalLKExpr_atTop (fun m ↦ (u : l2Seq) m) n)
      simpa only [zero_pow two_ne_zero] using ht.pow 2
    refine hsum.congr fun K ↦ ?_
    rw [lp_norm_sq_eq_tsum, tsum_eq_sum (s := S) fun n hn ↦ by
      rw [hvanish K n hn, norm_zero, zero_pow two_ne_zero]]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply, calLKOnCore_apply, R.opM0_apply]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)

/-- Strong convergence form of Proposition `\label{convM0}` in
$\ell^2(\mathbb{Z}_{>0}; \mathbb{C})$. -/
theorem tendsto_calLKOnCore_atTop (u : R.opM0Core.domain) :
    Tendsto (fun K : ℕ+ ↦ R.calLKOnCore K u) atTop
      (𝓝 (R.opM0 ⟨(u : l2Seq), R.opM0Core_le_opM0.1 u.2⟩)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (R.tendsto_calLK_c00_to_opM0 u)

end ConvergenceM0

end BirthDeathRates

end Papers.arxiv_2204_10748

end
