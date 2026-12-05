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

public import Papers.arxiv_2208_08771.Background

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infeasible Step Bounds and Scaled Direction Estimates (`arXiv:2208.08771`)

Implements the first half of Section 4 (`infeas`) of Gondzio and Sobral (2022) on
`PaperLib.Optimization.InteriorPoint.{StandardFormQP, InfeasibleComplexity}`:

1. Infeasible residual decay scalar `nuSeq`, special box starting point `infeasibleStartX`,
   initial complementarity identity `infeasibleStartComp` (`t:inf:mu0`), and exact ray equations
   `algo1Trace_residual_ray` and `infeasibleStep_ray_equations`.
2. Wright (1997) Lemmas 6.4 and 6.6: `infeasibleOmega`, `infeasible_xz_l1_bound` (`t:inf:xz1bnd`),
   and `infeasible_newton_scaled_dir_bound` (`t:inf:dxdzbnd`).
3. Newton sufficient decrease and symmetric neighborhood preservation `infeasibleNewtonDelta` and
   `infeasible_newton_sufficient_decrease` (`l:inf:symmetric`).
4. Infeasible quasi-Newton bounds: `infeasibleC3`, `infeasible_gamma1_le` (`l:inf:gamma1bnd`),
   `infeasible_rdx_norm_le` (`l:inf:rdxbnd`), `infeasible_combined_scaled_dir_le` (`l:inf:dxbnd`),
   and `infeasibleC6` / `infeasible_combined_scaled_dir_cor` (`c:inf:dxbnd`).
-/

public section

namespace Papers.arxiv_2208_08771

open Optimization.InteriorPoint
open scoped Matrix

section InfeasibleRay

/-- Infeasible residual scaling sequence `ν_k = ∏_{i=0}^{k-1} (1 - α_i)`. -/
def nuSeq (α : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 - α k) * nuSeq α k

@[simp] theorem nuSeq_zero (α : ℕ → ℝ) : nuSeq α 0 = 1 := by rfl

@[simp] theorem nuSeq_succ (α : ℕ → ℝ) (k : ℕ) :
    nuSeq α (k + 1) = (1 - α k) * nuSeq α k := by rfl

/-- Nonnegativity of `nuSeq α k` when every step size satisfies `α i ≤ 1`. -/
theorem nuSeq_nonneg {α : ℕ → ℝ} (hα : ∀ i, α i ≤ 1) (k : ℕ) : 0 ≤ nuSeq α k := by
  induction k with
  | zero => simp
  | succ k ih => exact mul_nonneg (sub_nonneg.mpr (hα k)) ih

/-- Upper bound `nuSeq α k ≤ 1` when every step size lies in `[0, 1]`. -/
theorem nuSeq_le_one {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) (k : ℕ) : nuSeq α k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 - α k ≤ 1 := sub_le_self 1 (hα k).1
    exact (mul_le_mul hk1 ih (nuSeq_nonneg (fun i ↦ (hα i).2) k) zero_le_one).trans_eq (one_mul 1)

/-- Special box starting point `ξ e` (`t:infinit`). -/
def infeasibleStartX (n : Type*) (ξ : ℝ) : n → ℝ :=
  fun _ ↦ ξ

theorem infeasibleStartX_def (n : Type*) (ξ : ℝ) :
    infeasibleStartX n ξ = fun _ ↦ ξ := by rfl

@[simp] theorem infeasibleStartX_apply (n : Type*) (ξ : ℝ) (j : n) :
    infeasibleStartX n ξ j = ξ := by rfl

/-- Initial complementarity measure `μ_0 = ξ^2` (`t:inf:mu0`) for `(ξ e, 0, ξ e)`. -/
theorem infeasibleStartComp {n : Type*} [Fintype n] [Nonempty n] (ξ : ℝ) :
    compMeasure (infeasibleStartX n ξ) (infeasibleStartX n ξ) = ξ ^ 2 := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [compMeasure_eq_div, dotProduct]
  simp only [infeasibleStartX_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← sq]
  field_simp

/-- Linear scaling of primal residual along any direction solving
`A *ᵥ dx = primalResidual A b x`. -/
theorem primalResidual_step_eq {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x dx : n → ℝ} {α : ℝ}
    (hp : A *ᵥ dx = primalResidual A b x) :
    primalResidual A b (x + α • dx) = (1 - α) • primalResidual A b x := by
  ext i
  have hpi := congrFun hp i
  simp only [primalResidual_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at hpi ⊢
  rw [hpi]
  ring

/-- Linear scaling of dual residual along any direction solving
`Aᵀ *ᵥ dlam + dz = dualResidual 0 A c x lam z`. -/
theorem dualResidual_step_eq {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {c x dx z dz : n → ℝ} {lam dlam : m → ℝ} {α : ℝ}
    (hd : Aᵀ *ᵥ dlam + dz = dualResidual 0 A c x lam z) :
    dualResidual 0 A c (x + α • dx) (lam + α • dlam) (z + α • dz) =
      (1 - α) • dualResidual 0 A c x lam z := by
  ext j
  have hdj := congrFun hd j
  simp only [dualResidual_apply, Matrix.zero_mulVec, Pi.zero_apply, Matrix.mulVec_add,
    Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero] at hdj ⊢
  have hdz : dz j = c j - (Aᵀ *ᵥ lam) j - z j - (Aᵀ *ᵥ dlam) j := by linarith
  rw [hdz]
  ring

/-- Package separate primal and dual residual scaling into `combinedResidual` scaling. -/
theorem combinedResidual_smul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    {x x0 : n → ℝ} {lam lam0 : m → ℝ} {z z0 : n → ℝ} {ν : ℝ}
    (hp : primalResidual A b x = ν • primalResidual A b x0)
    (hd : dualResidual 0 A c x lam z = ν • dualResidual 0 A c x0 lam0 z0) :
    combinedResidual A b c x lam z = ν • combinedResidual A b c x0 lam0 z0 := by
  ext (i | j)
  · simp only [combinedResidual_def, Sum.elim_inl, Pi.smul_apply, Pi.neg_apply, hp, smul_neg]
  · simp only [combinedResidual_def, Sum.elim_inr, Pi.smul_apply, Pi.neg_apply, hd, smul_neg]

/-- Equivalence between `combinedResidual` scaling and componentwise primal/dual residual
scaling. -/
theorem combinedResidual_eq_smul_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x x0 : n → ℝ} {lam lam0 : m → ℝ} {z z0 : n → ℝ} {ν : ℝ} :
    combinedResidual A b c x lam z = ν • combinedResidual A b c x0 lam0 z0 ↔
      primalResidual A b x = ν • primalResidual A b x0 ∧
        dualResidual 0 A c x lam z = ν • dualResidual 0 A c x0 lam0 z0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      have hi := congrFun h (Sum.inl i)
      simp only [combinedResidual_def, Sum.elim_inl, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul] at hi ⊢
      linarith
    · ext j
      have hj := congrFun h (Sum.inr j)
      simp only [combinedResidual_def, Sum.elim_inr, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul] at hj ⊢
      linarith
  · rintro ⟨hp, hd⟩
    exact combinedResidual_smul A b c hp hd

/-- Along any `IsAlgo1Trace`, both primal and dual residuals and the combined residual vector
remain scalar multiples `nuSeq α k` of their initial values. -/
theorem algo1Trace_residual_ray {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {x : ℕ → n → ℝ} {lam : ℕ → m → ℝ} {z : ℕ → n → ℝ}
    {dx : ℕ → n → ℝ} {dlam : ℕ → m → ℝ} {dz : ℕ → n → ℝ} {α σ : ℕ → ℝ}
    (hA : A.HasFullRowRank) (ht : IsAlgo1Trace A b c x lam z dx dlam dz α σ) (k : ℕ) :
    primalResidual A b (x k) = nuSeq α k • primalResidual A b (x 0) ∧
      dualResidual 0 A c (x k) (lam k) (z k) =
        nuSeq α k • dualResidual 0 A c (x 0) (lam 0) (z 0) ∧
      combinedResidual A b c (x k) (lam k) (z k) =
        nuSeq α k • combinedResidual A b c (x 0) (lam 0) (z 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := isAlgo1Step_iff.mp ((isAlgo1Trace_iff.mp ht).2.2 k)
    have hdir : A *ᵥ dx k = primalResidual A b (x k) ∧
        Aᵀ *ᵥ dlam k + dz k = dualResidual 0 A c (x k) (lam k) (z k) := by
      rcases Nat.even_or_odd k with hev | hodd
      · exact ⟨(hk.1 hev).primal_eq, (hk.1 hev).dual_eq⟩
      · obtain ⟨t, ht_eq⟩ := hodd
        have hprev := isAlgo1Step_iff.mp ((isAlgo1Trace_iff.mp ht).2.2 (2 * t))
        have hqn := hk.2.1 ⟨t, ht_eq⟩
        rw [show k - 1 = 2 * t by omega] at hqn
        have hjac := hqn.kktJacobian_prev_mulVec hA (ht.x_pos (2 * t)) (ht.z_pos (2 * t))
          (by simpa [ht_eq] using hprev.2.2.1)
          (by simpa [ht_eq] using hprev.2.2.2.1)
          (by simpa [ht_eq] using hprev.2.2.2.2.1)
        exact ⟨hjac.2.1, hjac.1⟩
    have hp_succ : primalResidual A b (x (k + 1)) =
        nuSeq α (k + 1) • primalResidual A b (x 0) := by
      rw [hk.2.2.1, primalResidual_step_eq hdir.1, ih.1, smul_smul, nuSeq_succ]
    have hd_succ : dualResidual 0 A c (x (k + 1)) (lam (k + 1)) (z (k + 1)) =
        nuSeq α (k + 1) • dualResidual 0 A c (x 0) (lam 0) (z 0) := by
      rw [hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, dualResidual_step_eq hdir.2, ih.2.1, smul_smul,
        nuSeq_succ]
    exact ⟨hp_succ, hd_succ, combinedResidual_smul A b c hp_succ hd_succ⟩

/-- Infeasible ray alignment equations relating `(xk, lamk, zk)`, `(x0, lam0, z0)`, and an
optimal primal–dual solution `(xStar, lamStar, zStar)`. -/
theorem infeasibleStep_ray_equations {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c xk x0 xStar zk z0 zStar : n → ℝ}
    {lamk lam0 lamStar : m → ℝ} {ν : ℝ}
    (hpStar : A *ᵥ xStar = b) (hdStar : Aᵀ *ᵥ lamStar + zStar = c)
    (hp : primalResidual A b xk = ν • primalResidual A b x0)
    (hd : dualResidual 0 A c xk lamk zk = ν • dualResidual 0 A c x0 lam0 z0) :
    A *ᵥ (xk - ν • x0 - (1 - ν) • xStar) = 0 ∧
      Aᵀ *ᵥ (lamk - ν • lam0 - (1 - ν) • lamStar) + (zk - ν • z0 - (1 - ν) • zStar) = 0 := by
  constructor
  · ext i
    have hpi := congrFun hp i
    have hsi := congrFun hpStar i
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, primalResidual_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hpi hsi ⊢
    rw [hsi]; linarith
  · ext j
    have hdj := congrFun hd j
    have hsj := congrFun hdStar j
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dualResidual_apply, Matrix.zero_mulVec,
      Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_zero] at hdj hsj ⊢
    rw [← hsj] at hdj; linarith

end InfeasibleRay

section WrightLemmas

/-- Constant `ω = 9 * β / √γ` from Wright (1997), Lemma 6.6 (`t:inf:dxdzbnd`). -/
noncomputable def infeasibleOmega (γ β : ℝ) : ℝ :=
  9 * β / Real.sqrt γ

theorem infeasibleOmega_def (γ β : ℝ) :
    infeasibleOmega γ β = 9 * β / Real.sqrt γ := by rfl

/-- Positivity of `infeasibleOmega γ β` for `0 < γ` and `0 < β`. -/
theorem infeasibleOmega_pos {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) :
    0 < infeasibleOmega γ β := by
  rw [infeasibleOmega_def]
  exact div_pos (by positivity) (Real.sqrt_pos.mpr hγ)

private lemma sqrt_div_mul_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
  rw [← Real.sqrt_mul (div_nonneg hb.le ha.le)]
  have hane : a ≠ 0 := ha.ne'
  have hbne : b ≠ 0 := hb.ne'
  rw [show (b / a) * (a / b) = 1 by field_simp, Real.sqrt_one]

private lemma pyth_orth_add_le {n : Type*} [Fintype n] {u v : n → ℝ} (horth : u ⬝ᵥ v = 0) :
    vecNorm u ≤ vecNorm (u + v) ∧ vecNorm v ≤ vecNorm (u + v) := by
  have hsq : vecNorm u ^ 2 + vecNorm v ^ 2 = vecNorm (u + v) ^ 2 := by
    rw [vecNorm_sq, vecNorm_sq, vecNorm_sq, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm v u, horth]
    ring
  exact ⟨le_of_sq_le_sq (by linarith [sq_nonneg (vecNorm v)]) (vecNorm_nonneg _),
    le_of_sq_le_sq (by linarith [sq_nonneg (vecNorm u)]) (vecNorm_nonneg _)⟩

private lemma scaled_orth_split {n : Type*} [Fintype n] {u v p q : n → ℝ}
    (horth : (u + p) ⬝ᵥ (v + q) = 0) :
    vecNorm u ≤ vecNorm ((u + p) + (v + q)) + vecNorm p ∧
      vecNorm v ≤ vecNorm ((u + p) + (v + q)) + vecNorm q := by
  obtain ⟨hup, hvq⟩ := pyth_orth_add_le horth
  have hu : vecNorm u ≤ vecNorm (u + p) + vecNorm p := by
    calc
      vecNorm u = vecNorm ((u + p) + (-p)) := by congr 1; ext j; simp
      _ ≤ vecNorm (u + p) + vecNorm (-p) := vecNorm_add_le _ _
      _ = vecNorm (u + p) + vecNorm p := by rw [vecNorm_neg]
  have hv : vecNorm v ≤ vecNorm (v + q) + vecNorm q := by
    calc
      vecNorm v = vecNorm ((v + q) + (-q)) := by congr 1; ext j; simp
      _ ≤ vecNorm (v + q) + vecNorm (-q) := vecNorm_add_le _ _
      _ = vecNorm (v + q) + vecNorm q := by rw [vecNorm_neg]
  exact ⟨by linarith, by linarith⟩

private lemma sum_comp_eq_card_mul {n : Type*} [Fintype n] [Nonempty n] (x z : n → ℝ) :
    ∑ j : n, x j * z j = (Fintype.card n : ℝ) * compMeasure x z := by
  have hne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← dotProduct, compMeasure_eq_div]
  field_simp

private lemma card_rpow_five_halves {n : Type*} [Fintype n] [Nonempty n] :
    (1 : ℝ) ≤ (Fintype.card n : ℝ) ∧
      (Fintype.card n : ℝ) ^ (5 / 2 : ℝ) =
        Real.sqrt (Fintype.card n : ℝ) * (Fintype.card n : ℝ) ^ 2 ∧
      Real.sqrt (Fintype.card n : ℝ) ≤ (Fintype.card n : ℝ) ^ (5 / 2 : ℝ) ∧
      (Fintype.card n : ℝ) ≤ (Fintype.card n : ℝ) ^ (5 / 2 : ℝ) := by
  set N := (Fintype.card n : ℝ)
  have hN_ge1 : (1 : ℝ) ≤ N := show (1 : ℝ) ≤ (Fintype.card n : ℝ) from by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hN_pos : 0 < N := by linarith
  have h52 : N ^ (5 / 2 : ℝ) = Real.sqrt N * N ^ 2 := by
    rw [show (5 / 2 : ℝ) = 1 / 2 + 2 by norm_num, Real.rpow_add hN_pos, Real.sqrt_eq_rpow,
      show N ^ (2 : ℝ) = N ^ (2 : ℕ) by norm_cast]
  have hsqrt : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN_ge1
  exact ⟨hN_ge1, h52, h52 ▸ le_mul_of_one_le_right (Real.sqrt_nonneg _) (by nlinarith),
    h52 ▸ by nlinarith⟩

/-- **Wright (1997), Lemma 6.4 (`t:inf:xz1bnd`)**: For `(xk, lamk, zk) ∈ 𝒩_s(γ, β)` along the
infeasible ray with `x 0 = ξ e`, `z 0 = ξ e`, `r^0 ≠ 0`, and `‖(x^*, z^*)‖_∞ ≤ ξ`,
`ν (‖x^k‖₁ + ‖z^k‖₁) ≤ (4 β / ξ) n μ_k`. -/
theorem infeasible_xz_l1_bound {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c xk x0 xStar zk z0 zStar : n → ℝ}
    {lamk lam0 lamStar : m → ℝ} {γ β ξ ν : ℝ}
    (hβ : 1 ≤ β) (hξ : 0 < ξ)
    (hx0 : x0 = infeasibleStartX n ξ) (hz0 : z0 = infeasibleStartX n ξ)
    (hpStar : A *ᵥ xStar = b) (hdStar : Aᵀ *ᵥ lamStar + zStar = c)
    (hStar : ∀ j, 0 ≤ xStar j ∧ xStar j ≤ ξ ∧ 0 ≤ zStar j ∧ zStar j ≤ ξ)
    (hcompStar : xStar ⬝ᵥ zStar = 0)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hr0 : combinedResidual A b c x0 lam0 z0 ≠ 0)
    (hcomb : combinedResidual A b c xk lamk zk = ν • combinedResidual A b c x0 lam0 z0)
    (hnbhd : InInfeasibleNsNbhd A b c γ β (vecNorm (combinedResidual A b c x0 lam0 z0))
      (ξ ^ 2) xk lamk zk) :
    ν * (∑ j, xk j + ∑ j, zk j) ≤ (4 * β / ξ) * (Fintype.card n : ℝ) * compMeasure xk zk := by
  obtain ⟨hpr, hdr⟩ := combinedResidual_eq_smul_iff.mp hcomb
  obtain ⟨hp_ray, hd_ray⟩ := infeasibleStep_ray_equations hpStar hdStar hpr hdr
  have hr0_pos : 0 < vecNorm (combinedResidual A b c x0 lam0 z0) := vecNorm_pos_iff.mpr hr0
  have hμ0 : compMeasure x0 z0 = ξ ^ 2 := by rw [hx0, hz0]; exact infeasibleStartComp ξ
  have hνμ : ν ≤ β * (compMeasure xk zk / compMeasure x0 z0) := by
    have hbd := hnbhd.residual_le
    rw [hcomb, vecNorm_smul, abs_of_nonneg hν0, ← hμ0] at hbd
    exact le_of_mul_le_mul_right (hbd.trans_eq (by ring)) hr0_pos
  have hopt : ∑ j, (xStar j + zStar j) ≤ 2 * (Fintype.card n : ℝ) * ξ := by
    calc
      ∑ j, (xStar j + zStar j) ≤ ∑ _j : n, (2 * ξ) :=
        Finset.sum_le_sum fun j _ ↦ by linarith [(hStar j).2.1, (hStar j).2.2.2]
      _ = 2 * (Fintype.card n : ℝ) * ξ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h63 := wright_lemma_6_3 (dyDiff := lamk - ν • lam0 - (1 - ν) • lamStar)
    hp_ray hd_ray hν0 hν1 hνμ (by rw [hμ0]; positivity) hξ
    (fun j ↦ ⟨hnbhd.x_pos j, hnbhd.z_pos j⟩)
    (fun j ↦ by rw [hx0, hz0]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩)
    (fun j ↦ ⟨(hStar j).1, (hStar j).2.2.1⟩) hcompStar hopt
  have hC1_le : wrightC1 β (Fintype.card n) ξ ξ (compMeasure x0 z0)
      (2 * (Fintype.card n : ℝ) * ξ) ≤ (4 * β / ξ) * (Fintype.card n : ℝ) := by
    rw [wrightC1_def, hμ0]
    have hξne : ξ ≠ 0 := hξ.ne'
    have hsimp : β * (ξ / ξ ^ 2) * (2 * (Fintype.card n : ℝ) * ξ) =
        2 * β * (Fintype.card n : ℝ) := by field_simp
    have hN_nn : (0 : ℝ) ≤ (Fintype.card n : ℝ) := Nat.cast_nonneg _
    have hnum : β * (Fintype.card n : ℝ) + (Fintype.card n : ℝ) +
        β * (ξ / ξ ^ 2) * (2 * (Fintype.card n : ℝ) * ξ) ≤
        4 * β * (Fintype.card n : ℝ) := by rw [hsimp]; nlinarith
    exact (div_le_div_of_nonneg_right hnum hξ.le).trans_eq (by ring)
  exact h63.trans (mul_le_mul_of_nonneg_right hC1_le
    (compMeasure_nonneg (fun j ↦ (hnbhd.x_pos j).le) (fun j ↦ (hnbhd.z_pos j).le)))

private lemma vecNorm_scaled_diff_le {n : Type*} [Fintype n] {a b u v : n → ℝ} {γ μ ξ : ℝ}
    (hab : ∀ j, 0 < a j ∧ 0 < b j) (hcomp : ∀ j, γ * μ ≤ a j * b j)
    (hdiff : ∀ j, |u j - v j| ≤ ξ) (hγ0 : 0 < γ) (hμ0 : 0 < μ) (hξ : 0 ≤ ξ) :
    vecNorm (fun j ↦ Real.sqrt (b j / a j) * (u j - v j)) ≤
      (ξ / Real.sqrt (γ * μ)) * ∑ j, b j := by
  have hsq : vecNorm (fun j ↦ Real.sqrt (b j / a j) * (u j - v j)) ^ 2 ≤
      ((ξ / Real.sqrt (γ * μ)) * ∑ j, b j) ^ 2 := by
    rw [vecNorm_sq, dotProduct, mul_pow, div_pow, Real.sq_sqrt (mul_pos hγ0 hμ0).le]
    have hterm : ∀ j, (Real.sqrt (b j / a j) * (u j - v j)) *
        (Real.sqrt (b j / a j) * (u j - v j)) ≤ (ξ ^ 2 / (γ * μ)) * (b j ^ 2) := by
      intro j
      have hane := (hab j).1.ne'
      have hbne := (hab j).2.ne'
      have hdiv_le : b j / a j ≤ b j ^ 2 / (γ * μ) := by
        rw [show b j / a j = b j ^ 2 / (a j * b j) by field_simp]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hγ0 hμ0) (hcomp j)
      have hdiff_sq : (u j - v j) ^ 2 ≤ ξ ^ 2 := by
        simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (u j - v j)]) (hdiff j)
      have heq : (Real.sqrt (b j / a j) * (u j - v j)) *
          (Real.sqrt (b j / a j) * (u j - v j)) = (b j / a j) * (u j - v j) ^ 2 := by
        rw [← sq (Real.sqrt (b j / a j) * (u j - v j)), mul_pow,
          Real.sq_sqrt (div_nonneg (hab j).2.le (hab j).1.le)]
      rw [heq]
      exact (mul_le_mul hdiv_le hdiff_sq (sq_nonneg _)
        (div_nonneg (sq_nonneg _) (mul_pos hγ0 hμ0).le)).trans_eq (by ring)
    have hsum_sq : ∑ j, b j ^ 2 ≤ (∑ j, b j) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun k _ ↦ (hab k).2.le) (Finset.mem_univ j)) (hab j).2.le
    calc
      ∑ j, (Real.sqrt (b j / a j) * (u j - v j)) * (Real.sqrt (b j / a j) * (u j - v j))
          ≤ ∑ j, (ξ ^ 2 / (γ * μ)) * (b j ^ 2) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (ξ ^ 2 / (γ * μ)) * ∑ j, b j ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (ξ ^ 2 / (γ * μ)) * (∑ j, b j) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_sq (div_nonneg (sq_nonneg ξ) (mul_pos hγ0 hμ0).le)
  exact le_of_sq_le_sq hsq (mul_nonneg (div_nonneg hξ (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ (hab j).2.le))

private lemma scaled_box_pq_le {n : Type*} [Fintype n] [Nonempty n]
    {xk zk x0 z0 xStar zStar : n → ℝ} {γ β ξ ν : ℝ}
    (hγ0 : 0 < γ) (hξ : 0 < ξ) (hν0 : 0 ≤ ν)
    (hxs : ∀ j, 0 < xk j ∧ 0 < zk j)
    (hcomp : ∀ j, γ * compMeasure xk zk ≤ xk j * zk j)
    (hx0 : x0 = infeasibleStartX n ξ) (hz0 : z0 = infeasibleStartX n ξ)
    (hStar : ∀ j, 0 ≤ xStar j ∧ xStar j ≤ ξ ∧ 0 ≤ zStar j ∧ zStar j ≤ ξ)
    (hl1 : ν * (∑ j, xk j + ∑ j, zk j) ≤ (4 * β / ξ) * (Fintype.card n : ℝ) * compMeasure xk zk) :
    ν * (vecNorm (fun j ↦ Real.sqrt (zk j / xk j) * (x0 j - xStar j)) +
        vecNorm (fun j ↦ Real.sqrt (xk j / zk j) * (z0 j - zStar j))) ≤
      (4 * β / Real.sqrt γ) * (Fintype.card n : ℝ) * Real.sqrt (compMeasure xk zk) := by
  have hμk : 0 < compMeasure xk zk := compMeasure_pos (fun j ↦ (hxs j).1) (fun j ↦ (hxs j).2)
  have hx_diff : ∀ j, |x0 j - xStar j| ≤ ξ := fun j ↦ by
    rw [hx0, infeasibleStartX_apply]
    exact abs_le.mpr ⟨by linarith [(hStar j).2.1], by linarith [(hStar j).1]⟩
  have hz_diff : ∀ j, |z0 j - zStar j| ≤ ξ := fun j ↦ by
    rw [hz0, infeasibleStartX_apply]
    exact abs_le.mpr ⟨by linarith [(hStar j).2.2.2], by linarith [(hStar j).2.2.1]⟩
  have hp_le := vecNorm_scaled_diff_le hxs hcomp hx_diff hγ0 hμk hξ.le
  have hq_le := vecNorm_scaled_diff_le (fun j ↦ ⟨(hxs j).2, (hxs j).1⟩)
    (fun j ↦ by simpa only [mul_comm] using hcomp j) hz_diff hγ0 hμk hξ.le
  have hsqrt_pos : 0 < Real.sqrt (γ * compMeasure xk zk) := Real.sqrt_pos.mpr (mul_pos hγ0 hμk)
  have ha : ν * (vecNorm (fun j ↦ Real.sqrt (zk j / xk j) * (x0 j - xStar j)) +
      vecNorm (fun j ↦ Real.sqrt (xk j / zk j) * (z0 j - zStar j))) ≤
      (ξ / Real.sqrt (γ * compMeasure xk zk)) * (ν * (∑ j, xk j + ∑ j, zk j)) :=
    (mul_le_mul_of_nonneg_left (add_le_add hp_le hq_le) hν0).trans_eq (by ring)
  have hb : (ξ / Real.sqrt (γ * compMeasure xk zk)) * (ν * (∑ j, xk j + ∑ j, zk j)) ≤
      (ξ / Real.sqrt (γ * compMeasure xk zk)) *
        ((4 * β / ξ) * (Fintype.card n : ℝ) * compMeasure xk zk) :=
    mul_le_mul_of_nonneg_left hl1 (div_nonneg hξ.le hsqrt_pos.le)
  refine ha.trans (hb.trans_eq ?_)
  rw [Real.sqrt_mul hγ0.le]
  have hξne : ξ ≠ 0 := hξ.ne'
  have hγne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ0).ne'
  have hμne : Real.sqrt (compMeasure xk zk) ≠ 0 := (Real.sqrt_pos.mpr hμk).ne'
  calc
    (ξ / (Real.sqrt γ * Real.sqrt (compMeasure xk zk))) *
        ((4 * β / ξ) * (Fintype.card n : ℝ) * compMeasure xk zk)
        = (ξ / (Real.sqrt γ * Real.sqrt (compMeasure xk zk))) *
            ((4 * β / ξ) * (Fintype.card n : ℝ) *
              (Real.sqrt (compMeasure xk zk) * Real.sqrt (compMeasure xk zk))) := by
          rw [Real.mul_self_sqrt hμk.le]
    _ = (4 * β / Real.sqrt γ) * (Fintype.card n : ℝ) * Real.sqrt (compMeasure xk zk) := by
          field_simp

/-- **Wright (1997), Lemma 6.6 (`t:inf:dxdzbnd`)**: Scaled Newton direction norms satisfy
`‖(D^k)^{-1} Δx^k‖ ≤ ω n μ_k^{1/2}` and `‖D^k Δz^k‖ ≤ ω n μ_k^{1/2}` with `ω = 9 β / √γ`. -/
theorem infeasible_newton_scaled_dir_bound {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c xk x0 xStar zk z0 zStar dxk dzk : n → ℝ}
    {lamk lam0 lamStar dlamk : m → ℝ} {γ β ξ ν σk : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ : 1 ≤ β) (hξ : 0 < ξ)
    (hσ0 : 0 ≤ σk) (hσ1 : σk ≤ 1)
    (hx0 : x0 = infeasibleStartX n ξ) (hz0 : z0 = infeasibleStartX n ξ)
    (hpStar : A *ᵥ xStar = b) (hdStar : Aᵀ *ᵥ lamStar + zStar = c)
    (hStar : ∀ j, 0 ≤ xStar j ∧ xStar j ≤ ξ ∧ 0 ≤ zStar j ∧ zStar j ≤ ξ)
    (hcompStar : xStar ⬝ᵥ zStar = 0)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hr0 : combinedResidual A b c x0 lam0 z0 ≠ 0)
    (hcomb : combinedResidual A b c xk lamk zk = ν • combinedResidual A b c x0 lam0 z0)
    (hnbhd : InInfeasibleNsNbhd A b c γ β (vecNorm (combinedResidual A b c x0 lam0 z0))
      (ξ ^ 2) xk lamk zk)
    (hN : IsNewtonStep A b c xk lamk zk σk dxk dlamk dzk) :
    vecNorm (fun j ↦ Real.sqrt (zk j / xk j) * dxk j) ≤
        infeasibleOmega γ β * (Fintype.card n : ℝ) * Real.sqrt (compMeasure xk zk) ∧
      vecNorm (fun j ↦ Real.sqrt (xk j / zk j) * dzk j) ≤
        infeasibleOmega γ β * (Fintype.card n : ℝ) * Real.sqrt (compMeasure xk zk) := by
  have hxs : ∀ j, 0 < xk j ∧ 0 < zk j := fun j ↦ ⟨hnbhd.x_pos j, hnbhd.z_pos j⟩
  have hμ : 0 < compMeasure xk zk := compMeasure_pos hnbhd.x_pos hnbhd.z_pos
  obtain ⟨hpr, hdr⟩ := combinedResidual_eq_smul_iff.mp hcomb
  set u : n → ℝ := fun j ↦ Real.sqrt (zk j / xk j) * dxk j
  set v : n → ℝ := fun j ↦ Real.sqrt (xk j / zk j) * dzk j
  set p0 : n → ℝ := fun j ↦ Real.sqrt (zk j / xk j) * (x0 j - xStar j)
  set q0 : n → ℝ := fun j ↦ Real.sqrt (xk j / zk j) * (z0 j - zStar j)
  set p : n → ℝ := ν • p0
  set q : n → ℝ := ν • q0
  have hdx_p : A *ᵥ (dxk + ν • (x0 - xStar)) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, hN.primal_eq, hpr, hpStar]
    ext i
    simp only [primalResidual_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
      smul_eq_mul]
    ring
  have hdz_d : Aᵀ *ᵥ (dlamk + ν • (lam0 - lamStar)) + (dzk + ν • (z0 - zStar)) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
    ext j
    have h1 := congrFun hN.dual_eq j
    have h2 := congrFun hdr j
    have h3 := congrFun hdStar j
    simp only [dualResidual_apply, Matrix.zero_mulVec, Pi.zero_apply, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_zero] at h1 h2 h3 ⊢
    rw [← h3] at h2; linarith
  have horth_dx : (dxk + ν • (x0 - xStar)) ⬝ᵥ (dzk + ν • (z0 - zStar)) = 0 := by
    rw [eq_neg_of_add_eq_zero_right hdz_d, dotProduct_neg, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hdx_p, zero_dotProduct, neg_zero]
  have horth_uv : (u + p) ⬝ᵥ (v + q) = 0 := by
    rw [← horth_dx]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      (u + p) j * (v + q) j
          = (Real.sqrt (zk j / xk j) * Real.sqrt (xk j / zk j)) *
              ((dxk j + ν * (x0 j - xStar j)) * (dzk j + ν * (z0 j - zStar j))) := by
        simp only [u, v, p, q, p0, q0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      _ = (dxk + ν • (x0 - xStar)) j * (dzk + ν • (z0 - zStar)) j := by
        rw [sqrt_div_mul_sqrt_div (hxs j).1 (hxs j).2, one_mul]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  obtain ⟨hu_split, hv_split⟩ := scaled_orth_split horth_uv
  have huv_sq : vecNorm (u + v) ^ 2 ≤ ((Fintype.card n : ℝ) / γ) * compMeasure xk zk := by
    have hterm : ∀ j, (u j + v j) ^ 2 =
        σk ^ 2 * compMeasure xk zk ^ 2 / (xk j * zk j) -
          2 * σk * compMeasure xk zk + xk j * zk j := by
      intro j
      have hxj := (hxs j).1; have hzj := (hxs j).2
      have hxne := hxj.ne'; have hzne := hzj.ne'
      calc
        (u j + v j) ^ 2 = Real.sqrt (zk j / xk j) ^ 2 * dxk j ^ 2 +
              2 * (Real.sqrt (zk j / xk j) * Real.sqrt (xk j / zk j)) * (dxk j * dzk j) +
              Real.sqrt (xk j / zk j) ^ 2 * dzk j ^ 2 := by simp only [u, v]; ring
        _ = (zk j / xk j) * dxk j ^ 2 + 2 * 1 * (dxk j * dzk j) + (xk j / zk j) * dzk j ^ 2 := by
          rw [Real.sq_sqrt (div_nonneg hzj.le hxj.le),
            Real.sq_sqrt (div_nonneg hxj.le hzj.le), sqrt_div_mul_sqrt_div hxj hzj]
        _ = (zk j * dxk j + xk j * dzk j) ^ 2 / (xk j * zk j) := by field_simp; ring
        _ = (σk * compMeasure xk zk - xk j * zk j) ^ 2 / (xk j * zk j) := by rw [hN.comp_eq j]
        _ = σk ^ 2 * compMeasure xk zk ^ 2 / (xk j * zk j) -
              2 * σk * compMeasure xk zk + xk j * zk j := by field_simp; ring
    rw [vecNorm_sq, dotProduct]
    simp only [Pi.add_apply, ← sq]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, sum_comp_eq_card_mul xk zk]
    have hinv : ∑ j : n, σk ^ 2 * compMeasure xk zk ^ 2 / (xk j * zk j) ≤
        (Fintype.card n : ℝ) * (σk ^ 2 * compMeasure xk zk ^ 2 / (γ * compMeasure xk zk)) := by
      rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j _ ↦
        div_le_div_of_nonneg_left (by positivity) (mul_pos hγ0 hμ) (hnbhd.comp_lower j)
    have hpoly : σk ^ 2 / γ - 2 * σk + 1 ≤ 1 / γ := by
      rw [← sub_nonneg, show 1 / γ - (σk ^ 2 / γ - 2 * σk + 1) =
          ((1 - σk) * (1 + σk - γ) + γ * σk) / γ by have hγne := hγ0.ne'; field_simp; ring]
      exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hσ1) (by linarith))
        (mul_nonneg hγ0.le hσ0)) hγ0.le
    calc
      ∑ j : n, σk ^ 2 * compMeasure xk zk ^ 2 / (xk j * zk j) -
          (Fintype.card n : ℝ) * (2 * σk * compMeasure xk zk) +
          (Fintype.card n : ℝ) * compMeasure xk zk
          ≤ (Fintype.card n : ℝ) *
              (σk ^ 2 * compMeasure xk zk ^ 2 / (γ * compMeasure xk zk)) -
              (Fintype.card n : ℝ) * (2 * σk * compMeasure xk zk) +
              (Fintype.card n : ℝ) * compMeasure xk zk := by linarith
      _ = (σk ^ 2 / γ - 2 * σk + 1) * ((Fintype.card n : ℝ) * compMeasure xk zk) := by
        have hμne := hμ.ne'; field_simp
      _ ≤ (1 / γ) * ((Fintype.card n : ℝ) * compMeasure xk zk) :=
        mul_le_mul_of_nonneg_right hpoly (mul_nonneg (Nat.cast_nonneg _) hμ.le)
      _ = ((Fintype.card n : ℝ) / γ) * compMeasure xk zk := by ring
  have huv_le : vecNorm (u + v) ≤
      (β / Real.sqrt γ) * (Fintype.card n : ℝ) * Real.sqrt (compMeasure xk zk) := by
    have hN_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
    have hN_le_sq : (Fintype.card n : ℝ) ≤ (Fintype.card n : ℝ) ^ 2 := by nlinarith
    have h1_bd : ((Fintype.card n : ℝ) / γ) * compMeasure xk zk ≤
        (((β / Real.sqrt γ) * (Fintype.card n : ℝ)) * Real.sqrt (compMeasure xk zk)) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hγ0.le, Real.sq_sqrt hμ.le]
      have hβ2 : 1 ≤ β ^ 2 := by nlinarith
      have h1 : (Fintype.card n : ℝ) / γ ≤ (β ^ 2 / γ) * (Fintype.card n : ℝ) ^ 2 := by
        rw [div_eq_mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hγ0]
        have hγne := hγ0.ne'
        rw [show (Fintype.card n : ℝ) * (1 / γ) * γ = (Fintype.card n : ℝ) by field_simp]
        nlinarith [mul_le_mul hN_le_sq hβ2 zero_le_one (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right h1 hμ.le
    exact le_of_sq_le_sq (huv_sq.trans h1_bd) (by positivity)
  have hl1 := infeasible_xz_l1_bound hβ hξ hx0 hz0 hpStar hdStar hStar hcompStar hν0 hν1 hr0 hcomb
    hnbhd
  have hpq_le := scaled_box_pq_le hγ0 hξ hν0 hxs (fun j ↦ hnbhd.comp_lower j) hx0 hz0 hStar hl1
  have hp_norm : vecNorm p = ν * vecNorm p0 := by rw [vecNorm_smul, abs_of_nonneg hν0]
  have hq_norm : vecNorm q = ν * vecNorm q0 := by rw [vecNorm_smul, abs_of_nonneg hν0]
  have hsum_tri : vecNorm ((u + p) + (v + q)) ≤
      vecNorm (u + v) + ν * (vecNorm p0 + vecNorm q0) := by
    have heq : (u + p) + (v + q) = (u + v) + (p + q) := by ext j; simp; ring
    rw [heq, mul_add, ← hp_norm, ← hq_norm]
    linarith [vecNorm_add_le (u + v) (p + q), vecNorm_add_le p q]
  have homega : infeasibleOmega γ β = β / Real.sqrt γ + 2 * (4 * β / Real.sqrt γ) := by
    rw [infeasibleOmega_def]; ring
  have hcomb_bd : vecNorm ((u + p) + (v + q)) + (vecNorm p + vecNorm q) ≤
      infeasibleOmega γ β * (Fintype.card n : ℝ) * Real.sqrt (compMeasure xk zk) := by
    have h1 : vecNorm ((u + p) + (v + q)) + (vecNorm p + vecNorm q) ≤
        vecNorm (u + v) + 2 * (ν * (vecNorm p0 + vecNorm q0)) := by
      rw [hp_norm, hq_norm, ← mul_add]; linarith
    have h2 : vecNorm (u + v) + 2 * (ν * (vecNorm p0 + vecNorm q0)) ≤
        (β / Real.sqrt γ) * (Fintype.card n : ℝ) * Real.sqrt (compMeasure xk zk) +
          2 * ((4 * β / Real.sqrt γ) * (Fintype.card n : ℝ) *
            Real.sqrt (compMeasure xk zk)) :=
      add_le_add huv_le (mul_le_mul_of_nonneg_left hpq_le zero_le_two)
    exact h1.trans (h2.trans_eq (by rw [homega]; ring))
  exact ⟨hu_split.trans (by linarith [vecNorm_nonneg q]),
    hv_split.trans (by linarith [vecNorm_nonneg p])⟩

/-- Second-order norm, coordinatewise, and inner-product bounds from scaled `ℓ₂` bounds. -/
theorem scaled_dir_mul_bounds {n : Type*} [Fintype n] {x z dx dz : n → ℝ} {B : ℝ}
    (hx : ∀ j, 0 < x j) (hz : ∀ j, 0 < z j) (hB : 0 ≤ B)
    (hu : vecNorm (fun j ↦ Real.sqrt (z j / x j) * dx j) ≤ B)
    (hv : vecNorm (fun j ↦ Real.sqrt (x j / z j) * dz j) ≤ B) :
    vecNorm (fun j ↦ dx j * dz j) ≤ B ^ 2 ∧
      (∀ j, |dx j * dz j| ≤ B ^ 2) ∧ |dx ⬝ᵥ dz| ≤ B ^ 2 := by
  set u : n → ℝ := fun j ↦ Real.sqrt (z j / x j) * dx j
  set v : n → ℝ := fun j ↦ Real.sqrt (x j / z j) * dz j
  have huv_eq : ∀ j, dx j * dz j = u j * v j := fun j ↦ by
    calc
      dx j * dz j = (Real.sqrt (z j / x j) * Real.sqrt (x j / z j)) * (dx j * dz j) := by
        rw [sqrt_div_mul_sqrt_div (hx j) (hz j), one_mul]
      _ = u j * v j := by simp only [u, v]; ring
  have hnorm_mul : vecNorm (fun j ↦ dx j * dz j) ≤ B ^ 2 := by
    have hsq : vecNorm (fun j ↦ dx j * dz j) ^ 2 ≤ (B ^ 2) ^ 2 := by
      rw [vecNorm_sq, dotProduct]
      simp_rw [huv_eq]
      have h2 : ∑ j : n, u j ^ 2 * v j ^ 2 ≤ (∑ j : n, u j ^ 2) * ∑ j : n, v j ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ j)) (sq_nonneg _)
      have h3 : ∑ j : n, u j ^ 2 = vecNorm u ^ 2 := by
        rw [vecNorm_sq, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ sq _
      have h4 : ∑ j : n, v j ^ 2 = vecNorm v ^ 2 := by
        rw [vecNorm_sq, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ sq _
      have h5 : vecNorm u ^ 2 * vecNorm v ^ 2 ≤ B ^ 2 * B ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ (vecNorm_nonneg _) hu 2)
          (pow_le_pow_left₀ (vecNorm_nonneg _) hv 2) (sq_nonneg _) (sq_nonneg _)
      calc
        ∑ j : n, (u j * v j) * (u j * v j) = ∑ j : n, u j ^ 2 * v j ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ (∑ j : n, u j ^ 2) * ∑ j : n, v j ^ 2 := h2
        _ = vecNorm u ^ 2 * vecNorm v ^ 2 := by rw [h3, h4]
        _ ≤ B ^ 2 * B ^ 2 := h5
        _ = (B ^ 2) ^ 2 := (sq (B ^ 2)).symm
    exact le_of_sq_le_sq hsq (sq_nonneg B)
  have hcoord : ∀ j, |dx j * dz j| ≤ B ^ 2 := fun j ↦ by
    have hsq : (dx j * dz j) ^ 2 ≤ vecNorm (fun i ↦ dx i * dz i) ^ 2 := by
      rw [vecNorm_sq, dotProduct]; simp_rw [← sq]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (dx k * dz k)) (Finset.mem_univ j)
    have habs : |dx j * dz j| ≤ vecNorm (fun i ↦ dx i * dz i) := by
      simpa only [Real.sqrt_sq_eq_abs] using
        (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (vecNorm_nonneg _))
    exact habs.trans hnorm_mul
  have hdot : |dx ⬝ᵥ dz| ≤ B ^ 2 := by
    have heq : dx ⬝ᵥ dz = u ⬝ᵥ v := by
      simp only [dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ huv_eq j
    have hcs_sq : (u ⬝ᵥ v) ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
      rw [mul_pow, vecNorm_sq, vecNorm_sq]
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    have hcs : |u ⬝ᵥ v| ≤ vecNorm u * vecNorm v := by
      simpa only [Real.sqrt_sq_eq_abs] using (Real.sqrt_le_sqrt hcs_sq).trans_eq
        (Real.sqrt_sq (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)))
    rw [heq]
    exact hcs.trans ((mul_le_mul hu hv (vecNorm_nonneg v) hB).trans_eq (sq B).symm)
  exact ⟨hnorm_mul, hcoord, hdot⟩

end WrightLemmas

section NewtonSufficientDecrease

/-- Uniform numerator `δ̄` in Lemma `l:inf:symmetric` (`gs2.tex:2635-2703`) such that any
Newton stepsize `α_k ∈ [0, δ̄ / n^2]` preserves `𝒩_s(γ, β)` and sufficient decrease. -/
noncomputable def infeasibleNewtonDelta (γ β σMin σMax αDec : ℝ) : ℝ :=
  min (min ((1 - αDec - σMax) / infeasibleOmega γ β ^ 2)
    (σMin * (1 - γ) / (infeasibleOmega γ β ^ 2 * (1 + γ))))
    (min (σMin / infeasibleOmega γ β ^ 2) 1)

theorem infeasibleNewtonDelta_def (γ β σMin σMax αDec : ℝ) :
    infeasibleNewtonDelta γ β σMin σMax αDec =
      min (min ((1 - αDec - σMax) / infeasibleOmega γ β ^ 2)
        (σMin * (1 - γ) / (infeasibleOmega γ β ^ 2 * (1 + γ))))
        (min (σMin / infeasibleOmega γ β ^ 2) 1) := by rfl

/-- Positivity of `infeasibleNewtonDelta` under standard neighborhood and step parameters. -/
theorem infeasibleNewtonDelta_pos {γ β σMin σMax αDec : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : 0 < β) (hσMin : 0 < σMin) (hdec : αDec + σMax < 1) :
    0 < infeasibleNewtonDelta γ β σMin σMax αDec := by
  have hω2 : 0 < infeasibleOmega γ β ^ 2 := sq_pos_of_pos (infeasibleOmega_pos hγ0 hβ)
  rw [infeasibleNewtonDelta_def]
  refine lt_min (lt_min ?_ ?_) (lt_min ?_ zero_lt_one)
  · exact div_pos (by linarith) hω2
  · exact div_pos (mul_pos hσMin (sub_pos.mpr hγ1)) (mul_pos hω2 (by positivity))
  · exact div_pos hσMin hω2

/-- `infeasibleNewtonDelta` is always at most `1`. -/
theorem infeasibleNewtonDelta_le_one (γ β σMin σMax αDec : ℝ) :
    infeasibleNewtonDelta γ β σMin σMax αDec ≤ 1 := by
  rw [infeasibleNewtonDelta_def]
  exact le_trans (min_le_right _ _) (min_le_right _ _)

private lemma abs_sub_mul_le {a b γ B : ℝ} (hγ0 : 0 < γ) (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |a - γ * b| ≤ (1 + γ) * B :=
  (abs_sub a (γ * b)).trans (by rw [abs_mul, abs_of_pos hγ0]; nlinarith)

private lemma newton_step_comp_bounds {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c xk zk dxk dzk : n → ℝ} {lamk dlamk : m → ℝ}
    {γ β σMin σk σMax αDec t : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : 0 < β) (hσMin : 0 < σMin) (hσlo : σMin ≤ σk)
    (hσhi : σk ≤ σMax)
    (hxs : ∀ j, 0 < xk j ∧ 0 < zk j)
    (hcomp_nbhd : ∀ j, γ * compMeasure xk zk ≤ xk j * zk j ∧ xk j * zk j ≤ compMeasure xk zk / γ)
    (hN : IsNewtonStep A b c xk lamk zk σk dxk dlamk dzk)
    (hdx_bd : vecNorm (fun j ↦ Real.sqrt (zk j / xk j) * dxk j) ≤
      infeasibleOmega γ β * (Fintype.card n : ℝ) * Real.sqrt (compMeasure xk zk))
    (hdz_bd : vecNorm (fun j ↦ Real.sqrt (xk j / zk j) * dzk j) ≤
      infeasibleOmega γ β * (Fintype.card n : ℝ) * Real.sqrt (compMeasure xk zk))
    (ht0 : 0 ≤ t)
    (ht : t ≤ infeasibleNewtonDelta γ β σMin σMax αDec / (Fintype.card n : ℝ) ^ 2) :
    0 < compMeasure (xk + t • dxk) (zk + t • dzk) ∧
      (∀ j, γ * compMeasure (xk + t • dxk) (zk + t • dzk) ≤
        (xk + t • dxk) j * (zk + t • dzk) j) ∧
      (∀ j, (xk + t • dxk) j * (zk + t • dzk) j ≤
        compMeasure (xk + t • dxk) (zk + t • dzk) / γ) ∧
      compMeasure (xk + t • dxk) (zk + t • dzk) ≤ (1 - αDec * t) * compMeasure xk zk ∧
      (1 - t) * compMeasure xk zk ≤ compMeasure (xk + t • dxk) (zk + t • dzk) := by
  set ω := infeasibleOmega γ β
  set N := (Fintype.card n : ℝ)
  have hN_ge1 : 1 ≤ N := show (1 : ℝ) ≤ (Fintype.card n : ℝ) from by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hN_pos : 0 < N := by linarith
  have hN2_pos : 0 < N ^ 2 := sq_pos_of_pos hN_pos
  have hω_pos : 0 < ω := infeasibleOmega_pos hγ0 hβ
  have hω2_pos : 0 < ω ^ 2 := sq_pos_of_pos hω_pos
  have hμ_pos : 0 < compMeasure xk zk :=
    compMeasure_pos (fun j ↦ (hxs j).1) (fun j ↦ (hxs j).2)
  have hB_nn : 0 ≤ ω * N * Real.sqrt (compMeasure xk zk) :=
    mul_nonneg (mul_nonneg hω_pos.le hN_pos.le) (Real.sqrt_nonneg _)
  obtain ⟨_, hmul_bd, hdot_bd⟩ :=
    scaled_dir_mul_bounds (fun j ↦ (hxs j).1) (fun j ↦ (hxs j).2) hB_nn hdx_bd hdz_bd
  have hB_sq : (ω * N * Real.sqrt (compMeasure xk zk)) ^ 2 = ω ^ 2 * N ^ 2 * compMeasure xk zk := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hμ_pos.le]
  rw [hB_sq] at hmul_bd hdot_bd
  have ht_delta : t * N ^ 2 ≤ infeasibleNewtonDelta γ β σMin σMax αDec :=
    (le_div_iff₀ hN2_pos).mp ht
  have ht_le_one : t ≤ 1 := by
    have h1 := ht_delta.trans (infeasibleNewtonDelta_le_one γ β σMin σMax αDec)
    nlinarith
  have ht_dec : t * ω ^ 2 * N ^ 2 ≤ 1 - αDec - σMax := by
    have h1 := (le_div_iff₀ hω2_pos).mp (ht_delta.trans ((min_le_left _ _).trans (min_le_left _ _)))
    linarith
  have ht_nbhd : t * ω ^ 2 * N ^ 2 * (1 + γ) ≤ σMin * (1 - γ) := by
    have h1 := (le_div_iff₀ (mul_pos hω2_pos (by positivity))).mp
      (ht_delta.trans ((min_le_left _ _).trans (min_le_right _ _)))
    linarith
  have ht_sig : t * ω ^ 2 * N ^ 2 ≤ σMin := by
    have h1 := (le_div_iff₀ hω2_pos).mp
      (ht_delta.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hcoord := fun j ↦ newtonStep_comp_prod hN (αk := t) rfl rfl j
  have hμ' : compMeasure (xk + t • dxk) (zk + t • dzk) =
      (1 - t + t * σk) * compMeasure xk zk + t ^ 2 * (dxk ⬝ᵥ dzk) / N :=
    newtonStep_compMeasure_eq hN rfl rfl
  have hdot_avg : |(dxk ⬝ᵥ dzk) / N| ≤ ω ^ 2 * N ^ 2 * compMeasure xk zk := by
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    exact hdot_bd.trans (le_mul_of_one_le_right (by positivity) hN_ge1)
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht_le_one
  have h1γ : 0 ≤ 1 - γ := (sub_pos.mpr hγ1).le
  have hdot_lo : -(t ^ 2 * ω ^ 2 * N ^ 2 * compMeasure xk zk) ≤ t ^ 2 * (dxk ⬝ᵥ dzk) / N := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (abs_le.mp hdot_avg).1 (sq_nonneg t)).trans_eq' (by ring)
  have hμ'_ge : (1 - t) * compMeasure xk zk ≤ compMeasure (xk + t • dxk) (zk + t • dzk) := by
    have h2 : t ^ 2 * ω ^ 2 * N ^ 2 * compMeasure xk zk ≤ t * σk * compMeasure xk zk := by
      have h3 := mul_le_mul_of_nonneg_left (ht_sig.trans hσlo) ht0
      exact (mul_le_mul_of_nonneg_right h3 hμ_pos.le).trans_eq' (by ring) |>.trans_eq (by ring)
    rw [hμ']; linarith
  have hμ'_pos : 0 < compMeasure (xk + t • dxk) (zk + t • dzk) := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa [hμ'] using hμ_pos
    · have ht_lt_sig : t * ω ^ 2 * N ^ 2 < σk := by
        have hstrict := ht_nbhd.trans_lt
          (mul_lt_mul_of_pos_left (by linarith : 1 - γ < 1 + γ) hσMin)
        exact (lt_of_mul_lt_mul_right hstrict (by positivity : (0 : ℝ) ≤ 1 + γ)).trans_le hσlo
      have h2 : 0 < t * (σk - t * ω ^ 2 * N ^ 2) * compMeasure xk zk :=
        mul_pos (mul_pos ht_pos (sub_pos.mpr ht_lt_sig)) hμ_pos
      have h3 : 0 ≤ (1 - t) * compMeasure xk zk := mul_nonneg h1t hμ_pos.le
      rw [hμ']; linarith
  have hμ'_dec :
      compMeasure (xk + t • dxk) (zk + t • dzk) ≤ (1 - αDec * t) * compMeasure xk zk := by
    have h1 : t ^ 2 * (dxk ⬝ᵥ dzk) / N ≤ t ^ 2 * ω ^ 2 * N ^ 2 * compMeasure xk zk := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (abs_le.mp hdot_avg).2 (sq_nonneg t)).trans_eq (by ring)
    have h2 : t * σk * compMeasure xk zk ≤ t * σMax * compMeasure xk zk :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσhi ht0) hμ_pos.le
    have h3 : t ^ 2 * ω ^ 2 * N ^ 2 * compMeasure xk zk ≤
        t * (1 - αDec - σMax) * compMeasure xk zk := by
      have h4 := mul_le_mul_of_nonneg_left ht_dec ht0
      exact (mul_le_mul_of_nonneg_right h4 hμ_pos.le).trans_eq' (by ring) |>.trans_eq (by ring)
    rw [hμ']; linarith
  have hσ_term : t * (1 - γ) * σMin * compMeasure xk zk ≤ (1 - γ) * t * σk * compMeasure xk zk := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσlo h1γ) ht0
    linarith [mul_le_mul_of_nonneg_right h1 hμ_pos.le]
  have ht2_bd : t ^ 2 * ((1 + γ) * ω ^ 2 * N ^ 2 * compMeasure xk zk) ≤
      t * (1 - γ) * σMin * compMeasure xk zk := by
    have h1 := mul_le_mul_of_nonneg_left ht_nbhd ht0
    exact (mul_le_mul_of_nonneg_right h1 hμ_pos.le).trans_eq' (by ring) |>.trans_eq (by ring)
  have hlower : ∀ j, γ * compMeasure (xk + t • dxk) (zk + t • dzk) ≤
      (xk + t • dxk) j * (zk + t • dzk) j := fun j ↦ by
    have hdiff_eq : (xk + t • dxk) j * (zk + t • dzk) j -
        γ * compMeasure (xk + t • dxk) (zk + t • dzk) =
        (1 - t) * (xk j * zk j - γ * compMeasure xk zk) + (1 - γ) * t * σk * compMeasure xk zk +
          t ^ 2 * (dxk j * dzk j - γ * ((dxk ⬝ᵥ dzk) / N)) := by
      rw [hcoord j, hμ']; ring
    have hq_lo := (abs_le.mp (abs_sub_mul_le hγ0 (hmul_bd j) hdot_avg)).1
    have hq_mul : -(t ^ 2 * ((1 + γ) * ω ^ 2 * N ^ 2 * compMeasure xk zk)) ≤
        t ^ 2 * (dxk j * dzk j - γ * ((dxk ⬝ᵥ dzk) / N)) :=
      (mul_le_mul_of_nonneg_left hq_lo (sq_nonneg t)).trans_eq' (by ring)
    have hnb_lo := mul_nonneg h1t (sub_nonneg.mpr (hcomp_nbhd j).1)
    linarith
  have hupper : ∀ j, (xk + t • dxk) j * (zk + t • dzk) j ≤
      compMeasure (xk + t • dxk) (zk + t • dzk) / γ := fun j ↦ by
    rw [le_div_iff₀ hγ0, mul_comm _ γ]
    have hdiff_eq : compMeasure (xk + t • dxk) (zk + t • dzk) -
        γ * ((xk + t • dxk) j * (zk + t • dzk) j) =
        (1 - t) * (compMeasure xk zk - γ * (xk j * zk j)) + (1 - γ) * t * σk * compMeasure xk zk +
          t ^ 2 * ((dxk ⬝ᵥ dzk) / N - γ * (dxk j * dzk j)) := by
      rw [hcoord j, hμ']; ring
    have hq_lo := (abs_le.mp (abs_sub_mul_le hγ0 hdot_avg (hmul_bd j))).1
    have hq_mul : -(t ^ 2 * ((1 + γ) * ω ^ 2 * N ^ 2 * compMeasure xk zk)) ≤
        t ^ 2 * ((dxk ⬝ᵥ dzk) / N - γ * (dxk j * dzk j)) :=
      (mul_le_mul_of_nonneg_left hq_lo (sq_nonneg t)).trans_eq' (by ring)
    have hnb_hi : 0 ≤ (1 - t) * (compMeasure xk zk - γ * (xk j * zk j)) := by
      have hle : xk j * zk j * γ ≤ compMeasure xk zk := (le_div_iff₀ hγ0).mp (hcomp_nbhd j).2
      exact mul_nonneg h1t (by linarith)
    linarith
  exact ⟨hμ'_pos, hlower, hupper, hμ'_dec, hμ'_ge⟩

/-- **Lemma (`l:inf:symmetric`)**: A Newton step from `(xk, lamk, zk) ∈ 𝒩_s(γ, β)` with any
stepsize `αk ∈ [0, δ̄ / n^2]` preserves `𝒩_s(γ, β)`, guarantees `InfSufficientDecrease`, and
maintains `(1 - αk) (xk ⬝ᵥ zk) ≤ (xk + αk dxk) ⬝ᵥ (zk + αk dzk)`. -/
theorem infeasible_newton_sufficient_decrease {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c xk zk dxk dzk : n → ℝ} {lamk dlamk : m → ℝ}
    {γ β r0Norm ξ σMin σk σMax αDec αk : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβ : 1 ≤ β) (hr0 : 0 ≤ r0Norm) (hξ : 0 < ξ)
    (hσMin : 0 < σMin) (hσlo : σMin ≤ σk) (hσhi : σk ≤ σMax)
    (hαDec : 0 < αDec) (hdec : αDec + σMax < 1)
    (hnbhd : InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2) xk lamk zk)
    (hN : IsNewtonStep A b c xk lamk zk σk dxk dlamk dzk)
    (hdx_bd : vecNorm (fun j ↦ Real.sqrt (zk j / xk j) * dxk j) ≤
      infeasibleOmega γ β * (Fintype.card n : ℝ) * Real.sqrt (compMeasure xk zk))
    (hdz_bd : vecNorm (fun j ↦ Real.sqrt (xk j / zk j) * dzk j) ≤
      infeasibleOmega γ β * (Fintype.card n : ℝ) * Real.sqrt (compMeasure xk zk))
    (hα : αk ∈ Set.Icc 0 (infeasibleNewtonDelta γ β σMin σMax αDec / (Fintype.card n : ℝ) ^ 2)) :
    InfSufficientDecrease A b c γ β r0Norm (ξ ^ 2) αDec xk lamk zk dxk dlamk dzk αk ∧
      (1 - αk) * (xk ⬝ᵥ zk) ≤ (xk + αk • dxk) ⬝ᵥ (zk + αk • dzk) := by
  have hβ_pos : 0 < β := by linarith
  have hxs : ∀ j, 0 < xk j ∧ 0 < zk j := fun j ↦ ⟨hnbhd.x_pos j, hnbhd.z_pos j⟩
  have hcomp_nbhd :
      ∀ j, γ * compMeasure xk zk ≤ xk j * zk j ∧ xk j * zk j ≤ compMeasure xk zk / γ :=
    fun j ↦ ⟨hnbhd.comp_lower j, hnbhd.comp_upper j⟩
  have hmain := newton_step_comp_bounds hγ0 hγ1 hβ_pos hσMin hσlo hσhi hxs hcomp_nbhd hN
    hdx_bd hdz_bd hα.1 hα.2
  have hpos_all : ∀ j, 0 < (xk + αk • dxk) j ∧ 0 < (zk + αk • dzk) j := fun j ↦ by
    have hpos_x : 0 < (xk + αk • dxk) j := by
      by_contra hle
      have hxle : (xk + αk • dxk) j ≤ 0 := not_lt.mp hle
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxle
      have hdx_neg : dxk j < 0 := by
        by_contra hdx0; linarith [hnbhd.x_pos j, mul_nonneg hα.1 (not_lt.mp hdx0)]
      set t := -xk j / dxk j
      have ht0 : 0 ≤ t := (div_pos_of_neg_of_neg (neg_lt_zero.mpr (hnbhd.x_pos j)) hdx_neg).le
      have htα : t ≤ αk := by
        simpa only [t, neg_div, div_neg] using (div_le_iff₀ (neg_pos.mpr hdx_neg)).mpr (by linarith)
      have hsub := newton_step_comp_bounds hγ0 hγ1 hβ_pos hσMin hσlo hσhi hxs hcomp_nbhd hN
        hdx_bd hdz_bd ht0 (htα.trans hα.2)
      have hprod_pos := lt_of_lt_of_le (mul_pos hγ0 hsub.1) (hsub.2.1 j)
      have hzero : (xk + t • dxk) j = 0 := by
        simp only [t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hdxne := hdx_neg.ne; field_simp; ring
      rw [hzero, zero_mul] at hprod_pos
      exact lt_irrefl 0 hprod_pos
    exact ⟨hpos_x, pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hγ0 hmain.1) (hmain.2.1 j))
      hpos_x.le⟩
  have hN_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hα_le_one : αk ≤ 1 :=
    (hα.2.trans (div_le_self (infeasibleNewtonDelta_pos hγ0 hγ1 hβ_pos hσMin hdec).le
      (by nlinarith))).trans (infeasibleNewtonDelta_le_one γ β σMin σMax αDec)
  have h1α : 0 ≤ 1 - αk := sub_nonneg.mpr hα_le_one
  have hr_eq : combinedResidual A b c (xk + αk • dxk) (lamk + αk • dlamk) (zk + αk • dzk) =
      (1 - αk) • combinedResidual A b c xk lamk zk :=
    combinedResidual_smul A b c (primalResidual_step_eq hN.primal_eq)
      (dualResidual_step_eq hN.dual_eq)
  have hr_norm : vecNorm (combinedResidual A b c (xk + αk • dxk) (lamk + αk • dlamk)
      (zk + αk • dzk)) ≤
      (r0Norm / ξ ^ 2) * β * compMeasure (xk + αk • dxk) (zk + αk • dzk) := by
    rw [hr_eq, vecNorm_smul, abs_of_nonneg h1α]
    calc
      (1 - αk) * vecNorm (combinedResidual A b c xk lamk zk)
          ≤ (1 - αk) * ((r0Norm / ξ ^ 2) * β * compMeasure xk zk) :=
        mul_le_mul_of_nonneg_left hnbhd.residual_le h1α
      _ = ((r0Norm / ξ ^ 2) * β) * ((1 - αk) * compMeasure xk zk) := by ring
      _ ≤ ((r0Norm / ξ ^ 2) * β) * compMeasure (xk + αk • dxk) (zk + αk • dzk) :=
        mul_le_mul_of_nonneg_left hmain.2.2.2.2 (by positivity)
  have hdot_le : (1 - αk) * (xk ⬝ᵥ zk) ≤ (xk + αk • dxk) ⬝ᵥ (zk + αk • dzk) := by
    have h1 := mul_le_mul_of_nonneg_left hmain.2.2.2.2 (show (0 : ℝ) ≤ Fintype.card n by positivity)
    rw [compMeasure_eq_div, compMeasure_eq_div] at h1
    have hne : (Fintype.card n : ℝ) ≠ 0 := by linarith
    refine (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1)).trans_eq' ?_ |>.trans_eq ?_
    · field_simp
    · field_simp
  refine ⟨?_, hdot_le⟩
  rw [infSufficientDecrease_iff, inInfeasibleNsNbhd_iff]
  exact ⟨⟨hr_norm, fun j ↦ (hpos_all j).1, fun j ↦ (hpos_all j).2,
    fun j ↦ ⟨hmain.2.1 j, hmain.2.2.1 j⟩⟩, hmain.2.2.2.1⟩

end NewtonSufficientDecrease

section InfeasibleQNBounds

/-- Constant `C_3 = (2 / (γ α_dec)) √((‖(r_b^0, r_c^0)‖ β γ / ξ^2)^2 + 1)` from
Lemma `l:inf:gamma1bnd` (`gs2.tex:2891-2893`). -/
noncomputable def infeasibleC3 (γ β r0Norm ξ αDec : ℝ) : ℝ :=
  (2 / (γ * αDec)) * Real.sqrt ((r0Norm * β * γ / ξ ^ 2) ^ 2 + 1)

theorem infeasibleC3_def (γ β r0Norm ξ αDec : ℝ) :
    infeasibleC3 γ β r0Norm ξ αDec =
      (2 / (γ * αDec)) * Real.sqrt ((r0Norm * β * γ / ξ ^ 2) ^ 2 + 1) := by rfl

/-- Positivity of `infeasibleC3` for `0 < γ` and `0 < αDec`. -/
theorem infeasibleC3_pos {γ β r0Norm ξ αDec : ℝ} (hγ : 0 < γ) (hαDec : 0 < αDec) :
    0 < infeasibleC3 γ β r0Norm ξ αDec := by
  rw [infeasibleC3_def]
  exact mul_pos (div_pos two_pos (mul_pos hγ hαDec)) (Real.sqrt_pos.mpr (by positivity))

/-- `infeasibleC3 ≥ 1` (in fact `> 2`) when `0 < γ ≤ 1` and `0 < αDec ≤ 1`. -/
theorem one_le_infeasibleC3 {γ β r0Norm ξ αDec : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hαDec0 : 0 < αDec) (hαDec1 : αDec ≤ 1) :
    1 ≤ infeasibleC3 γ β r0Norm ξ αDec := by
  rw [infeasibleC3_def]
  have hga : γ * αDec ≤ 1 := by nlinarith
  have h1 : 2 ≤ 2 / (γ * αDec) := (le_div_iff₀ (mul_pos hγ0 hαDec0)).mpr (by linarith)
  have h2 : 1 ≤ Real.sqrt ((r0Norm * β * γ / ξ ^ 2) ^ 2 + 1) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg (r0Norm * β * γ / ξ ^ 2)])
  nlinarith

/-- **Lemma (`l:inf:gamma1bnd`, `gs2.tex:2772-2896`)**: Bound `|γ₁| ≤ C_3 √n / α_k` on the
Broyden scalar coefficient `γ₁` in the infeasible `𝒩_s(γ, β)` neighborhood. -/
theorem infeasible_gamma1_le {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c xk xk1 zk zk1 : n → ℝ} {lamk lamk1 : m → ℝ}
    {γ β r0Norm ξ σk1 αDec αk : ℝ}
    (hγ0 : 0 < γ) (hξ : 0 < ξ) (hαDec : 0 < αDec) (hσ0 : 0 ≤ σk1) (hσ1 : σk1 ≤ 1)
    (hα0 : 0 < αk) (hxk : ∀ j, 0 < xk j) (hzk : ∀ j, 0 < zk j)
    (hnbhd1 : InInfeasibleNsNbhd A b c γ β r0Norm (ξ ^ 2) xk1 lamk1 zk1)
    (hdec : compMeasure xk1 zk1 ≤ (1 - αDec * αk) * compMeasure xk zk) :
    |(secantY A b c xk lamk zk xk1 lamk1 zk1 ⬝ᵥ newtonRhs A b c xk1 lamk1 zk1 σk1) /
      (secantY A b c xk lamk zk xk1 lamk1 zk1 ⬝ᵥ
        secantY A b c xk lamk zk xk1 lamk1 zk1)| ≤
      infeasibleC3 γ β r0Norm ξ αDec * Real.sqrt (Fintype.card n : ℝ) / αk := by
  set yk := secantY A b c xk lamk zk xk1 lamk1 zk1
  set v := newtonRhs A b c xk1 lamk1 zk1 σk1
  have hμk : 0 < compMeasure xk zk := compMeasure_pos hxk hzk
  have hμk1 : 0 < compMeasure xk1 zk1 := compMeasure_pos hnbhd1.x_pos hnbhd1.z_pos
  have hμ_le : compMeasure xk1 zk1 ≤ compMeasure xk zk := by nlinarith [mul_pos hαDec hα0]
  have hyk_ge : (αDec / 2) * αk * compMeasure xk zk ≤ vecNorm yk :=
    secantY_vecNorm_ge A b c xk lamk zk xk1 lamk1 zk1 hαDec.le hα0.le hμk.le hdec
  have hyk_pos : 0 < (αDec / 2) * αk * compMeasure xk zk := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hN_pos : (0 : ℝ) < (Fintype.card n : ℝ) := by linarith
  have hrpow_γ : γ ^ (-2 : ℝ) = (γ ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hγ0.le, Real.rpow_natCast]
  have hcomp_sq : vecNorm (compResidual xk1 zk1 σk1 (compMeasure xk1 zk1)) ^ 2 ≤
      γ ^ (-2 : ℝ) * (Fintype.card n : ℝ) * compMeasure xk1 zk1 ^ 2 := by
    have hzero : ∑ j : n, (compMeasure xk1 zk1 - xk1 j * zk1 j) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        sum_comp_eq_card_mul xk1 zk1]; ring
    have hexp : vecNorm (compResidual xk1 zk1 σk1 (compMeasure xk1 zk1)) ^ 2 =
        (Fintype.card n : ℝ) * (1 - σk1) ^ 2 * compMeasure xk1 zk1 ^ 2 +
          ∑ j : n, (xk1 j * zk1 j) ^ 2 - (Fintype.card n : ℝ) * compMeasure xk1 zk1 ^ 2 := by
      rw [vecNorm_sq, dotProduct]
      have hid : ∀ j : n, compResidual xk1 zk1 σk1 (compMeasure xk1 zk1) j *
          compResidual xk1 zk1 σk1 (compMeasure xk1 zk1) j =
          (1 - σk1) ^ 2 * compMeasure xk1 zk1 ^ 2 -
            2 * (1 - σk1) * compMeasure xk1 zk1 * (compMeasure xk1 zk1 - xk1 j * zk1 j) +
            ((xk1 j * zk1 j) ^ 2 - 2 * compMeasure xk1 zk1 * (xk1 j * zk1 j) +
              compMeasure xk1 zk1 ^ 2) := fun j ↦ by simp only [compResidual_apply]; ring
      simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hzero, mul_zero, sub_zero,
        sum_comp_eq_card_mul xk1 zk1]
      ring
    have hsum_sq : ∑ j : n, (xk1 j * zk1 j) ^ 2 ≤
        (Fintype.card n : ℝ) * (compMeasure xk1 zk1 / γ) ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀
        (mul_pos (hnbhd1.x_pos j) (hnbhd1.z_pos j)).le (hnbhd1.comp_upper j) 2).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    have hpoly : (1 - σk1) ^ 2 - 1 + 1 / γ ^ 2 ≤ γ ^ (-2 : ℝ) := by
      rw [hrpow_γ, one_div]; nlinarith
    calc
      vecNorm (compResidual xk1 zk1 σk1 (compMeasure xk1 zk1)) ^ 2
          ≤ ((1 - σk1) ^ 2 - 1 + 1 / γ ^ 2) *
              ((Fintype.card n : ℝ) * compMeasure xk1 zk1 ^ 2) := by
            rw [hexp]; linarith [show (Fintype.card n : ℝ) * (compMeasure xk1 zk1 / γ) ^ 2 =
              (1 / γ ^ 2) * ((Fintype.card n : ℝ) * compMeasure xk1 zk1 ^ 2) by ring]
      _ ≤ γ ^ (-2 : ℝ) * (Fintype.card n : ℝ) * compMeasure xk1 zk1 ^ 2 :=
          (mul_le_mul_of_nonneg_right hpoly (mul_nonneg hN_pos.le (sq_nonneg _))).trans_eq (by ring)
  have hv_sq : vecNorm v ^ 2 ≤
      (((r0Norm * β * γ / ξ ^ 2) ^ 2 + 1) * (Fintype.card n : ℝ) / γ ^ 2) *
        compMeasure xk1 zk1 ^ 2 := by
    have hv_split : vecNorm v ^ 2 =
        vecNorm (combinedResidual A b c xk1 lamk1 zk1) ^ 2 +
          vecNorm (compResidual xk1 zk1 σk1 (compMeasure xk1 zk1)) ^ 2 := by
      have hcomb_sq : vecNorm (combinedResidual A b c xk1 lamk1 zk1) ^ 2 =
          vecNorm (primalResidual A b xk1) ^ 2 +
            vecNorm (dualResidual 0 A c xk1 lamk1 zk1) ^ 2 := by
        rw [combinedResidual_def, vecNorm_sumElim_sq, vecNorm_neg, vecNorm_neg]
      rw [show v = newtonRhs A b c xk1 lamk1 zk1 σk1 from rfl, newtonRhs_def, vecNorm_packKKT_sq]
      linarith
    have hres_sq : vecNorm (combinedResidual A b c xk1 lamk1 zk1) ^ 2 ≤
        ((r0Norm * β / ξ ^ 2) ^ 2 * (Fintype.card n : ℝ)) * compMeasure xk1 zk1 ^ 2 := by
      have h1 := pow_le_pow_left₀ (vecNorm_nonneg _) hnbhd1.residual_le 2
      rw [show (r0Norm / ξ ^ 2 * β * compMeasure xk1 zk1) ^ 2 =
        (r0Norm * β / ξ ^ 2) ^ 2 * compMeasure xk1 zk1 ^ 2 by ring] at h1
      have h3 := le_mul_of_one_le_right
        (by positivity : 0 ≤ (r0Norm * β / ξ ^ 2) ^ 2 * compMeasure xk1 zk1 ^ 2) hN_ge1
      linarith
    have hγne : γ ≠ 0 := hγ0.ne'
    have hξne : ξ ≠ 0 := hξ.ne'
    have hcomb_rhs : ((r0Norm * β / ξ ^ 2) ^ 2 * (Fintype.card n : ℝ)) * compMeasure xk1 zk1 ^ 2 +
        γ ^ (-2 : ℝ) * (Fintype.card n : ℝ) * compMeasure xk1 zk1 ^ 2 =
        (((r0Norm * β * γ / ξ ^ 2) ^ 2 + 1) * (Fintype.card n : ℝ) / γ ^ 2) *
          compMeasure xk1 zk1 ^ 2 := by rw [hrpow_γ]; field_simp
    linarith
  have hv_le : vecNorm v ≤
      (Real.sqrt ((r0Norm * β * γ / ξ ^ 2) ^ 2 + 1) / γ) *
        Real.sqrt (Fintype.card n : ℝ) * compMeasure xk zk := by
    have h1 : vecNorm v ≤
        Real.sqrt (((r0Norm * β * γ / ξ ^ 2) ^ 2 + 1) * (Fintype.card n : ℝ) / γ ^ 2) *
          compMeasure xk1 zk1 := by
      refine le_of_sq_le_sq (hv_sq.trans_eq ?_) (mul_nonneg (Real.sqrt_nonneg _) hμk1.le)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hsqrt_eq : Real.sqrt (((r0Norm * β * γ / ξ ^ 2) ^ 2 + 1) * (Fintype.card n : ℝ) /
        γ ^ 2) =
        (Real.sqrt ((r0Norm * β * γ / ξ ^ 2) ^ 2 + 1) / γ) * Real.sqrt (Fintype.card n : ℝ) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hγ0.le]; ring
    rw [hsqrt_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hμ_le (by positivity))
  have hdiv : vecNorm v / vecNorm yk ≤
      ((Real.sqrt ((r0Norm * β * γ / ξ ^ 2) ^ 2 + 1) / γ) *
          Real.sqrt (Fintype.card n : ℝ) * compMeasure xk zk) /
        ((αDec / 2) * αk * compMeasure xk zk) :=
    div_le_div₀ (by positivity) hv_le hyk_pos hyk_ge
  refine (abs_broydenGamma_one_le yk v).trans (hdiv.trans_eq ?_)
  rw [infeasibleC3_def]
  have hγne : γ ≠ 0 := hγ0.ne'; have hαDec_ne : αDec ≠ 0 := hαDec.ne'
  have hαk_ne : αk ≠ 0 := hα0.ne'; have hμne : compMeasure xk zk ≠ 0 := hμk.ne'
  field_simp

private lemma vecNorm_const {n : Type*} [Fintype n] (c : ℝ) :
    vecNorm (fun _ : n ↦ c) = |c| * Real.sqrt (Fintype.card n : ℝ) := by
  have heq : (fun _ : n ↦ c) = c • (fun _ : n ↦ (1 : ℝ)) := by ext j; simp
  rw [heq, vecNorm_smul]
  congr 1
  rw [vecNorm_def, dotProduct]
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Lemma (`l:inf:rdxbnd`, `gs2.tex:3024-3095`)**: Bound on the scaled residual
`(X^k Z^k)^{-1/2} [Z^k (α_k Δx^k + ᾱ Δx^{k+1}) + X^k (α_k Δz^k + ᾱ Δz^{k+1})]`. -/
theorem infeasible_rdx_norm_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk dxk xk1 dxk1 xk2 : n → ℝ} {lamk dlamk lamk1 dlamk1 lamk2 : m → ℝ}
    {zk dzk zk1 dzk1 zk2 : n → ℝ}
    {γ σk αk σk1 αbar σMax ω C3 : ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hγ0 : 0 < γ) (hσ0 : 0 ≤ σk) (hσk : σk ≤ σMax) (hσ1 : 0 ≤ σk1) (hσk1 : σk1 ≤ σMax)
    (hαk0 : 0 < αk) (hαbar0 : 0 ≤ αbar) (hαbar1 : αbar ≤ 1)
    (hμ_dec : compMeasure xk1 zk1 ≤ compMeasure xk zk)
    (hcomp_k : ∀ j, γ * compMeasure xk zk ≤ xk j * zk j ∧ xk j * zk j ≤ compMeasure xk zk / γ)
    (hdx_bd : vecNorm (fun j ↦ Real.sqrt (zk j / xk j) * dxk j) ≤
      ω * (Fintype.card n : ℝ) * Real.sqrt (compMeasure xk zk))
    (hdz_bd : vecNorm (fun j ↦ Real.sqrt (xk j / zk j) * dzk j) ≤
      ω * (Fintype.card n : ℝ) * Real.sqrt (compMeasure xk zk))
    (hγ1_bd : |(secantY A b c xk lamk zk xk1 lamk1 zk1 ⬝ᵥ newtonRhs A b c xk1 lamk1 zk1 σk1) /
        (secantY A b c xk lamk zk xk1 lamk1 zk1 ⬝ᵥ
          secantY A b c xk lamk zk xk1 lamk1 zk1)| ≤
      C3 * Real.sqrt (Fintype.card n : ℝ) / αk)
    (hω : 0 ≤ ω) (hC3 : 0 ≤ C3) :
    vecNorm (fun j ↦
      (zk j * (αk * dxk j + αbar * dxk1 j) + xk j * (αk * dzk j + αbar * dzk1 j)) /
        Real.sqrt (xk j * zk j)) ≤
      ((σMax + γ⁻¹) * (αk + αbar) + (αk + C3) * αbar * αk * ω ^ 2) / Real.sqrt γ *
        (Fintype.card n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (compMeasure xk zk) := by
  obtain ⟨hxk, hzk, hxk1, hzk1, hN, hx1, _, hz1, _⟩ := isNewtonQNPair_iff.mp hp
  set N := (Fintype.card n : ℝ)
  obtain ⟨hN_ge1, hrpow_52, hrpow_le, _⟩ := card_rpow_five_halves (n := n)
  have hN_pos : 0 < N := by linarith
  have hμk : 0 < compMeasure xk zk := compMeasure_pos hxk hzk
  have hμk1_nn : 0 ≤ compMeasure xk1 zk1 :=
    compMeasure_nonneg (fun j ↦ (hxk1 j).le) (fun j ↦ (hzk1 j).le)
  obtain ⟨hmul_norm, _, _⟩ := scaled_dir_mul_bounds hxk hzk (by positivity) hdx_bd hdz_bd
  rw [show (ω * N * Real.sqrt (compMeasure xk zk)) ^ 2 =
    ω ^ 2 * N ^ 2 * compMeasure xk zk by rw [mul_pow, mul_pow, Real.sq_sqrt hμk.le]] at hmul_norm
  set γ₁ := (secantY A b c xk lamk zk xk1 lamk1 zk1 ⬝ᵥ newtonRhs A b c xk1 lamk1 zk1 σk1) /
    (secantY A b c xk lamk zk xk1 lamk1 zk1 ⬝ᵥ secantY A b c xk lamk zk xk1 lamk1 zk1)
  set w : n → ℝ := fun j ↦
    (1 - αbar) * αk * σk * compMeasure xk zk -
      (αbar + αk * (1 - αbar)) * (xk j * zk j) +
      αbar * σk1 * compMeasure xk1 zk1 -
      (1 + γ₁) * αbar * αk ^ 2 * (dxk j * dzk j)
  have hw_eq : ∀ j, zk j * (αk * dxk j + αbar * dxk1 j) +
      xk j * (αk * dzk j + αbar * dzk1 j) = w j := fun j ↦ by
    have huse := qnStep_useful_result hA hp j
    have hc := hN.comp_eq j
    have hprod := newtonStep_comp_prod hN hx1 hz1 j
    calc
      zk j * (αk * dxk j + αbar * dxk1 j) + xk j * (αk * dzk j + αbar * dzk1 j)
          = αk * (zk j * dxk j + xk j * dzk j) + αbar * (zk j * dxk1 j + xk j * dzk1 j) := by ring
      _ = αk * (σk * compMeasure xk zk - xk j * zk j) +
            αbar * (σk1 * compMeasure xk1 zk1 - xk1 j * zk1 j - γ₁ * αk ^ 2 * (dxk j * dzk j)) := by
          rw [hc, huse]
      _ = w j := by rw [hprod]; simp only [w]; ring
  have hdiv_le : vecNorm (fun j ↦ w j / Real.sqrt (xk j * zk j)) ≤
      vecNorm w / Real.sqrt (γ * compMeasure xk zk) := by
    have hsq : vecNorm (fun j ↦ w j / Real.sqrt (xk j * zk j)) ^ 2 ≤
        (vecNorm w / Real.sqrt (γ * compMeasure xk zk)) ^ 2 := by
      rw [vecNorm_sq, dotProduct, div_pow, Real.sq_sqrt (mul_pos hγ0 hμk).le, vecNorm_sq,
        dotProduct, div_eq_mul_one_div, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hxz : 0 < xk j * zk j := mul_pos (hxk j) (hzk j)
      calc
        (w j / Real.sqrt (xk j * zk j)) * (w j / Real.sqrt (xk j * zk j))
            = (w j * w j) / (xk j * zk j) := by
          rw [div_mul_div_comm, Real.mul_self_sqrt hxz.le]
        _ ≤ (w j * w j) / (γ * compMeasure xk zk) :=
          div_le_div_of_nonneg_left (mul_self_nonneg _) (mul_pos hγ0 hμk) (hcomp_k j).1
        _ = (w j * w j) * (1 / (γ * compMeasure xk zk)) := div_eq_mul_one_div _ _
    exact le_of_sq_le_sq hsq (div_nonneg (vecNorm_nonneg _) (Real.sqrt_nonneg _))
  set t1 : n → ℝ := fun _ ↦ (1 - αbar) * αk * σk * compMeasure xk zk
  set t2 : n → ℝ := fun j ↦ -((αbar + αk * (1 - αbar)) * (xk j * zk j))
  set t3 : n → ℝ := fun _ ↦ αbar * σk1 * compMeasure xk1 zk1
  set t4 : n → ℝ := fun j ↦ -((1 + γ₁) * αbar * αk ^ 2 * (dxk j * dzk j))
  have hw_tri : vecNorm w ≤ vecNorm t1 + vecNorm t2 + vecNorm t3 + vecNorm t4 := by
    have hs : w = (t1 + t2) + (t3 + t4) := by
      ext j; simp only [w, t1, t2, t3, t4, Pi.add_apply]; ring
    rw [hs]
    linarith [vecNorm_add_le (t1 + t2) (t3 + t4), vecNorm_add_le t1 t2, vecNorm_add_le t3 t4]
  have h1αbar : 0 ≤ 1 - αbar := sub_nonneg.mpr hαbar1
  have ht1_bd : vecNorm t1 ≤ (1 - αbar) * αk * σMax * Real.sqrt N * compMeasure xk zk := by
    rw [show t1 = fun _ : n ↦ (1 - αbar) * αk * σk * compMeasure xk zk from rfl, vecNorm_const,
      abs_of_nonneg (by positivity)]
    exact (by gcongr : (1 - αbar) * αk * σk * compMeasure xk zk * Real.sqrt N ≤
      (1 - αbar) * αk * σMax * compMeasure xk zk * Real.sqrt N).trans_eq (by ring)
  have ht2_bd : vecNorm t2 ≤ (αbar + αk * (1 - αbar)) * γ⁻¹ * Real.sqrt N * compMeasure xk zk := by
    have hsq : vecNorm t2 ^ 2 ≤
        ((αbar + αk * (1 - αbar)) * γ⁻¹ * Real.sqrt N * compMeasure xk zk) ^ 2 := by
      rw [vecNorm_sq, dotProduct, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]
      have hterm : ∀ j : n, t2 j * t2 j ≤
          (αbar + αk * (1 - αbar)) ^ 2 * (γ⁻¹) ^ 2 * compMeasure xk zk ^ 2 := fun j ↦ by
        have hxz_sq := pow_le_pow_left₀ (mul_pos (hxk j) (hzk j)).le (hcomp_k j).2 2
        calc
          t2 j * t2 j = (αbar + αk * (1 - αbar)) ^ 2 * (xk j * zk j) ^ 2 := by simp only [t2]; ring
          _ ≤ (αbar + αk * (1 - αbar)) ^ 2 * (compMeasure xk zk / γ) ^ 2 :=
              mul_le_mul_of_nonneg_left hxz_sq (sq_nonneg _)
          _ = (αbar + αk * (1 - αbar)) ^ 2 * (γ⁻¹) ^ 2 * compMeasure xk zk ^ 2 := by
              rw [div_eq_mul_inv]; ring
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)
    exact le_of_sq_le_sq hsq (by positivity)
  have ht3_bd : vecNorm t3 ≤ αbar * σMax * Real.sqrt N * compMeasure xk zk := by
    rw [show t3 = fun _ : n ↦ αbar * σk1 * compMeasure xk1 zk1 from rfl, vecNorm_const,
      abs_of_nonneg (mul_nonneg (mul_nonneg hαbar0 hσ1) hμk1_nn)]
    have h2 : αbar * σk1 * compMeasure xk1 zk1 ≤ αbar * σMax * compMeasure xk zk :=
      mul_le_mul (mul_le_mul_of_nonneg_left hσk1 hαbar0) hμ_dec hμk1_nn
        (mul_nonneg hαbar0 (hσ1.trans hσk1))
    exact (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hsqrtN_ge1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN_ge1
  have ht4_bd : vecNorm t4 ≤ (αk + C3) * αbar * αk * ω ^ 2 * N ^ (5 / 2 : ℝ) *
      compMeasure xk zk := by
    have ht4_smul : t4 = (-((1 + γ₁) * αbar * αk ^ 2)) • (fun j ↦ dxk j * dzk j) := by
      ext j; simp only [t4, Pi.smul_apply, smul_eq_mul]; ring
    rw [ht4_smul, vecNorm_smul, abs_neg, abs_mul, abs_mul, abs_of_nonneg hαbar0,
      abs_of_nonneg (sq_nonneg αk)]
    have h1γ1 : |1 + γ₁| ≤ 1 + C3 * Real.sqrt N / αk := by
      have htri : |(1 : ℝ) + γ₁| ≤ |(1 : ℝ)| + |γ₁| := abs_add_le (1 : ℝ) γ₁
      rw [abs_one] at htri; linarith
    have hcoeff : |1 + γ₁| * αbar * αk ^ 2 ≤ (αk + C3) * αbar * αk * Real.sqrt N := by
      have hαne := hαk0.ne'
      have h1 : (1 + C3 * Real.sqrt N / αk) * αbar * αk ^ 2 =
          (αk + C3 * Real.sqrt N) * αbar * αk := by field_simp
      have h2 : (αk + C3 * Real.sqrt N) * αbar * αk ≤
          (αk * Real.sqrt N + C3 * Real.sqrt N) * αbar * αk := by
        have hle := le_mul_of_one_le_right hαk0.le hsqrtN_ge1; gcongr
      calc
        |1 + γ₁| * αbar * αk ^ 2 ≤ (1 + C3 * Real.sqrt N / αk) * αbar * αk ^ 2 := by gcongr
        _ = (αk + C3 * Real.sqrt N) * αbar * αk := h1
        _ ≤ (αk * Real.sqrt N + C3 * Real.sqrt N) * αbar * αk := h2
        _ = (αk + C3) * αbar * αk * Real.sqrt N := by ring
    calc
      |1 + γ₁| * αbar * αk ^ 2 * vecNorm (fun j ↦ dxk j * dzk j)
          ≤ ((αk + C3) * αbar * αk * Real.sqrt N) * (ω ^ 2 * N ^ 2 * compMeasure xk zk) :=
        mul_le_mul hcoeff hmul_norm (vecNorm_nonneg _) (by positivity)
      _ = (αk + C3) * αbar * αk * ω ^ 2 * N ^ (5 / 2 : ℝ) * compMeasure xk zk := by
        rw [hrpow_52]; ring
  have h123_sum : vecNorm t1 + vecNorm t2 + vecNorm t3 ≤
      (σMax + γ⁻¹) * (αk + αbar) * N ^ (5 / 2 : ℝ) * compMeasure xk zk := by
    have hcoeff_nn : 0 ≤ σMax + γ⁻¹ := add_nonneg (hσ0.trans hσk) (inv_nonneg.mpr hγ0.le)
    have halpha : αbar + αk * (1 - αbar) ≤ αk + αbar := by nlinarith
    calc
      vecNorm t1 + vecNorm t2 + vecNorm t3
          ≤ ((1 - αbar) * αk * σMax + (αbar + αk * (1 - αbar)) * γ⁻¹ + αbar * σMax) *
              Real.sqrt N * compMeasure xk zk := by linarith [ht1_bd, ht2_bd, ht3_bd]
      _ = (σMax + γ⁻¹) * (αbar + αk * (1 - αbar)) * Real.sqrt N * compMeasure xk zk := by ring
      _ ≤ (σMax + γ⁻¹) * (αk + αbar) * N ^ (5 / 2 : ℝ) * compMeasure xk zk :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left halpha hcoeff_nn)
          hrpow_le (Real.sqrt_nonneg _) (mul_nonneg hcoeff_nn (by positivity))) hμk.le
  have hw_bd : vecNorm w ≤
      ((σMax + γ⁻¹) * (αk + αbar) + (αk + C3) * αbar * αk * ω ^ 2) *
        N ^ (5 / 2 : ℝ) * compMeasure xk zk := by linarith [hw_tri, h123_sum, ht4_bd]
  have hdiv_rhs : vecNorm w / Real.sqrt (γ * compMeasure xk zk) ≤
      ((σMax + γ⁻¹) * (αk + αbar) + (αk + C3) * αbar * αk * ω ^ 2) / Real.sqrt γ *
        N ^ (5 / 2 : ℝ) * Real.sqrt (compMeasure xk zk) := by
    refine (div_le_div_of_nonneg_right hw_bd (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul hγ0.le]
    have hγne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ0).ne'
    have hμne : Real.sqrt (compMeasure xk zk) ≠ 0 := (Real.sqrt_pos.mpr hμk).ne'
    field_simp
    rw [Real.sq_sqrt hμk.le]
  rw [show (fun j ↦ (zk j * (αk * dxk j + αbar * dxk1 j) +
      xk j * (αk * dzk j + αbar * dzk1 j)) / Real.sqrt (xk j * zk j)) =
    (fun j ↦ w j / Real.sqrt (xk j * zk j)) from funext fun j ↦ by rw [hw_eq j]]
  exact hdiv_le.trans hdiv_rhs

/-- **Lemma (`l:inf:dxbnd`, `gs2.tex:3097-3183`)**: Bounds on the scaled composite directions
`‖(D^k)^{-1} (α_k Δx^k + ᾱ Δx^{k+1})‖` and `‖D^k (α_k Δz^k + ᾱ Δz^{k+1})‖`. -/
theorem infeasible_combined_scaled_dir_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x0 xStar xk dxk xk1 dxk1 xk2 : n → ℝ}
    {lam0 lamStar lamk dlamk lamk1 dlamk1 lamk2 : m → ℝ}
    {z0 zStar zk dzk zk1 dzk1 zk2 : n → ℝ}
    {γ β ξ ν σk αk σk1 αbar σMax C3 : ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ : 1 ≤ β) (hξ : 0 < ξ)
    (hσ0 : 0 ≤ σk) (hσk : σk ≤ σMax) (hσ1 : 0 ≤ σk1) (hσk1 : σk1 ≤ σMax) (hσMax : σMax ≤ 1)
    (hαk0 : 0 < αk) (hαbar0 : 0 ≤ αbar) (hαbar1 : αbar ≤ 1)
    (hμ_dec : compMeasure xk1 zk1 ≤ compMeasure xk zk)
    (hx0 : x0 = infeasibleStartX n ξ) (hz0 : z0 = infeasibleStartX n ξ)
    (hpStar : A *ᵥ xStar = b) (hdStar : Aᵀ *ᵥ lamStar + zStar = c)
    (hStar : ∀ j, 0 ≤ xStar j ∧ xStar j ≤ ξ ∧ 0 ≤ zStar j ∧ zStar j ≤ ξ)
    (hcompStar : xStar ⬝ᵥ zStar = 0)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hr0 : combinedResidual A b c x0 lam0 z0 ≠ 0)
    (hcomb : combinedResidual A b c xk lamk zk = ν • combinedResidual A b c x0 lam0 z0)
    (hnbhd : InInfeasibleNsNbhd A b c γ β (vecNorm (combinedResidual A b c x0 lam0 z0))
      (ξ ^ 2) xk lamk zk)
    (hγ1_bd : |(secantY A b c xk lamk zk xk1 lamk1 zk1 ⬝ᵥ newtonRhs A b c xk1 lamk1 zk1 σk1) /
        (secantY A b c xk lamk zk xk1 lamk1 zk1 ⬝ᵥ
          secantY A b c xk lamk zk xk1 lamk1 zk1)| ≤
      C3 * Real.sqrt (Fintype.card n : ℝ) / αk)
    (hC3 : 0 ≤ C3) :
    vecNorm (fun j ↦ Real.sqrt (zk j / xk j) * (αk * dxk j + αbar * dxk1 j)) ≤
        ((σMax + γ⁻¹ + 8 * β) * (αk + αbar) +
          (αk + C3) * infeasibleOmega γ β ^ 2 * αk * αbar) / Real.sqrt γ *
          (Fintype.card n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (compMeasure xk zk) ∧
      vecNorm (fun j ↦ Real.sqrt (xk j / zk j) * (αk * dzk j + αbar * dzk1 j)) ≤
        ((σMax + γ⁻¹ + 8 * β) * (αk + αbar) +
          (αk + C3) * infeasibleOmega γ β ^ 2 * αk * αbar) / Real.sqrt γ *
          (Fintype.card n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (compMeasure xk zk) := by
  obtain ⟨hxk, hzk, _, _, hN, hx1, hlam1, hz1, hqn, _⟩ := isNewtonQNPair_iff.mp hp
  obtain ⟨hpr, hdr⟩ := combinedResidual_eq_smul_iff.mp hcomb
  obtain ⟨hdx_bd, hdz_bd⟩ := infeasible_newton_scaled_dir_bound hγ0 hγ1 hβ hξ hσ0 (hσk.trans hσMax)
    hx0 hz0 hpStar hdStar hStar hcompStar hν0 hν1 hr0 hcomb hnbhd hN
  let rdx : n → ℝ := fun j ↦ (zk j * (αk * dxk j + αbar * dxk1 j) +
      xk j * (αk * dzk j + αbar * dzk1 j)) / Real.sqrt (xk j * zk j)
  have hrdx : vecNorm rdx ≤
      ((σMax + γ⁻¹) * (αk + αbar) + (αk + C3) * αbar * αk * infeasibleOmega γ β ^ 2) /
        Real.sqrt γ * (Fintype.card n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (compMeasure xk zk) :=
    infeasible_rdx_norm_le hA hp hγ0 hσ0 hσk hσ1 hσk1 hαk0 hαbar0 hαbar1 hμ_dec
      (fun j ↦ ⟨hnbhd.comp_lower j, hnbhd.comp_upper j⟩) hdx_bd hdz_bd hγ1_bd
      (infeasibleOmega_pos hγ0 (by linarith)).le hC3
  have hjac := hqn.kktJacobian_prev_mulVec hA hxk hzk hx1 hlam1 hz1
  let νHat : ℝ := (1 - (1 - αk) * (1 - αbar)) * ν
  have h1m : (1 - αk) * (1 - αbar) ≤ 1 := by nlinarith
  have hνHat_nn : 0 ≤ νHat := mul_nonneg (sub_nonneg.mpr h1m) hν0
  let xHat : n → ℝ := (αk • dxk + αbar • dxk1) + νHat • (x0 - xStar)
  let lamHat : m → ℝ := (αk • dlamk + αbar • dlamk1) + νHat • (lam0 - lamStar)
  let zHat : n → ℝ := (αk • dzk + αbar • dzk1) + νHat • (z0 - zStar)
  have hp_hat : A *ᵥ xHat = 0 := by
    have h1 : A *ᵥ dxk1 = (1 - αk) • primalResidual A b xk := by
      rw [hjac.2.1, hx1, primalResidual_step_eq hN.primal_eq]
    dsimp only [xHat]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_sub, hN.primal_eq, h1, hpr, hpStar]
    ext i
    simp only [primalResidual_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
      smul_eq_mul, νHat]
    ring
  have hd_hat : Aᵀ *ᵥ lamHat + zHat = 0 := by
    have h1 : Aᵀ *ᵥ dlamk1 + dzk1 = (1 - αk) • dualResidual 0 A c xk lamk zk := by
      rw [hjac.1, hx1, hlam1, hz1, dualResidual_step_eq hN.dual_eq]
    ext j
    have hN_j := congrFun hN.dual_eq j; have h1_j := congrFun h1 j
    have hdr_j := congrFun hdr j; have hs_j := congrFun hdStar j
    simp only [lamHat, zHat, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
      dualResidual_apply, Matrix.zero_mulVec, Pi.zero_apply, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, add_zero] at hN_j h1_j hdr_j hs_j ⊢
    calc
      αk * (Aᵀ *ᵥ dlamk) j + αbar * (Aᵀ *ᵥ dlamk1) j + νHat * ((Aᵀ *ᵥ lam0) j - (Aᵀ *ᵥ lamStar) j) +
          (αk * dzk j + αbar * dzk1 j + νHat * (z0 j - zStar j))
          = αk * ((Aᵀ *ᵥ dlamk) j + dzk j) + αbar * ((Aᵀ *ᵥ dlamk1) j + dzk1 j) +
              νHat * (((Aᵀ *ᵥ lam0) j + z0 j) - ((Aᵀ *ᵥ lamStar) j + zStar j)) := by ring
      _ = αk * (ν * (c j - (Aᵀ *ᵥ lam0) j - z0 j)) +
            αbar * ((1 - αk) * (ν * (c j - (Aᵀ *ᵥ lam0) j - z0 j))) +
            νHat * ((Aᵀ *ᵥ lam0) j + z0 j - c j) := by rw [hN_j, h1_j, hdr_j, hs_j]
      _ = 0 := by dsimp only [νHat]; ring
  have horth_hat : xHat ⬝ᵥ zHat = 0 := by
    rw [eq_neg_of_add_eq_zero_right hd_hat, dotProduct_neg, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hp_hat, zero_dotProduct, neg_zero]
  let u0 : n → ℝ := fun j ↦ Real.sqrt (zk j / xk j) * (αk * dxk j + αbar * dxk1 j)
  let v0 : n → ℝ := fun j ↦ Real.sqrt (xk j / zk j) * (αk * dzk j + αbar * dzk1 j)
  let p0 : n → ℝ := fun j ↦ Real.sqrt (zk j / xk j) * (x0 j - xStar j)
  let q0 : n → ℝ := fun j ↦ Real.sqrt (xk j / zk j) * (z0 j - zStar j)
  have horth_uv : (u0 + νHat • p0) ⬝ᵥ (v0 + νHat • q0) = 0 := by
    rw [← horth_hat]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hprod : (u0 + νHat • p0) j * (v0 + νHat • q0) j =
        (Real.sqrt (zk j / xk j) * Real.sqrt (xk j / zk j)) * (xHat j * zHat j) := by
      simp only [u0, v0, p0, q0, xHat, zHat, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]; ring
    rw [hprod, sqrt_div_mul_sqrt_div (hxk j) (hzk j), one_mul]
  obtain ⟨hu_split, hv_split⟩ := scaled_orth_split horth_uv
  have hsum_eq : (u0 + νHat • p0) + (v0 + νHat • q0) = rdx + (νHat • p0 + νHat • q0) := by
    ext j
    have hxj := hxk j; have hzj := hzk j
    have hxne := hxj.ne'; have hzne := hzj.ne'
    have hrt1 : Real.sqrt (zk j / xk j) = Real.sqrt (zk j * xk j) / xk j := by
      rw [show zk j / xk j = (zk j * xk j) / xk j ^ 2 by field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_sq hxj.le]
    have hrt2 : Real.sqrt (xk j / zk j) = Real.sqrt (xk j * zk j) / zk j := by
      rw [show xk j / zk j = (xk j * zk j) / zk j ^ 2 by field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_sq hzj.le]
    have hrt_ne : Real.sqrt (xk j * zk j) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hxj hzj)).ne'
    simp only [u0, v0, p0, q0, rdx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrt1, hrt2, mul_comm (zk j) (xk j)]; field_simp
    rw [Real.sq_sqrt (mul_pos hxj hzj).le]; ring
  have hνp_norm : vecNorm (νHat • p0) = νHat * vecNorm p0 := by
    rw [vecNorm_smul, abs_of_nonneg hνHat_nn]
  have hνq_norm : vecNorm (νHat • q0) = νHat * vecNorm q0 := by
    rw [vecNorm_smul, abs_of_nonneg hνHat_nn]
  have hsum_bd : vecNorm ((u0 + νHat • p0) + (v0 + νHat • q0)) ≤
      vecNorm rdx + νHat * vecNorm p0 + νHat * vecNorm q0 := by
    rw [hsum_eq]
    linarith [vecNorm_add_le rdx (νHat • p0 + νHat • q0), vecNorm_add_le (νHat • p0) (νHat • q0)]
  have hl1 := infeasible_xz_l1_bound hβ hξ hx0 hz0 hpStar hdStar hStar hcompStar hν0 hν1 hr0 hcomb
    hnbhd
  have hpq_le := scaled_box_pq_le hγ0 hξ hν0 (fun j ↦ ⟨hxk j, hzk j⟩)
    (fun j ↦ hnbhd.comp_lower j) hx0 hz0 hStar hl1
  obtain ⟨_, _, _, hN_le_52⟩ := card_rpow_five_halves (n := n)
  have hν_pq : 2 * νHat * (vecNorm p0 + vecNorm q0) ≤
      (8 * β) * (αk + αbar) / Real.sqrt γ * (Fintype.card n : ℝ) ^ (5 / 2 : ℝ) *
        Real.sqrt (compMeasure xk zk) := by
    have h1_α : 1 - (1 - αk) * (1 - αbar) ≤ αk + αbar := by nlinarith
    have hpq_nn : 0 ≤ ν * (vecNorm p0 + vecNorm q0) :=
      mul_nonneg hν0 (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
    have h1 : 2 * νHat * (vecNorm p0 + vecNorm q0) ≤
        2 * (αk + αbar) * ((4 * β / Real.sqrt γ) * (Fintype.card n : ℝ) *
          Real.sqrt (compMeasure xk zk)) := by
      have ha : 2 * νHat * (vecNorm p0 + vecNorm q0) ≤
          2 * (αk + αbar) * (ν * (vecNorm p0 + vecNorm q0)) :=
        calc
          2 * νHat * (vecNorm p0 + vecNorm q0)
              = 2 * ((1 - (1 - αk) * (1 - αbar)) * (ν * (vecNorm p0 + vecNorm q0))) := by
            dsimp only [νHat]; ring
          _ ≤ 2 * ((αk + αbar) * (ν * (vecNorm p0 + vecNorm q0))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_α hpq_nn) zero_le_two
          _ = 2 * (αk + αbar) * (ν * (vecNorm p0 + vecNorm q0)) := by ring
      exact ha.trans (mul_le_mul_of_nonneg_left hpq_le (by positivity))
    have hN_mul := mul_le_mul_of_nonneg_left hN_le_52
      (by positivity : 0 ≤ (8 * β) * (αk + αbar) / Real.sqrt γ)
    have hlift : 2 * (αk + αbar) * ((4 * β / Real.sqrt γ) * (Fintype.card n : ℝ) *
          Real.sqrt (compMeasure xk zk)) ≤
        (8 * β) * (αk + αbar) / Real.sqrt γ * (Fintype.card n : ℝ) ^ (5 / 2 : ℝ) *
          Real.sqrt (compMeasure xk zk) :=
      (mul_le_mul_of_nonneg_right hN_mul (Real.sqrt_nonneg (compMeasure xk zk))).trans_eq'
        (by ring)
    exact h1.trans hlift
  have hrhs_le : vecNorm rdx + 2 * νHat * (vecNorm p0 + vecNorm q0) ≤
      ((σMax + γ⁻¹ + 8 * β) * (αk + αbar) +
        (αk + C3) * infeasibleOmega γ β ^ 2 * αk * αbar) / Real.sqrt γ *
        (Fintype.card n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (compMeasure xk zk) := by
    refine (add_le_add hrdx hν_pq).trans_eq (by ring)
  rw [hνp_norm] at hu_split; rw [hνq_norm] at hv_split
  exact ⟨(hu_split.trans (by linarith [mul_nonneg hνHat_nn (vecNorm_nonneg q0)])).trans hrhs_le,
    (hv_split.trans (by linarith [mul_nonneg hνHat_nn (vecNorm_nonneg p0)])).trans hrhs_le⟩

/-- Constant `C_6 = (σ_max + γ⁻¹ + 8 β)(1 + 2 C_3⁻¹) / √γ` from Corollary `c:inf:dxbnd`
(`gs2.tex:3217-3218`). -/
noncomputable def infeasibleC6 (γ β σMax C3 : ℝ) : ℝ :=
  (σMax + γ⁻¹ + 8 * β) * (1 + 2 * C3⁻¹) / Real.sqrt γ

theorem infeasibleC6_def (γ β σMax C3 : ℝ) :
    infeasibleC6 γ β σMax C3 = (σMax + γ⁻¹ + 8 * β) * (1 + 2 * C3⁻¹) / Real.sqrt γ := by rfl

/-- Positivity of `infeasibleC6` under standard parameter assumptions. -/
theorem infeasibleC6_pos {γ β σMax C3 : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hσMax : 0 ≤ σMax) (hC3 : 0 < C3) :
    0 < infeasibleC6 γ β σMax C3 := by
  rw [infeasibleC6_def]
  exact div_pos (mul_pos (by positivity) (by positivity)) (Real.sqrt_pos.mpr hγ)

/-- `infeasibleC6 ≥ 1` (in fact `> 9`) when `0 < γ ≤ 1`, `1 ≤ β`, `0 ≤ σMax`, `0 < C3`. -/
theorem one_le_infeasibleC6 {γ β σMax C3 : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ : 1 ≤ β) (hσMax : 0 ≤ σMax) (hC3 : 0 < C3) :
    1 ≤ infeasibleC6 γ β σMax C3 := by
  rw [infeasibleC6_def]
  have hsqrt_le : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr hγ1
  have hnum : 9 ≤ (σMax + γ⁻¹ + 8 * β) * (1 + 2 * C3⁻¹) := by
    have ha : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ0).mpr hγ1
    nlinarith [inv_nonneg.mpr hC3.le]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hγ0)).mpr (by linarith)

/-- **Corollary (`c:inf:dxbnd`, `gs2.tex:3189-3219`)**: Simplified scaled composite direction
bounds `C_6 α_k n^{5/2} μ_k^{1/2}` when `α_k ≤ (σ_max + γ⁻¹ + 8 β) / ((1 + C_3) ω^2)` and
`ᾱ ≤ C_3⁻¹ α_k`. -/
theorem infeasible_combined_scaled_dir_cor {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x0 xStar xk dxk xk1 dxk1 xk2 : n → ℝ}
    {lam0 lamStar lamk dlamk lamk1 dlamk1 lamk2 : m → ℝ}
    {z0 zStar zk dzk zk1 dzk1 zk2 : n → ℝ}
    {γ β ξ ν σk αk σk1 αbar σMax C3 : ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ : 1 ≤ β) (hξ : 0 < ξ)
    (hσ0 : 0 ≤ σk) (hσk : σk ≤ σMax) (hσ1 : 0 ≤ σk1) (hσk1 : σk1 ≤ σMax) (hσMax : σMax ≤ 1)
    (hαk0 : 0 < αk) (hαk_le : αk ≤ (σMax + γ⁻¹ + 8 * β) * ((1 + C3) * infeasibleOmega γ β ^ 2)⁻¹)
    (hαbar0 : 0 ≤ αbar) (hαbar_le : αbar ≤ C3⁻¹ * αk)
    (hμ_dec : compMeasure xk1 zk1 ≤ compMeasure xk zk)
    (hx0 : x0 = infeasibleStartX n ξ) (hz0 : z0 = infeasibleStartX n ξ)
    (hpStar : A *ᵥ xStar = b) (hdStar : Aᵀ *ᵥ lamStar + zStar = c)
    (hStar : ∀ j, 0 ≤ xStar j ∧ xStar j ≤ ξ ∧ 0 ≤ zStar j ∧ zStar j ≤ ξ)
    (hcompStar : xStar ⬝ᵥ zStar = 0)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hr0 : combinedResidual A b c x0 lam0 z0 ≠ 0)
    (hcomb : combinedResidual A b c xk lamk zk = ν • combinedResidual A b c x0 lam0 z0)
    (hnbhd : InInfeasibleNsNbhd A b c γ β (vecNorm (combinedResidual A b c x0 lam0 z0))
      (ξ ^ 2) xk lamk zk)
    (hγ1_bd : |(secantY A b c xk lamk zk xk1 lamk1 zk1 ⬝ᵥ newtonRhs A b c xk1 lamk1 zk1 σk1) /
        (secantY A b c xk lamk zk xk1 lamk1 zk1 ⬝ᵥ
          secantY A b c xk lamk zk xk1 lamk1 zk1)| ≤
      C3 * Real.sqrt (Fintype.card n : ℝ) / αk)
    (hC3 : 1 ≤ C3) :
    vecNorm (fun j ↦ Real.sqrt (zk j / xk j) * (αk * dxk j + αbar * dxk1 j)) ≤
        infeasibleC6 γ β σMax C3 * αk * (Fintype.card n : ℝ) ^ (5 / 2 : ℝ) *
          Real.sqrt (compMeasure xk zk) ∧
      vecNorm (fun j ↦ Real.sqrt (xk j / zk j) * (αk * dzk j + αbar * dzk1 j)) ≤
        infeasibleC6 γ β σMax C3 * αk * (Fintype.card n : ℝ) ^ (5 / 2 : ℝ) *
          Real.sqrt (compMeasure xk zk) := by
  set ω := infeasibleOmega γ β
  have hω_pos : 0 < ω := infeasibleOmega_pos hγ0 (by linarith)
  have hden_pos : 0 < (1 + C3) * ω ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hω_pos)
  have hαk1 : αk ≤ 1 := by
    have hγinv : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ0).mpr hγ1
    have hω_eq : 2 * ω ^ 2 = 162 * β ^ 2 / γ := by
      simp only [ω, infeasibleOmega_def, div_pow, mul_pow, Real.sq_sqrt hγ0.le]; ring
    have hnum_le : σMax + γ⁻¹ + 8 * β ≤ (1 + C3) * ω ^ 2 := by
      have h1 : σMax ≤ γ⁻¹ := hσMax.trans hγinv
      have h2 : 8 * β ≤ 8 * β * γ⁻¹ := le_mul_of_one_le_right (by linarith) hγinv
      have h3 : (2 + 8 * β) * γ⁻¹ ≤ 162 * β ^ 2 / γ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (inv_nonneg.mpr hγ0.le)
      have hbound : σMax + γ⁻¹ + 8 * β ≤ 2 * ω ^ 2 := by rw [hω_eq]; linarith
      exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    exact hαk_le.trans ((mul_le_mul_of_nonneg_right hnum_le (inv_nonneg.mpr hden_pos.le)).trans_eq
      (mul_inv_cancel₀ hden_pos.ne'))
  have hαbar1 : αbar ≤ 1 := hαbar_le.trans (by have := inv_le_one_of_one_le₀ hC3; nlinarith)
  have hbase := infeasible_combined_scaled_dir_le hA hp hγ0 hγ1 hβ hξ hσ0 hσk hσ1 hσk1 hσMax
    hαk0 hαbar0 hαbar1 hμ_dec hx0 hz0 hpStar hdStar hStar hcompStar hν0 hν1 hr0 hcomb hnbhd
    hγ1_bd (by linarith)
  have hquad : (αk + C3) * ω ^ 2 * αk ≤ σMax + γ⁻¹ + 8 * β := by
    have h2 : (1 + C3) * ω ^ 2 * αk ≤ σMax + γ⁻¹ + 8 * β :=
      (mul_le_mul_of_nonneg_left hαk_le hden_pos.le).trans_eq (by field_simp [hden_pos.ne'])
    exact (mul_le_mul_of_nonneg_right (by gcongr : (αk + C3) * ω ^ 2 ≤ (1 + C3) * ω ^ 2)
      hαk0.le).trans h2
  have hσMax_nn : 0 ≤ σMax := hσ0.trans hσk
  have hcoeff : ((σMax + γ⁻¹ + 8 * β) * (αk + αbar) +
      (αk + C3) * infeasibleOmega γ β ^ 2 * αk * αbar) / Real.sqrt γ ≤
      infeasibleC6 γ β σMax C3 * αk := by
    have hK_nn : 0 ≤ σMax + γ⁻¹ + 8 * β := by positivity
    have h1 : (σMax + γ⁻¹ + 8 * β) * (αk + αbar) + (αk + C3) * ω ^ 2 * αk * αbar ≤
        (σMax + γ⁻¹ + 8 * β) * (αk + 2 * αbar) := by
      linarith [mul_le_mul_of_nonneg_right hquad hαbar0]
    have h2 : (σMax + γ⁻¹ + 8 * β) * (αk + 2 * αbar) ≤
        (σMax + γ⁻¹ + 8 * β) * (1 + 2 * C3⁻¹) * αk :=
      (mul_le_mul_of_nonneg_left (by linarith : αk + 2 * αbar ≤ (1 + 2 * C3⁻¹) * αk)
        hK_nn).trans_eq (by ring)
    exact (div_le_div_of_nonneg_right (h1.trans h2) (Real.sqrt_nonneg _)).trans_eq
      (by rw [infeasibleC6_def]; ring)
  have hcoeff2 : ((σMax + γ⁻¹ + 8 * β) * (αk + αbar) +
      (αk + C3) * infeasibleOmega γ β ^ 2 * αk * αbar) / Real.sqrt γ *
        (Fintype.card n : ℝ) ^ (5 / 2 : ℝ) * Real.sqrt (compMeasure xk zk) ≤
      infeasibleC6 γ β σMax C3 * αk * (Fintype.card n : ℝ) ^ (5 / 2 : ℝ) *
        Real.sqrt (compMeasure xk zk) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff
        (by positivity : (0 : ℝ) ≤ (Fintype.card n : ℝ) ^ (5 / 2 : ℝ)))
      (Real.sqrt_nonneg _)
  exact ⟨hbase.1.trans hcoeff2, hbase.2.trans hcoeff2⟩

end InfeasibleQNBounds

end Papers.arxiv_2208_08771
