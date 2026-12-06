module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, "Convergence acceleration for
   the BLUES function method", arXiv:2207.08632, https://arxiv.org/abs/2207.08632. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08632.IterativeApproximants

/-!
# Exact-Solution Invariance and Parameter Reductions for VIM and BLUES Schemes

This module formalizes fixed-point stationarity of the exact reaction-diffusion-advection
solution `exactSol a`, special-case parameter reductions among the Picard, Mann, Ishikawa, and
Hybrid Picard--Krasnoselskii VIM and BLUES recurrences, the counterexample for the literal printed
sign in Eq. (15) (`BLUES_convergence.tex:241`), and the hybrid geometric contraction rate
dominance from Jonas Berx, *Convergence acceleration for the BLUES function method*
(`arXiv:2207.08632`).

## Main declarations

* **Exact-solution fixed-point invariance**: `picardIter_vimOp_exactSol`,
  `mannIter_vimOp_exactSol`, `ishikawaMid_vimOp_exactSol`, `ishikawaIter_vimOp_exactSol`,
  `hybridMid_vimOp_exactSol`, `hybridIter_vimOp_exactSol`, `picardIter_bluesOp_exactSol`,
  `mannIter_bluesOp_exactSol`, `ishikawaIter_bluesOp_exactSol`, `ishikawaMid_bluesOp_exactSol`,
  `hybridIter_bluesOp_exactSol`, and `hybridMid_bluesOp_exactSol`.
* **Special-case reductions & sign counterexample**: `vimIshikawaSeq_zero_right`,
  `vimMannSeq_one`, `vimHybridSeq_zero`, `vimHybridSeq_one`, `bluesIshikawaSeq_zero_right`,
  `bluesMannSeq_one`, `bluesHybridSeq_zero`, `bluesHybridSeq_one`,
  `abstractMannIter_const_eq_krasnoselskii`, `abstractMannIter_one_eq_picard`,
  `abstractIshikawaIter_zero_right_eq_mann`, `abstractHybridIter_zero_eq_picard`,
  `abstractHybridIter_one_eq_twoStepPicard`, `abstractIshikawaIter_one_const_eq_hybridIter`,
  `vimMannSeq_const_eq_krasnoselskii`, `bluesMannSeq_const_eq_krasnoselskii`,
  `vimIshikawaSeq_one_const`, `bluesIshikawaSeq_one_const`, and
  `vimIshikawaLiteralSeq_one_zero_ne_vimMannSeq`.
* **Hybrid rate dominance & contraction comparisons**: `hybrid_contraction_rate_dominance`,
  `abstractHybridIter_tendsto_of_lipschitzOnWith`, `ishikawa_contraction_factor_ge`,
  `hybrid_contraction_factor_lt_ishikawa`, and `hybrid_contraction_rate_dominance_witness`.

## Source correspondence

`BLUES_convergence.tex`:
* Section 4 (`BLUES_convergence.tex:205`) and Section 3.3 (`BLUES_convergence.tex:193`):
  special-case reductions among Ishikawa, Mann, Hybrid Picard--Krasnoselskii, and Picard
  schemes, and geometric contraction-rate comparison.

## Source notes

* In Section 4 (`BLUES_convergence.tex:241`), Eq. (15) writes
  $+\alpha_n \int_0^t \mathrm{d}s\,(\cdots)$ instead of $-\alpha_n \int_0^t \mathrm{d}s\,(\cdots)$
  in the second update equation for $u_{n+1}(x,t)$, breaking the $\beta_n = 0$ reduction to
  Eq. (12) (`BLUES_convergence.tex:218`, witnessed by
  `vimIshikawaLiteralSeq_one_zero_ne_vimMannSeq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08632

open Filter MeasureTheory Set

/-! ### 1. Exact-Solution Fixed-Point Invariance and Special-Case Reductions -/

private lemma isFixedPt_vimOp_exactSol (a : ℝ) : Function.IsFixedPt (vimOp a) (exactSol a) := by
  ext x t
  exact vimOp_exactSol a x t

/-- The exact solution `exactSol a` is stationary under Picard VIM iteration. -/
theorem picardIter_vimOp_exactSol (a : ℝ) (n : ℕ) (x t : ℝ) :
    picardIter (vimOp a) (exactSol a) n x t = exactSol a x t :=
  congrFun (congrFun (picardIter_eq_of_isFixedPt (isFixedPt_vimOp_exactSol a) n) x) t

/-- The exact solution `exactSol a` is stationary under Mann VIM iteration. -/
theorem mannIter_vimOp_exactSol (a : ℝ) (α : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    mannIter α (vimOp a) (exactSol a) n x t = exactSol a x t :=
  congrFun (congrFun (mannIter_eq_of_isFixedPt α (isFixedPt_vimOp_exactSol a) n) x) t

/-- The exact solution `exactSol a` is stationary for the Ishikawa VIM intermediate
predictor. -/
theorem ishikawaMid_vimOp_exactSol (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    ishikawaMid α β (vimOp a) (exactSol a) n x t = exactSol a x t :=
  congrFun (congrFun (ishikawaMid_eq_of_isFixedPt α β (isFixedPt_vimOp_exactSol a) n) x) t

/-- The exact solution `exactSol a` is stationary under Ishikawa VIM iteration. -/
theorem ishikawaIter_vimOp_exactSol (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    ishikawaIter α β (vimOp a) (exactSol a) n x t = exactSol a x t :=
  congrFun (congrFun (ishikawaIter_eq_of_isFixedPt α β (isFixedPt_vimOp_exactSol a) n) x) t

/-- The exact solution `exactSol a` is stationary for the Hybrid Picard--Krasnoselskii VIM
intermediate predictor. -/
theorem hybridMid_vimOp_exactSol (a lam : ℝ) (n : ℕ) (x t : ℝ) :
    hybridPicardKrasnoselskiiMid lam (vimOp a) (exactSol a) n x t = exactSol a x t :=
  congrFun
    (congrFun (hybridPicardKrasnoselskiiMid_eq_of_isFixedPt lam (isFixedPt_vimOp_exactSol a) n)
      x)
    t

/-- The exact solution `exactSol a` is stationary under Hybrid Picard--Krasnoselskii VIM
iteration. -/
theorem hybridIter_vimOp_exactSol (a lam : ℝ) (n : ℕ) (x t : ℝ) :
    hybridPicardKrasnoselskiiIter lam (vimOp a) (exactSol a) n x t = exactSol a x t :=
  congrFun
    (congrFun
      (hybridPicardKrasnoselskiiIter_eq_of_isFixedPt lam (isFixedPt_vimOp_exactSol a) n) x)
    t

private lemma bluesOp_eq_exactSol_of_eq_on_nonneg (a : ℝ) {u : ℝ → ℝ → ℝ}
    (hu : ∀ y s, 0 ≤ s → u y s = exactSol a y s) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bluesOp a u x t = exactSol a x t := by
  rw [bluesOp_congr_on_Icc a x ht fun y s hs ↦ hu y s hs.1, bluesOp_exactSol a x ht]

private lemma affine_combo_eq_exactSol_of_eq_on_nonneg (a : ℝ) {u₁ u₂ : ℝ → ℝ → ℝ}
    (h₁ : ∀ y s, 0 ≤ s → u₁ y s = exactSol a y s)
    (h₂ : ∀ y s, 0 ≤ s → u₂ y s = exactSol a y s) (c x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((1 - c) • u₁ + c • u₂) x t = exactSol a x t := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁ x t ht, h₂ x t ht]
  ring

/-- For $t \ge 0$, `exactSol a` is stationary under Picard BLUES iteration. -/
theorem picardIter_bluesOp_exactSol (a : ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    picardIter (bluesOp a) (exactSol a) n x t = exactSol a x t := by
  induction n generalizing x t with
  | zero => rfl
  | succ k ih =>
    rw [picardIter_succ]
    exact bluesOp_eq_exactSol_of_eq_on_nonneg a ih x ht

/-- For $t \ge 0$, `exactSol a` is stationary under Mann BLUES iteration. -/
theorem mannIter_bluesOp_exactSol (a : ℝ) (α : ℕ → ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    mannIter α (bluesOp a) (exactSol a) n x t = exactSol a x t := by
  induction n generalizing x t with
  | zero => rfl
  | succ k ih =>
    exact affine_combo_eq_exactSol_of_eq_on_nonneg a ih
      (fun y s hs ↦ bluesOp_eq_exactSol_of_eq_on_nonneg a ih y hs) (α k) x ht

/-- For $t \ge 0$, `exactSol a` is stationary under Ishikawa BLUES iteration. -/
theorem ishikawaIter_bluesOp_exactSol (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    ishikawaIter α β (bluesOp a) (exactSol a) n x t = exactSol a x t := by
  induction n generalizing x t with
  | zero => rfl
  | succ k ih =>
    have hTu : ∀ y s, 0 ≤ s →
        bluesOp a (ishikawaIter α β (bluesOp a) (exactSol a) k) y s = exactSol a y s :=
      fun y s hs ↦ bluesOp_eq_exactSol_of_eq_on_nonneg a ih y hs
    have hv : ∀ y s, 0 ≤ s →
        ishikawaMid α β (bluesOp a) (exactSol a) k y s = exactSol a y s :=
      fun y s hs ↦ affine_combo_eq_exactSol_of_eq_on_nonneg a ih hTu (β k) y hs
    have hTv : ∀ y s, 0 ≤ s →
        bluesOp a (ishikawaMid α β (bluesOp a) (exactSol a) k) y s = exactSol a y s :=
      fun y s hs ↦ bluesOp_eq_exactSol_of_eq_on_nonneg a hv y hs
    exact affine_combo_eq_exactSol_of_eq_on_nonneg a ih hTv (α k) x ht

/-- For $t \ge 0$, `exactSol a` is stationary for the Ishikawa BLUES intermediate predictor. -/
theorem ishikawaMid_bluesOp_exactSol (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    ishikawaMid α β (bluesOp a) (exactSol a) n x t = exactSol a x t := by
  have hu := ishikawaIter_bluesOp_exactSol a α β n
  have hTu : ∀ y s, 0 ≤ s →
      bluesOp a (ishikawaIter α β (bluesOp a) (exactSol a) n) y s = exactSol a y s :=
    fun y s hs ↦ bluesOp_eq_exactSol_of_eq_on_nonneg a hu y hs
  exact affine_combo_eq_exactSol_of_eq_on_nonneg a hu hTu (β n) x ht

/-- For $t \ge 0$, `exactSol a` is stationary under Hybrid Picard--Krasnoselskii BLUES
iteration. -/
theorem hybridIter_bluesOp_exactSol (a lam : ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    hybridPicardKrasnoselskiiIter lam (bluesOp a) (exactSol a) n x t = exactSol a x t := by
  induction n generalizing x t with
  | zero => rfl
  | succ k ih =>
    have hTu : ∀ y s, 0 ≤ s →
        bluesOp a (hybridPicardKrasnoselskiiIter lam (bluesOp a) (exactSol a) k) y s =
          exactSol a y s :=
      fun y s hs ↦ bluesOp_eq_exactSol_of_eq_on_nonneg a ih y hs
    have hv : ∀ y s, 0 ≤ s →
        hybridPicardKrasnoselskiiMid lam (bluesOp a) (exactSol a) k y s = exactSol a y s :=
      fun y s hs ↦ affine_combo_eq_exactSol_of_eq_on_nonneg a ih hTu lam y hs
    exact bluesOp_eq_exactSol_of_eq_on_nonneg a hv x ht

/-- For $t \ge 0$, `exactSol a` is stationary for the Hybrid Picard--Krasnoselskii BLUES
intermediate predictor. -/
theorem hybridMid_bluesOp_exactSol (a lam : ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    hybridPicardKrasnoselskiiMid lam (bluesOp a) (exactSol a) n x t = exactSol a x t := by
  have hu := hybridIter_bluesOp_exactSol a lam n
  have hTu : ∀ y s, 0 ≤ s →
      bluesOp a (hybridPicardKrasnoselskiiIter lam (bluesOp a) (exactSol a) n) y s =
        exactSol a y s :=
    fun y s hs ↦ bluesOp_eq_exactSol_of_eq_on_nonneg a hu y hs
  exact affine_combo_eq_exactSol_of_eq_on_nonneg a hu hTu lam x ht

/-- Ishikawa VIM with $\beta_n \equiv 0$ reduces to Mann VIM. -/
theorem vimIshikawaSeq_zero_right (a : ℝ) (α : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    vimIshikawaSeq a α (fun _ ↦ 0) n x t = vimMannSeq a α n x t := by
  rw [← ishikawaIter_vimOp_eq_vimIshikawaSeq, ← mannIter_vimOp_eq_vimMannSeq,
    ishikawaIter_zero_right_eq_mannIter]

/-- Mann VIM with $\alpha_n \equiv 1$ reduces to Picard VIM. -/
theorem vimMannSeq_one (a : ℝ) (n : ℕ) (x t : ℝ) :
    vimMannSeq a (fun _ ↦ 1) n x t = vimPicardApprox a n x t := by
  rw [← mannIter_vimOp_eq_vimMannSeq, mannIter_one_eq_picardIter,
    picardIter_vimOp_eq_vimPicardApprox]

/-- Hybrid Picard--Krasnoselskii VIM at $\lambda = 0$ reduces to Picard VIM. -/
theorem vimHybridSeq_zero (a : ℝ) (n : ℕ) (x t : ℝ) :
    vimHybridSeq a 0 n x t = vimPicardApprox a n x t := by
  rw [← hybridIter_vimOp_eq_vimHybridSeq, hybridPicardKrasnoselskiiIter_zero_eq_picardIter,
    picardIter_vimOp_eq_vimPicardApprox]

/-- Hybrid Picard--Krasnoselskii VIM at $\lambda = 1$ reduces to two-step Picard VIM. -/
theorem vimHybridSeq_one (a : ℝ) (n : ℕ) (x t : ℝ) :
    vimHybridSeq a 1 n x t = vimPicardApprox a (2 * n) x t := by
  rw [← hybridIter_vimOp_eq_vimHybridSeq, hybridPicardKrasnoselskiiIter_one_eq_picardIter_two_mul,
    picardIter_vimOp_eq_vimPicardApprox]

/-- Ishikawa BLUES with $\beta_n \equiv 0$ reduces to Mann BLUES. -/
theorem bluesIshikawaSeq_zero_right (a : ℝ) (α : ℕ → ℝ) (n : ℕ) (x t : ℝ) :
    bluesIshikawaSeq a α (fun _ ↦ 0) n x t = bluesMannSeq a α n x t := by
  rw [← ishikawaIter_bluesOp_eq_bluesIshikawaSeq, ← mannIter_bluesOp_eq_bluesMannSeq,
    ishikawaIter_zero_right_eq_mannIter]

/-- Mann BLUES with $\alpha_n \equiv 1$ reduces to Picard BLUES for $t \ge 0$. -/
theorem bluesMannSeq_one (a : ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bluesMannSeq a (fun _ ↦ 1) n x t = bluesPicardApprox a n x t := by
  rw [← mannIter_bluesOp_eq_bluesMannSeq, mannIter_one_eq_picardIter,
    picardIter_bluesOp_eq_bluesPicardApprox a n x ht]

/-- Hybrid Picard--Krasnoselskii BLUES at $\lambda = 0$ reduces to Picard BLUES for $t \ge 0$. -/
theorem bluesHybridSeq_zero (a : ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bluesHybridSeq a 0 n x t = bluesPicardApprox a n x t := by
  rw [← hybridIter_bluesOp_eq_bluesHybridSeq, hybridPicardKrasnoselskiiIter_zero_eq_picardIter,
    picardIter_bluesOp_eq_bluesPicardApprox a n x ht]

/-- Hybrid Picard--Krasnoselskii BLUES at $\lambda = 1$ reduces to two-step Picard BLUES for
$t \ge 0$. -/
theorem bluesHybridSeq_one (a : ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bluesHybridSeq a 1 n x t = bluesPicardApprox a (2 * n) x t := by
  rw [← hybridIter_bluesOp_eq_bluesHybridSeq,
    hybridPicardKrasnoselskiiIter_one_eq_picardIter_two_mul,
    picardIter_bluesOp_eq_bluesPicardApprox a (2 * n) x ht]

private lemma ishikawaIter_one_const_eq_hybridIter_vec {E : Type*} [AddCommGroup E]
    [Module ℝ E] (lam : ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    ishikawaIter (fun _ ↦ 1) (fun _ ↦ lam) T u₀ n =
      hybridPicardKrasnoselskiiIter lam T u₀ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [ishikawaIter_succ, hybridPicardKrasnoselskiiIter_succ, ih, sub_self,
      zero_smul, zero_add, one_smul]

/-- Abstract Mann iteration with constant weight $\alpha$ coincides with Krasnoselskii
averaging iteration. -/
theorem abstractMannIter_const_eq_krasnoselskii {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    mannIter (fun _ ↦ α) T u₀ n = (krasnoselskiiAvg α T)^[n] u₀ :=
  mannIter_const_eq_krasnoselskiiAvg α T u₀ n

/-- Abstract Mann iteration with $\alpha_n \equiv 1$ reduces to Picard iteration. -/
theorem abstractMannIter_one_eq_picard {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : E → E) (u₀ : E) (n : ℕ) :
    mannIter (fun _ ↦ 1) T u₀ n = picardIter T u₀ n :=
  mannIter_one_eq_picardIter T u₀ n

/-- Abstract Ishikawa iteration with $\beta_n \equiv 0$ reduces to Mann iteration. -/
theorem abstractIshikawaIter_zero_right_eq_mann {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : ℕ → ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    ishikawaIter α (fun _ ↦ 0) T u₀ n = mannIter α T u₀ n :=
  ishikawaIter_zero_right_eq_mannIter α T u₀ n

/-- Abstract Hybrid Picard--Krasnoselskii iteration at $\lambda = 0$ reduces to Picard
iteration. -/
theorem abstractHybridIter_zero_eq_picard {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : E → E) (u₀ : E) (n : ℕ) :
    hybridPicardKrasnoselskiiIter 0 T u₀ n = picardIter T u₀ n :=
  hybridPicardKrasnoselskiiIter_zero_eq_picardIter T u₀ n

/-- Abstract Hybrid Picard--Krasnoselskii iteration at $\lambda = 1$ reduces to two-step
Picard iteration. -/
theorem abstractHybridIter_one_eq_twoStepPicard {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : E → E) (u₀ : E) (n : ℕ) :
    hybridPicardKrasnoselskiiIter 1 T u₀ n = picardIter T u₀ (2 * n) :=
  hybridPicardKrasnoselskiiIter_one_eq_picardIter_two_mul T u₀ n

/-- Abstract Ishikawa iteration with $\alpha_n \equiv 1$ and $\beta_n \equiv \lambda$ coincides
with Hybrid Picard--Krasnoselskii iteration. -/
theorem abstractIshikawaIter_one_const_eq_hybridIter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (lam : ℝ) (T : E → E) (u₀ : E) (n : ℕ) :
    ishikawaIter (fun _ ↦ 1) (fun _ ↦ lam) T u₀ n =
      hybridPicardKrasnoselskiiIter lam T u₀ n :=
  ishikawaIter_one_const_eq_hybridIter_vec lam T u₀ n

/-- Mann VIM with constant weight $\alpha$ reduces to Krasnoselskii averaging on `vimOp a`. -/
theorem vimMannSeq_const_eq_krasnoselskii (a α : ℝ) (n : ℕ) (x t : ℝ) :
    vimMannSeq a (fun _ ↦ α) n x t = (krasnoselskiiAvg α (vimOp a))^[n] vimInit x t := by
  rw [← mannIter_vimOp_eq_vimMannSeq, mannIter_const_eq_krasnoselskiiAvg]

/-- Mann BLUES with constant weight $\alpha$ reduces to Krasnoselskii averaging on
`bluesOp a`. -/
theorem bluesMannSeq_const_eq_krasnoselskii (a α : ℝ) (n : ℕ) (x t : ℝ) :
    bluesMannSeq a (fun _ ↦ α) n x t =
      (krasnoselskiiAvg α (bluesOp a))^[n] (bluesInit a) x t := by
  rw [← mannIter_bluesOp_eq_bluesMannSeq, mannIter_const_eq_krasnoselskiiAvg]

/-- Ishikawa VIM with $\alpha_n \equiv 1$ and $\beta_n \equiv \lambda$ coincides with Hybrid
Picard--Krasnoselskii VIM. -/
theorem vimIshikawaSeq_one_const (a lam : ℝ) (n : ℕ) (x t : ℝ) :
    vimIshikawaSeq a (fun _ ↦ 1) (fun _ ↦ lam) n x t = vimHybridSeq a lam n x t := by
  rw [← ishikawaIter_vimOp_eq_vimIshikawaSeq, ishikawaIter_one_const_eq_hybridIter_vec,
    hybridIter_vimOp_eq_vimHybridSeq]

/-- Ishikawa BLUES with $\alpha_n \equiv 1$ and $\beta_n \equiv \lambda$ coincides with
Hybrid Picard--Krasnoselskii BLUES. -/
theorem bluesIshikawaSeq_one_const (a lam : ℝ) (n : ℕ) (x t : ℝ) :
    bluesIshikawaSeq a (fun _ ↦ 1) (fun _ ↦ lam) n x t = bluesHybridSeq a lam n x t := by
  rw [← ishikawaIter_bluesOp_eq_bluesIshikawaSeq, ishikawaIter_one_const_eq_hybridIter_vec,
    hybridIter_bluesOp_eq_bluesHybridSeq]

/-- Counterexample showing that the literal source sign in `vimIshikawaLiteralSeq` fails to
reduce to `vimMannSeq` at $\alpha_n \equiv 1$ and $\beta_n \equiv 0$: at $a = 2, n = 1, x = 0,
t = 1$, `vimIshikawaLiteralSeq` evaluates to $2$ whereas `vimMannSeq` evaluates to $0$. -/
theorem vimIshikawaLiteralSeq_one_zero_ne_vimMannSeq :
    vimIshikawaLiteralSeq 2 (fun _ ↦ 1) (fun _ ↦ 0) 1 0 1 ≠
      vimMannSeq 2 (fun _ ↦ 1) 1 0 1 := by
  have hmid : vimIshikawaLiteralMid 2 (fun _ ↦ 1) (fun _ ↦ 0) 0 =
      fun y _ ↦ Real.exp (-y) * (1 : ℝ) := by
    ext y r
    simp [vimIshikawaLiteralMid_apply, vimInit_apply, initialProfile_apply]
  have hpde : ∀ s : ℝ,
      nonlinearPDEOp 2 (vimIshikawaLiteralMid 2 (fun _ ↦ 1) (fun _ ↦ 0) 0) 0 s = 1 := by
    intro s
    rw [hmid, nonlinearPDEOp_separable 2 (hasDerivAt_const s (1 : ℝ)) 0]
    norm_num
  have hint :
      (∫ s in (0 : ℝ)..1,
        nonlinearPDEOp 2 (vimIshikawaLiteralMid 2 (fun _ ↦ 1) (fun _ ↦ 0) 0) 0 s) = 1 := by
    rw [intervalIntegral.integral_congr fun s _ ↦ hpde s]
    norm_num
  have hlit : vimIshikawaLiteralSeq 2 (fun _ ↦ 1) (fun _ ↦ 0) 1 0 1 = 2 := by
    rw [vimIshikawaLiteralSeq_succ, hint, hmid]
    norm_num
  have hmann : vimMannSeq 2 (fun _ ↦ 1) 1 0 1 = 0 := by
    rw [vimMannSeq_one, vimPicardApprox_apply, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [hlit, hmann]
  norm_num

/-- Rate-dominance comparison: for any contraction factor $q \in (0, 1)$
and hybrid parameter $\lambda \in (0, 1)$, the Hybrid Picard--Krasnoselskii geometric error
factor $q (1 - \lambda (1 - q))$ is strictly smaller at every step $n \ge 1$ than those of
Picard ($q$), Krasnoselskii/Mann ($1 - \lambda(1 - q)$), and Ishikawa
($1 - \lambda(1 - q^2)$). -/
theorem hybrid_contraction_rate_dominance {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    (q * (1 - lam * (1 - q))) ^ (n + 1) <
      (min q (min (1 - lam * (1 - q)) (1 - lam * (1 - q ^ 2)))) ^ (n + 1) :=
  pow_hybrid_contraction_factor_lt hq0 hq1 hlam0 hlam1 n

/-- Convergence of abstract Hybrid Picard--Krasnoselskii iteration on a convex invariant set $C$
for a $q$-Lipschitz contraction with $q < 1$ and $\lambda \in [0, 1]$. -/
theorem abstractHybridIter_tendsto_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C) {T : E → E} (hT : Set.MapsTo T C C)
    {q : NNReal} (hq : LipschitzOnWith q T C) (hq1 : (q : ℝ) < 1)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {p : E} (hp : p ∈ fixedPointsOn C T) {u₀ : E} (hu₀ : u₀ ∈ C) :
    Filter.Tendsto (hybridPicardKrasnoselskiiIter lam T u₀) Filter.atTop (nhds p) :=
  tendsto_hybridPicardKrasnoselskiiIter_of_lipschitzOnWith hC hT hq hq1 hlam hp hu₀

/-- Lower bound on the general Ishikawa contraction factor $1 - \lambda (1 - q (1 - b(1 - q)))$
for $q \in (0, 1)$, $\lambda > 0$, and $b \in [0, 1]$. -/
theorem ishikawa_contraction_factor_ge {q lam b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam0 : 0 < lam) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    1 - lam * (1 - q ^ 2) ≤ 1 - lam * (1 - q * (1 - b * (1 - q))) := by
  have hb_sq : b ^ 2 ≤ 1 := by
    calc b ^ 2 = b * b := sq b
      _ ≤ b := mul_le_of_le_one_right hb0 hb1
      _ ≤ 1 := hb1
  have hb_sub : 0 ≤ 1 - b := by
    refine nonneg_of_mul_nonneg_left ?_ (by linarith : 0 < 1 + b)
    rw [show (1 - b) * (1 + b) = 1 - b ^ 2 by ring]
    exact sub_nonneg.mpr hb_sq
  have hdiff : (1 - lam * (1 - q * (1 - b * (1 - q)))) - (1 - lam * (1 - q ^ 2)) =
      lam * q * (1 - q) * (1 - b) := by
    ring
  have hnonneg : 0 ≤ lam * q * (1 - q) * (1 - b) :=
    mul_nonneg (mul_nonneg (mul_nonneg hlam0.le hq0.le) (sub_nonneg.mpr hq1.le)) hb_sub
  linarith

/-- Strict dominance of the Hybrid Picard--Krasnoselskii contraction factor over the general
two-parameter Ishikawa contraction factor $1 - \lambda (1 - q (1 - b(1 - q)))$ for
$q, \lambda \in (0, 1)$ and $b \in [0, 1]$. -/
theorem hybrid_contraction_factor_lt_ishikawa {q lam b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    q * (1 - lam * (1 - q)) < 1 - lam * (1 - q * (1 - b * (1 - q))) := by
  have h1 : q * (1 - lam * (1 - q)) < 1 - lam * (1 - q ^ 2) :=
    (hybrid_contraction_factor_lt hq0 hq1 hlam0 hlam1).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  exact h1.trans_le (ishikawa_contraction_factor_ge hq0 hq1 hlam0 hb0 hb1)

/-- Explicit non-vacuity witness for `hybrid_contraction_rate_dominance` at
$q = \lambda = \frac{1}{2}$. -/
theorem hybrid_contraction_rate_dominance_witness (n : ℕ) :
    ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)))) ^ (n + 1) <
      (min (1 / 2 : ℝ)
        (min (1 - (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)))
          (1 - (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ 2)))) ^ (n + 1) :=
  hybrid_contraction_rate_dominance (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) n

end Papers.arxiv_2207_08632
