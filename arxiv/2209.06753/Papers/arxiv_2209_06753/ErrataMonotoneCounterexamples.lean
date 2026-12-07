module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua W. Moore, Trevor C. Dale, Thomas E.
   Woolley, "Modelling polarity-driven laminar patterns in bilayer tissues with mixed signalling
   mechanisms", arXiv:2209.06753v2, https://arxiv.org/abs/2209.06753. Original paper copyright (c)
   2022 Joshua W. Moore, Trevor C. Dale, Thomas E. Woolley, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.TypeKComparison
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2209_06753.BipartiteSpectralGap

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Monotone-Dynamics and Interwoven-Product Sharpness Counterexamples

This module constructs explicit finite-dimensional counterexamples on the canonical `IOSystem`,
connectivity matrix, bilayer quotient, and Kamke monotonicity carriers under standard Lean axioms,
establishing sharpness boundaries for the monotone-dynamics and irreducibility discrepancies in
Sections 3.1, 3.2, and 3.4 of `arXiv:2209.06753v2`:

1. Off-diagonal Jacobian row-sum monotonicity (`counterexample_lemma_type_k_offDiag_rowSum`).
2. Reduced MIMO laminar monotonicity and homogeneous trajectories
   (`counterexample_thm_laminar_reduced_mimo_and_homogeneous`).
3. Large-scale non-bipartite bilayer monotonicity with `w₁ > 0`
   (`counterexample_lemma_large_scale_mono_pos_w1`,
   `counterexample_thm_global_convergence_staggered_pos_w1`).
4. Period-two bipartite interwoven product reducibility
   (`counterexample_lemma_irreducible_bipartite_period_two`).

## Main declarations

* `Papers.«arxiv-2209.06753».counterexample_lemma_type_k_offDiag_rowSum`
* `Papers.«arxiv-2209.06753».counterexample_thm_laminar_reduced_mimo_and_homogeneous`
* `Papers.«arxiv-2209.06753».counterexample_lemma_large_scale_mono_pos_w1`
* `Papers.«arxiv-2209.06753».counterexample_thm_global_convergence_staggered_pos_w1`
* `Papers.«arxiv-2209.06753».counterexample_lemma_irreducible_bipartite_period_two`

## Source correspondence

* `arXiv:2209.06753v2`, Section 3.1 (`\label{sec:monotone_intro}`, lines 528–537):
  Lemma 3.1 (`\label{lemma:type_k}`, line 534).
* `arXiv:2209.06753v2`, Section 3.2 (`\label{sec:quotient_pattern}`, lines 651–756):
  Lemma 3.4 (`\label{lemma:irreducible}`, lines 651–669), Theorem 3.1
  (`\label{thm: existence_of_laminar}`, lines 673–756).
* `arXiv:2209.06753v2`, Section 3.4 (`\label{sec:global_convergence}`, lines 945–1042):
  Lemma 3.6 (`\label{lemma:large_scale_mono}`, lines 945–1032), Theorem 3.2
  (`\label{thm:global_convergence}`, lines 1036–1042).

## Formalization notes

See `README.md#formalization-notes` for full statements, line citations, and repaired theorems.
-/

public section

namespace Papers.arxiv_2209_06753

open Matrix Filter Set
open scoped Kronecker Matrix NNReal ContDiff Topology

/-! ### Shared matrix and scalar helpers -/

section SharedHelpers

private def swapTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]

private lemma isIrreducible_pos_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ i j : Fin 2, 0 < M i j) : M.IsIrreducible := by
  refine ⟨fun i j ↦ (h i j).le, fun i j ↦ ?_⟩
  let _ := Matrix.toQuiver M
  exact ⟨(@Quiver.Hom.toPath _ (Matrix.toQuiver M) i j (PLift.up (h i j))), by simp⟩

private lemma isConnectivityMatrix_swapTwo : IsConnectivityMatrix swapTwoMatrix := by
  rw [isConnectivityMatrix_iff]
  have hnn : ∀ i j : Fin 2, 0 ≤ swapTwoMatrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [swapTwoMatrix]
  refine ⟨Matrix.mem_rowStochastic.mpr ⟨hnn, ?_⟩, ?_, hnn, ?_⟩
  · ext i; fin_cases i <;> norm_num [swapTwoMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · let _ := Matrix.toQuiver swapTwoMatrix
    have hedge : ∀ a b : Fin 2, a ≠ b → @Quiver.Hom (Fin 2) (Matrix.toQuiver swapTwoMatrix) a b :=
      fun a b h ↦ PLift.up (by fin_cases a <;> fin_cases b <;> simp_all [swapTwoMatrix])
    intro i j; fin_cases i <;> fin_cases j
    · exact ⟨((hedge 0 1 (by decide)).toPath).comp (hedge 1 0 (by decide)).toPath, by simp⟩
    · exact ⟨(hedge 0 1 (by decide)).toPath, by simp⟩
    · exact ⟨(hedge 1 0 (by decide)).toPath, by simp⟩
    · exact ⟨((hedge 1 0 (by decide)).toPath).comp (hedge 0 1 (by decide)).toPath, by simp⟩

private lemma swapTwo_rowSum : swapTwoMatrix *ᵥ 1 = 1 :=
  (Matrix.mem_rowStochastic.mp (isConnectivityMatrix_iff.mp isConnectivityMatrix_swapTwo).1).2

private lemma neg_two_lt_arctan (x : ℝ) : -2 < Real.arctan x := by
  linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_lt_four]

private lemma arctan_lt_two (x : ℝ) : Real.arctan x < 2 := by
  linarith [Real.arctan_lt_pi_div_two x, Real.pi_lt_four]

private lemma pi_fin_one_nonneg_norm_le {φ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hpos : ∀ t, 0 < φ t) (hlt : ∀ t, φ t ≤ B) (u : Fin 1 → ℝ) :
    0 ≤ (fun v : Fin 1 → ℝ ↦ ![φ (v 0)]) u ∧
      ‖(fun v : Fin 1 → ℝ ↦ ![φ (v 0)]) u‖ ≤ B := by
  refine ⟨fun j ↦ by fin_cases j; exact (hpos _).le, ?_⟩
  rw [pi_norm_le_iff_of_nonneg hB]
  intro j; fin_cases j
  simp only [Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs, abs_of_pos (hpos _)]
  exact hlt _

private lemma contDiff_coord {ι : Type*} [Fintype ι] {n : WithTop ℕ∞} (i : ι) :
    ContDiff ℝ n (fun x : ι → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff

private lemma hasFDerivAt_mulVecLin_iff {ι κ : Type*} [Fintype ι] [Finite κ]
    {g : (ι → ℝ) → κ → ℝ} {J : Matrix κ ι ℝ} {x : ι → ℝ} :
    HasFDerivAt g (LinearMap.toContinuousLinearMap J.mulVecLin) x ↔
      ∀ i : κ, HasFDerivAt (fun y ↦ g y i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (LinearMap.toContinuousLinearMap J.mulVecLin)) x := by
  have := Fintype.ofFinite κ
  have hL : LinearMap.toContinuousLinearMap J.mulVecLin =
      ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).comp
        (LinearMap.toContinuousLinearMap J.mulVecLin) := by ext v i; rfl
  conv_lhs => rw [hL]
  exact hasFDerivAt_pi

end SharedHelpers

/-! ### 4. Off-diagonal row-sum monotonicity, reduced MIMO system, and large-scale polarity -/

section CounterexampleTypeKAndPolarity

/-- **Sharpness counterexample for off-diagonal row-sum Type K criteria**: on `Fin 3`,
nonnegative (even strictly positive) off-diagonal row sums of the Jacobian do not imply
`ODE.IsTypeKOn` on `{z | 0 ≤ z}` or forward order preservation of the linear flow. -/
theorem counterexample_lemma_type_k_offDiag_rowSum :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M.IsHurwitzStable ∧
      (∀ i : Fin 3, 0 < ∑ j ∈ Finset.univ.erase i, M i j) ∧
      (Matrix.of fun i j ↦ |M i j|).IsIrreducible ∧
      ¬ ODE.IsTypeKOn (fun z ↦ M *ᵥ z) {z | 0 ≤ z} ∧
      ¬ (∀ t : ℝ, 0 ≤ t → ∀ x y : Fin 3 → ℝ, 0 ≤ x → x ≤ y →
          NormedSpace.exp (t • M) *ᵥ x ≤ NormedSpace.exp (t • M) *ᵥ y) :=
  ODE.exists_offDiag_rowSum_nonneg_not_isTypeKOn_fin_three

private noncomputable def mimoTransfer (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![10 - 2 * Real.arctan (u 0 - 10) - Real.arctan (u 1 - 10),
    10 - Real.arctan (u 0 - 10) - 2 * Real.arctan (u 1 - 10)]

private noncomputable def mimoTransferJac (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-2 / (1 + (u 0 - 10) ^ 2), -1 / (1 + (u 1 - 10) ^ 2)],
    ![-1 / (1 + (u 0 - 10) ^ 2), -2 / (1 + (u 1 - 10) ^ 2)]]

private lemma hasFDerivAt_mimoTransfer (u : Fin 2 → ℝ) :
    HasFDerivAt mimoTransfer
      (LinearMap.toContinuousLinearMap (mimoTransferJac u).mulVecLin) u := by
  rw [hasFDerivAt_mulVecLin_iff]; intro i
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hd0 := (Real.hasDerivAt_arctan (u 0 - 10)).comp_hasFDerivAt u (p0.hasFDerivAt.sub_const 10)
  have hd1 := (Real.hasDerivAt_arctan (u 1 - 10)).comp_hasFDerivAt u (p1.hasFDerivAt.sub_const 10)
  fin_cases i
  · refine (((hasFDerivAt_const (10 : ℝ) u).sub (hd0.const_mul 2)).sub hd1).congr_fderiv ?_
    ext v; simp [p0, p1, mimoTransferJac, dotProduct, Fin.sum_univ_two]; ring
  · refine (((hasFDerivAt_const (10 : ℝ) u).sub hd0).sub (hd1.const_mul 2)).congr_fderiv ?_
    ext v; simp [p0, p1, mimoTransferJac, dotProduct, Fin.sum_univ_two]; ring

private noncomputable def mimoDiagField (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(v 0) - 2 * Real.arctan (v 0) - Real.arctan (v 1),
    -(v 1) - Real.arctan (v 0) - 2 * Real.arctan (v 1)]

private lemma arctan_quad_nonneg (x y : ℝ) :
    0 ≤ 2 * x * Real.arctan x + x * Real.arctan y +
      y * Real.arctan x + 2 * y * Real.arctan y := by
  have hmul : ∀ t : ℝ, t * Real.arctan t = |t| * |Real.arctan t| := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (Real.arctan_nonneg.mpr ht)]
    · have ha : Real.arctan t ≤ 0 := by simpa using Real.arctan_mono ht
      rw [abs_of_nonpos ht, abs_of_nonpos ha]; ring
  have habs_at : ∀ t : ℝ, |Real.arctan t| = Real.arctan |t| := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (Real.arctan_nonneg.mpr ht)]
    · have ha : Real.arctan t ≤ 0 := by simpa using Real.arctan_mono ht
      rw [abs_of_nonpos ht, abs_of_nonpos ha, Real.arctan_neg]
  have hcheb : 0 ≤ (|x| - |y|) * (|Real.arctan x| - |Real.arctan y|) := by
    rw [habs_at x, habs_at y]
    rcases le_total |x| |y| with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (Real.arctan_mono h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.arctan_mono h))
  have h1 : -(|x| * |Real.arctan y|) ≤ x * Real.arctan y := by
    rw [← abs_mul]; exact neg_abs_le _
  have h2 : -(|y| * |Real.arctan x|) ≤ y * Real.arctan x := by
    rw [← abs_mul]; exact neg_abs_le _
  have hnn : 0 ≤ |x| * |Real.arctan x| + |y| * |Real.arctan y| := by positivity
  rw [mul_assoc, hmul x, mul_assoc, hmul y]; linarith

private lemma exists_mimoDiag_global_tendsto_zero (v₀ : Fin 2 → ℝ)
    (hv₀ : ∀ j : Fin 2, -9 ≤ v₀ j) :
    ∃ v : ℝ → Fin 2 → ℝ, v 0 = v₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt v (mimoDiagField (v t)) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ j : Fin 2, -9 ≤ v t j) ∧
      Tendsto v atTop (𝓝 0) := by
  let V : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
  have hV_diss : ∀ x : Fin 2 → ℝ,
      2 * (x 0 * mimoDiagField x 0 + x 1 * mimoDiagField x 1) ≤ -2 * V x := fun x ↦ by
    have hq := arctan_quad_nonneg (x 0) (x 1)
    simp only [mimoDiagField, V, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hv_cd : ContDiff ℝ 1 mimoDiagField := by
    rw [contDiff_pi]; intro i
    have hp0 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 0) := contDiff_coord 0
    have hp1 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 1) := contDiff_coord 1
    fin_cases i
    · exact (hp0.neg.sub (contDiff_const.mul ((Real.contDiff_arctan (n := 1)).comp hp0))).sub
        ((Real.contDiff_arctan (n := 1)).comp hp1)
    · exact (hp1.neg.sub ((Real.contDiff_arctan (n := 1)).comp hp0)).sub
        (contDiff_const.mul ((Real.contDiff_arctan (n := 1)).comp hp1))
  let B : ℝ := |v₀ 0| + |v₀ 1|
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hV0_le : V v₀ ≤ B ^ 2 := by
    dsimp [V, B]; nlinarith [abs_nonneg (v₀ 0), abs_nonneg (v₀ 1), sq_abs (v₀ 0), sq_abs (v₀ 1)]
  have htrap : ∀ (T : ℝ) (γ : ℝ → Fin 2 → ℝ), 0 < T → γ 0 = v₀ →
      (∀ t ∈ Set.Ico 0 T,
        γ t ∈ Set.univ ∧ HasDerivWithinAt γ (mimoDiagField (γ t)) (Set.Ici 0) t) →
      ∀ t ∈ Set.Ico 0 T, γ t ∈ Metric.closedBall (0 : Fin 2 → ℝ) B := by
    intro T γ _ hγ0 hγ t ht
    have hVc : ContinuousOn (fun τ ↦ V (γ τ)) (Set.Ico 0 T) := fun s hs ↦ by
      have hc : ∀ j : Fin 2, ContinuousWithinAt (fun τ ↦ γ τ j) (Set.Ico 0 T) s := fun j ↦
        (continuous_apply j).continuousAt.comp_continuousWithinAt
          ((hγ s hs).2.continuousWithinAt.mono Set.Ico_subset_Ici_self)
      exact ((hc 0).pow 2).add ((hc 1).pow 2)
    have hVd : ∀ s ∈ Set.Ico 0 T,
        HasDerivWithinAt (fun τ ↦ V (γ τ))
          (2 * (γ s 0 * mimoDiagField (γ s) 0 + γ s 1 * mimoDiagField (γ s) 1))
          (Set.Ici s) s := fun s hs ↦ by
      have hc : ∀ j : Fin 2, HasDerivWithinAt (fun τ ↦ γ τ j) (mimoDiagField (γ s) j)
          (Set.Ici s) s := fun j ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt
          |>.comp_hasDerivWithinAt s ((hγ s hs).2.mono (Set.Ici_subset_Ici.mpr hs.1))
      exact (((hc 0).pow 2).add ((hc 1).pow 2)).congr_deriv (by simp; ring)
    have hVle := ODE.le_of_hasDerivWithinAt_nonpos_of_gt hVc hVd
      (show V (γ 0) ≤ B ^ 2 by rw [hγ0]; exact hV0_le)
      (fun s _ _ ↦ (hV_diss (γ s)).trans
        (by dsimp [V]; nlinarith [sq_nonneg (γ s 0), sq_nonneg (γ s 1)]))
      t ht
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB_nn]
    intro j; rw [Real.norm_eq_abs]
    have hsq : |γ t j| ^ 2 ≤ B ^ 2 := by
      rw [sq_abs]
      have hj : γ t j ^ 2 ≤ V (γ t) := by
        fin_cases j <;> dsimp [V] <;> linarith [sq_nonneg (γ t 0), sq_nonneg (γ t 1)]
      linarith
    nlinarith [abs_nonneg (γ t j)]
  obtain ⟨v, hv0, hv_sol, _⟩ := ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ
    hv_cd.contDiffOn (Set.mem_univ v₀) (isCompact_closedBall (0 : Fin 2 → ℝ) B)
    (Set.subset_univ _) htrap
  have hv_ge : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j : Fin 2, -9 ≤ v t j := by
    intro t ht j
    have hz_d : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun τ ↦ -v τ j) (-mimoDiagField (v s) j) (Set.Ici s) s := fun s hs ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt
        |>.comp_hasDerivAt s (hv_sol s hs).2.2).neg.hasDerivWithinAt
    have hle : -v t j ≤ 9 := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun τ ↦ -v τ j) (y' := fun s ↦ -mimoDiagField (v s) j) (B := 9)
      (fun s hs ↦ ((continuous_apply j).continuousAt.comp
        (hv_sol s hs).2.2.continuousAt).neg.continuousWithinAt)
      hz_d (by rw [hv0]; linarith [hv₀ j])
      (fun s _ hgt ↦ by
        have h0a := neg_two_lt_arctan (v s 0); have h0b := arctan_lt_two (v s 0)
        have h1a := neg_two_lt_arctan (v s 1); have h1b := arctan_lt_two (v s 1)
        fin_cases j <;> simp [mimoDiagField] at hgt ⊢ <;> linarith)
      t ht
    linarith
  have hE_le : ∀ t ∈ Set.Ici (0 : ℝ), Real.exp (2 * t) * V (v t) ≤ V v₀ := by
    intro t ht
    have hEd : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun τ ↦ Real.exp (2 * τ) * V (v τ))
          (Real.exp (2 * s) * (2 * (v s 0 * mimoDiagField (v s) 0 +
            v s 1 * mimoDiagField (v s) 1) + 2 * V (v s))) s := fun s hs ↦ by
      have hc : ∀ j : Fin 2, HasDerivAt (fun τ ↦ v τ j) (mimoDiagField (v s) j) s := fun j ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt
          |>.comp_hasDerivAt s (hv_sol s hs).2.2
      exact ((((hasDerivAt_id s).const_mul (2 : ℝ)).exp).mul
        (((hc 0).pow 2).add ((hc 1).pow 2))).congr_deriv (by simp; ring)
    exact ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (fun s hs ↦ (hEd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hEd s hs).hasDerivWithinAt)
      (by simp [hv0])
      (fun s _ _ ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [hV_diss (v s)]))
      t ht
  have hv_tendsto : Tendsto v atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro j
    refine squeeze_zero_norm' ?_
      (by simpa using tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero :
        Tendsto (fun t : ℝ ↦ Real.sqrt (V v₀) * Real.exp (-t)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    have hsq : |v t j| ^ 2 ≤ (Real.sqrt (V v₀) * Real.exp (-t)) ^ 2 := by
      have hVt : V (v t) ≤ V v₀ * Real.exp (-(2 * t)) := by
        calc V (v t) = Real.exp (-(2 * t)) * (Real.exp (2 * t) * V (v t)) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          _ ≤ Real.exp (-(2 * t)) * V v₀ :=
              mul_le_mul_of_nonneg_left (hE_le t ht) (Real.exp_pos _).le
          _ = V v₀ * Real.exp (-(2 * t)) := mul_comm _ _
      have hj : |v t j| ^ 2 ≤ V (v t) := by
        rw [sq_abs]; fin_cases j <;> dsimp [V] <;> linarith [sq_nonneg (v t 0), sq_nonneg (v t 1)]
      rw [mul_pow, Real.sq_sqrt (by dsimp [V]; positivity), ← Real.exp_nat_mul]
      have hexp : (2 : ℕ) * (-t) = -(2 * t) := by push_cast; ring
      rw [hexp]; linarith
    nlinarith [abs_nonneg (v t j), show 0 ≤ Real.sqrt (V v₀) * Real.exp (-t) by positivity]
  exact ⟨v, hv0, fun t ht ↦ (hv_sol t ht).2.2, hv_ge, hv_tendsto⟩

private lemma isConnectivityMatrix_exampleContactBilayer_three {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    IsConnectivityMatrix (exampleContactBilayer 3 w₁ w₂) := by
  have hw1_pos : 0 < w₁ / (2 * w₁ + w₂) := div_pos hw₁ (by linarith)
  have hw2_pos : 0 < w₂ / (2 * w₁ + w₂) := div_pos hw₂ (by linarith)
  rw [isConnectivityMatrix_iff]
  refine ⟨exampleContactBilayer_mem_rowStochastic le_rfl hw₁ hw₂,
    isSymm_exampleContactBilayer 3 w₁ w₂,
    (exampleContactBilayer_mem_rowStochastic le_rfl hw₁ hw₂).1, ?_⟩
  let W := exampleContactBilayer 3 w₁ w₂
  let _ := Matrix.toQuiver W
  have he : ∀ u v : Fin 3 ⊕ Fin 3, 0 < W u v → @Quiver.Hom _ (Matrix.toQuiver W) u v :=
    fun _ _ h ↦ PLift.up h
  have hcyc : ∀ i j : Fin 3, i ≠ j → 0 < W (Sum.inl i) (Sum.inl j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [W, exampleContactBilayer_def, cycleBlock_apply]
  have hlr : ∀ i : Fin 3, 0 < W (Sum.inl i) (Sum.inr i) := fun _ ↦ by
    simp [W, exampleContactBilayer_def, contactInterlayerBlock_apply, hw2_pos]
  have hrl : ∀ i : Fin 3, 0 < W (Sum.inr i) (Sum.inl i) := fun _ ↦ by
    simp [W, exampleContactBilayer_def, contactInterlayerBlock_apply, hw2_pos]
  have hto : ∀ u : Fin 3 ⊕ Fin 3,
      ∃ p : @Quiver.Path _ (Matrix.toQuiver W) u (Sum.inl 0), 0 < p.length := fun u ↦ by
    rcases u with i | i <;> fin_cases i
    · exact ⟨((he _ _ (hcyc 0 1 (by decide))).toPath).comp
        (he _ _ (hcyc 1 0 (by decide))).toPath, by simp⟩
    · exact ⟨(he _ _ (hcyc 1 0 (by decide))).toPath, by simp⟩
    · exact ⟨(he _ _ (hcyc 2 0 (by decide))).toPath, by simp⟩
    · exact ⟨(he _ _ (hrl 0)).toPath, by simp⟩
    · exact ⟨((he _ _ (hrl 1)).toPath).comp (he _ _ (hcyc 1 0 (by decide))).toPath, by simp⟩
    · exact ⟨((he _ _ (hrl 2)).toPath).comp (he _ _ (hcyc 2 0 (by decide))).toPath, by simp⟩
  have hfrom : ∀ v : Fin 3 ⊕ Fin 3,
      ∃ p : @Quiver.Path _ (Matrix.toQuiver W) (Sum.inl 0) v, 0 < p.length := fun v ↦ by
    rcases v with j | j <;> fin_cases j
    · exact ⟨((he _ _ (hcyc 0 1 (by decide))).toPath).comp
        (he _ _ (hcyc 1 0 (by decide))).toPath, by simp⟩
    · exact ⟨(he _ _ (hcyc 0 1 (by decide))).toPath, by simp⟩
    · exact ⟨(he _ _ (hcyc 0 2 (by decide))).toPath, by simp⟩
    · exact ⟨(he _ _ (hlr 0)).toPath, by simp⟩
    · exact ⟨((he _ _ (hcyc 0 1 (by decide))).toPath).comp (he _ _ (hlr 1)).toPath, by simp⟩
    · exact ⟨((he _ _ (hcyc 0 2 (by decide))).toPath).comp (he _ _ (hlr 2)).toPath, by simp⟩
  intro u v; obtain ⟨p₁, hp₁⟩ := hto u; obtain ⟨p₂, _⟩ := hfrom v
  exact ⟨p₁.comp p₂, by rw [Quiver.Path.length_comp]; exact Nat.add_pos_left hp₁ _⟩

private lemma isEquitablePartition_exampleContactBilayer_three {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    Matrix.IsEquitablePartition (bilayerPartition (L₁ := Fin 3) (L₂ := Fin 3))
      (reducedBilayerMatrix (polarityFraction 2 1 w₁ w₂) (polarityFraction 2 1 w₁ w₂))
      (exampleContactBilayer 3 w₁ w₂) := by
  have hs : 0 < 2 * w₁ + w₂ := by linarith
  have h1_sub : 1 - polarityFraction 2 1 w₁ w₂ = w₂ / (2 * w₁ + w₂) := by
    rw [polarityFraction_def]; push_cast; field_simp [hs.ne']; ring
  have ha_eq : polarityFraction 2 1 w₁ w₂ = 2 * (w₁ / (2 * w₁ + w₂)) := by
    rw [polarityFraction_def]; push_cast; ring
  have hfilt0 : (Finset.univ.filter fun j : Fin 3 ⊕ Fin 3 ↦ bilayerPartition j = 0) =
      Finset.univ.image Sum.inl := by ext (x | y) <;> simp
  have hfilt1 : (Finset.univ.filter fun j : Fin 3 ⊕ Fin 3 ↦ bilayerPartition j = 1) =
      Finset.univ.image Sum.inr := by ext (x | y) <;> simp
  rw [Matrix.isEquitablePartition_iff]; intro u c
  rcases u with i | i <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [hfilt0, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
    fin_cases i <;>
      simp [Fin.sum_univ_three, exampleContactBilayer_def, cycleBlock_apply, ha_eq] <;> ring
  · rw [hfilt1, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    fin_cases i <;> simp [exampleContactBilayer_def, contactInterlayerBlock_apply, h1_sub]
  · rw [hfilt0, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
    fin_cases i <;> simp [exampleContactBilayer_def, contactInterlayerBlock_apply, h1_sub]
  · rw [hfilt1, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    fin_cases i <;>
      simp [Fin.sum_univ_three, exampleContactBilayer_def, cycleBlock_apply, ha_eq] <;> ring

/-- **Sharpness counterexample for reduced MIMO laminar monotonicity and homogeneous
trajectories (`r = 2`, `0 < a_k, b_k ≤ 1/2`)**:
1. For a full `C^2` two-channel `IOSystem` with globally injective `C^2` branch `S`, unique
   intracellular root `f(x, u) = 0 ↔ x = S u`, Hurwitz-stable intracellular Jacobian `∂f/∂x = -I₂`,
   ambient equitable bilayer `W k = exampleContactBilayer 3 3 14` (`n₁ w₁ = 6 ≤ 14 = n₂ w₂`)
   reducing to `a = b = fun _ ↦ 3 / 10` (`0 < a_k, b_k ≤ 1/2`), and competitive `S₂` transfer map
   `T`, the HSS `z* = homogeneousVec (Fin 2) ![10, 10]` satisfies `det (1 - Λ₂ * DT u₀) < 0` while
   `-1 + DT u₀` is Hurwitz-stable, yet the `R`-transformed auxiliary vector field fails
   `ODE.IsTypeKOn` on `Set.univ`, on `{w | ∀ p, 0 < w p}`, and on `{w | ∀ p, 0 < (R *ᵥ w) p}`.
2. For every `ε > 0`, the spatially homogeneous initial state
   `z₀ = homogeneousVec (Fin 2) (![10 + ε, 10])` has a global positive forward solution `z(t)` of
   both `auxiliaryVectorField W_red T` and `sys.vectorField W_red` that stays homogeneous for all
   `t ≥ 0` and converges back to `z*` as `t → +∞` rather than to a laminar pattern. -/
theorem counterexample_thm_laminar_reduced_mimo_and_homogeneous :
    let a : Fin 2 → ℝ := fun _ ↦ 3 / 10
    let b : Fin 2 → ℝ := fun _ ↦ 3 / 10
    let W_red : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ reducedBilayerMatrix (a k) (b k)
    let R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      laminarSignSmall ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ∃ (W : Fin 2 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) (sys : IOSystem (Fin 2) (Fin 2))
      (S T : (Fin 2 → ℝ) → Fin 2 → ℝ) (DT : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (u₀ : Fin 2 → ℝ),
      (∀ k, 0 < a k ∧ a k ≤ 1 / 2 ∧ 0 < b k ∧ b k ≤ 1 / 2) ∧
      (∀ k, IsConnectivityMatrix (W k)) ∧
      (∀ k, Matrix.IsEquitablePartition (bilayerPartition (L₁ := Fin 3) (L₂ := Fin 3))
        (W_red k) (W k)) ∧
      (∀ k, IsConnectivityMatrix (W_red k)) ∧
      ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ sys.f p.1 p.2) ∧ ContDiff ℝ 2 sys.h ∧
      ContDiff ℝ 2 S ∧ ContDiff ℝ 2 T ∧ Function.Injective S ∧ (∀ u, 0 ≤ S u) ∧
      (∀ u x, sys.f x u = 0 ↔ x = S u) ∧ (∀ u, T u = sys.h (S u)) ∧
      ((-1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable ∧
      (∀ u x, HasFDerivAt (fun y ↦ sys.f y u)
        (LinearMap.toContinuousLinearMap (-1 : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin) x) ∧
      (∀ u, (∀ j, 0 < T u j) ∧ ‖T u‖ ≤ 16) ∧
      (∀ u, HasFDerivAt T (LinearMap.toContinuousLinearMap (DT u).mulVecLin) u) ∧
      (∀ u, HasSignPatternS2 (DT u)) ∧ 0 ≤ u₀ ∧ T u₀ = u₀ ∧
      sys.IsHomogeneousSteadyState W_red u₀ ∧ (-1 + DT u₀).IsHurwitzStable ∧
      (1 - laminarDiag a b * DT u₀).det < 0 ∧
      ¬ ODE.IsTypeKOn (fun w ↦ R *ᵥ auxiliaryVectorField W_red T (R *ᵥ w)) Set.univ ∧
      ¬ ODE.IsTypeKOn (fun w ↦ R *ᵥ auxiliaryVectorField W_red T (R *ᵥ w)) {w | ∀ p, 0 < w p} ∧
      ¬ ODE.IsTypeKOn (fun w ↦ R *ᵥ auxiliaryVectorField W_red T (R *ᵥ w))
        {w | ∀ p, 0 < (R *ᵥ w) p} ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ z : ℝ → Fin 2 × Fin 2 → ℝ,
          z 0 = homogeneousVec (Fin 2) (u₀ + ![ε, 0]) ∧
          ‖z 0 - homogeneousVec (Fin 2) u₀‖ = ε ∧
          (∀ t ∈ Set.Ici (0 : ℝ),
            (∀ p, 0 < z t p) ∧
            (∀ j : Fin 2, z t (0, j) = z t (1, j)) ∧
            HasDerivAt z (auxiliaryVectorField W_red T (z t)) t ∧
            HasDerivAt z (sys.vectorField W_red (z t)) t) ∧
          Tendsto z atTop (𝓝 (homogeneousVec (Fin 2) u₀)) := by
  intro a b W_red R
  let W : Fin 2 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := fun _ ↦ exampleContactBilayer 3 3 14
  let T : (Fin 2 → ℝ) → Fin 2 → ℝ := mimoTransfer
  let sys : IOSystem (Fin 2) (Fin 2) := { f := fun x u ↦ -x + T u, h := fun x ↦ x }
  let u₀ : Fin 2 → ℝ := ![10, 10]
  have hpol : polarityFraction 2 1 (3 : ℝ) 14 = 3 / 10 := by rw [polarityFraction_def]; norm_num
  have hW_eq : ∀ k : Fin 2, Matrix.IsEquitablePartition
      (bilayerPartition (L₁ := Fin 3) (L₂ := Fin 3)) (W_red k) (W k) := fun k ↦ by
    simpa [W, W_red, a, b, hpol] using
      isEquitablePartition_exampleContactBilayer_three (w₁ := 3) (w₂ := 14)
        (by norm_num) (by norm_num)
  have hW_conn : ∀ k : Fin 2, IsConnectivityMatrix (W_red k) := fun k ↦ by
    have hirr : (W_red k).IsIrreducible := isIrreducible_pos_fin_two fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [W_red, reducedBilayerMatrix_def, a, b]
    rw [isConnectivityMatrix_iff]
    refine ⟨Matrix.mem_rowStochastic.mpr ⟨hirr.1, ?_⟩, ?_, hirr.1, hirr.2⟩
    · ext i; fin_cases i <;>
        norm_num [W_red, reducedBilayerMatrix_def, a, b, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [W_red, reducedBilayerMatrix_def, a, b]
  have hW_row : ∀ k : Fin 2, W_red k *ᵥ 1 = 1 := fun k ↦
    (Matrix.mem_rowStochastic.mp (isConnectivityMatrix_iff.mp (hW_conn k)).1).2
  have hT_cd : ContDiff ℝ 2 T := by
    rw [contDiff_pi]; intro i
    have h0 : ContDiff ℝ 2 (fun u : Fin 2 → ℝ ↦ Real.arctan (u 0 - 10)) :=
      (Real.contDiff_arctan (n := 2)).comp ((contDiff_coord 0).sub contDiff_const)
    have h1 : ContDiff ℝ 2 (fun u : Fin 2 → ℝ ↦ Real.arctan (u 1 - 10)) :=
      (Real.contDiff_arctan (n := 2)).comp ((contDiff_coord 1).sub contDiff_const)
    fin_cases i
    · exact (contDiff_const.sub (contDiff_const.mul h0)).sub h1
    · exact (contDiff_const.sub h0).sub (contDiff_const.mul h1)
  have hf_cd : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ sys.f p.1 p.2) :=
    contDiff_fst.neg.add (hT_cd.comp contDiff_snd)
  have hT_inj : Function.Injective T := fun u v h ↦ by
    have h0 := congr_fun h 0; have h1 := congr_fun h 1
    simp only [T, mimoTransfer, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext j; fin_cases j
    · dsimp; have ha : Real.arctan (u 0 - 10) = Real.arctan (v 0 - 10) := by linarith
      linarith [Real.arctan_strictMono.injective ha]
    · dsimp; have ha : Real.arctan (u 1 - 10) = Real.arctan (v 1 - 10) := by linarith
      linarith [Real.arctan_strictMono.injective ha]
  have hA_hurw : ((-1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff]
    norm_num [Matrix.trace_fin_two, Matrix.det_fin_two]
  have hf_deriv : ∀ u (x : Fin 2 → ℝ), HasFDerivAt (fun y ↦ sys.f y u)
      (LinearMap.toContinuousLinearMap (-1 : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin) x := fun u x ↦ by
    refine ((hasFDerivAt_id x).neg.add_const (T u)).congr_fderiv ?_
    ext v j; simp
  have hT_bnd : ∀ u, (∀ j, 0 < T u j) ∧ ‖T u‖ ≤ 16 := fun u ↦ by
    have h0a := neg_two_lt_arctan (u 0 - 10); have h0b := arctan_lt_two (u 0 - 10)
    have h1a := neg_two_lt_arctan (u 1 - 10); have h1b := arctan_lt_two (u 1 - 10)
    refine ⟨fun j ↦ by fin_cases j <;> simp [T, mimoTransfer] <;> linarith, ?_⟩
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j; fin_cases j <;> simp [T, mimoTransfer, abs_le] <;> constructor <;> linarith
  have hT_s2 : ∀ u, HasSignPatternS2 (mimoTransferJac u) := fun u ↦ by
    rw [hasSignPatternS2_iff]
    have hirr : (-mimoTransferJac u).IsIrreducible := isIrreducible_pos_fin_two fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp only [Matrix.neg_apply, mimoTransferJac,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        neg_div, neg_neg] <;> positivity
    exact ⟨fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp only [mimoTransferJac, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity), hirr.1, hirr.2⟩
  let F_R : (Fin 2 × Fin 2 → ℝ) → Fin 2 × Fin 2 → ℝ :=
    fun w ↦ R *ᵥ auxiliaryVectorField W_red T (R *ᵥ w)
  have hnot_pos : ¬ ODE.IsTypeKOn F_R {w | ∀ p, 0 < w p} := fun hK ↦ by
    let w₁ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 10
    let w₂ : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 1) then 11 else 10
    have hw₁ : w₁ ∈ {w | ∀ p, 0 < w p} := fun _ ↦ by norm_num [w₁]
    have hw₂ : w₂ ∈ {w | ∀ p, 0 < w p} := fun p ↦ by dsimp [w₂]; split_ifs <;> norm_num
    have hw_le : w₁ ≤ w₂ := fun p ↦ by dsimp [w₁, w₂]; split_ifs <;> norm_num
    have hcomp := (ODE.isTypeKOn_iff.mp hK) hw₁ hw₂ hw_le (0, 0) rfl
    have hdiff : F_R w₂ (0, 0) - F_R w₁ (0, 0) =
        -(3 / 10 : ℝ) * (Real.arctan (-20) - Real.arctan (-21)) := by
      simp only [F_R, R, auxiliaryVectorField_apply, auxiliaryMap_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
        laminarSignSmall_apply, Matrix.one_apply, W_red, reducedBilayerMatrix_def, a, b, T,
        mimoTransfer, w₁, w₂]
      norm_num; ring
    linarith [Real.arctan_strictMono (show (-21 : ℝ) < -20 by norm_num)]
  have hnot_Rpos : ¬ ODE.IsTypeKOn F_R {w | ∀ p, 0 < (R *ᵥ w) p} := fun hK ↦ by
    let z₁ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 10
    let z₂ : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 1) then 9 else 10
    have hRR : ∀ x : Fin 2 × Fin 2 → ℝ, R *ᵥ (R *ᵥ x) = x := fun x ↦ by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        simp [R, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          laminarSignSmall_apply]
    have hcomp := (ODE.isTypeKOn_iff.mp hK)
      (show R *ᵥ z₁ ∈ {w | ∀ p, 0 < (R *ᵥ w) p} from fun _ ↦ by rw [hRR]; norm_num [z₁])
      (show R *ᵥ z₂ ∈ {w | ∀ p, 0 < (R *ᵥ w) p} from fun p ↦ by
        rw [hRR]; dsimp [z₂]; split_ifs <;> norm_num)
      (fun ⟨i, j⟩ ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [z₁, z₂, R, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
            laminarSignSmall_apply]; norm_num)
      (0, 0) (by simp [z₁, z₂, R, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, laminarSignSmall_apply])
    have hdiff : F_R (R *ᵥ z₂) (0, 0) - F_R (R *ᵥ z₁) (0, 0) =
        -(3 / 10 : ℝ) * (Real.arctan 0 - Real.arctan (-1)) := by
      simp only [F_R, hRR z₁, hRR z₂, R, auxiliaryVectorField_apply, auxiliaryMap_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.kroneckerMap_apply, laminarSignSmall_apply, Matrix.one_apply, W_red,
        reducedBilayerMatrix_def, a, b, T, mimoTransfer, z₁, z₂]
      norm_num; ring
    linarith [Real.arctan_strictMono (show (-1 : ℝ) < 0 by norm_num)]
  refine ⟨W, sys, T, T, mimoTransferJac, u₀, fun _ ↦ by dsimp [a, b]; norm_num,
    fun _ ↦ isConnectivityMatrix_exampleContactBilayer_three (by norm_num) (by norm_num),
    hW_eq, hW_conn, hf_cd, contDiff_id, hT_cd, hT_cd, hT_inj,
    fun u j ↦ ((hT_bnd u).1 j).le,
    (fun u x ↦ by simp [sys, neg_add_eq_zero]),
    fun _ ↦ rfl, hA_hurw, hf_deriv, hT_bnd,
    hasFDerivAt_mimoTransfer, hT_s2,
    fun j ↦ by fin_cases j <;> norm_num [u₀],
    by ext j; fin_cases j <;> norm_num [T, mimoTransfer, u₀],
    (sys.isHomogeneousSteadyState_iff_f_eq_zero hW_row u₀).mpr
      (by ext j; fin_cases j <;> norm_num [sys, T, mimoTransfer, u₀]),
    by rw [Matrix.isHurwitzStable_fin_two_iff]
       norm_num [mimoTransferJac, u₀, Matrix.trace_fin_two, Matrix.det_fin_two],
    by norm_num [laminarDiag_apply, a, b, mimoTransferJac, u₀, Matrix.det_fin_two,
         Matrix.mul_apply, Fin.sum_univ_two],
    fun hK ↦ hnot_pos (hK.mono (Set.subset_univ _)), hnot_pos, hnot_Rpos, ?_⟩
  intro ε hε
  obtain ⟨v, hv0, hv_sol, hv_ge, hv_tendsto⟩ :=
    exists_mimoDiag_global_tendsto_zero ![ε, 0] (fun j ↦ by fin_cases j <;> simp; linarith)
  let z : ℝ → Fin 2 × Fin 2 → ℝ := fun t ↦ homogeneousVec (Fin 2) (u₀ + v t)
  have hnorm0 : ‖z 0 - homogeneousVec (Fin 2) u₀‖ = ε := by
    have hdiff : z 0 - homogeneousVec (Fin 2) u₀ = homogeneousVec (Fin 2) ![ε, 0] := by
      ext ⟨i, j⟩; fin_cases j <;> simp [z, hv0, u₀]
    rw [hdiff]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg hε.le]; intro ⟨i, j⟩
      fin_cases j <;> simp [Real.norm_eq_abs, abs_of_pos hε, hε.le]
    · simpa [Real.norm_eq_abs, abs_of_pos hε] using
        norm_le_pi_norm (homogeneousVec (Fin 2) ![ε, 0]) (0, 0)
  have hdiag_vec : ∀ w : Fin 2 → ℝ,
      auxiliaryVectorField W_red T (homogeneousVec (Fin 2) (u₀ + w)) =
        homogeneousVec (Fin 2) (mimoDiagField w) := fun w ↦ by
    rw [auxiliaryVectorField_def, auxiliaryMap_homogeneousVec hW_row]
    ext ⟨i, j⟩
    fin_cases j <;>
      simp [Pi.add_apply, homogeneousVec_apply, u₀, T, mimoTransfer, mimoDiagField,
        Matrix.vecHead, Matrix.vecTail] <;> ring_nf
  have hsys_eq_aux : ∀ w : Fin 2 → ℝ,
      sys.vectorField W_red (homogeneousVec (Fin 2) w) =
        auxiliaryVectorField W_red T (homogeneousVec (Fin 2) w) := fun w ↦ by
    rw [sys.vectorField_homogeneousVec hW_row, auxiliaryVectorField_def,
      auxiliaryMap_homogeneousVec hW_row]
    ext ⟨i, j⟩; simp [sys]
  let liftHom : (Fin 2 → ℝ) →L[ℝ] Fin 2 × Fin 2 → ℝ :=
    ContinuousLinearMap.pi fun p : Fin 2 × Fin 2 ↦ ContinuousLinearMap.proj p.2
  refine ⟨z, by simp [z, hv0], hnorm0, fun t ht ↦ ?_,
    tendsto_pi_nhds.mpr fun ⟨i, j⟩ ↦ by
      simpa [z] using tendsto_const_nhds.add ((tendsto_pi_nhds.mp hv_tendsto) j)⟩
  have hd_hom : HasDerivAt z (homogeneousVec (Fin 2) (mimoDiagField (v t))) t := by
    refine ((liftHom.hasFDerivAt.comp_hasDerivAt t (hv_sol t ht)).const_add
      (homogeneousVec (Fin 2) u₀)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      |>.congr_deriv ?_
    · ext ⟨i, j⟩; simp [z, liftHom, homogeneousVec_apply, add_comm]
    · ext ⟨i, j⟩; simp [liftHom, homogeneousVec_apply]
  refine ⟨fun ⟨i, j⟩ ↦ ?_, fun _ ↦ by simp only [z, homogeneousVec_apply],
    by rwa [hdiag_vec (v t)], by rwa [hsys_eq_aux (u₀ + v t), hdiag_vec (v t)]⟩
  fin_cases j
  · have hge := hv_ge t ht 0
    simp only [z, homogeneousVec_apply, Pi.add_apply, u₀]; norm_num; linarith
  · have hge := hv_ge t ht 1
    simp only [z, homogeneousVec_apply, Pi.add_apply, u₀]; norm_num; linarith

private noncomputable def sisoArctanTransfer (u : Fin 1 → ℝ) : Fin 1 → ℝ :=
  ![25 - 10 * Real.arctan (u 0 - 25)]

private noncomputable def sisoArctanJac (u : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![-10 / (1 + (u 0 - 25) ^ 2)]]

private noncomputable def sisoArctanSystem : IOSystem (Fin 1) (Fin 1) where
  f x u := -x + sisoArctanTransfer u
  h x := x

private lemma sisoArctanSystem_props :
    ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ sisoArctanSystem.f p.1 p.2) ∧
    ContDiff ℝ 2 sisoArctanSystem.h ∧
    ContDiff ℝ 2 sisoArctanTransfer ∧
    Function.Injective sisoArctanTransfer ∧
    (∀ u, (∀ j, 0 < sisoArctanTransfer u j) ∧ ‖sisoArctanTransfer u‖ ≤ 45) ∧
    (∀ u x, sisoArctanSystem.f x u = 0 ↔ x = sisoArctanTransfer u) ∧
    ((-1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitzStable ∧
    (∀ u x, HasFDerivAt (fun y ↦ sisoArctanSystem.f y u)
      (LinearMap.toContinuousLinearMap (-1 : Matrix (Fin 1) (Fin 1) ℝ).mulVecLin) x) ∧
    (∀ u, HasFDerivAt sisoArctanTransfer
      (LinearMap.toContinuousLinearMap (sisoArctanJac u).mulVecLin) u) ∧
    (∀ u, HasSignPatternS2 (sisoArctanJac u)) ∧
    (-1 + sisoArctanJac ![25]).IsHurwitzStable := by
  have hT_cd : ContDiff ℝ 2 sisoArctanTransfer := by
    rw [contDiff_pi]; intro i; fin_cases i
    exact contDiff_const.sub (contDiff_const.mul
      ((Real.contDiff_arctan (n := 2)).comp ((contDiff_coord 0).sub contDiff_const)))
  have hT_inj : Function.Injective sisoArctanTransfer := fun u v h ↦ by
    have h0 := congr_fun h 0
    simp only [sisoArctanTransfer, Matrix.cons_val_zero] at h0
    ext j; fin_cases j; dsimp
    linarith [Real.arctan_strictMono.injective (by linarith :
      Real.arctan (u 0 - 25) = Real.arctan (v 0 - 25))]
  have hT_bnd : ∀ u, (∀ j, 0 < sisoArctanTransfer u j) ∧ ‖sisoArctanTransfer u‖ ≤ 45 := fun u ↦ by
    have hpos : ∀ t : ℝ, 0 < 25 - 10 * Real.arctan (t - 25) := fun t ↦ by
      linarith [arctan_lt_two (t - 25)]
    have hle : ∀ t : ℝ, 25 - 10 * Real.arctan (t - 25) ≤ 45 := fun t ↦ by
      linarith [neg_two_lt_arctan (t - 25)]
    exact ⟨fun j ↦ by fin_cases j; exact hpos (u 0),
      (pi_fin_one_nonneg_norm_le (by norm_num) hpos hle u).2⟩
  have hT_deriv : ∀ u, HasFDerivAt sisoArctanTransfer
      (LinearMap.toContinuousLinearMap (sisoArctanJac u).mulVecLin) u := fun u ↦ by
    rw [hasFDerivAt_mulVecLin_iff]; intro i; fin_cases i
    let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    refine ((hasFDerivAt_const (25 : ℝ) u).sub
      (((Real.hasDerivAt_arctan (u 0 - 25)).comp_hasFDerivAt u
        (p0.hasFDerivAt.sub_const 25)).const_mul 10)).congr_fderiv ?_
    ext v; simp [p0, sisoArctanJac, dotProduct]; ring
  have hT_s2 : ∀ u, HasSignPatternS2 (sisoArctanJac u) := fun u ↦ by
    rw [hasSignPatternS2_iff]
    have hpos : 0 < 10 / (1 + (u 0 - 25) ^ 2) := by positivity
    refine ⟨fun i j ↦ by
        fin_cases i; fin_cases j; simpa [sisoArctanJac, neg_div] using hpos.le,
      fun i j ↦ by
        fin_cases i; fin_cases j; simpa [sisoArctanJac, neg_div] using hpos.le,
      fun i j ↦ by
        let _ := Matrix.toQuiver (-sisoArctanJac u); fin_cases i; fin_cases j
        have he : @Quiver.Hom _ (Matrix.toQuiver (-sisoArctanJac u)) 0 0 := PLift.up (by
          simpa [sisoArctanJac, neg_div] using hpos)
        exact ⟨he.toPath, by simp⟩⟩
  have hneg1 : ((-1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitzStable := by
    have : (-1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal ![-1] := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [this, Matrix.isHurwitzStable_diagonal_iff]; intro i; fin_cases i; norm_num
  have hhom : (-1 + sisoArctanJac ![25]).IsHurwitzStable := by
    have : -1 + sisoArctanJac ![25] = Matrix.diagonal ![-11] := by
      ext i j; fin_cases i; fin_cases j; norm_num [sisoArctanJac]
    rw [this, Matrix.isHurwitzStable_diagonal_iff]; intro i; fin_cases i; norm_num
  refine ⟨contDiff_fst.neg.add (hT_cd.comp contDiff_snd), contDiff_id, hT_cd, hT_inj, hT_bnd,
    fun u x ↦ by simp [sisoArctanSystem, neg_add_eq_zero],
    hneg1, fun u x ↦ ((hasFDerivAt_id x).neg.add_const (sisoArctanTransfer u)).congr_fderiv
      (by ext v j; simp),
    hT_deriv, hT_s2, hhom⟩

private lemma not_isTypeKOn_bilayer_of_inl01_pos
    (W : Fin 1 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ)
    (h01 : 0 < W 0 (Sum.inl 0) (Sum.inl 1)) :
    let R : Matrix ((Fin 3 ⊕ Fin 3) × Fin 1) ((Fin 3 ⊕ Fin 3) × Fin 1) ℝ :=
      bilayerSignDiag (Fin 3) (Fin 3) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let F_R : ((Fin 3 ⊕ Fin 3) × Fin 1 → ℝ) → (Fin 3 ⊕ Fin 3) × Fin 1 → ℝ :=
      fun w ↦ R *ᵥ auxiliaryVectorField W sisoArctanTransfer (R *ᵥ w)
    ¬ ODE.IsTypeKOn F_R Set.univ ∧
      ¬ ODE.IsTypeKOn F_R {w | ∀ p, 0 < w p} ∧
      ¬ ODE.IsTypeKOn F_R {w | ∀ p, 0 < (R *ᵥ w) p} := by
  intro R F_R
  have hRR : ∀ x : (Fin 3 ⊕ Fin 3) × Fin 1 → ℝ, R *ᵥ (R *ᵥ x) = x := fun x ↦ by
    ext ⟨u, j⟩; rcases u with u | u <;> fin_cases u <;> fin_cases j <;>
      simp [R, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, bilayerSignDiag_apply]
  have hR_inl : ∀ (u : Fin 3) (j : Fin 1) (x : (Fin 3 ⊕ Fin 3) × Fin 1 → ℝ),
      (R *ᵥ x) (Sum.inl u, j) = x (Sum.inl u, j) := fun u j x ↦ by
    fin_cases j
    simp [R, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, bilayerSignDiag_apply]
  have hR_inr : ∀ (u : Fin 3) (j : Fin 1) (x : (Fin 3 ⊕ Fin 3) × Fin 1 → ℝ),
      (R *ᵥ x) (Sum.inr u, j) = -x (Sum.inr u, j) := fun u j x ↦ by
    fin_cases j
    simp [R, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, bilayerSignDiag_apply]
  have hstep : ∀ (x y : (Fin 3 ⊕ Fin 3) × Fin 1 → ℝ),
      (∀ p, p ≠ (Sum.inl 1, 0) → x p = y p) →
      x (Sum.inl 1, 0) = 25 → y (Sum.inl 1, 0) = 26 →
      F_R (R *ᵥ y) (Sum.inl 0, 0) - F_R (R *ᵥ x) (Sum.inl 0, 0) < 0 := fun x y hxy hx1 hy1 ↦ by
    have hdiff : F_R (R *ᵥ y) (Sum.inl 0, 0) - F_R (R *ᵥ x) (Sum.inl 0, 0) =
        -10 * W 0 (Sum.inl 0) (Sum.inl 1) * Real.arctan 1 := by
      simp only [F_R, hRR, hR_inl, auxiliaryVectorField_apply, auxiliaryMap_apply]
      rw [hxy (Sum.inl 0, 0) (by decide)]
      have hsub :
          (∑ u : Fin 3 ⊕ Fin 3, W 0 (Sum.inl 0) u * sisoArctanTransfer (fun k ↦ y (u, k)) 0) -
          (∑ u : Fin 3 ⊕ Fin 3, W 0 (Sum.inl 0) u * sisoArctanTransfer (fun k ↦ x (u, k)) 0) =
          W 0 (Sum.inl 0) (Sum.inl 1) *
            (sisoArctanTransfer (fun k ↦ y (Sum.inl 1, k)) 0 -
             sisoArctanTransfer (fun k ↦ x (Sum.inl 1, k)) 0) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (Sum.inl 1)]
        · ring
        · intro u _ hu
          have heq : (fun k : Fin 1 ↦ y (u, k)) = (fun k : Fin 1 ↦ x (u, k)) := by
            ext k; fin_cases k; exact (hxy (u, 0) (fun h ↦ hu (congr_arg Prod.fst h))).symm
          rw [heq, sub_self]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hlin : -(y (Sum.inl 0, 0)) + (∑ u, W 0 (Sum.inl 0) u *
          sisoArctanTransfer (fun k ↦ y (u, k)) 0) -
          (-(y (Sum.inl 0, 0)) + ∑ u, W 0 (Sum.inl 0) u *
            sisoArctanTransfer (fun k ↦ x (u, k)) 0) =
          (∑ u, W 0 (Sum.inl 0) u * sisoArctanTransfer (fun k ↦ y (u, k)) 0) -
          (∑ u, W 0 (Sum.inl 0) u * sisoArctanTransfer (fun k ↦ x (u, k)) 0) := by ring
      rw [hlin, hsub]
      simp only [sisoArctanTransfer, Matrix.cons_val_zero, hx1, hy1]
      have h25 : (25 : ℝ) - 25 = 0 := by norm_num
      have h26 : (26 : ℝ) - 25 = 1 := by norm_num
      rw [h25, h26, Real.arctan_zero]; ring
    rw [hdiff]
    have ha : 0 < Real.arctan 1 := by simpa using Real.arctan_strictMono zero_lt_one
    nlinarith
  have hnot_pos : ¬ ODE.IsTypeKOn F_R {w | ∀ p, 0 < w p} := fun hK ↦ by
    let a : (Fin 3 ⊕ Fin 3) × Fin 1 → ℝ := fun _ ↦ 25
    let b : (Fin 3 ⊕ Fin 3) × Fin 1 → ℝ := fun p ↦ if p = (Sum.inl 1, 0) then 26 else 25
    have hcomp : F_R a (Sum.inl 0, 0) ≤ F_R b (Sum.inl 0, 0) :=
      (ODE.isTypeKOn_iff.mp hK) (fun _ ↦ by norm_num [a])
        (fun p ↦ by dsimp [b]; split_ifs <;> norm_num)
        (fun p ↦ by dsimp [a, b]; split_ifs <;> norm_num) (Sum.inl 0, 0) rfl
    have hlt := hstep (R *ᵥ a) (R *ᵥ b)
      (fun ⟨u, j⟩ hp ↦ by
        rcases u with u | u
        · rw [hR_inl, hR_inl]; fin_cases j; dsimp [a, b]
          split_ifs with heq
          · exact False.elim (hp (by simpa using heq))
          · rfl
        · rw [hR_inr, hR_inr]; simp [a, b])
      (by rw [hR_inl]) (by rw [hR_inl]; simp [b])
    rw [hRR, hRR] at hlt
    linarith
  have hnot_Rpos : ¬ ODE.IsTypeKOn F_R {w | ∀ p, 0 < (R *ᵥ w) p} := fun hK ↦ by
    let z₁ : (Fin 3 ⊕ Fin 3) × Fin 1 → ℝ := fun _ ↦ 25
    let z₂ : (Fin 3 ⊕ Fin 3) × Fin 1 → ℝ := fun p ↦ if p = (Sum.inl 1, 0) then 26 else 25
    have hcomp : F_R (R *ᵥ z₁) (Sum.inl 0, 0) ≤ F_R (R *ᵥ z₂) (Sum.inl 0, 0) :=
      (ODE.isTypeKOn_iff.mp hK) (fun _ ↦ by rw [hRR]; norm_num [z₁])
        (fun p ↦ by rw [hRR]; dsimp [z₂]; split_ifs <;> norm_num)
        (fun ⟨u, j⟩ ↦ by
          rcases u with u | u
          · rw [hR_inl, hR_inl]; fin_cases j; dsimp [z₁, z₂]; split_ifs <;> norm_num
          · rw [hR_inr, hR_inr]; simp [z₁, z₂])
        (Sum.inl 0, 0) (by rw [hR_inl, hR_inl]; simp [z₁, z₂])
    have hlt := hstep z₁ z₂ (fun p hp ↦ by simp [z₁, z₂, hp]) rfl (by simp [z₂])
    linarith
  exact ⟨fun hK ↦ hnot_pos (hK.mono (Set.subset_univ _)), hnot_pos, hnot_Rpos⟩

private lemma sisoArctan_bilayer_counterexample
    (W : Fin 1 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ)
    (hW_row : ∀ j : Fin 1, W j *ᵥ 1 = 1) (h01 : 0 < W 0 (Sum.inl 0) (Sum.inl 1)) :
    let R : Matrix ((Fin 3 ⊕ Fin 3) × Fin 1) ((Fin 3 ⊕ Fin 3) × Fin 1) ℝ :=
      bilayerSignDiag (Fin 3) (Fin 3) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)
    ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ sisoArctanSystem.f p.1 p.2) ∧
    ContDiff ℝ 2 sisoArctanSystem.h ∧
    ContDiff ℝ 2 sisoArctanTransfer ∧
    ContDiff ℝ 2 sisoArctanTransfer ∧
    Function.Injective sisoArctanTransfer ∧
    (∀ u, 0 ≤ sisoArctanTransfer u) ∧
    (∀ u x, sisoArctanSystem.f x u = 0 ↔ x = sisoArctanTransfer u) ∧
    (∀ u, sisoArctanTransfer u = sisoArctanSystem.h (sisoArctanTransfer u)) ∧
    ((-1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitzStable ∧
    (∀ u x, HasFDerivAt (fun y ↦ sisoArctanSystem.f y u)
      (LinearMap.toContinuousLinearMap (-1 : Matrix (Fin 1) (Fin 1) ℝ).mulVecLin) x) ∧
    (∀ u, (∀ j, 0 < sisoArctanTransfer u j) ∧ ‖sisoArctanTransfer u‖ ≤ 45) ∧
    (∀ u, HasFDerivAt sisoArctanTransfer
      (LinearMap.toContinuousLinearMap (sisoArctanJac u).mulVecLin) u) ∧
    (∀ u, HasSignPatternS2 (sisoArctanJac u)) ∧
    0 ≤ (![25] : Fin 1 → ℝ) ∧ sisoArctanTransfer ![25] = ![25] ∧
    sisoArctanSystem.IsHomogeneousSteadyState W ![25] ∧
    (-1 + sisoArctanJac ![25]).IsHurwitzStable ∧
    ¬ ODE.IsTypeKOn (fun w ↦ R *ᵥ auxiliaryVectorField W sisoArctanTransfer (R *ᵥ w)) Set.univ ∧
    ¬ ODE.IsTypeKOn (fun w ↦ R *ᵥ auxiliaryVectorField W sisoArctanTransfer (R *ᵥ w))
      {w | ∀ p, 0 < w p} ∧
    ¬ ODE.IsTypeKOn (fun w ↦ R *ᵥ auxiliaryVectorField W sisoArctanTransfer (R *ᵥ w))
      {w | ∀ p, 0 < (R *ᵥ w) p} := by
  obtain ⟨hf_cd, hh_cd, hT_cd, hT_inj, hT_bnd, hf_iff, hA_hurw, hf_deriv, hT_deriv, hT_s2,
    hhom⟩ := sisoArctanSystem_props
  obtain ⟨hnu, hnp, hnr⟩ := not_isTypeKOn_bilayer_of_inl01_pos W h01
  have hfix : sisoArctanTransfer ![25] = ![25] := by
    ext j; fin_cases j; simp [sisoArctanTransfer]
  exact ⟨hf_cd, hh_cd, hT_cd, hT_cd, hT_inj, fun u j ↦ ((hT_bnd u).1 j).le, hf_iff, fun _ ↦ rfl,
    hA_hurw, hf_deriv, hT_bnd, hT_deriv, hT_s2, fun j ↦ by fin_cases j; norm_num, hfix,
    (sisoArctanSystem.isHomogeneousSteadyState_iff_f_eq_zero hW_row ![25]).mpr
      ((hf_iff ![25] ![25]).mpr hfix.symm), hhom, hnu, hnp, hnr⟩

/-- **Sharpness counterexample for large-scale non-bipartite bilayer monotonicity (`w₁ > 0`)**:
on the `m = 3` periodic triangle contact bilayer (`Fin 3 ⊕ Fin 3`), which is connected, symmetric,
row-stochastic, equitable for `bilayerPartition`, and non-bipartite (having an intralayer
3-cycle), for EVERY `w₁ > 0` and `w₂ > 0` (including `0 < w₁ ≪ w₂`), a full `C^2` Hurwitz-stable
SISO `IOSystem` with injective `S`, bounded positive `S₂` transfer `T`, and unique HSS `u₀ ≥ 0`
has its `bilayerSignDiag`-transformed large-scale auxiliary vector field failing `ODE.IsTypeKOn` on
`Set.univ`, on `{w | ∀ p, 0 < w p}`, and on `{w | ∀ p, 0 < (R *ᵥ w) p}`. -/
theorem counterexample_lemma_large_scale_mono_pos_w1 :
    ∀ w₁ w₂ : ℝ, 0 < w₁ → 0 < w₂ →
      let W : Fin 1 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
        fun _ ↦ exampleContactBilayer 3 w₁ w₂
      let R : Matrix ((Fin 3 ⊕ Fin 3) × Fin 1) ((Fin 3 ⊕ Fin 3) × Fin 1) ℝ :=
        bilayerSignDiag (Fin 3) (Fin 3) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ∃ (sys : IOSystem (Fin 1) (Fin 1)) (S T : (Fin 1 → ℝ) → Fin 1 → ℝ)
        (DT : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ) (u₀ : Fin 1 → ℝ),
        IsConnectivityMatrix (W 0) ∧
        (0 < W 0 (Sum.inl 0) (Sum.inl 1) ∧ 0 < W 0 (Sum.inl 1) (Sum.inl 2) ∧
          0 < W 0 (Sum.inl 2) (Sum.inl 0)) ∧
        Matrix.IsEquitablePartition (bilayerPartition (L₁ := Fin 3) (L₂ := Fin 3))
          (reducedBilayerMatrix (polarityFraction 2 1 w₁ w₂) (polarityFraction 2 1 w₁ w₂))
          (W 0) ∧
        ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ sys.f p.1 p.2) ∧
        ContDiff ℝ 2 sys.h ∧
        ContDiff ℝ 2 S ∧
        ContDiff ℝ 2 T ∧
        Function.Injective S ∧
        (∀ u, 0 ≤ S u) ∧
        (∀ u x, sys.f x u = 0 ↔ x = S u) ∧
        (∀ u, T u = sys.h (S u)) ∧
        ((-1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitzStable ∧
        (∀ u x, HasFDerivAt (fun y ↦ sys.f y u)
          (LinearMap.toContinuousLinearMap (-1 : Matrix (Fin 1) (Fin 1) ℝ).mulVecLin) x) ∧
        (∀ u, (∀ j, 0 < T u j) ∧ ‖T u‖ ≤ 45) ∧
        (∀ u, HasFDerivAt T (LinearMap.toContinuousLinearMap (DT u).mulVecLin) u) ∧
        (∀ u, HasSignPatternS2 (DT u)) ∧
        0 ≤ u₀ ∧ T u₀ = u₀ ∧ sys.IsHomogeneousSteadyState W u₀ ∧
        (-1 + DT u₀).IsHurwitzStable ∧
        ¬ ODE.IsTypeKOn (fun w ↦ R *ᵥ auxiliaryVectorField W T (R *ᵥ w)) Set.univ ∧
        ¬ ODE.IsTypeKOn (fun w ↦ R *ᵥ auxiliaryVectorField W T (R *ᵥ w)) {w | ∀ p, 0 < w p} ∧
        ¬ ODE.IsTypeKOn (fun w ↦ R *ᵥ auxiliaryVectorField W T (R *ᵥ w))
          {w | ∀ p, 0 < (R *ᵥ w) p} := by
  intro w₁ w₂ hw₁ hw₂ W R
  have hw1_pos : 0 < w₁ / (2 * w₁ + w₂) := div_pos hw₁ (by linarith)
  have h01 : 0 < W 0 (Sum.inl 0) (Sum.inl 1) := by
    simp [W, exampleContactBilayer_def, cycleBlock_apply, hw1_pos]
  have hW_row : ∀ j : Fin 1, W j *ᵥ 1 = 1 := fun _ ↦
    (Matrix.mem_rowStochastic.mp (exampleContactBilayer_mem_rowStochastic le_rfl hw₁ hw₂)).2
  have hc := sisoArctan_bilayer_counterexample W hW_row h01
  exact ⟨sisoArctanSystem, sisoArctanTransfer, sisoArctanTransfer, sisoArctanJac, ![25],
    isConnectivityMatrix_exampleContactBilayer_three hw₁ hw₂,
    ⟨h01, by simp [W, exampleContactBilayer_def, cycleBlock_apply, hw1_pos],
     by simp [W, exampleContactBilayer_def, cycleBlock_apply, hw1_pos]⟩,
    isEquitablePartition_exampleContactBilayer_three hw₁ hw₂,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma isEquitablePartition_staggeredContactBilayer_three {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    Matrix.IsEquitablePartition (bilayerPartition (L₁ := Fin 3) (L₂ := Fin 3))
      (reducedBilayerMatrix (polarityFraction 2 2 w₁ w₂) (polarityFraction 2 2 w₁ w₂))
      (staggeredContactBilayer 3 w₁ w₂) := by
  have hs : 0 < 2 * w₁ + 2 * w₂ := by linarith
  have ha_eq : polarityFraction 2 2 w₁ w₂ = 2 * (w₁ / (2 * w₁ + 2 * w₂)) := by
    rw [polarityFraction_def]; push_cast; ring
  have h1_sub : 1 - polarityFraction 2 2 w₁ w₂ = 2 * (w₂ / (2 * w₁ + 2 * w₂)) := by
    rw [polarityFraction_def]; push_cast; field_simp [hs.ne']; ring
  have hfilt0 : (Finset.univ.filter fun j : Fin 3 ⊕ Fin 3 ↦ bilayerPartition j = 0) =
      Finset.univ.image Sum.inl := by ext (x | y) <;> simp
  have hfilt1 : (Finset.univ.filter fun j : Fin 3 ⊕ Fin 3 ↦ bilayerPartition j = 1) =
      Finset.univ.image Sum.inr := by ext (x | y) <;> simp
  rw [Matrix.isEquitablePartition_iff]; intro u c
  rcases u with i | i <;> fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [hfilt0, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
    fin_cases i <;> simp [Fin.sum_univ_three, staggeredContactBilayer_def, ha_eq] <;> ring
  · rw [hfilt1, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    fin_cases i <;> simp [Fin.sum_univ_three, staggeredContactBilayer_def, h1_sub] <;> ring
  · rw [hfilt0, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
    fin_cases i <;> simp [Fin.sum_univ_three, staggeredContactBilayer_def, h1_sub] <;> ring
  · rw [hfilt1, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    fin_cases i <;> simp [Fin.sum_univ_three, staggeredContactBilayer_def, ha_eq] <;> ring

/-- **Sharpness counterexample for Theorem 3.2 under spectral dominance (`w₁ > 0`)**: on the
non-bipartite staggered contact bilayer `staggeredContactBilayer 3 w₁ w₂` for EVERY `0 < w₁` and
`4 * w₁ ≤ w₂`, the laminar quotient eigenvalue attains `IsLeast (spectrum ℝ (W 0))` and the full
`C^2` Hurwitz-stable SISO `IOSystem` satisfies `(1 - Λ₂ * DT u₀).det < 0` and Hurwitz `-1 + DT u₀`,
yet its `bilayerSignDiag`-transformed large-scale auxiliary vector field still fails
`ODE.IsTypeKOn` on `Set.univ`, on `{w | ∀ p, 0 < w p}`, and on `{w | ∀ p, 0 < (R *ᵥ w) p}`. -/
theorem counterexample_thm_global_convergence_staggered_pos_w1 :
    ∀ w₁ w₂ : ℝ, 0 < w₁ → 4 * w₁ ≤ w₂ →
      let W : Fin 1 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
        fun _ ↦ staggeredContactBilayer 3 w₁ w₂
      let a : Fin 1 → ℝ := fun _ ↦ polarityFraction 2 2 w₁ w₂
      let R : Matrix ((Fin 3 ⊕ Fin 3) × Fin 1) ((Fin 3 ⊕ Fin 3) × Fin 1) ℝ :=
        bilayerSignDiag (Fin 3) (Fin 3) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ∃ (sys : IOSystem (Fin 1) (Fin 1)) (S T : (Fin 1 → ℝ) → Fin 1 → ℝ)
        (DT : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ) (u₀ : Fin 1 → ℝ),
        IsConnectivityMatrix (W 0) ∧
        ¬ (matrixSupportGraph (W 0)).IsBipartite ∧
        Matrix.IsEquitablePartition (bilayerPartition (L₁ := Fin 3) (L₂ := Fin 3))
          (reducedBilayerMatrix (a 0) (a 0)) (W 0) ∧
        IsLeast (spectrum ℝ (W 0)) (laminarEigenvalue (a 0) (a 0)) ∧
        ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ sys.f p.1 p.2) ∧
        ContDiff ℝ 2 sys.h ∧
        ContDiff ℝ 2 S ∧
        ContDiff ℝ 2 T ∧
        Function.Injective S ∧
        (∀ u, 0 ≤ S u) ∧
        (∀ u x, sys.f x u = 0 ↔ x = S u) ∧
        (∀ u, T u = sys.h (S u)) ∧
        ((-1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitzStable ∧
        (∀ u x, HasFDerivAt (fun y ↦ sys.f y u)
          (LinearMap.toContinuousLinearMap (-1 : Matrix (Fin 1) (Fin 1) ℝ).mulVecLin) x) ∧
        (∀ u, (∀ j, 0 < T u j) ∧ ‖T u‖ ≤ 45) ∧
        (∀ u, HasFDerivAt T (LinearMap.toContinuousLinearMap (DT u).mulVecLin) u) ∧
        (∀ u, HasSignPatternS2 (DT u)) ∧
        0 ≤ u₀ ∧ T u₀ = u₀ ∧ sys.IsHomogeneousSteadyState W u₀ ∧
        (-1 + DT u₀).IsHurwitzStable ∧
        (1 - laminarDiag a a * DT u₀).det < 0 ∧
        ¬ ODE.IsTypeKOn (fun w ↦ R *ᵥ auxiliaryVectorField W T (R *ᵥ w)) Set.univ ∧
        ¬ ODE.IsTypeKOn (fun w ↦ R *ᵥ auxiliaryVectorField W T (R *ᵥ w)) {w | ∀ p, 0 < w p} ∧
        ¬ ODE.IsTypeKOn (fun w ↦ R *ᵥ auxiliaryVectorField W T (R *ᵥ w))
          {w | ∀ p, 0 < (R *ᵥ w) p} := by
  intro w₁ w₂ hw₁ hw₂ W a R
  have hw₂_pos : 0 < w₂ := by linarith
  have h01 : 0 < W 0 (Sum.inl 0) (Sum.inl 1) := by
    simp only [W, staggeredContactBilayer_def]; norm_num; exact div_pos hw₁ (by linarith)
  have hConn := isConnectivityMatrix_staggeredContactBilayer (m := 3) le_rfl hw₁ hw₂_pos
  have hW_row : ∀ j : Fin 1, W j *ᵥ 1 = 1 := fun _ ↦
    (Matrix.mem_rowStochastic.mp (isConnectivityMatrix_iff.mp hConn).1).2
  have hlam : laminarEigenvalue (a 0) (a 0) = (w₁ - w₂) / (w₁ + w₂) := by
    rw [laminarEigenvalue_def]; dsimp [a]; rw [polarityFraction_def]; push_cast
    field_simp [show w₁ + w₂ ≠ 0 by linarith]; ring
  have hdet : (1 - laminarDiag a a * sisoArctanJac ![25]).det < 0 := by
    rw [Matrix.det_fin_one, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Fin.sum_univ_one, laminarDiag_def, Matrix.diagonal_apply_eq]
    simp only [hlam, sisoArctanJac, Matrix.of_apply, Matrix.cons_val_zero]
    have hd : 0 < w₁ + w₂ := by linarith
    have heq : 1 - (w₁ - w₂) / (w₁ + w₂) * (-10 / (1 + ((25 : ℝ) - 25) ^ 2)) =
        (11 * w₁ - 9 * w₂) / (w₁ + w₂) := by field_simp [hd.ne']; ring
    rw [heq]; exact div_neg_of_neg_of_pos (by linarith) hd
  have hc := sisoArctan_bilayer_counterexample W hW_row h01
  exact ⟨sisoArctanSystem, sisoArctanTransfer, sisoArctanTransfer, sisoArctanJac, ![25],
    hConn, not_isBipartite_staggeredContactBilayer le_rfl hw₁ hw₂_pos,
    isEquitablePartition_staggeredContactBilayer_three hw₁ hw₂_pos,
    hlam ▸ (isLeast_spectrum_staggeredContactBilayer le_rfl hw₁ hw₂).1,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdet,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end CounterexampleTypeKAndPolarity

/-! ### 5. Imprimitive bipartite product reducibility -/

section CounterexampleLemmaIrreducible

private lemma parity_eq_of_quiverPath_bipartite
    {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    (hstep : ∀ p q : Fin 2 × Fin 2, 0 < M p q →
      (p.1.val + p.2.val) % 2 = (q.1.val + q.2.val) % 2)
    {p q : Fin 2 × Fin 2} (path : @Quiver.Path _ (Matrix.toQuiver M) p q) :
    (p.1.val + p.2.val) % 2 = (q.1.val + q.2.val) % 2 := by
  let _ := Matrix.toQuiver M
  induction path with
  | nil => rfl
  | @cons a b _ e ih => exact ih.trans (hstep a b e.down)

/-- **Sharpness counterexample for interwoven product irreducibility**: for `Cell = Fin 2`,
`Chan = Fin 2`, `W c = ![![0, 1], ![1, 0]]` (`IsConnectivityMatrix (W c)`), and
`Q u = ![![0, 1], ![1, 0]]` (`(Q u).IsIrreducible`), the product
`interwovenMatrix W * blockDiag Q` preserves `(i.val + c.val) % 2` along every directed edge and
is therefore reducible (`¬ M.IsIrreducible`). -/
theorem counterexample_lemma_irreducible_bipartite_period_two :
    ∃ (W : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ c, IsConnectivityMatrix (W c)) ∧
      (∀ u, (Q u).IsIrreducible) ∧
      ¬ (interwovenMatrix W *
        Matrix.of fun p q : Fin 2 × Fin 2 ↦
          if p.1 = q.1 then Q p.1 p.2 q.2 else 0).IsIrreducible := by
  let W : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ swapTwoMatrix
  let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ swapTwoMatrix
  let Q_diag : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    Matrix.of fun p q : Fin 2 × Fin 2 ↦ if p.1 = q.1 then Q p.1 p.2 q.2 else 0
  let M := interwovenMatrix W * Q_diag
  refine ⟨W, Q, fun _ ↦ isConnectivityMatrix_swapTwo,
    fun _ ↦ (isConnectivityMatrix_iff.mp isConnectivityMatrix_swapTwo).2.2, fun hIrr ↦ ?_⟩
  obtain ⟨path, _⟩ := hIrr.connected ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (1 : Fin 2))
  have hstep : ∀ p q : Fin 2 × Fin 2, 0 < M p q →
      (p.1.val + p.2.val) % 2 = (q.1.val + q.2.val) % 2 := fun p q hpos ↦ by
    have hne : swapTwoMatrix p.1 q.1 * swapTwoMatrix p.2 q.2 ≠ 0 := by
      convert hpos.ne' using 1
      simp only [M, Q_diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        interwovenMatrix_apply, Matrix.of_apply, W, Q]
      fin_cases p <;> fin_cases q <;> norm_num [swapTwoMatrix]
    fin_cases p <;> fin_cases q <;> norm_num [swapTwoMatrix] at hne <;> norm_num
  have hpar := parity_eq_of_quiverPath_bipartite hstep path
  norm_num at hpar

end CounterexampleLemmaIrreducible

end Papers.arxiv_2209_06753
