module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taduri Srinivasa Siva Rama Krishna Rao,
   "Orthogonality for biadjoints of operators", arXiv:2212.05109,
   https://arxiv.org/abs/2212.05109v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2212_05109.Defs

import PaperLib.Analysis.Convex.JohannesenExtreme

/-!
# Extremal Solutions for Biadjoint Optimization (`arXiv:2212.05109`, Proposition 4)

This module formalizes Proposition 4 of T. S. S. R. K. Rao,
*Orthogonality for biadjoints of operators* (`arXiv:2212.05109`, Section 2, `lines 149–171`):

If $\Lambda \in X^{**}_1$ attains both $\|T^{**}\|$ and
$\sup_{\tau \in X^{**}_1} d(T^{**}(\tau), Z^{\bot\bot})$, then there exists an extreme point
$\Lambda_0 \in \mathrm{ext}(X^{**}_1)$ attaining both maxima.

Following the paper's proof (`main.tex` lines 160–170), we apply Johannesen's theorem
(`IsExtreme.exists_mem_extremePoints_of_diff_subset_iUnion`; A. Lima, *Intersection properties of
balls in spaces of compact operators*, Ann. Inst. Fourier 28, 35–65 (1978), Theorem 5.8) to the
weak*-compact convex sublevel sets of $\tau \mapsto \|T^{**}(\tau)\|$ and
$\tau \mapsto d(T^{**}(\tau), Z^{\bot\bot}) = \|(\pi \circ T)^{**}(\tau)\|$ in $X^{**}_1$.
The composition $\pi^{**}(T^{**}(\tau))$ (`main.tex` line 168) is formalized as
`biadjoint (Submodule.mkQL Z) (biadjoint T τ)`.

## Main declarations

* `Papers.arxiv_2212_05109.proposition_4_exists_extremePoint`: Proposition 4 of
  `arXiv:2212.05109`.

## Source correspondence

* `main.tex` Section 2 (`lines 149–171`): Proposition 4.
-/

public section

open Filter Metric Set Topology
open scoped Topology

namespace Papers.arxiv_2212_05109

section ExtremalSolutions

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma isClosed_and_convex_opNorm_biadjoint_le {W' : Type*}
    [SeminormedAddCommGroup W'] [NormedSpace 𝕜 W']
    (S : X →L[𝕜] W') (r : ℝ) :
    IsClosed { τ : WeakDual 𝕜 (StrongDual 𝕜 X) |
      ‖biadjoint S (WeakDual.toStrongDual τ)‖ ≤ r } ∧
    Convex ℝ { τ : WeakDual 𝕜 (StrongDual 𝕜 X) |
      ‖biadjoint S (WeakDual.toStrongDual τ)‖ ≤ r } := by
  let U : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) :=
    { τ | ‖biadjoint S (WeakDual.toStrongDual τ)‖ ≤ r }
  have hclosed : IsClosed U := by
    have heq : U =
        ⋂ (w' : StrongDual 𝕜 W') (_ : ‖w'‖ ≤ 1),
          { τ : WeakDual 𝕜 (StrongDual 𝕜 X) |
            RCLike.re (biadjoint S (WeakDual.toStrongDual τ) w') ≤ r } := by
      ext τ
      simp only [U, mem_ofPred_eq, mem_iInter]
      constructor
      · intro hτ w' hw'
        have hr0 : 0 ≤ r := (norm_nonneg _).trans hτ
        calc
          RCLike.re (biadjoint S (WeakDual.toStrongDual τ) w') ≤
              ‖biadjoint S (WeakDual.toStrongDual τ) w'‖ := RCLike.re_le_norm _
          _ ≤ ‖biadjoint S (WeakDual.toStrongDual τ)‖ * ‖w'‖ :=
            (biadjoint S (WeakDual.toStrongDual τ)).le_opNorm w'
          _ ≤ r * 1 := mul_le_mul hτ hw' (norm_nonneg _) hr0
          _ = r := mul_one _
      · intro hall
        have hr0 : 0 ≤ r := by
          simpa using hall 0 (by simp)
        refine ContinuousLinearMap.opNorm_le_bound _ hr0 fun w' ↦ ?_
        by_cases hw' : ‖w'‖ = 0
        · have h0 : ‖biadjoint S (WeakDual.toStrongDual τ) w'‖ ≤ 0 := by
            calc
              ‖biadjoint S (WeakDual.toStrongDual τ) w'‖ ≤
                  ‖biadjoint S (WeakDual.toStrongDual τ)‖ * ‖w'‖ :=
                (biadjoint S (WeakDual.toStrongDual τ)).le_opNorm w'
              _ = 0 := by simp [hw']
          simp only [hw', mul_zero] at h0 ⊢
          exact h0
        · have hw'_pos : 0 < ‖w'‖ := lt_of_le_of_ne (norm_nonneg w') (Ne.symm hw')
          let e : StrongDual 𝕜 W' := (algebraMap ℝ 𝕜 ‖w'‖⁻¹) • w'
          have he_norm : ‖e‖ ≤ 1 := by
            rw [norm_smul, norm_algebraMap', Real.norm_eq_abs,
              abs_of_nonneg (inv_nonneg.mpr hw'_pos.le), inv_mul_cancel₀ hw']
          by_cases hηe : biadjoint S (WeakDual.toStrongDual τ) e = 0
          · have hηw' : biadjoint S (WeakDual.toStrongDual τ) w' = 0 := by
              have h1 := congrArg (fun z ↦ (algebraMap ℝ 𝕜 ‖w'‖) • z) hηe
              simp only [← map_smul, smul_smul, ← map_mul, mul_inv_cancel₀ hw', map_one,
                one_smul, smul_zero, e] at h1
              exact h1
            simp only [hηw', norm_zero]
            exact mul_nonneg hr0 hw'_pos.le
          · let c : 𝕜 := algebraMap ℝ 𝕜 ‖biadjoint S (WeakDual.toStrongDual τ) e‖ *
              (biadjoint S (WeakDual.toStrongDual τ) e)⁻¹
            have hc_norm : ‖c‖ = 1 := by
              rw [norm_mul, norm_algebraMap', Real.norm_eq_abs,
                abs_of_nonneg (norm_nonneg _), norm_inv,
                mul_inv_cancel₀ (norm_ne_zero_iff.mpr hηe)]
            have hce_norm : ‖c • e‖ ≤ 1 := by
              rw [norm_smul, hc_norm, one_mul]
              exact he_norm
            have hre := hall (c • e) hce_norm
            have hval : biadjoint S (WeakDual.toStrongDual τ) (c • e) =
                algebraMap ℝ 𝕜 ‖biadjoint S (WeakDual.toStrongDual τ) e‖ := by
              rw [map_smul, smul_eq_mul]
              dsimp only [c]
              rw [mul_assoc, inv_mul_cancel₀ hηe, mul_one]
            rw [hval, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re] at hre
            have he_val : ‖biadjoint S (WeakDual.toStrongDual τ) e‖ =
                ‖w'‖⁻¹ * ‖biadjoint S (WeakDual.toStrongDual τ) w'‖ := by
              dsimp only [e]
              rw [map_smul, norm_smul, norm_algebraMap', Real.norm_eq_abs,
                abs_of_nonneg (inv_nonneg.mpr hw'_pos.le)]
            rw [he_val, inv_mul_le_iff₀ hw'_pos] at hre
            linarith [mul_comm r ‖w'‖]
    rw [heq]
    let ev : StrongDual 𝕜 X → WeakDual 𝕜 (StrongDual 𝕜 X) → ℝ :=
      fun x' τ ↦ RCLike.re (WeakBilin.eval (topDualPairing 𝕜 (StrongDual 𝕜 X)) x' τ)
    have hev_cont : ∀ x', Continuous (ev x') := fun x' ↦
      RCLike.continuous_re.comp
        (WeakBilin.eval_continuous (topDualPairing 𝕜 (StrongDual 𝕜 X)) x')
    refine isClosed_iInter fun w' ↦ isClosed_iInter fun _ ↦ ?_
    simp only [biadjoint_apply]
    exact isClosed_Iic.preimage (hev_cont (dualMap S w'))
  refine ⟨hclosed, fun τ₁ hτ₁ τ₂ hτ₂ a b ha hb hab ↦ ?_⟩
  change ‖biadjoint S (WeakDual.toStrongDual (a • τ₁ + b • τ₂))‖ ≤ r
  have hlin : WeakDual.toStrongDual (a • τ₁ + b • τ₂) =
      (algebraMap ℝ 𝕜 a) • WeakDual.toStrongDual τ₁ +
        (algebraMap ℝ 𝕜 b) • WeakDual.toStrongDual τ₂ := by
    ext x'
    change (a • τ₁ x') + (b • τ₂ x') = algebraMap ℝ 𝕜 a * τ₁ x' + algebraMap ℝ 𝕜 b * τ₂ x'
    simp only [Algebra.smul_def]
  rw [hlin, map_add, map_smul, map_smul]
  calc
    ‖(algebraMap ℝ 𝕜 a) • biadjoint S (WeakDual.toStrongDual τ₁) +
        (algebraMap ℝ 𝕜 b) • biadjoint S (WeakDual.toStrongDual τ₂)‖ ≤
        ‖(algebraMap ℝ 𝕜 a) • biadjoint S (WeakDual.toStrongDual τ₁)‖ +
          ‖(algebraMap ℝ 𝕜 b) • biadjoint S (WeakDual.toStrongDual τ₂)‖ := norm_add_le _ _
    _ = a * ‖biadjoint S (WeakDual.toStrongDual τ₁)‖ +
          b * ‖biadjoint S (WeakDual.toStrongDual τ₂)‖ := by
        rw [norm_smul, norm_smul, norm_algebraMap', norm_algebraMap',
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left hτ₁ ha) (mul_le_mul_of_nonneg_left hτ₂ hb)
    _ = r := by linear_combination r * hab

private lemma weakDual_toStrongDual_smul_add_smul {a b : ℝ}
    (τ₁ τ₂ : WeakDual 𝕜 (StrongDual 𝕜 X)) :
    WeakDual.toStrongDual (a • τ₁ + b • τ₂) =
      (algebraMap ℝ 𝕜 a) • WeakDual.toStrongDual τ₁ +
        (algebraMap ℝ 𝕜 b) • WeakDual.toStrongDual τ₂ := by
  ext x'
  change (a • τ₁ x') + (b • τ₂ x') = algebraMap ℝ 𝕜 a * τ₁ x' + algebraMap ℝ 𝕜 b * τ₂ x'
  simp only [Algebra.smul_def]

private lemma isExtreme_bidualBall_attaining_two_norms {W : Type*}
    [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]
    (T : X →L[𝕜] Y) (S : X →L[𝕜] W) (M : ℝ)
    (hM_bound : ∀ τ ∈ WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1,
      ‖biadjoint S (WeakDual.toStrongDual τ)‖ ≤ M) :
    IsExtreme ℝ
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1)
      { τ ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 |
        ‖biadjoint T (WeakDual.toStrongDual τ)‖ = ‖biadjoint T‖ ∧
        ‖biadjoint S (WeakDual.toStrongDual τ)‖ = M } := by
  let K : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1
  have hK_norm_le : ∀ τ ∈ K, ‖biadjoint T (WeakDual.toStrongDual τ)‖ ≤ ‖biadjoint T‖ := by
    intro τ hτ
    simp only [K, mem_preimage, Metric.mem_closedBall, dist_zero_right] at hτ
    calc
      ‖biadjoint T (WeakDual.toStrongDual τ)‖ ≤
          ‖biadjoint T‖ * ‖WeakDual.toStrongDual τ‖ := (biadjoint T).le_opNorm _
      _ ≤ ‖biadjoint T‖ * 1 := mul_le_mul_of_nonneg_left hτ (norm_nonneg _)
      _ = ‖biadjoint T‖ := mul_one _
  refine ⟨fun _ h ↦ h.1, ?_⟩
  rintro τ₁ hτ₁ τ₂ hτ₂ τ ⟨_, hτ_norm, hτ_snorm⟩ ⟨a, b, ha, hb, hab, hτ_eq⟩
  have hlin : WeakDual.toStrongDual τ =
      (algebraMap ℝ 𝕜 a) • WeakDual.toStrongDual τ₁ +
        (algebraMap ℝ 𝕜 b) • WeakDual.toStrongDual τ₂ := by
    rw [← hτ_eq]
    exact weakDual_toStrongDual_smul_add_smul τ₁ τ₂
  have h1_le := hK_norm_le τ₁ hτ₁
  have h2_le := hK_norm_le τ₂ hτ₂
  have hsum_norm : ‖biadjoint T‖ ≤
      a * ‖biadjoint T (WeakDual.toStrongDual τ₁)‖ +
        b * ‖biadjoint T (WeakDual.toStrongDual τ₂)‖ := by
    rw [← hτ_norm, hlin, map_add, map_smul, map_smul]
    calc
      ‖(algebraMap ℝ 𝕜 a) • biadjoint T (WeakDual.toStrongDual τ₁) +
          (algebraMap ℝ 𝕜 b) • biadjoint T (WeakDual.toStrongDual τ₂)‖ ≤
          ‖(algebraMap ℝ 𝕜 a) • biadjoint T (WeakDual.toStrongDual τ₁)‖ +
            ‖(algebraMap ℝ 𝕜 b) • biadjoint T (WeakDual.toStrongDual τ₂)‖ := norm_add_le _ _
      _ = a * ‖biadjoint T (WeakDual.toStrongDual τ₁)‖ +
            b * ‖biadjoint T (WeakDual.toStrongDual τ₂)‖ := by
          rw [norm_smul, norm_smul, norm_algebraMap', norm_algebraMap',
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha.le, abs_of_nonneg hb.le]
  have hτ₁_norm : ‖biadjoint T (WeakDual.toStrongDual τ₁)‖ = ‖biadjoint T‖ := by
    by_contra hne
    have hlt : ‖biadjoint T (WeakDual.toStrongDual τ₁)‖ < ‖biadjoint T‖ :=
      lt_of_le_of_ne h1_le hne
    have ha_lt : a * ‖biadjoint T (WeakDual.toStrongDual τ₁)‖ < a * ‖biadjoint T‖ :=
      mul_lt_mul_of_pos_left hlt ha
    have hb_le : b * ‖biadjoint T (WeakDual.toStrongDual τ₂)‖ ≤ b * ‖biadjoint T‖ :=
      mul_le_mul_of_nonneg_left h2_le hb.le
    have hab_eq : a * ‖biadjoint T‖ + b * ‖biadjoint T‖ = ‖biadjoint T‖ := by
      linear_combination ‖biadjoint T‖ * hab
    linarith
  have hd1_le := hM_bound τ₁ hτ₁
  have hd2_le := hM_bound τ₂ hτ₂
  have hsum_snorm : M ≤
      a * ‖biadjoint S (WeakDual.toStrongDual τ₁)‖ +
        b * ‖biadjoint S (WeakDual.toStrongDual τ₂)‖ := by
    rw [← hτ_snorm, hlin, map_add, map_smul, map_smul]
    calc
      ‖(algebraMap ℝ 𝕜 a) • biadjoint S (WeakDual.toStrongDual τ₁) +
          (algebraMap ℝ 𝕜 b) • biadjoint S (WeakDual.toStrongDual τ₂)‖ ≤
          ‖(algebraMap ℝ 𝕜 a) • biadjoint S (WeakDual.toStrongDual τ₁)‖ +
            ‖(algebraMap ℝ 𝕜 b) • biadjoint S (WeakDual.toStrongDual τ₂)‖ :=
          norm_add_le _ _
      _ = a * ‖biadjoint S (WeakDual.toStrongDual τ₁)‖ +
            b * ‖biadjoint S (WeakDual.toStrongDual τ₂)‖ := by
          rw [norm_smul, norm_smul, norm_algebraMap', norm_algebraMap',
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha.le, abs_of_nonneg hb.le]
  have hτ₁_snorm : ‖biadjoint S (WeakDual.toStrongDual τ₁)‖ = M := by
    by_contra hne
    have hlt : ‖biadjoint S (WeakDual.toStrongDual τ₁)‖ < M :=
      lt_of_le_of_ne hd1_le hne
    have ha_lt : a * ‖biadjoint S (WeakDual.toStrongDual τ₁)‖ < a * M :=
      mul_lt_mul_of_pos_left hlt ha
    have hb_le : b * ‖biadjoint S (WeakDual.toStrongDual τ₂)‖ ≤ b * M :=
      mul_le_mul_of_nonneg_left hd2_le hb.le
    have hab_eq : a * M + b * M = M := by linear_combination M * hab
    linarith
  exact ⟨hτ₁, hτ₁_norm, hτ₁_snorm⟩

private lemma bidualBall_sdiff_attaining_two_norms_subset_iUnion {W : Type*}
    [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]
    (T : X →L[𝕜] Y) (S : X →L[𝕜] W) (M : ℝ)
    (hM_bound : ∀ τ ∈ WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1,
      ‖biadjoint S (WeakDual.toStrongDual τ)‖ ≤ M) :
    ∃ C : ℕ → Set (WeakDual 𝕜 (StrongDual 𝕜 X)),
      (∀ n, IsClosed (C n)) ∧
      (∀ n, Convex ℝ (C n)) ∧
      ((WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1) \
        { τ ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 |
          ‖biadjoint T (WeakDual.toStrongDual τ)‖ = ‖biadjoint T‖ ∧
          ‖biadjoint S (WeakDual.toStrongDual τ)‖ = M } ⊆ ⋃ n, C n) ∧
      (∀ n, Disjoint
        { τ ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 |
          ‖biadjoint T (WeakDual.toStrongDual τ)‖ = ‖biadjoint T‖ ∧
          ‖biadjoint S (WeakDual.toStrongDual τ)‖ = M }
        (C n)) := by
  let K : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1
  let E₀ : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) := { τ ∈ K |
    ‖biadjoint T (WeakDual.toStrongDual τ)‖ = ‖biadjoint T‖ ∧
    ‖biadjoint S (WeakDual.toStrongDual τ)‖ = M }
  let C : ℕ → Set (WeakDual 𝕜 (StrongDual 𝕜 X)) := fun n ↦
    if Even n then
      { τ | ‖biadjoint T (WeakDual.toStrongDual τ)‖ ≤
        ‖biadjoint T‖ - 1 / (((n / 2 : ℕ) : ℝ) + 1) }
    else
      { τ | ‖biadjoint S (WeakDual.toStrongDual τ)‖ ≤
        M - 1 / (((n / 2 : ℕ) : ℝ) + 1) }
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp only [C]
    split_ifs
    · exact (isClosed_and_convex_opNorm_biadjoint_le T _).1
    · exact (isClosed_and_convex_opNorm_biadjoint_le S _).1
  · intro n
    dsimp only [C]
    split_ifs
    · exact (isClosed_and_convex_opNorm_biadjoint_le T _).2
    · exact (isClosed_and_convex_opNorm_biadjoint_le S _).2
  · intro τ ⟨hτK, hτ_not_E₀⟩
    simp only [mem_ofPred_eq, hτK, true_and, not_and_or] at hτ_not_E₀
    rcases hτ_not_E₀ with hne_norm | hne_snorm
    · have hK_norm_le : ‖biadjoint T (WeakDual.toStrongDual τ)‖ ≤ ‖biadjoint T‖ := by
        simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right] at hτK
        calc
          ‖biadjoint T (WeakDual.toStrongDual τ)‖ ≤
              ‖biadjoint T‖ * ‖WeakDual.toStrongDual τ‖ := (biadjoint T).le_opNorm _
          _ ≤ ‖biadjoint T‖ * 1 := mul_le_mul_of_nonneg_left hτK (norm_nonneg _)
          _ = ‖biadjoint T‖ := mul_one _
      have hlt : ‖biadjoint T (WeakDual.toStrongDual τ)‖ < ‖biadjoint T‖ :=
        lt_of_le_of_ne hK_norm_le hne_norm
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      refine mem_iUnion.mpr ⟨2 * m, ?_⟩
      simp only [C, even_two, Even.mul_right, ↓reduceIte, Nat.mul_div_right m zero_lt_two,
        mem_ofPred_eq]
      linarith
    · have hlt : ‖biadjoint S (WeakDual.toStrongDual τ)‖ < M :=
        lt_of_le_of_ne (hM_bound τ hτK) hne_snorm
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      refine mem_iUnion.mpr ⟨2 * m + 1, ?_⟩
      have hnot_even : ¬ Even (2 * m + 1) := by simp
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp only [C, hnot_even, ↓reduceIte, hdiv, mem_ofPred_eq]
      linarith
  · intro n
    rw [Set.disjoint_left]
    intro τ ⟨_, hτ_norm, hτ_snorm⟩ hτC
    have hpos : (0 : ℝ) < 1 / (((n / 2 : ℕ) : ℝ) + 1) := by positivity
    dsimp only [C] at hτC
    split_ifs at hτC
    · change ‖biadjoint T (WeakDual.toStrongDual τ)‖ ≤ _ at hτC
      linarith
    · change ‖biadjoint S (WeakDual.toStrongDual τ)‖ ≤ _ at hτC
      linarith

/-- **Proposition 4** (`arXiv:2212.05109`, `main.tex:154–171`): if `Λ ∈ X**_1` attains both
`‖T**‖` and `sup_{τ ∈ X**_1} d(T**(τ), Z⊥⊥)`, then there exists an extreme point
`Λ₀ ∈ ext(X**_1)` attaining both maxima. -/
theorem proposition_4_exists_extremePoint (T : X →L[𝕜] Y) (Z : Submodule 𝕜 Y)
    [IsClosed (Z : Set Y)]
    (Λ : StrongDual 𝕜 (StrongDual 𝕜 X))
    (hΛ_ball : Λ ∈ Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1)
    (hΛ_norm : ‖biadjoint T Λ‖ = ‖biadjoint T‖)
    (hΛ_sup : Metric.infDist (biadjoint T Λ) (bidualAnnihilator 𝕜 Z : Set _) =
      sSup ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
        Metric.infDist (biadjoint T τ) (bidualAnnihilator 𝕜 Z : Set _)) ''
          Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1)) :
    ∃ Λ₀ ∈ (Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1).extremePoints ℝ,
      ‖biadjoint T Λ₀‖ = ‖biadjoint T‖ ∧
      Metric.infDist (biadjoint T Λ₀) (bidualAnnihilator 𝕜 Z : Set _) =
        sSup ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
          Metric.infDist (biadjoint T τ) (bidualAnnihilator 𝕜 Z : Set _)) ''
            Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1) := by
  have : LocallyConvexSpace ℝ (WeakDual 𝕜 (StrongDual 𝕜 X)) :=
    (topDualPairing 𝕜 (StrongDual 𝕜 X)).weakBilin_withSeminorms.toLocallyConvexSpace
  let K : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1
  have hK_comp : IsCompact K := WeakDual.isCompact_closedBall 0 1
  have hK_conv : Convex ℝ K := by
    intro τ₁ hτ₁ τ₂ hτ₂ a b ha hb hab
    simp only [K, mem_preimage, Metric.mem_closedBall, dist_zero_right] at hτ₁ hτ₂ ⊢
    rw [weakDual_toStrongDual_smul_add_smul]
    calc
      ‖(algebraMap ℝ 𝕜 a) • WeakDual.toStrongDual τ₁ +
          (algebraMap ℝ 𝕜 b) • WeakDual.toStrongDual τ₂‖ ≤
          ‖(algebraMap ℝ 𝕜 a) • WeakDual.toStrongDual τ₁‖ +
            ‖(algebraMap ℝ 𝕜 b) • WeakDual.toStrongDual τ₂‖ := norm_add_le _ _
      _ = a * ‖WeakDual.toStrongDual τ₁‖ + b * ‖WeakDual.toStrongDual τ₂‖ := by
          rw [norm_smul, norm_smul, norm_algebraMap', norm_algebraMap',
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hτ₁ ha) (mul_le_mul_of_nonneg_left hτ₂ hb)
      _ = 1 := by linear_combination hab
  let π : Y →L[𝕜] Y ⧸ Z := Submodule.mkQL Z
  let M : ℝ := sSup ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
    Metric.infDist (biadjoint T τ) (bidualAnnihilator 𝕜 Z : Set _)) ''
      Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1)
  have hbdd : BddAbove ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
      Metric.infDist (biadjoint T τ) (bidualAnnihilator 𝕜 Z : Set _)) ''
        Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1) := by
    refine ⟨‖biadjoint T‖, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hτ
    calc
      Metric.infDist (biadjoint T τ) (bidualAnnihilator 𝕜 Z : Set _) ≤
          dist (biadjoint T τ) 0 :=
        Metric.infDist_le_dist_of_mem (bidualAnnihilator 𝕜 Z).zero_mem
      _ = ‖biadjoint T τ‖ := dist_zero_right _
      _ ≤ ‖biadjoint T‖ * ‖τ‖ := (biadjoint T).le_opNorm τ
      _ ≤ ‖biadjoint T‖ * 1 := mul_le_mul_of_nonneg_left hτ (norm_nonneg _)
      _ = ‖biadjoint T‖ := mul_one _
  have hM_bound : ∀ τ ∈ K, ‖biadjoint (π.comp T) (WeakDual.toStrongDual τ)‖ ≤ M := by
    intro τ hτ
    have hdist_eq : Metric.infDist (biadjoint T (WeakDual.toStrongDual τ))
        (bidualAnnihilator 𝕜 Z : Set _) =
        ‖biadjoint (π.comp T) (WeakDual.toStrongDual τ)‖ := by
      rw [biadjoint_comp]
      exact infDist_bidualAnnihilator_eq_norm_biadjoint_mkQL 𝕜 Z
        (biadjoint T (WeakDual.toStrongDual τ))
    rw [← hdist_eq]
    exact le_csSup hbdd (mem_image_of_mem _ hτ)
  let E₀ : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) := { τ ∈ K |
    ‖biadjoint T (WeakDual.toStrongDual τ)‖ = ‖biadjoint T‖ ∧
    ‖biadjoint (π.comp T) (WeakDual.toStrongDual τ)‖ = M }
  have hE₀_ne : E₀.Nonempty := by
    refine ⟨StrongDual.toWeakDual Λ, hΛ_ball, hΛ_norm, ?_⟩
    have hdist_eq := infDist_bidualAnnihilator_eq_norm_biadjoint_mkQL 𝕜 Z (biadjoint T Λ)
    rw [biadjoint_comp]
    exact hdist_eq.symm.trans hΛ_sup
  have hE₀_ext : IsExtreme ℝ K E₀ :=
    isExtreme_bidualBall_attaining_two_norms T (π.comp T) M hM_bound
  obtain ⟨C, hC_closed, hC_conv, hdiff, hdisj⟩ :=
    bidualBall_sdiff_attaining_two_norms_subset_iUnion T (π.comp T) M hM_bound
  obtain ⟨τ₀, hτ₀_ext, hτ₀_E₀⟩ :=
    IsExtreme.exists_mem_extremePoints_of_diff_subset_iUnion
      hK_comp hK_conv hE₀_ne hE₀_ext hC_closed hC_conv hdiff hdisj
  refine ⟨WeakDual.toStrongDual τ₀, ⟨hτ₀_ext.1, fun x₁ hx₁ x₂ hx₂ hopen ↦ ?_⟩,
    hτ₀_E₀.2.1, ?_⟩
  · have hweak_open : τ₀ ∈ openSegment ℝ (StrongDual.toWeakDual x₁) (StrongDual.toWeakDual x₂) := by
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
      refine ⟨a, b, ha, hb, hab, ?_⟩
      refine DFunLike.ext _ _ fun x' ↦ ?_
      exact congrFun (congrArg DFunLike.coe hcomb) x'
    have hweak_eq := hτ₀_ext.2 hx₁ hx₂ hweak_open
    exact congrArg WeakDual.toStrongDual hweak_eq
  · have hdist_eq := infDist_bidualAnnihilator_eq_norm_biadjoint_mkQL 𝕜 Z
      (biadjoint T (WeakDual.toStrongDual τ₀))
    have hτ₀_M := hτ₀_E₀.2.2
    rw [biadjoint_comp] at hτ₀_M
    exact hdist_eq.trans hτ₀_M

end ExtremalSolutions

end Papers.arxiv_2212_05109
