module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asma BenSaber, Sophie Dabo-Niang,
   Abderrazek Karoui, "Multivariate nonparametric regression by least squares Jacobi polynomials
   approximations", arXiv:2202.01283, https://arxiv.org/abs/2202.01283. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01283.SobolevTail

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Periodic Sobolev Jacobi Projection Error and Source Erratum Disproof

Formalizes Section 3 (Theorem 4, , `\eqref{Eq3.20}`–`\eqref{Eq3.21}`) of
BenSaber, Dabo-Niang, and Karoui (`arXiv:2202.01283v1`), together with the source-erratum
counterexample for the omitted Sobolev norm factor.

## Main declarations

* Repaired Theorem 4 (, `\eqref{Eq3.20}`–`\eqref{Eq3.21}`):
  `sobolev_jacobiProj_L2_error`, `sobolev_jacobiProj_sup_error`, `sobolev_jacobiProj_error`.
* Source erratum disproof: `not_theorem4_literal_missing_norm`.

## Source correspondence
(`Multivariate_Regression_Final_02-02-2022.tex`)

* Theorem 4 (, `\eqref{Eq3.20}`–`\eqref{Eq3.21}`):
  `sobolev_jacobiProj_L2_error`, `sobolev_jacobiProj_sup_error`, `sobolev_jacobiProj_error`.

## Formalization Notes

* Theorem 4 (`\eqref{Eq3.20}`–`\eqref{Eq3.21}`): omits the Sobolev norm factor `‖f‖_{H^{s+d/2}}`
  on the right-hand side (and writes `‖f‖_{H^s}` in intermediate steps `\eqref{Eq4.9}`–
  `\eqref{Eq4.13}`); disproved by `not_theorem4_literal_missing_norm` via scaling `u ↦ c • u`.
  In the proof, splitting frequencies at `N / (2 e π)` handles all `α ≥ -1 / 2` (avoiding the
  unweighted Bessel inequality at `α = -1 / 2`) at the cost of an explicit `Real.exp s` factor
  and replacing `d / (s - d(α + 1))` by `√(d / (2s))` via `abs_jacobiProj_le_of_sup`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set Topology

namespace Papers.arxiv_2202_01283

private lemma jacobiProj_zero_dim_eq {α : ℝ} (N : ℕ) (f : (Fin 0 → ℝ) → ℝ) (x : Fin 0 → ℝ) :
    jacobiProj 0 α N f x = f x := by
  have h0_eq : ∀ y : Fin 0 → ℝ, f y = f x := fun y ↦ congrArg f (Subsingleton.elim y x)
  have hb0 : ∀ (m : Fin 0 → ℕ) (y : Fin 0 → ℝ), tensorJacobiBasis 0 α m y = 1 := fun m y ↦ by
    simp [tensorJacobiBasis_def]
  have hwt0 : ∀ y : Fin 0 → ℝ, tensorWeight 0 α y = 1 := fun y ↦ by simp [tensorWeight_def]
  have huc0 : unitCube 0 = Set.univ := by ext y; simp
  have hvol0 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    simp [MeasureTheory.volume_pi]
  rw [jacobiProj_def, Fintype.sum_subsingleton _ (0 : Fin 0 → Fin (N + 1)), hb0, mul_one,
    jacobiCoeff_def, jacobiWeightedInner_def, huc0]
  simp_rw [hb0, hwt0, mul_one, h0_eq]
  simp [Measure.real, hvol0]

/-- **Theorem 4 (, `\eqref{Eq3.20}`, repaired)**: weighted `L²(ω_α)` Jacobi
projection error for periodic Sobolev functions `u ∈ H^{s + d / 2}([0, 1]^d)` (`α ≥ -1 / 2`,
`N ≥ 2`, `N / log N ≥ (s + d + 1 / 2) / log 2`). -/
theorem sobolev_jacobiProj_L2_error (d : ℕ) {α : ℝ} (hα : -1 / 2 ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℝ}, 0 < s → ∀ {N : ℕ}, 2 ≤ N →
      (s + (d : ℝ) + 1 / 2) / Real.log 2 ≤ (N : ℝ) / Real.log N →
      ∀ (u : PeriodicBox.PeriodicBoxSobolev (unitLen d) (s + (d : ℝ) / 2)),
        jacobiWeightedNorm d α (fun x ↦ realBoxEval u x - jacobiProj d α N (realBoxEval u) x) ≤
          C * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) * ‖u‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, zero_lt_one, fun {s} hs {N} _ _ u ↦ ?_⟩
    have hz : (fun x : Fin 0 → ℝ ↦ realBoxEval u x - jacobiProj 0 α N (realBoxEval u) x) =
        fun _ ↦ 0 := funext fun x ↦ by rw [jacobiProj_zero_dim_eq, sub_self]
    rw [hz, jacobiWeightedNorm_def, jacobiWeightedNormSq_def]
    simp
  · have hα_gt : -1 < α := by linarith
    set C_low : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * (d : ℝ) * (1 + lowFreqTailConst α) ^ d *
      lowFreqTailConst α
    set C_high : ℝ := Real.sqrt (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) *
      (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.exp 1 * Real.pi + 1))
    set C : ℝ := max 1 (Real.sqrt (gammaConst d α) * (C_low + C_high))
    refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {s} hs {N} hN hlog u ↦ ?_⟩
    set M := 2 * Nat.floor ((N : ℝ) / (2 * Real.exp 1 * Real.pi))
    set u_low := PeriodicBox.proj (unitLen d) (s + (d : ℝ) / 2) M u
    set u_high := u - u_low
    have hsplit_u : u = u_low + u_high := by dsimp [u_high]; abel
    have hr : (d : ℝ) / 2 < s + (d : ℝ) / 2 := by linarith
    have hcl : ContinuousOn (realBoxEval u_low) (unitCube d) :=
      (continuous_realBoxEval hr u_low).continuousOn
    have hch : ContinuousOn (realBoxEval u_high) (unitCube d) :=
      (continuous_realBoxEval hr u_high).continuousOn
    have hclp : ContinuousOn (fun x ↦ realBoxEval u_low x - jacobiProj d α N (realBoxEval u_low) x)
        (unitCube d) := hcl.sub (continuous_jacobiProj α N (realBoxEval u_low)).continuousOn
    have hchp : ContinuousOn
        (fun x ↦ realBoxEval u_high x - jacobiProj d α N (realBoxEval u_high) x) (unitCube d) :=
      hch.sub (continuous_jacobiProj α N (realBoxEval u_high)).continuousOn
    have hlin : (fun x ↦ realBoxEval u x - jacobiProj d α N (realBoxEval u) x) =
        fun x ↦ (realBoxEval u_low x - jacobiProj d α N (realBoxEval u_low) x) +
          (realBoxEval u_high x - jacobiProj d α N (realBoxEval u_high) x) := by
      ext x
      have ha1 : realBoxEval u x = realBoxEval u_low x + realBoxEval u_high x := by
        conv_lhs => rw [hsplit_u, realBoxEval_add hr u_low u_high x]
      have ha2 : jacobiProj d α N (realBoxEval u) x =
          jacobiProj d α N (realBoxEval u_low) x + jacobiProj d α N (realBoxEval u_high) x := by
        rw [← jacobiProj_add hα_gt N hcl hch x]
        congr 1; ext y; conv_lhs => rw [hsplit_u, realBoxEval_add hr u_low u_high y]
      linarith
    have htri := (hlin ▸ jacobiWeightedNorm_add_le hα_gt hclp hchp)
    have hB_low : 0 ≤ C_low * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) * ‖u‖ := by
      dsimp [C_low]; positivity [lowFreqTailConst_nonneg α]
    have h1 := jacobiWeightedNorm_le_of_sup hα_gt hB_low hclp
      (fun x hx ↦ low_freq_eval_sub_proj_le hd hN hα hs hlog u hx)
    have hB_high :
        0 ≤ C_high * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) * ‖u‖ := by
      dsimp [C_high]; positivity
    have h2 : jacobiWeightedNorm d α
        (fun x ↦ realBoxEval u_high x - jacobiProj d α N (realBoxEval u_high) x) ≤
        C_high * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) * ‖u‖ *
          Real.sqrt (gammaConst d α) :=
      (jacobiWeightedNorm_sub_jacobiProj_le hα_gt N hch).trans
        (jacobiWeightedNorm_le_of_sup hα_gt hB_high hch
          (fun x _ ↦ high_freq_eval_le hd hN hs hlog u x))
    have h1_le : C_low * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) * ‖u‖ *
        Real.sqrt (gammaConst d α) ≤
        (Real.sqrt (gammaConst d α) * C_low) * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) *
          (N : ℝ) ^ (-s) * ‖u‖ := by
      have hexp1 : 1 ≤ Real.exp s := Real.one_le_exp hs.le
      calc _ = (Real.sqrt (gammaConst d α) * C_low) * 1 * Real.sqrt ((d : ℝ) / (2 * s)) *
              (N : ℝ) ^ (-s) * ‖u‖ := by ring
        _ ≤ (Real.sqrt (gammaConst d α) * C_low) * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) *
              (N : ℝ) ^ (-s) * ‖u‖ := by
            gcongr; dsimp [C_low]; positivity [lowFreqTailConst_nonneg α]
    calc jacobiWeightedNorm d α (fun x ↦ realBoxEval u x - jacobiProj d α N (realBoxEval u) x)
        ≤ Real.sqrt (gammaConst d α) * (C_low + C_high) * Real.exp s *
            Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) * ‖u‖ := by
          linarith [htri, h1.trans h1_le, h2]
      _ ≤ C * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) * ‖u‖ := by
          gcongr; exact le_max_right _ _

/-- **Theorem 4 (, `\eqref{Eq3.21}`, repaired)**: uniform `L^∞` Jacobi projection
error on `[0, 1]^d` for periodic Sobolev functions `u ∈ H^{s + d / 2}([0, 1]^d)`.
Note: applying `abs_jacobiProj_le_of_sup` gives the `√(d / (2s))` prefactor unconditionally for
all `s > 0`; when `s > d * (α + 1)`, the exponent `-s + d * (α + 1)` is strictly negative. -/
theorem sobolev_jacobiProj_sup_error (d : ℕ) {α : ℝ} (hα : -1 / 2 ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℝ}, 0 < s → ∀ {N : ℕ}, 2 ≤ N →
      (s + (d : ℝ) + 1 / 2) / Real.log 2 ≤ (N : ℝ) / Real.log N →
      ∀ (u : PeriodicBox.PeriodicBoxSobolev (unitLen d) (s + (d : ℝ) / 2)),
        ∀ x ∈ unitCube d,
          |realBoxEval u x - jacobiProj d α N (realBoxEval u) x| ≤
            C * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) *
              (N : ℝ) ^ (-s + (d : ℝ) * (α + 1)) * ‖u‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, zero_lt_one, fun {s} _ {N} _ _ u x _ ↦ ?_⟩
    rw [jacobiProj_zero_dim_eq, sub_self, abs_zero]
    simp
  · have hα_gt : -1 < α := by linarith
    set C_low : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * (d : ℝ) * (1 + lowFreqTailConst α) ^ d *
      lowFreqTailConst α
    set C_high : ℝ := Real.sqrt (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) *
      (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.exp 1 * Real.pi + 1))
    set C_p : ℝ := 1 + Real.sqrt ((christoffelConstant α) ^ d) * (2 : ℝ) ^ ((d : ℝ) * (α + 1))
    set C : ℝ := max 1 (C_low + C_p * C_high)
    refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {s} hs {N} hN hlog u x hx ↦ ?_⟩
    set M := 2 * Nat.floor ((N : ℝ) / (2 * Real.exp 1 * Real.pi))
    set u_low := PeriodicBox.proj (unitLen d) (s + (d : ℝ) / 2) M u
    set u_high := u - u_low
    have hsplit_u : u = u_low + u_high := by dsimp [u_high]; abel
    have hr : (d : ℝ) / 2 < s + (d : ℝ) / 2 := by linarith
    have hcl : ContinuousOn (realBoxEval u_low) (unitCube d) :=
      (continuous_realBoxEval hr u_low).continuousOn
    have hch : ContinuousOn (realBoxEval u_high) (unitCube d) :=
      (continuous_realBoxEval hr u_high).continuousOn
    have hlin : realBoxEval u x - jacobiProj d α N (realBoxEval u) x =
        (realBoxEval u_low x - jacobiProj d α N (realBoxEval u_low) x) +
          (realBoxEval u_high x - jacobiProj d α N (realBoxEval u_high) x) := by
      have ha1 : realBoxEval u x = realBoxEval u_low x + realBoxEval u_high x := by
        conv_lhs => rw [hsplit_u, realBoxEval_add hr u_low u_high x]
      have ha2 : jacobiProj d α N (realBoxEval u) x =
          jacobiProj d α N (realBoxEval u_low) x + jacobiProj d α N (realBoxEval u_high) x := by
        rw [← jacobiProj_add hα_gt N hcl hch x]
        congr 1; ext y; conv_lhs => rw [hsplit_u, realBoxEval_add hr u_low u_high y]
      linarith
    have hB_high :
        0 ≤ C_high * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) * ‖u‖ := by
      dsimp [C_high]; positivity
    have hhigh_sup : ∀ y ∈ unitCube d,
        |realBoxEval u_high y| ≤ C_high * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) *
          (N : ℝ) ^ (-s) * ‖u‖ := fun y _ ↦ high_freq_eval_le hd hN hs hlog u y
    have hproj_high := abs_jacobiProj_le_of_sup hα hB_high N hch hhigh_sup hx
    have hN_pos : (0 : ℝ) < N := by positivity
    have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hdal : 0 ≤ (d : ℝ) * (α + 1) := mul_nonneg (Nat.cast_nonneg d) (by linarith)
    have hN1_pow : ((N : ℝ) + 1) ^ ((d : ℝ) * (α + 1)) ≤
        (2 : ℝ) ^ ((d : ℝ) * (α + 1)) * (N : ℝ) ^ ((d : ℝ) * (α + 1)) :=
      (Real.rpow_le_rpow (by positivity) (by linarith) hdal).trans_eq
        (Real.mul_rpow zero_le_two hN_pos.le)
    have hN_dal : (1 : ℝ) ≤ (N : ℝ) ^ ((d : ℝ) * (α + 1)) := Real.one_le_rpow hN_ge1 hdal
    have hrpow_split : (N : ℝ) ^ (-s + (d : ℝ) * (α + 1)) =
        (N : ℝ) ^ ((d : ℝ) * (α + 1)) * (N : ℝ) ^ (-s) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hlow_le : |realBoxEval u_low x - jacobiProj d α N (realBoxEval u_low) x| ≤
        C_low * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) *
          (N : ℝ) ^ (-s + (d : ℝ) * (α + 1)) * ‖u‖ := by
      have hexp1 : 1 ≤ Real.exp s := Real.one_le_exp hs.le
      have hClow_nn : 0 ≤ C_low := by dsimp [C_low]; positivity [lowFreqTailConst_nonneg α]
      have h1 : (N : ℝ) ^ (-s) ≤ Real.exp s * ((N : ℝ) ^ ((d : ℝ) * (α + 1)) * (N : ℝ) ^ (-s)) :=
        (show (N : ℝ) ^ (-s) = 1 * (1 * (N : ℝ) ^ (-s)) by ring).trans_le
          (mul_le_mul hexp1 (mul_le_mul_of_nonneg_right hN_dal (by positivity))
            (by positivity) (by positivity))
      have h2 : C_low * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) * ‖u‖ ≤
          C_low * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) *
            (N : ℝ) ^ (-s + (d : ℝ) * (α + 1)) * ‖u‖ := by
        rw [hrpow_split]
        calc C_low * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) * ‖u‖
            = (C_low * Real.sqrt ((d : ℝ) / (2 * s)) * ‖u‖) * (N : ℝ) ^ (-s) := by ring
          _ ≤ (C_low * Real.sqrt ((d : ℝ) / (2 * s)) * ‖u‖) *
                (Real.exp s * ((N : ℝ) ^ ((d : ℝ) * (α + 1)) * (N : ℝ) ^ (-s))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = C_low * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) *
                ((N : ℝ) ^ ((d : ℝ) * (α + 1)) * (N : ℝ) ^ (-s)) * ‖u‖ := by ring
      exact (low_freq_eval_sub_proj_le hd hN hα hs hlog u hx).trans h2
    have hhigh_le : |realBoxEval u_high x - jacobiProj d α N (realBoxEval u_high) x| ≤
        (C_p * C_high) * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) *
          (N : ℝ) ^ (-s + (d : ℝ) * (α + 1)) * ‖u‖ := by
      have htri_h := (abs_sub _ _).trans (add_le_add (hhigh_sup x hx) hproj_high)
      have hfactor : (1 + Real.sqrt ((christoffelConstant α) ^ d) *
          ((N : ℝ) + 1) ^ ((d : ℝ) * (α + 1))) ≤ C_p * (N : ℝ) ^ ((d : ℝ) * (α + 1)) := by
        calc 1 + Real.sqrt ((christoffelConstant α) ^ d) * ((N : ℝ) + 1) ^ ((d : ℝ) * (α + 1))
            ≤ (N : ℝ) ^ ((d : ℝ) * (α + 1)) + Real.sqrt ((christoffelConstant α) ^ d) *
                ((2 : ℝ) ^ ((d : ℝ) * (α + 1)) * (N : ℝ) ^ ((d : ℝ) * (α + 1))) :=
              add_le_add hN_dal (mul_le_mul_of_nonneg_left hN1_pow (Real.sqrt_nonneg _))
          _ = C_p * (N : ℝ) ^ ((d : ℝ) * (α + 1)) := by dsimp [C_p]; ring
      rw [← one_add_mul] at htri_h
      exact (htri_h.trans (mul_le_mul_of_nonneg_right hfactor hB_high)).trans_eq
        (by rw [hrpow_split]; ring)
    have hsum_le : |realBoxEval u x - jacobiProj d α N (realBoxEval u) x| ≤
        (C_low + C_p * C_high) * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) *
          (N : ℝ) ^ (-s + (d : ℝ) * (α + 1)) * ‖u‖ := by
      have h1 := (hlin ▸ abs_add_le _ _).trans (add_le_add hlow_le hhigh_le)
      linarith
    exact hsum_le.trans (by gcongr; exact le_max_right _ _)

/-- **Combined Theorem 4 (, `\eqref{Eq3.20}` and `\eqref{Eq3.21}`, repaired)**:
joint existence of constants depending only on `α, d` bounding both the `L²(ω_α)` and `L^∞`
Jacobi projection errors. -/
theorem sobolev_jacobiProj_error (d : ℕ) {α : ℝ} (hα : -1 / 2 ≤ α) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {s : ℝ}, 0 < s → ∀ {N : ℕ}, 2 ≤ N →
      (s + (d : ℝ) + 1 / 2) / Real.log 2 ≤ (N : ℝ) / Real.log N →
      ∀ (u : PeriodicBox.PeriodicBoxSobolev (unitLen d) (s + (d : ℝ) / 2)),
        jacobiWeightedNorm d α (fun x ↦ realBoxEval u x - jacobiProj d α N (realBoxEval u) x) ≤
            C₁ * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) * ‖u‖ ∧
        ((d : ℝ) * (α + 1) < s → ∀ x ∈ unitCube d,
          |realBoxEval u x - jacobiProj d α N (realBoxEval u) x| ≤
            C₂ * Real.exp s * Real.sqrt ((d : ℝ) / (2 * s)) *
              (N : ℝ) ^ (-s + (d : ℝ) * (α + 1)) * ‖u‖) := by
  obtain ⟨C₁, hC₁, hL2⟩ := sobolev_jacobiProj_L2_error d hα
  obtain ⟨C₂, hC₂, hsup⟩ := sobolev_jacobiProj_sup_error d hα
  exact ⟨C₁, C₂, hC₁, hC₂, fun {s} hs {N} hN hlog u ↦
    ⟨hL2 hs hN hlog u, fun _ x hx ↦ hsup hs hN hlog u x hx⟩⟩

/-! ### Source Erratum Disproof (`not_theorem4_literal_missing_norm`) -/

private lemma quadratic_second_diff_eq {p : Polynomial ℝ} (hp : p.natDegree ≤ 2) :
    (p.eval (1 / 8) - 2 * p.eval (1 / 4) + p.eval (3 / 8)) -
      (p.eval (1 / 4) - 2 * p.eval (3 / 8) + p.eval (1 / 2)) = 0 := by
  have hrep : ∀ t : ℝ, p.eval t = p.coeff 0 + p.coeff 1 * t + p.coeff 2 * t ^ 2 := fun t ↦ by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i =
        ∑ i ∈ Finset.range 3, p.coeff i * t ^ i := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
      rw [Finset.mem_range, not_lt] at hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
    rw [← Polynomial.coe_evalRingHom t, map_sum]
    simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  simp_rw [hrep]; ring

/-- **Source Erratum Disproof (Theorem 4, `\eqref{Eq3.20}` omitting `‖f‖_{H^{s+d/2}}`)**:
at `d = 1, α = -1/2, s = 1/2, N = 2`, the real periodic mode `f(x) = cos(2π x)` satisfies
`PeriodicBox.conj u₀ = u₀` and `2 / log 2 ≥ (1/2 + 1 + 1/2) / log 2`, yet `f - π₂ f ≠ 0` so
scaling `u := c • u₀` refutes every unnormalized bound `C * √(1 / (2s)) * N ^ (-s)`. -/
theorem not_theorem4_literal_missing_norm :
    let d : ℕ := 1; let α : ℝ := -1 / 2; let s : ℝ := 1 / 2; let N : ℕ := 2
    let u₀ : PeriodicBox.PeriodicBoxSobolev (unitLen d) (s + (d : ℝ) / 2) :=
      PeriodicBox.single (unitLen d) (s + (d : ℝ) / 2) (fun _ ↦ 1) (1 / 2 : ℂ) +
      PeriodicBox.single (unitLen d) (s + (d : ℝ) / 2) (fun _ ↦ -1) (1 / 2 : ℂ)
    0 < s ∧ 2 ≤ N ∧ (s + (d : ℝ) + 1 / 2) / Real.log 2 ≤ (N : ℝ) / Real.log N ∧
      PeriodicBox.conj u₀ = u₀ ∧
      ∀ C : ℝ, ∃ u : PeriodicBox.PeriodicBoxSobolev (unitLen d) (s + (d : ℝ) / 2),
        PeriodicBox.conj u = u ∧
        C * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) <
          jacobiWeightedNorm d α
            (fun x ↦ realBoxEval u x - jacobiProj d α N (realBoxEval u) x) := by
  intro d α s N u₀
  have hα_gt : -1 < α := by norm_num [α]
  have hs_pos : 0 < s := by norm_num [s]
  have hlog : (s + (d : ℝ) + 1 / 2) / Real.log 2 ≤ (N : ℝ) / Real.log N := by
    norm_num [s, d, N]
  have hconj : PeriodicBox.conj u₀ = u₀ := by
    ext k
    simp only [u₀, PeriodicBox.conj_coeff, PeriodicBox.add_coeff, PeriodicBox.single_coeff]
    have h1 : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    by_cases hk1 : k = (fun _ : Fin d ↦ (1 : ℤ))
    · subst hk1
      have heq : -(fun _ : Fin d ↦ (1 : ℤ)) = fun _ ↦ -1 := funext fun _ ↦ by norm_num
      have hne1 : (fun _ : Fin d ↦ (-1 : ℤ)) ≠ fun _ ↦ 1 := fun h ↦ by
        have := congrFun h ⟨0, by norm_num [d]⟩; simp at this
      have hne2 : (fun _ : Fin d ↦ (1 : ℤ)) ≠ fun _ ↦ -1 := fun h ↦ by
        have := congrFun h ⟨0, by norm_num [d]⟩; simp at this
      rw [heq, ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne2, zero_add, add_zero, h1]
    · by_cases hk2 : k = (fun _ : Fin d ↦ (-1 : ℤ))
      · subst hk2
        have heq : -(fun _ : Fin d ↦ (-1 : ℤ)) = fun _ ↦ 1 := funext fun _ ↦ by norm_num
        have hne2 : (fun _ : Fin d ↦ (1 : ℤ)) ≠ fun _ ↦ -1 := fun h ↦ by
          have := congrFun h ⟨0, by norm_num [d]⟩; simp at this
        have hne3 : (fun _ : Fin d ↦ (-1 : ℤ)) ≠ fun _ ↦ 1 := fun h ↦ by
          have := congrFun h ⟨0, by norm_num [d]⟩; simp at this
        rw [heq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne2, ite_eq_right_iff.mpr fun h ↦ absurd h hne3,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add, add_zero, h1]
      · have hne1 : -k ≠ fun _ : Fin d ↦ (1 : ℤ) := fun h ↦ hk2 (funext fun j ↦ by
          have hj := congrFun h j; simp only [Pi.neg_apply] at hj; omega)
        have hne2 : -k ≠ fun _ : Fin d ↦ (-1 : ℤ) := fun h ↦ hk1 (funext fun j ↦ by
          have hj := congrFun h j; simp only [Pi.neg_apply] at hj; omega)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne2, ite_eq_right_iff.mpr fun h ↦ absurd h hk1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hk2, add_zero, map_zero]
  have heval0 : ∀ x : Fin 1 → ℝ, realBoxEval u₀ x = Real.cos (2 * Real.pi * x 0) := fun x ↦ by
    have htu : toUnitBox u₀ =
        PeriodicBox.single (fun j ↦ unitLen d j - zeroVec d j) (s + (d : ℝ) / 2) (fun _ ↦ 1)
          (1 / 2 : ℂ) +
        PeriodicBox.single (fun j ↦ unitLen d j - zeroVec d j) (s + (d : ℝ) / 2) (fun _ ↦ -1)
          (1 / 2 : ℂ) := by
      ext k; simp [u₀, toUnitBox_coeff, PeriodicBox.add_coeff, PeriodicBox.single_coeff]
    rw [realBoxEval_def, htu, PeriodicBox.eval_add (zeroVec d) (unitLen d) (by norm_num [s, d]),
      PeriodicBox.eval_single, PeriodicBox.eval_single, boxChar_eq_prod_1d, boxChar_eq_prod_1d,
      Fin.prod_univ_one, Fin.prod_univ_one, Complex.add_re, Complex.mul_re, Complex.mul_re]
    have h12 : (1 / 2 : ℂ).re = 1 / 2 ∧ (1 / 2 : ℂ).im = 0 := by norm_num
    rw [h12.1, h12.2, zero_mul, sub_zero, zero_mul, sub_zero,
      show 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x 0 : ℂ) =
        ((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show 2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * (x 0 : ℂ) =
        ((-(2 * Real.pi * x 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  let p : Polynomial ℝ := ∑ m : Fin 1 → Fin (N + 1),
    C (jacobiCoeff d α (realBoxEval u₀) (fun j ↦ (m j).val) /
      Real.sqrt (shiftedJacobiNormSq (α + 1) (α + 1) (m 0).val)) *
    shiftedJacobiPoly ℝ (α + 1) (α + 1) (m 0).val
  have hp_deg : p.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m _ ↦ ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [shiftedJacobiPoly_def]
    refine (Polynomial.natDegree_comp_le).trans ?_
    have h1 := Polynomial.natDegree_jacobiPoly_le ℝ (α + 1 - 1) (α + 1 - 1) (m 0).val
    have h2 : (C (2 : ℝ) * X - C (1 : ℝ)).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans
        Polynomial.natDegree_X_le) (by simp))
    have hm2 : (m 0).val ≤ 2 := by omega
    calc (jacobiPoly ℝ (α + 1 - 1) (α + 1 - 1) (m 0).val).natDegree *
            (C (2 : ℝ) * X - C (1 : ℝ)).natDegree
        ≤ (m 0).val * 1 := Nat.mul_le_mul h1 h2
      _ ≤ 2 := by omega
  have hp_eq : ∀ t : ℝ, jacobiProj d α N (realBoxEval u₀) (fun _ ↦ t) = p.eval t := fun t ↦ by
    rw [jacobiProj_def]
    dsimp only [d, α, N, p]
    rw [← Polynomial.coe_evalRingHom t, map_sum]
    simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, tensorJacobiBasis_def,
      Fin.prod_univ_one, normShiftedJacobi_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  let diff1d : ℝ → ℝ :=
    fun t ↦ realBoxEval u₀ (fun _ ↦ t) - jacobiProj d α N (realBoxEval u₀) (fun _ ↦ t)
  have hdiff_ne : (diff1d (1 / 8) - 2 * diff1d (1 / 4) + diff1d (3 / 8)) -
      (diff1d (1 / 4) - 2 * diff1d (3 / 8) + diff1d (1 / 2)) ≠ 0 := by
    have hp0 := quadratic_second_diff_eq hp_deg
    simp only [diff1d, hp_eq, heval0]
    have hpi1 : Real.cos (2 * Real.pi * (1 / 8)) = Real.sqrt 2 / 2 := by
      rw [show 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]
    have hpi2 : Real.cos (2 * Real.pi * (1 / 4)) = 0 := by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hpi3 : Real.cos (2 * Real.pi * (3 / 8)) = -(Real.sqrt 2 / 2) := by
      rw [show 2 * Real.pi * (3 / 8 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]
    have hpi4 : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
      rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 :=
      (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2))
    have hval : ((Real.cos (2 * Real.pi * (1 / 8)) - p.eval (1 / 8)) -
        2 * (Real.cos (2 * Real.pi * (1 / 4)) - p.eval (1 / 4)) +
        (Real.cos (2 * Real.pi * (3 / 8)) - p.eval (3 / 8))) -
        ((Real.cos (2 * Real.pi * (1 / 4)) - p.eval (1 / 4)) -
        2 * (Real.cos (2 * Real.pi * (3 / 8)) - p.eval (3 / 8)) +
        (Real.cos (2 * Real.pi * (1 / 2)) - p.eval (1 / 2))) = 1 - Real.sqrt 2 := by
      rw [hpi1, hpi2, hpi3, hpi4]; linarith
    linarith
  have hex_pt : ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, diff1d t₀ ≠ 0 := by
    by_contra! hzero
    have h1 := hzero (1 / 8) (by norm_num)
    have h2 := hzero (1 / 4) (by norm_num)
    have h3 := hzero (3 / 8) (by norm_num)
    have h4 := hzero (1 / 2) (by norm_num)
    apply hdiff_ne; rw [h1, h2, h3, h4]; norm_num
  obtain ⟨t₀, ht₀, hne₀⟩ := hex_pt
  let g1d : ℝ → ℝ := fun t ↦ diff1d t ^ 2 * omegaWeight α t
  have hg1d_cont : ContinuousAt g1d t₀ := by
    have hd_cont : Continuous diff1d := by
      have hsub : diff1d = fun t ↦ Real.cos (2 * Real.pi * t) - p.eval t := funext fun t ↦ by
        simp [diff1d, heval0, hp_eq]
      rw [hsub]
      exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub p.continuous
    have hw_cont : ContinuousAt (omegaWeight α) t₀ := by
      have heq : omegaWeight α = fun t ↦ t ^ α * (1 - t) ^ α := funext (omegaWeight_def α)
      rw [heq]
      exact (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl ht₀.1.ne')).mul
        (ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
          (Or.inl (sub_pos.mpr ht₀.2).ne'))
    exact (hd_cont.continuousAt.pow 2).mul hw_cont
  have hg1d_pos : 0 < g1d t₀ := by
    dsimp [g1d]; rw [omegaWeight_def]
    exact mul_pos (sq_pos_of_ne_zero hne₀) (mul_pos (Real.rpow_pos_of_pos ht₀.1 α)
      (Real.rpow_pos_of_pos (sub_pos.mpr ht₀.2) α))
  have hev : ∀ᶠ t in 𝓝 t₀, g1d t₀ / 2 < g1d t := hg1d_cont.eventually (lt_mem_nhds (by linarith))
  obtain ⟨r, hr_pos, hr_mem⟩ := Metric.mem_nhds_iff.mp hev
  set ε := min r (min (t₀ / 2) ((1 - t₀) / 2))
  have hε_pos : 0 < ε := lt_min hr_pos (lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2]))
  have hIcc_sub : Set.Icc (t₀ - ε) (t₀ + ε) ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦ by
    have h1 : ε ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ε ≤ (1 - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, ht₀.2]⟩
  have hint_Icc : IntegrableOn g1d (Set.Icc (0 : ℝ) 1) volume := by
    have hd_cont : Continuous diff1d := by
      have hsub : diff1d = fun t ↦ Real.cos (2 * Real.pi * t) - p.eval t := funext fun t ↦ by
        simp [diff1d, heval0, hp_eq]
      rw [hsub]
      exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub p.continuous
    exact integrable_continuousOn_mul_omegaWeight hα_gt (hd_cont.pow 2).continuousOn
  have hIcc_pos : 0 < ∫ t in Set.Icc (0 : ℝ) 1, g1d t := by
    let S : Set ℝ := Set.Icc (t₀ - ε / 2) (t₀ + ε / 2)
    have hS_sub : S ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
      hIcc_sub ⟨by linarith [ht.1, hε_pos], by linarith [ht.2, hε_pos]⟩
    have h_ball : ∀ t ∈ S, g1d t₀ / 2 ≤ g1d t := fun t ht ↦ by
      have hlt : dist t t₀ < r := by
        rw [Real.dist_eq]
        have h1 : |t - t₀| ≤ ε / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le (half_lt_self hε_pos) (min_le_left _ _))
      exact (hr_mem hlt).le
    have hint_S : IntegrableOn g1d S volume := hint_Icc.mono_set hS_sub
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ g1d t₀ / 2) S volume := by
      refine integrableOn_const (hs := ?_)
      simp [S, Real.volume_Icc]
    have hS_mono : ∫ _ in S, g1d t₀ / 2 ≤ ∫ t in S, g1d t :=
      setIntegral_mono_on hconst_int hint_S measurableSet_Icc h_ball
    have hS_val : ∫ _ in S, g1d t₀ / 2 = ε * (g1d t₀ / 2) := by
      have hlen : (t₀ + ε / 2) - (t₀ - ε / 2) = ε := by ring
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, hlen,
        ENNReal.toReal_ofReal hε_pos.le]
    have hnn_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g1d t := fun t ht ↦
      mul_nonneg (sq_nonneg _) (omegaWeight_nonneg ht.1 ht.2)
    have hmono_set : ∫ t in S, g1d t ≤ ∫ t in Set.Icc (0 : ℝ) 1, g1d t :=
      setIntegral_mono_set hint_Icc
        ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hnn_Icc t ht)
        (Filter.Eventually.of_forall fun _ h ↦ hS_sub h)
    linarith [mul_pos hε_pos (half_pos hg1d_pos)]
  let err₀ : (Fin 1 → ℝ) → ℝ := fun x ↦ realBoxEval u₀ x - jacobiProj 1 α N (realBoxEval u₀) x
  have hnormSq_eq : jacobiWeightedNormSq 1 α err₀ = ∫ t in Set.Icc (0 : ℝ) 1, g1d t := by
    rw [jacobiWeightedNormSq_def, unitCube_def, MeasureTheory.volume_pi,
      MeasureTheory.Measure.restrict_pi_pi]
    have hprod : (fun x : Fin 1 → ℝ ↦ (err₀ x) ^ 2 * tensorWeight 1 α x) =
        fun x : Fin 1 → ℝ ↦ ∏ j : Fin 1, g1d (x j) := funext fun x ↦ by
      have hx_eq : x = fun _ ↦ x 0 := funext fun j ↦ by rw [Fin.eq_zero j]
      rw [Fin.prod_univ_one]
      dsimp only [g1d, err₀, diff1d]
      conv_lhs => rw [hx_eq]
      rw [tensorWeight_def, Fin.prod_univ_one]
    rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod (fun _ t ↦ g1d t)]
    exact Fin.prod_univ_one _
  have herr₀_pos : 0 < jacobiWeightedNorm d α err₀ := by
    rw [jacobiWeightedNorm_def]
    exact Real.sqrt_pos.mpr (hnormSq_eq ▸ hIcc_pos)
  refine ⟨hs_pos, by omega, hlog, hconj, fun C ↦ ?_⟩
  let c : ℝ := (|C| * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) + 1) /
    jacobiWeightedNorm d α err₀
  have hc_pos : 0 < c := by positivity
  refine ⟨(c : ℂ) • u₀, ?_, ?_⟩
  · ext k
    rw [PeriodicBox.conj_coeff, PeriodicBox.smul_coeff, PeriodicBox.smul_coeff,
      map_mul, Complex.conj_ofReal, ← PeriodicBox.conj_coeff, hconj]
  · have herr_smul : (fun x ↦ realBoxEval ((c : ℂ) • u₀) x -
        jacobiProj d α N (realBoxEval ((c : ℂ) • u₀)) x) = fun x ↦ c * err₀ x := funext fun x ↦ by
      have hre : realBoxEval ((c : ℂ) • u₀) = fun y ↦ c * realBoxEval u₀ y :=
        funext (realBoxEval_smul c u₀)
      rw [hre, jacobiProj_smul]
      dsimp only [err₀, d, α, N]
      ring
    have hnorm_smul : jacobiWeightedNorm d α (fun x ↦ c * err₀ x) =
        c * jacobiWeightedNorm d α err₀ := by
      rw [jacobiWeightedNorm_def, jacobiWeightedNormSq_def,
        show (fun x ↦ (c * err₀ x) ^ 2 * tensorWeight d α x) =
          fun x ↦ c ^ 2 * (err₀ x ^ 2 * tensorWeight d α x) by ext x; ring,
        integral_const_mul, ← jacobiWeightedNormSq_def,
        Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le, jacobiWeightedNorm_def]
    rw [herr_smul, hnorm_smul]
    have hval : c * jacobiWeightedNorm d α err₀ =
        |C| * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) + 1 :=
      div_mul_cancel₀ _ herr₀_pos.ne'
    have hleC : C * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) ≤
        |C| * Real.sqrt ((d : ℝ) / (2 * s)) * (N : ℝ) ^ (-s) := by
      gcongr; exact le_abs_self C
    linarith

end Papers.arxiv_2202_01283
