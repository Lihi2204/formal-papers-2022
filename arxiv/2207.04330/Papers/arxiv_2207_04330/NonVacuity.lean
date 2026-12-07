module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Sharayu Moharir, Gauri
   Joshi, "Multi-Model Federated Learning with Provable Guarantees", arXiv:2207.04330 (v6),
   https://arxiv.org/abs/2207.04330. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04330.GainAndExamples
public import Papers.arxiv_2207_04330.MFARR
public import Papers.arxiv_2207_04330.MFARand
public import Papers.arxiv_2207_04330.SimFramework

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

Constructs an explicit non-degenerate 2-model, 2-client, 2-sample-per-client multi-model federated
learning instance on `EuclideanSpace ℝ (Fin 2)` with distinct nonzero client minimizers and
strictly positive heterogeneity gap `Γ^(m) = 1 / 2 > 0`, and proves unconditionally that all
standing and local hypotheses of Theorems 1, 2, and 3 (`thm1`, `thm1_max`, `thm2`, `corr1`, `thm3`)
hold simultaneously alongside the Section 6.1 quadratic simulation model (`SimFramework`).

## Main declarations

* `Papers.arxiv_2207_04330.WitnessSpace`,
  `Papers.arxiv_2207_04330.witnessFSample`,
  `Papers.arxiv_2207_04330.witnessGradSample`,
  `Papers.arxiv_2207_04330.witnessW₀`:
  concrete non-degenerate 2D multi-model federated learning instance.
* `Papers.arxiv_2207_04330.joint_nonvacuity_witness`:
  unconditional theorem certifying joint satisfaction of all standing and local hypotheses of
  `thm1`, `thm1_max`, `thm2`, `corr1`, `thm3` (`E = 2` and `E = 1`), and `SimFramework`.

## Source correspondence

* `samplepaper.tex` (`arXiv:2207.04330v6`), Sections 2–6 (`assump1`–`assump4`, `thm1`, `thm2`,
  `corr1`, `thm3`, `eqn3`–`eqn8`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_04330

/-! ### Concrete non-degenerate 2D multi-model FL witness -/

section WitnessConstruction

/-- Two-dimensional Euclidean Hilbert space for the concrete non-vacuity witness. -/
abbrev WitnessSpace : Type := EuclideanSpace ℝ (Fin 2)

/-- Per-sample target center `c_{k,y}^(m) ∈ ℝ^2` (`M = 2, N = 2, calN = 2`):
for model `m`, client `0` has samples `(2 e_m, 0)` and client `1` has samples `(-2 e_m, 0)`. -/
def witnessCenter (m k y : Fin 2) : WitnessSpace :=
  if y.1 = 0 then EuclideanSpace.single m (if k.1 = 0 then (2 : ℝ) else (-2 : ℝ)) else 0

/-- Evaluates `witnessCenter` at sample `y = 0`. -/
@[simp]
theorem witnessCenter_zero (m k : Fin 2) :
    witnessCenter m k 0 =
      EuclideanSpace.single m (if k.1 = 0 then (2 : ℝ) else (-2 : ℝ)) := by
  simp [witnessCenter]

/-- Evaluates `witnessCenter` at sample `y = 1`. -/
@[simp]
theorem witnessCenter_one (m k : Fin 2) : witnessCenter m k 1 = 0 := by
  simp [witnessCenter]

/-- Every per-sample target center has Euclidean norm at most `2`. -/
theorem norm_witnessCenter_le_two (m k y : Fin 2) : ‖witnessCenter m k y‖ ≤ 2 := by
  fin_cases y
  · change ‖witnessCenter m k 0‖ ≤ 2
    rw [witnessCenter_zero, PiLp.norm_single, Real.norm_eq_abs]
    split_ifs <;> norm_num
  · change ‖witnessCenter m k 1‖ ≤ 2
    simp

/-- Per-client empirical mean center `c̄_k^(m) = (1 / 2) • (c_{k,0}^(m) + c_{k,1}^(m))`. -/
def witnessClientCenter (m k : Fin 2) : WitnessSpace :=
  EuclideanSpace.single m (if k.1 = 0 then (1 : ℝ) else (-1 : ℝ))

/-- Client `0` and client `1` have distinct empirical centers. -/
theorem witnessClientCenter_zero_ne_one (m : Fin 2) :
    witnessClientCenter m 0 ≠ witnessClientCenter m 1 := by
  intro h
  have hcoord := congrArg (fun v : WitnessSpace ↦ v m) h
  simp [witnessClientCenter] at hcoord
  norm_num at hcoord

/-- The empirical client centers sum to zero across the two clients. -/
theorem witnessClientCenter_sum (m : Fin 2) :
    witnessClientCenter m 0 + witnessClientCenter m 1 = 0 := by
  ext i
  by_cases hi : i = m
  · subst hi
    simp [witnessClientCenter]
  · simp [witnessClientCenter, hi]

/-- Per-sample quadratic loss `f_{k,y}^(m)(w) = (1 / 2) * ‖w - c_{k,y}^(m)‖ ^ 2`. -/
def witnessFSample (m k y : Fin 2) (w : WitnessSpace) : ℝ :=
  (1 / 2 : ℝ) * ‖w - witnessCenter m k y‖ ^ 2

/-- Evaluates `witnessFSample`. -/
@[simp]
theorem witnessFSample_apply (m k y : Fin 2) (w : WitnessSpace) :
    witnessFSample m k y w = (1 / 2 : ℝ) * ‖w - witnessCenter m k y‖ ^ 2 := by
  rfl

/-- Per-sample gradient `∇f_{k,y}^(m)(w) = w - c_{k,y}^(m)`. -/
def witnessGradSample (m k y : Fin 2) (w : WitnessSpace) : WitnessSpace :=
  w - witnessCenter m k y

/-- Evaluates `witnessGradSample`. -/
@[simp]
theorem witnessGradSample_apply (m k y : Fin 2) (w : WitnessSpace) :
    witnessGradSample m k y w = w - witnessCenter m k y := by
  rfl

/-- Initial weight vector `w₀ m = 2 e_m` (`‖w₀ m‖ = 2`). -/
def witnessW₀ (m : Fin 2) : WitnessSpace :=
  EuclideanSpace.single m (2 : ℝ)

/-- Euclidean norm of `witnessW₀ m` is `2`. -/
theorem norm_witnessW₀ (m : Fin 2) : ‖witnessW₀ m‖ = 2 := by
  rw [witnessW₀, PiLp.norm_single, Real.norm_eq_abs]
  norm_num

/-- Fréchet derivative of `witnessFSample m k y` equals `innerSL ℝ (witnessGradSample m k y w)`. -/
theorem hasFDerivAt_witnessFSample (m k y : Fin 2) (w : WitnessSpace) :
    HasFDerivAt (witnessFSample m k y) (innerSL ℝ (witnessGradSample m k y w)) w := by
  have h1 : HasFDerivAt (fun x : WitnessSpace ↦ x - witnessCenter m k y)
      (ContinuousLinearMap.id ℝ WitnessSpace) w :=
    (hasFDerivAt_id w).sub_const (witnessCenter m k y)
  have h2 : HasFDerivAt (fun x : WitnessSpace ↦ ‖x - witnessCenter m k y‖ ^ 2)
      ((2 • innerSL ℝ (w - witnessCenter m k y)).comp
        (ContinuousLinearMap.id ℝ WitnessSpace)) w :=
    HasFDerivAt.comp (g := fun z : WitnessSpace ↦ ‖z‖ ^ 2) w
      (hasStrictFDerivAt_norm_sq (w - witnessCenter m k y)).hasFDerivAt h1
  have h3 := h2.const_mul (1 / 2 : ℝ)
  refine h3.congr_fderiv ?_
  ext v
  simp [witnessGradSample_apply]

/-- Closed-form client gradient `∇F_k^(m)(w) = w - witnessClientCenter m k`. -/
theorem clientGrad_witnessGradSample (m k : Fin 2) (w : WitnessSpace) :
    clientGrad witnessGradSample m k w = w - witnessClientCenter m k := by
  rw [clientGrad_apply, Fin.sum_univ_two]
  simp only [Nat.cast_ofNat, witnessGradSample_apply, witnessCenter_zero, witnessCenter_one,
    sub_zero]
  ext i
  by_cases hi : i = m
  · subst hi
    fin_cases k <;> simp [witnessClientCenter] <;> ring
  · simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.single_apply, smul_eq_mul,
      witnessClientCenter, hi, ↓reduceIte]
    ring

/-- Closed-form global gradient `∇F^(m)(w) = w`. -/
theorem globalGrad_witnessGradSample (m : Fin 2) (w : WitnessSpace) :
    globalGrad witnessGradSample m w = w := by
  rw [globalGrad_apply, Fin.sum_univ_two, clientGrad_witnessGradSample,
    clientGrad_witnessGradSample]
  have hsum : (w - witnessClientCenter m 0) + (w - witnessClientCenter m 1) = (2 : ℝ) • w := by
    have h0 := witnessClientCenter_sum m
    calc
      (w - witnessClientCenter m 0) + (w - witnessClientCenter m 1)
        = (w + w) - (witnessClientCenter m 0 + witnessClientCenter m 1) := by abel
      _ = (2 : ℝ) • w := by rw [h0, sub_zero, two_smul]
  rw [hsum, smul_smul]
  norm_num

private lemma strongConvexOn_half_norm_sub_sq (c : WitnessSpace) :
    StrongConvexOn Set.univ (1 : ℝ) (fun w : WitnessSpace ↦ (1 / 2 : ℝ) * ‖w - c‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hfun : (fun w : WitnessSpace ↦ (1 / 2 : ℝ) * ‖w - c‖ ^ 2 - (1 : ℝ) / 2 * ‖w‖ ^ 2) =
      (fun w : WitnessSpace ↦ -⟪w, c⟫ + (1 / 2 : ℝ) * ‖c‖ ^ 2) := by
    ext w
    rw [norm_sub_sq_real]
    ring
  rw [hfun]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have h1 : a * ((1 / 2 : ℝ) * ‖c‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖c‖ ^ 2) =
      (1 / 2 : ℝ) * ‖c‖ ^ 2 := by
    calc
      a * ((1 / 2 : ℝ) * ‖c‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖c‖ ^ 2)
        = (a + b) * ((1 / 2 : ℝ) * ‖c‖ ^ 2) := by ring
      _ = (1 / 2 : ℝ) * ‖c‖ ^ 2 := by rw [hab, one_mul]
  linarith

/-- Assumption 1 holds for `witnessFSample` with `μ = 1`. -/
theorem isStrongConvexClients_witnessFSample :
    IsStrongConvexClients (1 : ℝ) witnessFSample := by
  refine isStrongConvexClients_iff.mpr ⟨zero_lt_one, fun m k ↦ ?_⟩
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [clientLoss_apply, clientLoss_apply, clientLoss_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Nat.cast_ofNat, smul_eq_mul, witnessFSample_apply]
  have h0 := (strongConvexOn_half_norm_sub_sq (witnessCenter m k 0)).2
    (mem_univ x) (mem_univ y) ha hb hab
  have h1 := (strongConvexOn_half_norm_sub_sq (witnessCenter m k 1)).2
    (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h0 h1
  linarith

/-- Assumption 2 holds for `(witnessFSample, witnessGradSample)` with `L = 1`. -/
theorem hasLipschitzGradClients_witnessFSample :
    HasLipschitzGradClients (1 : ℝ) witnessFSample witnessGradSample := by
  refine hasLipschitzGradClients_iff.mpr ⟨zero_lt_one, hasFDerivAt_witnessFSample, fun m k ↦ ?_⟩
  refine ⟨zero_le_one, hasFDerivAt_clientLoss hasFDerivAt_witnessFSample m k, fun x y ↦ ?_⟩
  rw [clientGrad_witnessGradSample, clientGrad_witnessGradSample, sub_sub_sub_cancel_right,
    one_mul]

/-- Assumption 4 holds for `witnessGradSample` with `β₁ = 2` and `β₂ = 2`. -/
theorem hasPerSampleGradBound_witnessGradSample :
    HasPerSampleGradBound (fun _ ↦ 2) (fun _ ↦ 2) witnessGradSample := by
  refine hasPerSampleGradBound_iff.mpr ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun m k y w ↦ ?_⟩
  rw [witnessGradSample_apply, clientGrad_witnessGradSample]
  have hsplit : w - witnessCenter m k y =
      (w - witnessClientCenter m k) + (witnessClientCenter m k - witnessCenter m k y) := by
    abel
  have hsq : ‖w - witnessCenter m k y‖ ^ 2 ≤
      2 * ‖w - witnessClientCenter m k‖ ^ 2 +
        2 * ‖witnessClientCenter m k - witnessCenter m k y‖ ^ 2 := by
    rw [hsplit]
    have htri := norm_add_le (w - witnessClientCenter m k)
      (witnessClientCenter m k - witnessCenter m k y)
    have h1 := (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 htri
    nlinarith [sq_nonneg (‖w - witnessClientCenter m k‖ -
      ‖witnessClientCenter m k - witnessCenter m k y‖)]
  have hdiff_norm : ‖witnessClientCenter m k - witnessCenter m k y‖ = 1 := by
    fin_cases k <;> fin_cases y
    · change ‖witnessClientCenter m 0 - witnessCenter m 0 0‖ = 1
      have hsub : witnessClientCenter m 0 - witnessCenter m 0 0 =
          EuclideanSpace.single m (-1 : ℝ) := by
        ext i
        by_cases hi : i = m <;> simp [witnessClientCenter, witnessCenter, hi]
        norm_num
      rw [hsub, PiLp.norm_single, Real.norm_eq_abs]
      norm_num
    · change ‖witnessClientCenter m 0 - witnessCenter m 0 1‖ = 1
      simp [witnessClientCenter, witnessCenter, PiLp.norm_single]
    · change ‖witnessClientCenter m 1 - witnessCenter m 1 0‖ = 1
      have hsub : witnessClientCenter m 1 - witnessCenter m 1 0 =
          EuclideanSpace.single m (1 : ℝ) := by
        ext i
        by_cases hi : i = m <;> simp [witnessClientCenter, witnessCenter, hi]
        norm_num
      rw [hsub, PiLp.norm_single, Real.norm_eq_abs]
      norm_num
    · change ‖witnessClientCenter m 1 - witnessCenter m 1 1‖ = 1
      simp [witnessClientCenter, witnessCenter, PiLp.norm_single]
  rw [hdiff_norm] at hsq
  linarith

/-- The unique global minimizer of `witnessFSample m` is `0`. -/
theorem globalMinimizer_witnessFSample (m : Fin 2) :
    globalMinimizer witnessFSample m = 0 := by
  have hconv := isStrongConvexClients_witnessFSample
  have hsm := hasLipschitzGradClients_witnessFSample
  have hmin0 : IsMinOn (globalLoss witnessFSample m) univ 0 := by
    intro y _
    have hd := (hasLipschitzGrad_globalLoss (by omega : 1 ≤ 2) hsm m).hasFDerivAt 0
    have htan :=
      (strongConvexOn_globalLoss (by omega : 1 ≤ 2) hconv m).add_inner_add_half_le_of_hasFDerivAt
        hd y
    rw [globalGrad_witnessGradSample, inner_zero_left, add_zero] at htan
    have hnn : 0 ≤ (1 : ℝ) / 2 * ‖y - 0‖ ^ 2 := by positivity
    exact (le_add_of_nonneg_right hnn).trans htan
  exact (eq_globalMinimizer_of_isMinOn (by omega : 1 ≤ 2) hconv hsm m hmin0).symm

/-- The unique local minimizer of `witnessFSample m k` is `witnessClientCenter m k`. -/
theorem clientMinimizer_witnessFSample (m k : Fin 2) :
    clientMinimizer witnessFSample m k = witnessClientCenter m k := by
  have hconv := isStrongConvexClients_witnessFSample
  have hsm := hasLipschitzGradClients_witnessFSample
  have hminc : IsMinOn (clientLoss witnessFSample m k) univ (witnessClientCenter m k) := by
    intro y _
    have hd := (hsm.hasLipschitzGrad m k).hasFDerivAt (witnessClientCenter m k)
    have htan := (hconv.strongConvexOn m k).add_inner_add_half_le_of_hasFDerivAt hd y
    rw [clientGrad_witnessGradSample, sub_self, inner_zero_left, add_zero] at htan
    have hnn : 0 ≤ (1 : ℝ) / 2 * ‖y - witnessClientCenter m k‖ ^ 2 := by positivity
    exact (le_add_of_nonneg_right hnn).trans htan
  obtain ⟨u, _, hu_uniq⟩ := existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad
    hconv.pos hsm.pos (hconv.strongConvexOn m k) (hsm.hasLipschitzGrad m k)
  exact (hu_uniq _ (clientMinimizer_isMinOn hconv hsm m k)).trans (hu_uniq _ hminc).symm

/-- Each client loss evaluated at `0` equals `1`. -/
theorem clientLoss_witnessFSample_zero (m k : Fin 2) :
    clientLoss witnessFSample m k 0 = 1 := by
  rw [clientLoss_apply, Fin.sum_univ_two]
  simp only [Nat.cast_ofNat, witnessFSample_apply, zero_sub, norm_neg, witnessCenter_zero,
    witnessCenter_one, PiLp.norm_single, norm_zero]
  fin_cases k <;> norm_num

/-- Each client loss evaluated at its own minimizer equals `1 / 2`. -/
theorem clientLoss_witnessFSample_clientMinimizer (m k : Fin 2) :
    clientLoss witnessFSample m k (clientMinimizer witnessFSample m k) = 1 / 2 := by
  rw [clientMinimizer_witnessFSample, clientLoss_apply, Fin.sum_univ_two]
  simp only [Nat.cast_ofNat, witnessFSample_apply, witnessClientCenter, witnessCenter_zero,
    witnessCenter_one, sub_zero, PiLp.norm_single]
  fin_cases k
  · have hsub : EuclideanSpace.single m (1 : ℝ) - EuclideanSpace.single m (2 : ℝ) =
        EuclideanSpace.single m (-1 : ℝ) := by
      ext i
      by_cases hi : i = m <;> simp [hi]
      norm_num
    simp only [↓reduceIte, hsub, PiLp.norm_single]
    norm_num
  · have hsub : EuclideanSpace.single m (-1 : ℝ) - EuclideanSpace.single m (-2 : ℝ) =
        EuclideanSpace.single m (1 : ℝ) := by
      ext i
      by_cases hi : i = m <;> simp [hi]
      norm_num
    simp only [one_ne_zero, ↓reduceIte, hsub, PiLp.norm_single]
    norm_num

/-- The heterogeneity gap of `witnessFSample` is `1 / 2 > 0`. -/
theorem heterogeneityGap_witnessFSample (m : Fin 2) :
    heterogeneityGap witnessFSample m = 1 / 2 := by
  rw [heterogeneityGap_def, globalMinimizer_witnessFSample, globalLoss_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, clientLoss_witnessFSample_zero,
    clientLoss_witnessFSample_zero, clientLoss_witnessFSample_clientMinimizer,
    clientLoss_witnessFSample_clientMinimizer]
  norm_num

/-! ### Ball invariance `‖u‖ ≤ 2` along trajectories and Assumption 3 -/

/-- Any point in the closed ball `‖u‖ ≤ 2` satisfies `HasBoundedStochGradAt` with `G = 4` for any
nonempty batch size `1 ≤ s`. -/
theorem hasBoundedStochGradAt_witnessGradSample_of_norm_le_two (m k : Fin 2) {s : ℕ}
    (hs1 : 1 ≤ s) {u : WitnessSpace} (hu : ‖u‖ ≤ 2) :
    HasBoundedStochGradAt witnessGradSample m k s 4 u := by
  refine hasBoundedStochGradAt_iff.mpr ⟨by norm_num, ?_⟩
  by_cases hsN : s ≤ 2
  · have hpos : (0 : ℝ) < Nat.choose 2 s := Nat.cast_pos.mpr (Nat.choose_pos hsN)
    have hcard : ((Finset.univ : Finset (Fin 2)).powersetCard s).card = Nat.choose 2 s := by
      simp [Finset.card_powersetCard, Finset.card_univ]
    have hterm : ∀ ξ ∈ (Finset.univ : Finset (Fin 2)).powersetCard s,
        ‖miniBatchGrad witnessGradSample m k ξ u‖ ^ 2 ≤ (4 : ℝ) ^ 2 := by
      intro ξ hξ
      have hξcard : ξ.card = s := (Finset.mem_powersetCard.mp hξ).2
      have hξpos : (0 : ℝ) < ξ.card := by exact_mod_cast (hξcard ▸ hs1)
      rw [miniBatchGrad_apply]
      have hmb : ‖(#ξ : ℝ)⁻¹ • ∑ y ∈ ξ, witnessGradSample m k y u‖ ≤ 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hsum : ‖∑ y ∈ ξ, witnessGradSample m k y u‖ ≤ ∑ _y ∈ ξ, (4 : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
          rw [witnessGradSample_apply]
          exact (norm_sub_le _ _).trans (by linarith [norm_witnessCenter_le_two m k y])
        rw [Finset.sum_const, nsmul_eq_mul] at hsum
        calc
          (#ξ : ℝ)⁻¹ * ‖∑ y ∈ ξ, witnessGradSample m k y u‖
            ≤ (#ξ : ℝ)⁻¹ * ((#ξ : ℝ) * 4) :=
                mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 4 := by field_simp [hξpos.ne']
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 hmb
    calc
      (Nat.choose 2 s : ℝ)⁻¹ *
          ∑ ξ ∈ (Finset.univ : Finset (Fin 2)).powersetCard s,
            ‖miniBatchGrad witnessGradSample m k ξ u‖ ^ 2
        ≤ (Nat.choose 2 s : ℝ)⁻¹ *
            ∑ _ξ ∈ (Finset.univ : Finset (Fin 2)).powersetCard s, (4 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = (4 : ℝ) ^ 2 := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hpos.ne', one_mul]
  · have hzero : Nat.choose 2 s = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hzero]

/-- One local SGD step with `0 ≤ η ≤ 1` and nonempty batch preserves `‖u‖ ≤ 2`. -/
theorem norm_localSDGIter_step_le_two (m k : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {B : Finset (Fin 2)} (hB : B.Nonempty) {u : WitnessSpace} (hu : ‖u‖ ≤ 2) :
    ‖u - η • miniBatchGrad witnessGradSample m k B u‖ ≤ 2 := by
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have heq : u - η • miniBatchGrad witnessGradSample m k B u =
      (1 - η) • u + η • ((#B : ℝ)⁻¹ • ∑ y ∈ B, witnessCenter m k y) := by
    rw [miniBatchGrad_apply]
    simp only [witnessGradSample_apply, Finset.sum_sub_distrib, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hBpos.ne', one_smul,
      sub_smul]
    abel
  have havg : ‖(#B : ℝ)⁻¹ • ∑ y ∈ B, witnessCenter m k y‖ ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsum : ‖∑ y ∈ B, witnessCenter m k y‖ ≤ ∑ _y ∈ B, (2 : ℝ) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ norm_witnessCenter_le_two m k y)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    calc
      (#B : ℝ)⁻¹ * ‖∑ y ∈ B, witnessCenter m k y‖
        ≤ (#B : ℝ)⁻¹ * ((#B : ℝ) * 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 := by field_simp [hBpos.ne']
  rw [heq]
  calc
    ‖(1 - η) • u + η • ((#B : ℝ)⁻¹ • ∑ y ∈ B, witnessCenter m k y)‖
      ≤ ‖(1 - η) • u‖ + ‖η • ((#B : ℝ)⁻¹ • ∑ y ∈ B, witnessCenter m k y)‖ := norm_add_le _ _
    _ = (1 - η) * ‖u‖ + η * ‖(#B : ℝ)⁻¹ • ∑ y ∈ B, witnessCenter m k y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hη1),
            Real.norm_of_nonneg hη0]
    _ ≤ (1 - η) * 2 + η * 2 := by nlinarith
    _ = 2 := by ring

/-- Every iterate of `localSDGIter` stays inside `‖u‖ ≤ 2` when `0 ≤ η ≤ 1`. -/
theorem norm_localSDGIter_le_two (m k : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {ξ : ℕ → Finset (Fin 2)} (hξ : ∀ q : ℕ, (ξ q).Nonempty) {wInit : WitnessSpace}
    (hw : ‖wInit‖ ≤ 2) (q : ℕ) :
    ‖localSDGIter witnessGradSample m k η ξ wInit q‖ ≤ 2 := by
  induction q with
  | zero =>
      rw [localSDGIter_zero]
      exact hw
  | succ q ih =>
      rw [localSDGIter_succ]
      exact norm_localSDGIter_step_le_two m k hη0 hη1 (hξ q) ih

private lemma nonempty_localBatchAt {calN E : ℕ} (hcal : 1 ≤ calN)
    {sVal : ℕ} (hs1 : 1 ≤ sVal) (ξ : Fin E → MiniBatch calN sVal) (q : ℕ) :
    (localBatchAt (fun j ↦ (ξ j).1) q).Nonempty := by
  by_cases hq : q < E
  · rw [localBatchAt_of_lt _ hq, ← Finset.card_pos, (Finset.mem_powersetCard.mp (ξ ⟨q, hq⟩).2).2]
    exact hs1
  · rw [localBatchAt_of_not_lt _ hq, ← Finset.card_pos, Finset.card_univ, Fintype.card_fin]
    exact hcal

/-- Every iterate of `mfaRandSeq` with `β = 2, γ = 8` stays in `‖w‖ ≤ 2`. -/
theorem norm_mfaRandSeq_le_two {s : ℕ → ℕ} (hs1 : ∀ r : ℕ, 1 ≤ s r)
    (r : ℕ) (ω : RandTraj 2 1 2 2 s) (m : Fin 2) :
    ‖mfaRandSeq witnessGradSample (mfaRandStepsize 2 8) witnessW₀ r ω m‖ ≤ 2 := by
  induction r with
  | zero =>
      rw [mfaRandSeq_zero]
      exact (norm_witnessW₀ m).le
  | succ r ih =>
      rw [mfaRandSeq_succ]
      have hη0 : 0 ≤ mfaRandStepsize 2 8 (r + 1) := by
        rw [mfaRandStepsize_apply]; positivity
      have hη1 : mfaRandStepsize 2 8 (r + 1) ≤ 1 := by
        rw [mfaRandStepsize_apply]
        have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        rw [div_le_one (by linarith)]
        push_cast
        linarith
      have hsub_card : (subsetOfPerm (ω r).perm ((ω r).matchPerm m)).card = 1 :=
        card_subsetOfPerm _ _
      simp only [Nat.cast_one, inv_one, one_smul]
      calc
        ‖∑ k ∈ subsetOfPerm (ω r).perm ((ω r).matchPerm m),
            localSDGIter witnessGradSample m k (mfaRandStepsize 2 8 (r + 1))
              (localBatchAt (fun p ↦ ((ω r).batches k p).1))
              (mfaRandSeq witnessGradSample (mfaRandStepsize 2 8) witnessW₀ r ω m) 2‖
          ≤ ∑ _k ∈ subsetOfPerm (ω r).perm ((ω r).matchPerm m), (2 : ℝ) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
              exact norm_localSDGIter_le_two m k hη0 hη1
                (nonempty_localBatchAt (by omega) (hs1 r) ((ω r).batches k)) ih 2
        _ = 2 := by rw [Finset.sum_const, hsub_card, one_smul]

/-- Every subround iterate of `mfaRRSubroundSeq` stays in `‖w‖ ≤ 2` when `0 ≤ αVal ≤ 1`. -/
theorem norm_mfaRRSubroundSeq_le_two {sFrame : Fin 2 → ℕ} (hs1 : ∀ i : Fin 2, 1 ≤ sFrame i)
    {αVal : ℝ} (hα0 : 0 ≤ αVal) (hα1 : αVal ≤ 1)
    (f : RRFrameOutcome 2 1 2 2 sFrame) {wInit : Fin 2 → WitnessSpace}
    (hw : ∀ m : Fin 2, ‖wInit m‖ ≤ 2) (i : ℕ) (m : Fin 2) :
    ‖mfaRRSubroundSeq witnessGradSample αVal f wInit i m‖ ≤ 2 := by
  induction i with
  | zero =>
      rw [mfaRRSubroundSeq_zero]
      exact hw m
  | succ i ih =>
      by_cases hi : i < 2
      · rw [mfaRRSubroundSeq_succ_lt witnessGradSample αVal f wInit hi m]
        dsimp only
        have hcard : (mfaRRSubset f.perm ⟨i, hi⟩ m).card = 1 := card_mfaRRSubset _ _ _
        obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard
        rw [hk₀, Finset.sum_singleton]
        push_cast
        have hloc : ‖localSDGIter witnessGradSample m k₀ αVal
            (localBatchAt (fun p ↦ (f.batches ⟨i, hi⟩ k₀ p).1))
            (mfaRRSubroundSeq witnessGradSample αVal f wInit i m) 2‖ ≤ 2 :=
          norm_localSDGIter_le_two m k₀ hα0 hα1
            (nonempty_localBatchAt (by omega) (hs1 ⟨i, hi⟩) (f.batches ⟨i, hi⟩ k₀)) ih 2
        have hrew : mfaRRSubroundSeq witnessGradSample αVal f wInit i m -
            ((2 * 1 : ℝ)⁻¹ • (mfaRRSubroundSeq witnessGradSample αVal f wInit i m -
              localSDGIter witnessGradSample m k₀ αVal
                (localBatchAt (fun p ↦ (f.batches ⟨i, hi⟩ k₀ p).1))
                (mfaRRSubroundSeq witnessGradSample αVal f wInit i m) 2)) =
            (1 / 2 : ℝ) • mfaRRSubroundSeq witnessGradSample αVal f wInit i m +
              (1 / 2 : ℝ) • localSDGIter witnessGradSample m k₀ αVal
                (localBatchAt (fun p ↦ (f.batches ⟨i, hi⟩ k₀ p).1))
                (mfaRRSubroundSeq witnessGradSample αVal f wInit i m) 2 := by
          module
        rw [hrew]
        calc
          ‖(1 / 2 : ℝ) • mfaRRSubroundSeq witnessGradSample αVal f wInit i m +
              (1 / 2 : ℝ) • localSDGIter witnessGradSample m k₀ αVal
                (localBatchAt (fun p ↦ (f.batches ⟨i, hi⟩ k₀ p).1))
                (mfaRRSubroundSeq witnessGradSample αVal f wInit i m) 2‖
            ≤ (1 / 2 : ℝ) * ‖mfaRRSubroundSeq witnessGradSample αVal f wInit i m‖ +
                (1 / 2 : ℝ) * ‖localSDGIter witnessGradSample m k₀ αVal
                  (localBatchAt (fun p ↦ (f.batches ⟨i, hi⟩ k₀ p).1))
                  (mfaRRSubroundSeq witnessGradSample αVal f wInit i m) 2‖ := by
                refine (norm_add_le _ _).trans ?_
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
          _ ≤ (1 / 2 : ℝ) * 2 + (1 / 2 : ℝ) * 2 := by linarith
          _ = 2 := by ring
      · rw [mfaRRSubroundSeq_succ_of_not_lt witnessGradSample αVal f wInit hi]
        exact ih

/-- Every frame boundary iterate of `mfaRRFrameSeq` with `β = 2, γ = 2` stays in `‖w‖ ≤ 2`. -/
theorem norm_mfaRRFrameSeq_le_two {sRound : ℕ → ℕ} (hs1 : ∀ t : ℕ, 1 ≤ sRound t)
    (l : ℕ) (ω : RRTraj 2 1 2 2 sRound) (m : Fin 2) :
    ‖mfaRRFrameSeq witnessGradSample (mfaRRFrameStepsize 2 2) witnessW₀ l ω m‖ ≤ 2 := by
  revert m
  induction l with
  | zero =>
      intro m
      rw [mfaRRFrameSeq_zero]
      exact (norm_witnessW₀ m).le
  | succ l ih =>
      intro m
      rw [mfaRRFrameSeq_succ]
      have hα0 : 0 ≤ mfaRRFrameStepsize 2 2 (l + 1) := by
        rw [mfaRRFrameStepsize_apply]; positivity
      have hα1 : mfaRRFrameStepsize 2 2 (l + 1) ≤ 1 := by
        rw [mfaRRFrameStepsize_apply]
        have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
        rw [div_le_one (by linarith)]
        push_cast
        linarith
      exact norm_mfaRRSubroundSeq_le_two
        (fun i ↦ by rw [frameBatchSizes_def]; exact hs1 (l * 2 + i.1 + 1))
        hα0 hα1 (ω l) ih 2 m

/-- Virtual centralized GD on `witnessGradSample` stays in `‖u‖ ≤ 2` when `0 ≤ α ≤ 1`. -/
theorem norm_centralizedGDIter_le_two (m : Fin 2) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {wInit : WitnessSpace} (hw : ‖wInit‖ ≤ 2) (q : ℕ) :
    ‖centralizedGDIter witnessGradSample m α wInit q‖ ≤ 2 := by
  induction q with
  | zero =>
      rw [centralizedGDIter_zero]
      exact hw
  | succ q ih =>
      rw [centralizedGDIter_succ, globalGrad_witnessGradSample]
      have heq : centralizedGDIter witnessGradSample m α wInit q -
          α • centralizedGDIter witnessGradSample m α wInit q =
          (1 - α) • centralizedGDIter witnessGradSample m α wInit q := by module
      rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα1)]
      nlinarith

/-! ### Joint unconditional non-vacuity witness theorem -/

/-- **Unconditional non-degenerate joint-hypothesis witness**: certifies that the 2-model,
2-client, 2-sample instance `(witnessFSample, witnessGradSample, witnessW₀)` on
`WitnessSpace = EuclideanSpace ℝ (Fin 2)` has distinct nonzero client minimizers, strictly
positive heterogeneity gap `Γ^(0) = 1 / 2 > 0`, and simultaneously satisfies all hypotheses and
conclusions of `thm1`, `thm1_max`, `thm2`, `corr1`, `thm3` (both `E = 2` and `E = 1`), and the
Section 6.1 quadratic simulation framework (`SimFramework`). -/
theorem joint_nonvacuity_witness :
    Nontrivial WitnessSpace ∧
    IsStrongConvexClients (1 : ℝ) witnessFSample ∧
    HasLipschitzGradClients (1 : ℝ) witnessFSample witnessGradSample ∧
    HasPerSampleGradBound (fun _ ↦ 2) (fun _ ↦ 2) witnessGradSample ∧
    clientMinimizer witnessFSample 0 0 ≠ clientMinimizer witnessFSample 0 1 ∧
    heterogeneityGap witnessFSample 0 = 1 / 2 ∧
    perfMetric (randTrajMeasure 2 1 2 2 (fun _ ↦ 2))
      (mfaRandWeight witnessGradSample (mfaRandStepsize 2 8) witnessW₀)
      (globalMinimizer witnessFSample) 0 1 = 2 ∧
    (perfMetric (randTrajMeasure 2 1 2 2 (fun _ ↦ 2))
      (mfaRandWeight witnessGradSample (mfaRandStepsize 2 8) witnessW₀)
      (globalMinimizer witnessFSample) 0 2 ≤
        Real.sqrt (mfaRandNu 2 (2 * 1) 2 1 1 2 8 (heterogeneityGap witnessFSample 0) 2 2 4
          (∫ ω : RandTraj 2 1 2 2 (fun _ ↦ 2),
            ‖mfaRandWeight witnessGradSample (mfaRandStepsize 2 8) witnessW₀ 1 ω 0 -
              globalMinimizer witnessFSample 0‖ ^ 2 ∂randTrajMeasure 2 1 2 2 (fun _ ↦ 2))) /
          Real.sqrt ((2 : ℝ) + 8)) ∧
    (perfMetric (rrTrajMeasure 2 1 2 2 (fun _ ↦ 2))
      (mfaRRWeight witnessGradSample (mfaRRFrameStepsize 2 2) witnessW₀)
      (globalMinimizer witnessFSample) 0 3 ≤
        mfaRRPhi 2 1 1 2 4 0
          (perfMetric (rrTrajMeasure 2 1 2 2 (fun _ ↦ 2))
            (mfaRRWeight witnessGradSample (mfaRRFrameStepsize 2 2) witnessW₀)
            (globalMinimizer witnessFSample) 0 1) 2 2 /
          ((3 : ℝ) / 2 + 2)) ∧
    (∀ E ∈ ({1, 2} : Finset ℕ), ∀ m : Fin 2,
      let B := mfaRandB 2 E 1 (heterogeneityGap witnessFSample m) 2 2 4
      let D1sq := ∫ ω : RandTraj 2 1 2 2 (fun _ ↦ 2),
        ‖mfaRandWeight witnessGradSample (mfaRandStepsize 2 8) witnessW₀ 1 ω m -
          globalMinimizer witnessFSample m‖ ^ 2 ∂randTrajMeasure 2 1 2 2 (fun _ ↦ 2)
      mfaRandGain 2 1 8 B (E : ℝ) 4 (2 : ℝ) D1sq 1 1 = 1 ∧
        ∃ g' : ℝ, 0 < g' ∧
          HasDerivAt (mfaRandGain 2 1 8 B (E : ℝ) 4 (2 : ℝ) D1sq 1) g' 1) ∧
    (simGlobalMatrix 2 1).PosDef ∧
    0 < heterogeneityGap (simFSample 2 2 2 1 1) 0 := by
  have hconv := isStrongConvexClients_witnessFSample
  have hsm := hasLipschitzGradClients_witnessFSample
  have hper := hasPerSampleGradBound_witnessGradSample
  have hcm_ne : clientMinimizer witnessFSample 0 0 ≠ clientMinimizer witnessFSample 0 1 := by
    rw [clientMinimizer_witnessFSample, clientMinimizer_witnessFSample]
    exact witnessClientCenter_zero_ne_one 0
  have hinit_rand : perfMetric (randTrajMeasure 2 1 2 2 (fun _ ↦ 2))
      (mfaRandWeight witnessGradSample (mfaRandStepsize 2 8) witnessW₀)
      (globalMinimizer witnessFSample) 0 1 = 2 := by
    have : IsProbabilityMeasure (randTrajMeasure 2 1 2 2 (fun _ ↦ 2)) :=
      isProbabilityMeasure_randTrajMeasure fun _ ↦ le_rfl
    rw [perfMetric_def]
    simp_rw [mfaRandWeight_one, globalMinimizer_witnessFSample, sub_zero, norm_witnessW₀]
    simp
  have hG_rand : ∀ (r : ℕ) (m : Fin 2) (k : Fin (2 * 1))
      (pref : Π i : Fin r, RandRoundOutcome 2 1 2 2 ((fun _ : ℕ ↦ 2) i.1))
      (ξ : Fin 2 → MiniBatch 2 ((fun _ : ℕ ↦ 2) r)) (q : Fin 2),
      HasBoundedStochGradAt witnessGradSample m k ((fun _ : ℕ ↦ 2) r)
        ((fun _ : Fin 2 ↦ (4 : ℝ)) m)
        (localSDGIter witnessGradSample m k (mfaRandStepsize 2 8 (r + 1))
          (localBatchAt (fun j ↦ (ξ j).1))
          (@mfaRandPrefixSeq WitnessSpace _ _ 2 1 2 2 (fun _ ↦ 2)
            witnessGradSample (mfaRandStepsize 2 8) witnessW₀ r pref m) q.1) := by
    intro r m k pref ξ q
    have hη0 : 0 ≤ mfaRandStepsize 2 8 (r + 1) := by rw [mfaRandStepsize_apply]; positivity
    have hη1 : mfaRandStepsize 2 8 (r + 1) ≤ 1 := by
      rw [mfaRandStepsize_apply]
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      rw [div_le_one (by linarith)]
      push_cast
      linarith
    obtain ⟨o₀⟩ :=
      nonempty_randRoundOutcome (M := 2) (K := 1) (calN := 2) (E := 2) (sVal := 2) le_rfl
    let ω : RandTraj 2 1 2 2 (fun _ ↦ 2) := fun t ↦ if ht : t < r then pref ⟨t, ht⟩ else o₀
    have hpref_eq :
        @mfaRandPrefixSeq WitnessSpace _ _ 2 1 2 2 (fun _ ↦ 2)
            witnessGradSample (mfaRandStepsize 2 8) witnessW₀ r pref m =
          mfaRandSeq witnessGradSample (mfaRandStepsize 2 8) witnessW₀ r ω m := by
      rw [mfaRandSeq_def]
      congr 1
      funext i
      dsimp only [ω]
      exact (dite_eq_left (t := fun ht ↦ pref ⟨i.1, ht⟩) i.isLt).symm
    rw [hpref_eq]
    exact hasBoundedStochGradAt_witnessGradSample_of_norm_le_two m k (by norm_num)
      (norm_localSDGIter_le_two m k hη0 hη1
        (nonempty_localBatchAt (by norm_num) (by norm_num) ξ)
        (norm_mfaRandSeq_le_two (fun _ ↦ by norm_num) r ω m) q.1)
  have hthm1 := thm1 (s := fun _ ↦ 2) (G := fun _ ↦ 4) (by omega : 1 ≤ 2) (by omega : 1 ≤ 1)
    (by omega : 1 ≤ 2) (fun _ ↦ by omega) (fun _ ↦ le_rfl) hconv hsm hper
    (by norm_num : (1 : ℝ) / 1 < 2) (by norm_num : 4 * (1 : ℝ) * 2 - 1 < 8)
    witnessW₀ hG_rand 0 (by omega : 1 ≤ 2)
  have hG_rr_loc : ∀ (l : ℕ) (ω : RRTraj 2 1 2 2 (fun _ ↦ 2)) (m : Fin 2)
      (f : RRFrameOutcome 2 1 2 2 (frameBatchSizes 2 (fun _ ↦ 2) l))
      (j : Fin 2) (k : Fin (2 * 1)), k ∈ mfaRRSubset f.perm j m → ∀ q : Fin 2,
        HasBoundedStochGradAt witnessGradSample m k (frameBatchSizes 2 (fun _ ↦ 2) l j)
          ((fun _ : Fin 2 ↦ (4 : ℝ)) m)
          (rrFrameLocalIter witnessGradSample (mfaRRFrameStepsize 2 2 (l + 1)) f
            (mfaRRFrameSeq witnessGradSample (mfaRRFrameStepsize 2 2) witnessW₀ l ω) m j k q.1)
              := by
    intro l ω m f j k _ q
    have hα0 : 0 ≤ mfaRRFrameStepsize 2 2 (l + 1) := by rw [mfaRRFrameStepsize_apply]; positivity
    have hα1 : mfaRRFrameStepsize 2 2 (l + 1) ≤ 1 := by
      rw [mfaRRFrameStepsize_apply]
      have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      rw [div_le_one (by linarith)]
      push_cast
      linarith
    have hsub := norm_mfaRRSubroundSeq_le_two
      (fun i ↦ by rw [frameBatchSizes_def]; omega) hα0 hα1 f
      (norm_mfaRRFrameSeq_le_two (fun _ ↦ by omega) l ω) j.1 m
    rw [rrFrameLocalIter_apply]
    exact hasBoundedStochGradAt_witnessGradSample_of_norm_le_two m k
      (by rw [frameBatchSizes_def]; omega)
      (norm_localSDGIter_le_two m k hα0 hα1
        (nonempty_localBatchAt (by omega)
          (by rw [frameBatchSizes_def]; omega) (f.batches j k)) hsub q.1)
  have hG_rr_cent : ∀ (l : ℕ) (ω : RRTraj 2 1 2 2 (fun _ ↦ 2)) (m : Fin 2)
      (q : Fin 2) (k : Fin (2 * 1)),
      HasBoundedStochGradAt witnessGradSample m k 2 ((fun _ : Fin 2 ↦ (4 : ℝ)) m)
        (centralizedGDIter witnessGradSample m (mfaRRFrameStepsize 2 2 (l + 1))
          (mfaRRFrameSeq witnessGradSample (mfaRRFrameStepsize 2 2) witnessW₀ l ω m) q.1) := by
    intro l ω m q k
    have hα0 : 0 ≤ mfaRRFrameStepsize 2 2 (l + 1) := by rw [mfaRRFrameStepsize_apply]; positivity
    have hα1 : mfaRRFrameStepsize 2 2 (l + 1) ≤ 1 := by
      rw [mfaRRFrameStepsize_apply]
      have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      rw [div_le_one (by linarith)]
      push_cast
      linarith
    exact hasBoundedStochGradAt_witnessGradSample_of_norm_le_two m k (by omega)
      (norm_centralizedGDIter_le_two m hα0 hα1
        (norm_mfaRRFrameSeq_le_two (fun _ ↦ by omega) l ω m) q.1)
  have hthm2 := thm2 (sCent := 2) (sRound := fun _ ↦ 2) (G := fun _ ↦ 4) (V := 0)
    (by omega : 1 ≤ 2) (by omega : 1 ≤ 1) (by omega : 1 ≤ 2)
    (by omega : 1 ≤ 2) le_rfl (fun _ ↦ by omega) (fun _ ↦ le_rfl) hconv hsm hper
    (by norm_num : (1 : ℝ) / 1 < 2) (by norm_num : (2 : ℝ) * 1 - 1 < 2)
    witnessW₀ hG_rr_loc hG_rr_cent le_rfl (fun _ _ ↦ by simp) 0 (by omega : 1 ≤ 3)
  have hthm3 : ∀ E ∈ ({1, 2} : Finset ℕ), ∀ m : Fin 2,
      let B := mfaRandB 2 E 1 (heterogeneityGap witnessFSample m) 2 2 4
      let D1sq := ∫ ω : RandTraj 2 1 2 2 (fun _ ↦ 2),
        ‖mfaRandWeight witnessGradSample (mfaRandStepsize 2 8) witnessW₀ 1 ω m -
          globalMinimizer witnessFSample m‖ ^ 2 ∂randTrajMeasure 2 1 2 2 (fun _ ↦ 2)
      mfaRandGain 2 1 8 B (E : ℝ) 4 (2 : ℝ) D1sq 1 1 = 1 ∧
        ∃ g' : ℝ, 0 < g' ∧
          HasDerivAt (mfaRandGain 2 1 8 B (E : ℝ) 4 (2 : ℝ) D1sq 1) g' 1 := by
    intro E hE_mem m
    have hE1 : 1 ≤ E := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hE_mem
      rcases hE_mem with rfl | rfl <;> omega
    have hL2 : ∀ m' : Fin 2, MemLp (fun ω : RandTraj 2 1 2 2 (fun _ ↦ 2) ↦
        ‖mfaRandWeight witnessGradSample (mfaRandStepsize 2 8) witnessW₀ 1 ω m' -
          globalMinimizer witnessFSample m'‖) 2 (randTrajMeasure 2 1 2 2 (fun _ ↦ 2)) := by
      intro m'
      have : IsProbabilityMeasure (randTrajMeasure 2 1 2 2 (fun _ ↦ 2)) :=
        isProbabilityMeasure_randTrajMeasure fun _ ↦ le_rfl
      have hfn : (fun ω : RandTraj 2 1 2 2 (fun _ ↦ 2) ↦
          ‖mfaRandWeight witnessGradSample (mfaRandStepsize 2 8) witnessW₀ 1 ω m' -
            globalMinimizer witnessFSample m'‖) = fun _ ↦ (2 : ℝ) := by
        ext ω
        rw [mfaRandWeight_one, globalMinimizer_witnessFSample, sub_zero, norm_witnessW₀]
      rw [hfn]
      exact memLp_const (2 : ℝ)
    have hε_lt : (1 : ℝ) < Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega : 1 ≤ 2)))
        (fun m' ↦ perfMetric (randTrajMeasure 2 1 2 2 (fun _ ↦ 2))
          (mfaRandWeight witnessGradSample (mfaRandStepsize 2 8) witnessW₀)
          (globalMinimizer witnessFSample) m' 1) := by
      rw [Finset.lt_inf'_iff]
      intro m' _
      have : IsProbabilityMeasure (randTrajMeasure 2 1 2 2 (fun _ ↦ 2)) :=
        isProbabilityMeasure_randTrajMeasure fun _ ↦ le_rfl
      rw [perfMetric_def]
      simp_rw [mfaRandWeight_one, globalMinimizer_witnessFSample, sub_zero, norm_witnessW₀]
      simp
    have hE1_cond : E = 1 → (2 : ℝ) > 1 + Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega : 1 ≤ 2)))
        (fun m' : Fin 2 ↦ 6 * 1 * heterogeneityGap witnessFSample m' / (4 : ℝ) ^ 2) := by
      intro _
      have hsup_eq : Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega : 1 ≤ 2)))
          (fun m' : Fin 2 ↦ 6 * 1 * heterogeneityGap witnessFSample m' / (4 : ℝ) ^ 2) =
          3 / 16 := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun m' _ ↦ ?_
          rw [heterogeneityGap_witnessFSample]
          norm_num
        · refine le_trans ?_ (Finset.le_sup'
            (fun m' : Fin 2 ↦ 6 * 1 * heterogeneityGap witnessFSample m' / (4 : ℝ) ^ 2)
            (Finset.mem_univ 0))
          rw [heterogeneityGap_witnessFSample]
          norm_num
      rw [hsup_eq]
      norm_num
    have : IsProbabilityMeasure (randTrajMeasure 2 1 2 2 (fun _ ↦ 2)) :=
      isProbabilityMeasure_randTrajMeasure fun _ ↦ le_rfl
    obtain ⟨hg1, hderiv, _⟩ := thm3 (P := randTrajMeasure 2 1 2 2 (fun _ ↦ 2))
      (Γ := fun m' ↦ heterogeneityGap witnessFSample m') (G := fun _ ↦ 4)
      (β₁ := fun _ ↦ 2) (β₂ := fun _ ↦ 2)
      (by omega : 1 ≤ 2) hE1 (N := 2)
      (by norm_num : (1 : ℝ) < 2 * 1) zero_lt_one (by norm_num : (0 : ℝ) ≤ 8) zero_lt_one
      (fun m' ↦ by rw [heterogeneityGap_witnessFSample]; norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hL2 hε_lt hE1_cond le_rfl (by norm_num) m
    exact ⟨hg1, hderiv⟩
  exact ⟨inferInstance, hconv, hsm, hper, hcm_ne, heterogeneityGap_witnessFSample 0,
    hinit_rand, hthm1, hthm2, hthm3, simGlobalMatrix_posDef (by omega : 1 ≤ 2) 1,
    heterogeneityGap_simFSample_pos (by omega : 2 ≤ 2) (by omega : 1 ≤ 2) zero_lt_one 0⟩

end WitnessConstruction

end Papers.arxiv_2207_04330
