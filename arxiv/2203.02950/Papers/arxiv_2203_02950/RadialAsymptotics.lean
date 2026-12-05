module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02950.FirstIterationAsymptotics
public import Papers.arxiv_2203_02950.ScaledLeviCivita

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-!
# Radial Squared-Distance Asymptotics and Co-Rotating Angle-Lipschitz Bounds

Formalizes the Levi-Civita squared distance $R = U^2 + V^2$, its first and second scaled-time
derivatives along `IsScaledRTBPSolutionOn` and `IsScaledHillSolutionOn`, the uniform $[0, 2\pi]$
harmonic approximations of $R$, $R'$, and $R''$ along `fullEjectionRTBP` and `fullEjectionHill`,
the zero-extra-$n$ angle-Lipschitz estimate on $R'$, and the leading order-6 asymptotic expansion
of $R'(\pi)$ under standard Lean axioms.

## Main declarations

- `scaledSqDist`, `scaledSqDistDeriv`, `scaledSqDistSecondDerivRTBP`,
  `scaledSqDistSecondDerivHill`.
- `isScaledRTBPSolutionOn_fullEjectionRTBP`, `isScaledHillSolutionOn_fullEjectionHill`,
  `IsScaledRTBPSolutionOn.hasDerivAt_scaledSqDist_Ioo`,
  `IsScaledRTBPSolutionOn.hasDerivAt_scaledSqDistDeriv_Ioo`,
  `IsScaledHillSolutionOn.hasDerivAt_scaledSqDist_Ioo`,
  `IsScaledHillSolutionOn.hasDerivAt_scaledSqDistDeriv_Ioo`.
- `radApproxConst0`, `radApproxConst1`, `radApproxConst2`, `radLipConst`, `radPiConst`,
  `abs_scaledSqDist_fullEjectionRTBP_sub_le`, `abs_scaledSqDistDeriv_fullEjectionRTBP_sub_le`,
  `abs_scaledSqDistSecondDerivRTBP_fullEjectionRTBP_sub_le`,
  `abs_scaledSqDistDeriv_fullEjectionRTBP_sub_angle_le`,
  `abs_scaledSqDistDeriv_fullEjectionRTBP_pi_sub_le`, and the corresponding Hill theorems.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Section 7 (`main.tex:1543–1632`): radial distance $R = \mathcal{U}^2 + \mathcal{V}^2$,
  first and second derivatives $R'$ and $R''$, uniform harmonic estimates on $[0, 2\pi]$,
  co-rotating angle-Lipschitz bound on $R'$, and evaluation at $\hat{\mathcal{T}}_0^* = \pi$.
- Section 8 (`main.tex:1715–1741`): Hill limit ($\mu = 1$) radial asymptotics.

## Formalization Notes

None (uses only the exact position components $\mathcal{U}_6^e(\pi)$ and $\mathcal{V}_6^e(\pi)$
of Lemma 5 together with $\mathcal{U}_0^e(\pi) = \mathcal{V}_0^e(\pi) = 0$).
-/

public section

namespace Papers.arxiv_2203_02950

open Filter Set Topology

noncomputable section

/-! ### 1. Radial distance, radial derivatives, and ODE calculus -/

/-- Squared Euclidean distance `u ^ 2 + v ^ 2` to the first primary in Levi-Civita space. -/
def scaledSqDist (z : Fin 4 → ℝ) : ℝ := z 0 ^ 2 + z 1 ^ 2

/-- Definitional expansion of `scaledSqDist`. -/
theorem scaledSqDist_def (z : Fin 4 → ℝ) : scaledSqDist z = z 0 ^ 2 + z 1 ^ 2 := by rfl

/-- Scaled-time derivative `2 * (u * u' + v * v')` of `scaledSqDist` along any scaled ODE. -/
def scaledSqDistDeriv (z : Fin 4 → ℝ) : ℝ := 2 * (z 0 * z 2 + z 1 * z 3)

/-- Definitional expansion of `scaledSqDistDeriv`. -/
theorem scaledSqDistDeriv_def (z : Fin 4 → ℝ) :
    scaledSqDistDeriv z = 2 * (z 0 * z 2 + z 1 * z 3) := by rfl

/-- Second scaled-time derivative of `scaledSqDist` along the scaled RTBP vector field. -/
def scaledSqDistSecondDerivRTBP (μ : ℝ) (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  2 * (z 0 * scaledRTBPField μ n ξ z 2 + z 2 ^ 2 + z 1 * scaledRTBPField μ n ξ z 3 + z 3 ^ 2)

/-- Definitional expansion of `scaledSqDistSecondDerivRTBP`. -/
theorem scaledSqDistSecondDerivRTBP_def (μ : ℝ) (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledSqDistSecondDerivRTBP μ n ξ z =
      2 * (z 0 * scaledRTBPField μ n ξ z 2 + z 2 ^ 2 +
        z 1 * scaledRTBPField μ n ξ z 3 + z 3 ^ 2) := by rfl

/-- Second scaled-time derivative of `scaledSqDist` along the scaled Hill vector field. -/
def scaledSqDistSecondDerivHill (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  2 * (z 0 * scaledHillField n ξ z 2 + z 2 ^ 2 + z 1 * scaledHillField n ξ z 3 + z 3 ^ 2)

/-- Definitional expansion of `scaledSqDistSecondDerivHill`. -/
theorem scaledSqDistSecondDerivHill_def (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    scaledSqDistSecondDerivHill n ξ z =
      2 * (z 0 * scaledHillField n ξ z 2 + z 2 ^ 2 +
        z 1 * scaledHillField n ξ z 3 + z 3 ^ 2) := by rfl

/-- Evenness of `scaledSqDist` under Levi-Civita deck sign flip `z ↦ -z`. -/
@[simp] theorem scaledSqDist_neg (z : Fin 4 → ℝ) : scaledSqDist (-z) = scaledSqDist z := by
  simp [scaledSqDist_def]

/-- Rotation invariance of `scaledSqDist` under `phaseRot θ`. -/
@[simp] theorem scaledSqDist_phaseRot (θ : ℝ) (z : Fin 4 → ℝ) :
    scaledSqDist (phaseRot θ z) = scaledSqDist z := by
  rw [scaledSqDist_def, scaledSqDist_def, phaseRot_sq_zero_add_one]

/-- Evenness of `scaledSqDistDeriv` under Levi-Civita deck sign flip `z ↦ -z`. -/
@[simp] theorem scaledSqDistDeriv_neg (z : Fin 4 → ℝ) :
    scaledSqDistDeriv (-z) = scaledSqDistDeriv z := by
  simp [scaledSqDistDeriv_def]

/-- Rotation invariance of `scaledSqDistDeriv` under `phaseRot θ`. -/
@[simp] theorem scaledSqDistDeriv_phaseRot (θ : ℝ) (z : Fin 4 → ℝ) :
    scaledSqDistDeriv (phaseRot θ z) = scaledSqDistDeriv z := by
  rw [scaledSqDistDeriv_def, scaledSqDistDeriv_def, phaseRot_apply_zero, phaseRot_apply_one,
    phaseRot_apply_two, phaseRot_apply_three]
  linear_combination 2 * (z 0 * z 2 + z 1 * z 3) * Real.cos_sq_add_sin_sq θ

/-- Exact radial distance identity along `unpertEjection`. -/
@[simp] theorem scaledSqDist_unpertEjection (n : ℕ) (ξ θ₀ T : ℝ) :
    scaledSqDist (unpertEjection n ξ θ₀ T) = Real.sin ((n : ℝ) * T) ^ 2 := by
  rw [scaledSqDist_def, unpertEjection_norm_sq]

/-- Exact radial derivative identity `R'(U₀^e) = n * sin(2 * n * T)` along `unpertEjection`. -/
@[simp] theorem scaledSqDistDeriv_unpertEjection (n : ℕ) (ξ θ₀ T : ℝ) :
    scaledSqDistDeriv (unpertEjection n ξ θ₀ T) = (n : ℝ) * Real.sin (2 * (n : ℝ) * T) := by
  rw [scaledSqDistDeriv_def, unpertEjection_apply_zero, unpertEjection_apply_one,
    unpertEjection_apply_two, unpertEjection_apply_three,
    show 2 * (n : ℝ) * T = 2 * ((n : ℝ) * T) by ring, Real.sin_two_mul]
  linear_combination 2 * (n : ℝ) * Real.sin ((n : ℝ) * T) * Real.cos ((n : ℝ) * T) *
    Real.cos_sq_add_sin_sq (θ₀ - ejectionRotHalf n ξ T)

private lemma unpert_secondDeriv_eq {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ T : ℝ) :
    2 * (unpertEjection n ξ θ₀ T 0 * unpertF0 n ξ (unpertEjection n ξ θ₀ T) 2 +
        unpertEjection n ξ θ₀ T 2 ^ 2 +
        unpertEjection n ξ θ₀ T 1 * unpertF0 n ξ (unpertEjection n ξ θ₀ T) 3 +
        unpertEjection n ξ θ₀ T 3 ^ 2) =
      2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T) := by
  have hd_u := hasDerivAt_unpertEjection hn ξ θ₀ T
  have h0 := (hasDerivAt_pi.mp hd_u) 0; rw [unpertF0_apply_zero] at h0
  have h1 := (hasDerivAt_pi.mp hd_u) 1; rw [unpertF0_apply_one] at h1
  have h2 := (hasDerivAt_pi.mp hd_u) 2
  have h3 := (hasDerivAt_pi.mp hd_u) 3
  have hd_lhs : HasDerivAt (fun s ↦ scaledSqDistDeriv (unpertEjection n ξ θ₀ s))
      (2 * (unpertEjection n ξ θ₀ T 0 * unpertF0 n ξ (unpertEjection n ξ θ₀ T) 2 +
        unpertEjection n ξ θ₀ T 2 ^ 2 +
        unpertEjection n ξ θ₀ T 1 * unpertF0 n ξ (unpertEjection n ξ θ₀ T) 3 +
        unpertEjection n ξ θ₀ T 3 ^ 2)) T := by
    have hmul : HasDerivAt (fun s ↦ 2 * (unpertEjection n ξ θ₀ s 0 * unpertEjection n ξ θ₀ s 2 +
        unpertEjection n ξ θ₀ s 1 * unpertEjection n ξ θ₀ s 3))
        (2 * (unpertEjection n ξ θ₀ T 0 * unpertF0 n ξ (unpertEjection n ξ θ₀ T) 2 +
          unpertEjection n ξ θ₀ T 2 ^ 2 +
          unpertEjection n ξ θ₀ T 1 * unpertF0 n ξ (unpertEjection n ξ θ₀ T) 3 +
          unpertEjection n ξ θ₀ T 3 ^ 2)) T :=
      (((h0.mul h2).add (h1.mul h3)).const_mul 2).congr_deriv (by ring)
    exact hmul.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [scaledSqDistDeriv_def])
  have hfn_eq : (fun s ↦ scaledSqDistDeriv (unpertEjection n ξ θ₀ s)) =
      fun s ↦ (n : ℝ) * Real.sin (2 * (n : ℝ) * s) :=
    funext (scaledSqDistDeriv_unpertEjection n ξ θ₀)
  have hd_rhs : HasDerivAt (fun s ↦ (n : ℝ) * Real.sin (2 * (n : ℝ) * s))
      (2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)) T := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (n : ℝ) * s) (2 * (n : ℝ)) T := by
      simpa using (hasDerivAt_id' T).const_mul (2 * (n : ℝ))
    exact (hlin.sin.const_mul (n : ℝ)).congr_deriv (by ring)
  rw [hfn_eq] at hd_lhs
  exact hd_lhs.unique hd_rhs

/-- `fullEjectionRTBP` satisfies `IsScaledRTBPSolutionOn` on `[0, 2π]`. -/
theorem isScaledRTBPSolutionOn_fullEjectionRTBP {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    IsScaledRTBPSolutionOn μ n ξ (Icc 0 (2 * Real.pi)) (fullEjectionRTBP μ n ξ θ₀) := by
  refine isScaledRTBPSolutionOn_of_norm_sq_le_four hμ hn (hξ.trans pertXiMax_le_inv_five)
    (fun T hT ↦ (fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₀ hT).trans (by norm_num))
    (fun T hT ↦ ?_)
  simpa only [← scaledRTBPField_def] using hasDerivWithinAt_fullEjectionRTBP hμ hn hξ θ₀ hT

/-- `fullEjectionHill` satisfies `IsScaledHillSolutionOn` on `[0, 2π]`. -/
theorem isScaledHillSolutionOn_fullEjectionHill {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    IsScaledHillSolutionOn n ξ (Icc 0 (2 * Real.pi)) (fullEjectionHill n ξ θ₀) := fun T hT ↦ by
  simpa only [← scaledHillField_def] using hasDerivWithinAt_fullEjectionHill hn hξ θ₀ hT

private lemma continuousOn_scaledSqDist_of {S : Set ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hU : ContinuousOn U S) : ContinuousOn (fun T ↦ scaledSqDist (U T)) S := by
  have hc := continuousOn_pi.mp hU
  simp_rw [scaledSqDist_def]
  exact ((hc 0).pow 2).add ((hc 1).pow 2)

private lemma continuousOn_scaledSqDistDeriv_of {S : Set ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hU : ContinuousOn U S) : ContinuousOn (fun T ↦ scaledSqDistDeriv (U T)) S := by
  have hc := continuousOn_pi.mp hU
  simp_rw [scaledSqDistDeriv_def]
  exact (((hc 0).mul (hc 2)).add ((hc 1).mul (hc 3))).const_mul 2

private lemma hasDerivWithinAt_scaledSqDist_of {F : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hF0 : ∀ z, F z 0 = z 2) (hF1 : ∀ z, F z 1 = z 3) {S : Set ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hd : ∀ T ∈ S, HasDerivWithinAt U (F (U T)) S T) {T : ℝ} (hT : T ∈ S) :
    HasDerivWithinAt (fun s ↦ scaledSqDist (U s)) (scaledSqDistDeriv (U T)) S T := by
  have h0 := (hasDerivWithinAt_pi.mp (hd T hT)) 0; rw [hF0] at h0
  have h1 := (hasDerivWithinAt_pi.mp (hd T hT)) 1; rw [hF1] at h1
  have hpow : HasDerivWithinAt (fun s ↦ U s 0 ^ 2 + U s 1 ^ 2) (scaledSqDistDeriv (U T)) S T :=
    ((h0.pow 2).add (h1.pow 2)).congr_deriv (by rw [scaledSqDistDeriv_def]; norm_num; ring)
  exact hpow.congr (fun s _ ↦ (scaledSqDist_def (U s)).symm) (scaledSqDist_def (U T)).symm

private lemma hasDerivWithinAt_scaledSqDistDeriv_of {F : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hF0 : ∀ z, F z 0 = z 2) (hF1 : ∀ z, F z 1 = z 3) {S : Set ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hd : ∀ T ∈ S, HasDerivWithinAt U (F (U T)) S T) {T : ℝ} (hT : T ∈ S) :
    HasDerivWithinAt (fun s ↦ scaledSqDistDeriv (U s))
      (2 * (U T 0 * F (U T) 2 + U T 2 ^ 2 + U T 1 * F (U T) 3 + U T 3 ^ 2)) S T := by
  have h0 := (hasDerivWithinAt_pi.mp (hd T hT)) 0; rw [hF0] at h0
  have h1 := (hasDerivWithinAt_pi.mp (hd T hT)) 1; rw [hF1] at h1
  have h2 := (hasDerivWithinAt_pi.mp (hd T hT)) 2
  have h3 := (hasDerivWithinAt_pi.mp (hd T hT)) 3
  have hmul : HasDerivWithinAt (fun s ↦ 2 * (U s 0 * U s 2 + U s 1 * U s 3))
      (2 * (U T 0 * F (U T) 2 + U T 2 ^ 2 + U T 1 * F (U T) 3 + U T 3 ^ 2)) S T :=
    (((h0.mul h2).add (h1.mul h3)).const_mul 2).congr_deriv (by ring)
  exact hmul.congr (fun s _ ↦ (scaledSqDistDeriv_def (U s)).symm)
    (scaledSqDistDeriv_def (U T)).symm

/-- Continuity of `scaledSqDist ∘ U` along any `IsScaledRTBPSolutionOn` on `S`. -/
theorem IsScaledRTBPSolutionOn.continuousOn_scaledSqDist {μ ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledRTBPSolutionOn μ n ξ S U) :
    ContinuousOn (fun T ↦ scaledSqDist (U T)) S :=
  continuousOn_scaledSqDist_of hsol.continuousOn

/-- Continuity of `scaledSqDistDeriv ∘ U` along any `IsScaledRTBPSolutionOn` on `S`. -/
theorem IsScaledRTBPSolutionOn.continuousOn_scaledSqDistDeriv {μ ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledRTBPSolutionOn μ n ξ S U) :
    ContinuousOn (fun T ↦ scaledSqDistDeriv (U T)) S :=
  continuousOn_scaledSqDistDeriv_of hsol.continuousOn

/-- Within-derivative of `scaledSqDist ∘ U` along any `IsScaledRTBPSolutionOn`. -/
theorem IsScaledRTBPSolutionOn.hasDerivWithinAt_scaledSqDist {μ ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledRTBPSolutionOn μ n ξ S U) {T : ℝ} (hT : T ∈ S) :
    HasDerivWithinAt (fun s ↦ scaledSqDist (U s)) (scaledSqDistDeriv (U T)) S T :=
  hasDerivWithinAt_scaledSqDist_of (scaledRTBPField_apply_zero μ n ξ)
    (scaledRTBPField_apply_one μ n ξ) hsol.2 hT

/-- Within-derivative of `scaledSqDistDeriv ∘ U` along any `IsScaledRTBPSolutionOn`. -/
theorem IsScaledRTBPSolutionOn.hasDerivWithinAt_scaledSqDistDeriv {μ ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledRTBPSolutionOn μ n ξ S U) {T : ℝ} (hT : T ∈ S) :
    HasDerivWithinAt (fun s ↦ scaledSqDistDeriv (U s))
      (scaledSqDistSecondDerivRTBP μ n ξ (U T)) S T := by
  rw [scaledSqDistSecondDerivRTBP_def]
  exact hasDerivWithinAt_scaledSqDistDeriv_of (scaledRTBPField_apply_zero μ n ξ)
    (scaledRTBPField_apply_one μ n ξ) hsol.2 hT

/-- Interior `HasDerivAt` for `scaledSqDist ∘ U` along `IsScaledRTBPSolutionOn` on `Icc a b`. -/
theorem IsScaledRTBPSolutionOn.hasDerivAt_scaledSqDist_Ioo {μ ξ a b : ℝ} {n : ℕ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledRTBPSolutionOn μ n ξ (Icc a b) U)
    {T : ℝ} (hT : T ∈ Ioo a b) :
    HasDerivAt (fun s ↦ scaledSqDist (U s)) (scaledSqDistDeriv (U T)) T :=
  (hsol.hasDerivWithinAt_scaledSqDist (Ioo_subset_Icc_self hT)).hasDerivAt
    (mem_of_superset (Ioo_mem_nhds hT.1 hT.2) Ioo_subset_Icc_self)

/-- Interior `HasDerivAt` for `scaledSqDistDeriv ∘ U` along `IsScaledRTBPSolutionOn` on `Icc a b`.
-/
theorem IsScaledRTBPSolutionOn.hasDerivAt_scaledSqDistDeriv_Ioo {μ ξ a b : ℝ} {n : ℕ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledRTBPSolutionOn μ n ξ (Icc a b) U)
    {T : ℝ} (hT : T ∈ Ioo a b) :
    HasDerivAt (fun s ↦ scaledSqDistDeriv (U s))
      (scaledSqDistSecondDerivRTBP μ n ξ (U T)) T :=
  (hsol.hasDerivWithinAt_scaledSqDistDeriv (Ioo_subset_Icc_self hT)).hasDerivAt
    (mem_of_superset (Ioo_mem_nhds hT.1 hT.2) Ioo_subset_Icc_self)

/-- Continuity of `scaledSqDist ∘ U` along any `IsScaledHillSolutionOn` on `S`. -/
theorem IsScaledHillSolutionOn.continuousOn_scaledSqDist {ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledHillSolutionOn n ξ S U) :
    ContinuousOn (fun T ↦ scaledSqDist (U T)) S :=
  continuousOn_scaledSqDist_of hsol.continuousOn

/-- Continuity of `scaledSqDistDeriv ∘ U` along any `IsScaledHillSolutionOn` on `S`. -/
theorem IsScaledHillSolutionOn.continuousOn_scaledSqDistDeriv {ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledHillSolutionOn n ξ S U) :
    ContinuousOn (fun T ↦ scaledSqDistDeriv (U T)) S :=
  continuousOn_scaledSqDistDeriv_of hsol.continuousOn

/-- Within-derivative of `scaledSqDist ∘ U` along any `IsScaledHillSolutionOn`. -/
theorem IsScaledHillSolutionOn.hasDerivWithinAt_scaledSqDist {ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledHillSolutionOn n ξ S U) {T : ℝ} (hT : T ∈ S) :
    HasDerivWithinAt (fun s ↦ scaledSqDist (U s)) (scaledSqDistDeriv (U T)) S T :=
  hasDerivWithinAt_scaledSqDist_of (scaledHillField_apply_zero n ξ)
    (scaledHillField_apply_one n ξ) hsol hT

/-- Within-derivative of `scaledSqDistDeriv ∘ U` along any `IsScaledHillSolutionOn`. -/
theorem IsScaledHillSolutionOn.hasDerivWithinAt_scaledSqDistDeriv {ξ : ℝ} {n : ℕ} {S : Set ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledHillSolutionOn n ξ S U) {T : ℝ} (hT : T ∈ S) :
    HasDerivWithinAt (fun s ↦ scaledSqDistDeriv (U s))
      (scaledSqDistSecondDerivHill n ξ (U T)) S T := by
  rw [scaledSqDistSecondDerivHill_def]
  exact hasDerivWithinAt_scaledSqDistDeriv_of (scaledHillField_apply_zero n ξ)
    (scaledHillField_apply_one n ξ) hsol hT

/-- Interior `HasDerivAt` for `scaledSqDist ∘ U` along `IsScaledHillSolutionOn` on `Icc a b`. -/
theorem IsScaledHillSolutionOn.hasDerivAt_scaledSqDist_Ioo {ξ a b : ℝ} {n : ℕ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledHillSolutionOn n ξ (Icc a b) U)
    {T : ℝ} (hT : T ∈ Ioo a b) :
    HasDerivAt (fun s ↦ scaledSqDist (U s)) (scaledSqDistDeriv (U T)) T :=
  (hsol.hasDerivWithinAt_scaledSqDist (Ioo_subset_Icc_self hT)).hasDerivAt
    (mem_of_superset (Ioo_mem_nhds hT.1 hT.2) Ioo_subset_Icc_self)

/-- Interior `HasDerivAt` for `scaledSqDistDeriv ∘ U` along `IsScaledHillSolutionOn` on `Icc a b`.
-/
theorem IsScaledHillSolutionOn.hasDerivAt_scaledSqDistDeriv_Ioo {ξ a b : ℝ} {n : ℕ}
    {U : ℝ → (Fin 4 → ℝ)} (hsol : IsScaledHillSolutionOn n ξ (Icc a b) U)
    {T : ℝ} (hT : T ∈ Ioo a b) :
    HasDerivAt (fun s ↦ scaledSqDistDeriv (U s))
      (scaledSqDistSecondDerivHill n ξ (U T)) T :=
  (hsol.hasDerivWithinAt_scaledSqDistDeriv (Ioo_subset_Icc_self hT)).hasDerivAt
    (mem_of_superset (Ioo_mem_nhds hT.1 hT.2) Ioo_subset_Icc_self)

/-- Initial squared distance `scaledSqDist (fullEjectionRTBP μ n ξ θ₀ 0) = 0`. -/
theorem scaledSqDist_fullEjectionRTBP_zero (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) :
    scaledSqDist (fullEjectionRTBP μ n ξ θ₀ 0) = 0 := by
  simp [scaledSqDist_def]

/-- Initial radial derivative `scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₀ 0) = 0`. -/
theorem scaledSqDistDeriv_fullEjectionRTBP_zero (μ : ℝ) (n : ℕ) (ξ θ₀ : ℝ) :
    scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₀ 0) = 0 := by
  simp [scaledSqDistDeriv_def]

/-- Initial squared distance `scaledSqDist (fullEjectionHill n ξ θ₀ 0) = 0`. -/
theorem scaledSqDist_fullEjectionHill_zero (n : ℕ) (ξ θ₀ : ℝ) :
    scaledSqDist (fullEjectionHill n ξ θ₀ 0) = 0 := by
  simp [scaledSqDist_def]

/-- Initial radial derivative `scaledSqDistDeriv (fullEjectionHill n ξ θ₀ 0) = 0`. -/
theorem scaledSqDistDeriv_fullEjectionHill_zero (n : ℕ) (ξ θ₀ : ℝ) :
    scaledSqDistDeriv (fullEjectionHill n ξ θ₀ 0) = 0 := by
  simp [scaledSqDistDeriv_def]

/-! ### 2. Explicit uniform `[0, 2π]` radial approximation and Lipschitz constants -/

/-- Uniform `[0, 2π]` approximation constant `10¹⁰` for `scaledSqDist`. -/
def radApproxConst0 : ℝ := 10000000000
/-- Definitional value of `radApproxConst0`. -/
theorem radApproxConst0_def : radApproxConst0 = 10000000000 := by rfl
/-- Strict positivity of `radApproxConst0`. -/
theorem radApproxConst0_pos : 0 < radApproxConst0 := by norm_num [radApproxConst0_def]

/-- Uniform `[0, 2π]` approximation constant `3 × 10¹⁰` for `scaledSqDistDeriv`. -/
def radApproxConst1 : ℝ := 30000000000
/-- Definitional value of `radApproxConst1`. -/
theorem radApproxConst1_def : radApproxConst1 = 30000000000 := by rfl
/-- Strict positivity of `radApproxConst1`. -/
theorem radApproxConst1_pos : 0 < radApproxConst1 := by norm_num [radApproxConst1_def]

/-- Uniform `[0, 2π]` approximation constant `10¹¹` for `scaledSqDistSecondDeriv`. -/
def radApproxConst2 : ℝ := 100000000000
/-- Definitional value of `radApproxConst2`. -/
theorem radApproxConst2_def : radApproxConst2 = 100000000000 := by rfl
/-- Strict positivity of `radApproxConst2`. -/
theorem radApproxConst2_pos : 0 < radApproxConst2 := by norm_num [radApproxConst2_def]

/-- Uniform `[0, 2π]` co-rotating angle-Lipschitz constant `2 × 10¹¹` for `scaledSqDistDeriv`
with zero extra factor of `n`. -/
def radLipConst : ℝ := 200000000000
/-- Definitional value of `radLipConst`. -/
theorem radLipConst_def : radLipConst = 200000000000 := by rfl
/-- Strict positivity of `radLipConst`. -/
theorem radLipConst_pos : 0 < radLipConst := by norm_num [radLipConst_def]

/-- Order-`8` remainder constant `3 × 10¹¹` for `scaledSqDistDeriv` at `T = π`. -/
def radPiConst : ℝ := 300000000000
/-- Definitional value of `radPiConst`. -/
theorem radPiConst_def : radPiConst = 300000000000 := by rfl
/-- Strict positivity of `radPiConst`. -/
theorem radPiConst_pos : 0 < radPiConst := by norm_num [radPiConst_def]

/-! ### 3. Unified perturbation-bound helpers -/

private lemma abs_pow_six_eq (ξ : ℝ) : |ξ| ^ 6 = ξ ^ 6 := by
  rw [show |ξ| ^ 6 = (|ξ| ^ 2) ^ 3 by ring, show ξ ^ 6 = (ξ ^ 2) ^ 3 by ring, sq_abs]

private lemma two_mul_pertM1_alpha_xi6_le_half {α ξ : ℝ} (hα₁ : α ≤ 1)
    (hξ : |ξ| ≤ pertXiMax) : 2 * pertM1 * α * |ξ| ^ 6 ≤ 1 / 2 := by
  have hξ6 : |ξ| ^ 6 ≤ pertXiMax ^ 6 := pow_le_pow_left₀ (abs_nonneg ξ) hξ 6
  have h2M : 2 * pertM1 * α ≤ 2 * pertM1 := by
    rw [pertM1_def]; exact mul_le_of_le_one_right (by norm_num) hα₁
  exact (mul_le_mul h2M hξ6 (by positivity) (by rw [pertM1_def]; positivity)).trans
    (by norm_num [pertM1_def, pertXiMax_def])

private lemma abs_scaledSqDist_pert_sub_le {n : ℕ} {α ξ θ₀ T : ℝ} {u : Fin 4 → ℝ}
    (hn : 1 ≤ n) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hξ : |ξ| ≤ pertXiMax)
    (hu : weightedStateNorm n u ≤ 2 * pertM1 * α * |ξ| ^ 6) :
    |scaledSqDist (unpertEjection n ξ θ₀ T + u) - Real.sin ((n : ℝ) * T) ^ 2| ≤
      radApproxConst0 * α * |ξ| ^ 6 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz₀_0 := abs_unpertEjection_zero_le_one n ξ θ₀ T
  have hz₀_1 := abs_unpertEjection_one_le_one n ξ θ₀ T
  have hu_pos : |u 0| + |u 1| ≤ 2 * pertM1 * α * |ξ| ^ 6 / (n : ℝ) :=
    (abs_pos_sum_le_weightedStateNorm hn u).trans (div_le_div_of_nonneg_right hu hn_pos.le)
  have hhalf : 2 * pertM1 * α * |ξ| ^ 6 / (n : ℝ) ≤ 1 :=
    (div_le_self (by rw [pertM1_def]; positivity) hn1).trans
      ((two_mul_pertM1_alpha_xi6_le_half hα₁ hξ).trans (by norm_num))
  have hu0_1 : |u 0| ≤ 1 := (le_add_of_nonneg_right (abs_nonneg (u 1))).trans (hu_pos.trans hhalf)
  have hu1_1 : |u 1| ≤ 1 := (le_add_of_nonneg_left (abs_nonneg (u 0))).trans (hu_pos.trans hhalf)
  have heq : scaledSqDist (unpertEjection n ξ θ₀ T + u) - Real.sin ((n : ℝ) * T) ^ 2 =
      (2 * unpertEjection n ξ θ₀ T 0 + u 0) * u 0 +
        (2 * unpertEjection n ξ θ₀ T 1 + u 1) * u 1 := by
    rw [scaledSqDist_def, ← unpertEjection_norm_sq n ξ θ₀ T]; simp only [Pi.add_apply]; ring
  have htri : |(2 * unpertEjection n ξ θ₀ T 0 + u 0) * u 0 +
      (2 * unpertEjection n ξ θ₀ T 1 + u 1) * u 1| ≤ 3 * (|u 0| + |u 1|) := by
    have h1 := abs_add_le ((2 * unpertEjection n ξ θ₀ T 0 + u 0) * u 0)
      ((2 * unpertEjection n ξ θ₀ T 1 + u 1) * u 1)
    rw [abs_mul, abs_mul] at h1
    have ha0 : |2 * unpertEjection n ξ θ₀ T 0 + u 0| ≤ 3 :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
    have ha1 : |2 * unpertEjection n ξ θ₀ T 1 + u 1| ≤ 3 :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
    have hm0 := mul_le_mul_of_nonneg_right ha0 (abs_nonneg (u 0))
    have hm1 := mul_le_mul_of_nonneg_right ha1 (abs_nonneg (u 1))
    linarith
  rw [heq, radApproxConst0_def]
  have h3 : 3 * (|u 0| + |u 1|) ≤ 6 * pertM1 * (α * |ξ| ^ 6 / (n : ℝ)) :=
    (mul_le_mul_of_nonneg_left hu_pos (by norm_num)).trans_eq (by ring)
  have hM : 6 * pertM1 ≤ 10000000000 := by norm_num [pertM1_def]
  have h10 : 6 * pertM1 * (α * |ξ| ^ 6 / (n : ℝ)) ≤ 10000000000 * (α * |ξ| ^ 6 / (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hM (by positivity)
  exact htri.trans (h3.trans (h10.trans_eq (by ring)))

private lemma abs_scaledSqDistDeriv_pert_sub_le {n : ℕ} {α ξ θ₀ T : ℝ} {u : Fin 4 → ℝ}
    (hn : 1 ≤ n) (hα₀ : 0 ≤ α)
    (hu : weightedStateNorm n u ≤ 2 * pertM1 * α * |ξ| ^ 6)
    (hz2 : |(unpertEjection n ξ θ₀ T + u) 2| ≤ 2 * (n : ℝ))
    (hz3 : |(unpertEjection n ξ θ₀ T + u) 3| ≤ 2 * (n : ℝ)) :
    |scaledSqDistDeriv (unpertEjection n ξ θ₀ T + u) - (n : ℝ) * Real.sin (2 * (n : ℝ) * T)| ≤
      (n : ℝ) * (radApproxConst1 * α * |ξ| ^ 6) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz₀_0 : |unpertEjection n ξ θ₀ T 0| ≤ 1 := abs_unpertEjection_zero_le_one n ξ θ₀ T
  have hz₀_1 : |unpertEjection n ξ θ₀ T 1| ≤ 1 := abs_unpertEjection_one_le_one n ξ θ₀ T
  have hu_pos : |u 0| + |u 1| ≤ 2 * pertM1 * α * |ξ| ^ 6 / (n : ℝ) :=
    (abs_pos_sum_le_weightedStateNorm hn u).trans (div_le_div_of_nonneg_right hu hn_pos.le)
  have hu_vel : |u 2| + |u 3| ≤ 2 * pertM1 * α * |ξ| ^ 6 :=
    (abs_vel_sum_le_weightedStateNorm n u).trans hu
  have heq : scaledSqDistDeriv (unpertEjection n ξ θ₀ T + u) -
        (n : ℝ) * Real.sin (2 * (n : ℝ) * T) =
      2 * (unpertEjection n ξ θ₀ T 0 * u 2 + u 0 * (unpertEjection n ξ θ₀ T + u) 2 +
        unpertEjection n ξ θ₀ T 1 * u 3 + u 1 * (unpertEjection n ξ θ₀ T + u) 3) := by
    rw [← scaledSqDistDeriv_unpertEjection n ξ θ₀ T, scaledSqDistDeriv_def, scaledSqDistDeriv_def]
    simp only [Pi.add_apply]; ring
  have h02 : |unpertEjection n ξ θ₀ T 0 * u 2| ≤ |u 2| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hz₀_0
  have h13 : |unpertEjection n ξ θ₀ T 1 * u 3| ≤ |u 3| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hz₀_1
  have hu02 : |u 0 * (unpertEjection n ξ θ₀ T + u) 2| ≤ 2 * (n : ℝ) * |u 0| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hz2 (abs_nonneg _)
  have hu13 : |u 1 * (unpertEjection n ξ θ₀ T + u) 3| ≤ 2 * (n : ℝ) * |u 1| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hz3 (abs_nonneg _)
  have hsum_pos : (n : ℝ) * (|u 0| + |u 1|) ≤ 2 * pertM1 * α * |ξ| ^ 6 :=
    (mul_le_mul_of_nonneg_left hu_pos hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
  have hsum_vel : |u 2| + |u 3| ≤ (n : ℝ) * (2 * pertM1 * α * |ξ| ^ 6) :=
    hu_vel.trans (le_mul_of_one_le_left (by rw [pertM1_def]; positivity) hn1)
  have hsum_pos2 : 2 * (n : ℝ) * (|u 0| + |u 1|) ≤ (n : ℝ) * (4 * pertM1 * α * |ξ| ^ 6) := by
    have h4 : 2 * ((n : ℝ) * (|u 0| + |u 1|)) ≤ 4 * pertM1 * α * |ξ| ^ 6 :=
      (mul_le_mul_of_nonneg_left hsum_pos (by norm_num)).trans_eq (by ring)
    exact (le_of_eq (by ring)).trans
      (h4.trans (le_mul_of_one_le_left (by rw [pertM1_def]; positivity) hn1))
  have htri : |unpertEjection n ξ θ₀ T 0 * u 2 + u 0 * (unpertEjection n ξ θ₀ T + u) 2 +
      unpertEjection n ξ θ₀ T 1 * u 3 + u 1 * (unpertEjection n ξ θ₀ T + u) 3| ≤
      (|u 2| + |u 3|) + 2 * (n : ℝ) * (|u 0| + |u 1|) := by
    have h1 := abs_add_le (unpertEjection n ξ θ₀ T 0 * u 2 +
      u 0 * (unpertEjection n ξ θ₀ T + u) 2 + unpertEjection n ξ θ₀ T 1 * u 3)
      (u 1 * (unpertEjection n ξ θ₀ T + u) 3)
    have h2 := abs_add_le (unpertEjection n ξ θ₀ T 0 * u 2 +
      u 0 * (unpertEjection n ξ θ₀ T + u) 2) (unpertEjection n ξ θ₀ T 1 * u 3)
    have h3 := abs_add_le (unpertEjection n ξ θ₀ T 0 * u 2)
      (u 0 * (unpertEjection n ξ θ₀ T + u) 2)
    linarith
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), radApproxConst1_def]
  have h2_le : 2 * ((|u 2| + |u 3|) + 2 * (n : ℝ) * (|u 0| + |u 1|)) ≤
      (n : ℝ) * (12 * pertM1 * α * |ξ| ^ 6) := by linarith
  have hM : 12 * pertM1 ≤ 30000000000 := by norm_num [pertM1_def]
  have h12_30 : (n : ℝ) * ((12 * pertM1) * (α * |ξ| ^ 6)) ≤
      (n : ℝ) * (30000000000 * (α * |ξ| ^ 6)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ α * |ξ| ^ 6)) hn_pos.le
  exact ((mul_le_mul_of_nonneg_left htri (by norm_num)).trans h2_le).trans
    ((le_of_eq (by ring)).trans (h12_30.trans_eq (by ring)))

private lemma secondDeriv_r_diff_le {n : ℕ} {α ξ θ₀ T : ℝ} {u : Fin 4 → ℝ}
    (hn : 1 ≤ n) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hξ : |ξ| ≤ pertXiMax)
    (hu : weightedStateNorm n u ≤ 2 * pertM1 * α * |ξ| ^ 6) :
    |((unpertEjection n ξ θ₀ T + u) 0 ^ 2 + (unpertEjection n ξ θ₀ T + u) 1 ^ 2) -
        (unpertEjection n ξ θ₀ T 0 ^ 2 + unpertEjection n ξ θ₀ T 1 ^ 2)| ≤
      6 * pertM1 * α * |ξ| ^ 6 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hz₀_0 := abs_unpertEjection_zero_le_one n ξ θ₀ T
  have hz₀_1 := abs_unpertEjection_one_le_one n ξ θ₀ T
  have hu_pos : |u 0| + |u 1| ≤ 2 * pertM1 * α * |ξ| ^ 6 / (n : ℝ) :=
    (abs_pos_sum_le_weightedStateNorm hn u).trans (div_le_div_of_nonneg_right hu hn_pos.le)
  have hhalf : 2 * pertM1 * α * |ξ| ^ 6 / (n : ℝ) ≤ 1 :=
    (div_le_self (by positivity [pertM1_pos.le]) hn1).trans
      ((two_mul_pertM1_alpha_xi6_le_half hα₁ hξ).trans (by norm_num))
  have hu01 : |u 0| ≤ 1 := (le_add_of_nonneg_right (abs_nonneg _)).trans (hu_pos.trans hhalf)
  have hu11 : |u 1| ≤ 1 := (le_add_of_nonneg_left (abs_nonneg _)).trans (hu_pos.trans hhalf)
  have heq : ((unpertEjection n ξ θ₀ T + u) 0 ^ 2 + (unpertEjection n ξ θ₀ T + u) 1 ^ 2) -
        (unpertEjection n ξ θ₀ T 0 ^ 2 + unpertEjection n ξ θ₀ T 1 ^ 2) =
      (2 * unpertEjection n ξ θ₀ T 0 + u 0) * u 0 +
        (2 * unpertEjection n ξ θ₀ T 1 + u 1) * u 1 := by
    simp only [Pi.add_apply]; ring
  rw [heq]
  have htri := abs_add_le ((2 * unpertEjection n ξ θ₀ T 0 + u 0) * u 0)
    ((2 * unpertEjection n ξ θ₀ T 1 + u 1) * u 1)
  rw [abs_mul, abs_mul] at htri
  have ha0 : |2 * unpertEjection n ξ θ₀ T 0 + u 0| ≤ 3 :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
  have ha1 : |2 * unpertEjection n ξ θ₀ T 1 + u 1| ≤ 3 :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
  have hm0 := mul_le_mul_of_nonneg_right ha0 (abs_nonneg (u 0))
  have hm1 := mul_le_mul_of_nonneg_right ha1 (abs_nonneg (u 1))
  have h3 : 3 * (|u 0| + |u 1|) ≤ 6 * pertM1 * α * |ξ| ^ 6 / (n : ℝ) :=
    (mul_le_mul_of_nonneg_left hu_pos (by norm_num)).trans_eq (by ring)
  have hdiv : 6 * pertM1 * α * |ξ| ^ 6 / (n : ℝ) ≤ 6 * pertM1 * α * |ξ| ^ 6 :=
    div_le_self (by positivity [pertM1_pos.le]) hn1
  linarith

private lemma secondDeriv_ang_diff_le {n : ℕ} {α ξ : ℝ} {z₀ z u : Fin 4 → ℝ}
    (hn : 1 ≤ n) (hz : z = z₀ + u) (hz₀_0 : |z₀ 0| ≤ 1) (hz₀_1 : |z₀ 1| ≤ 1)
    (hz2 : |z 2| ≤ 2 * (n : ℝ)) (hz3 : |z 3| ≤ 2 * (n : ℝ))
    (hu : weightedStateNorm n u ≤ 2 * pertM1 * α * |ξ| ^ 6) :
    |(z 0 * z 3 - z 1 * z 2) - (z₀ 0 * z₀ 3 - z₀ 1 * z₀ 2)| ≤
      6 * pertM1 * α * |ξ| ^ 6 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hu_pos : |u 0| + |u 1| ≤ 2 * pertM1 * α * |ξ| ^ 6 / (n : ℝ) :=
    (abs_pos_sum_le_weightedStateNorm hn u).trans (div_le_div_of_nonneg_right hu hn_pos.le)
  have hu_vel : |u 2| + |u 3| ≤ 2 * pertM1 * α * |ξ| ^ 6 :=
    (abs_vel_sum_le_weightedStateNorm n u).trans hu
  have hid : (z 0 * z 3 - z 1 * z 2) - (z₀ 0 * z₀ 3 - z₀ 1 * z₀ 2) =
      (z₀ 0 * u 3 - z₀ 1 * u 2) + (u 0 * z 3 - u 1 * z 2) := by
    subst hz; simp only [Pi.add_apply]; ring
  rw [hid]
  have htri1 := abs_add_le (z₀ 0 * u 3 - z₀ 1 * u 2) (u 0 * z 3 - u 1 * z 2)
  have ha : |z₀ 0 * u 3 - z₀ 1 * u 2| ≤ |u 3| + |u 2| := by
    have h := abs_sub (z₀ 0 * u 3) (z₀ 1 * u 2); rw [abs_mul, abs_mul] at h
    linarith [mul_le_of_le_one_left (abs_nonneg (u 3)) hz₀_0,
      mul_le_of_le_one_left (abs_nonneg (u 2)) hz₀_1]
  have hb : |u 0 * z 3 - u 1 * z 2| ≤ 2 * (n : ℝ) * (|u 0| + |u 1|) := by
    have h := abs_sub (u 0 * z 3) (u 1 * z 2); rw [abs_mul, abs_mul] at h
    have h3' := mul_le_mul_of_nonneg_left hz3 (abs_nonneg (u 0))
    have h2' := mul_le_mul_of_nonneg_left hz2 (abs_nonneg (u 1))
    linarith
  have hpos_b : 2 * (n : ℝ) * (|u 0| + |u 1|) ≤ 4 * pertM1 * α * |ξ| ^ 6 :=
    (mul_le_mul_of_nonneg_left hu_pos (by positivity)).trans_eq
      (by field_simp [hn_pos.ne']; ring)
  linarith

private lemma secondDeriv_term2_le {n : ℕ} {α ξ : ℝ} {z₀ z u : Fin 4 → ℝ}
    (hn : 1 ≤ n) (hα₀ : 0 ≤ α) (hz : z = z₀ + u)
    (hz2 : |z 2| ≤ 2 * (n : ℝ)) (hz3 : |z 3| ≤ 2 * (n : ℝ))
    (hz₀_2 : |z₀ 2| ≤ 2 * (n : ℝ)) (hz₀_3 : |z₀ 3| ≤ 2 * (n : ℝ))
    (hu : weightedStateNorm n u ≤ 2 * pertM1 * α * |ξ| ^ 6) :
    |2 * ((z 2 ^ 2 + z 3 ^ 2) - (z₀ 2 ^ 2 + z₀ 3 ^ 2))| ≤
      (n : ℝ) ^ 2 * (16 * pertM1 * α * |ξ| ^ 6) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu_vel : |u 2| + |u 3| ≤ 2 * pertM1 * α * |ξ| ^ 6 :=
    (abs_vel_sum_le_weightedStateNorm n u).trans hu
  have hid : (z 2 ^ 2 + z 3 ^ 2) - (z₀ 2 ^ 2 + z₀ 3 ^ 2) =
      (z 2 + z₀ 2) * u 2 + (z 3 + z₀ 3) * u 3 := by
    subst hz; simp only [Pi.add_apply]; ring
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_add_le ((z 2 + z₀ 2) * u 2) ((z 3 + z₀ 3) * u 3)
  rw [abs_mul, abs_mul] at htri
  have ha2 : |z 2 + z₀ 2| ≤ 4 * (n : ℝ) := (abs_add_le _ _).trans (by linarith)
  have ha3 : |z 3 + z₀ 3| ≤ 4 * (n : ℝ) := (abs_add_le _ _).trans (by linarith)
  have hm2 := mul_le_mul_of_nonneg_right ha2 (abs_nonneg (u 2))
  have hm3 := mul_le_mul_of_nonneg_right ha3 (abs_nonneg (u 3))
  have h4 : 2 * (|z 2 + z₀ 2| * |u 2| + |z 3 + z₀ 3| * |u 3|) ≤
      8 * (n : ℝ) * (|u 2| + |u 3|) := by linarith
  have hvel_n : 8 * (n : ℝ) * (|u 2| + |u 3|) ≤ (n : ℝ) * (16 * pertM1 * α * |ξ| ^ 6) :=
    (mul_le_mul_of_nonneg_left hu_vel (by positivity)).trans_eq (by ring)
  have hMnn : 0 ≤ 16 * pertM1 * α * |ξ| ^ 6 := by rw [pertM1_def]; positivity
  have hn_sq_le : (n : ℝ) * (16 * pertM1 * α * |ξ| ^ 6) ≤
      (n : ℝ) ^ 2 * (16 * pertM1 * α * |ξ| ^ 6) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hMnn
  exact (mul_le_mul_of_nonneg_left htri (by norm_num)).trans (h4.trans (hvel_n.trans hn_sq_le))

private lemma secondDeriv_term3_le {n : ℕ} {α ξ : ℝ} (hn : 1 ≤ n) (hα₀ : 0 ≤ α)
    (hξ : |ξ| ≤ pertXiMax) {r2 r₀2 a b : ℝ} (hr2_nn : 0 ≤ r2) (hr2_le : r2 ≤ 2)
    (hr_diff : |r2 - r₀2| ≤ 6 * pertM1 * α * |ξ| ^ 6) (ha : |a| ≤ 2 * |ξ| ^ 3)
    (hb_diff : |b - a| ≤ 6 * pertM1 * α * |ξ| ^ 6) :
    |16 * ((r2 - r₀2) * a + r2 * (b - a)) * ξ ^ 3| ≤
      (n : ℝ) ^ 2 * (pertM1 * α * |ξ| ^ 6) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1_le_n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hMnn : 0 ≤ pertM1 * α * |ξ| ^ 6 := by rw [pertM1_def]; positivity
  have hξ3_max : |ξ| ^ 3 ≤ (1 / 200 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq pertXiMax_def) 3
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_pow]
  have htri := abs_add_le ((r2 - r₀2) * a) (r2 * (b - a))
  rw [abs_mul, abs_mul, abs_of_nonneg hr2_nn] at htri
  have hp1 : |r2 - r₀2| * |a| ≤ 6 * pertM1 * α * |ξ| ^ 6 * 1 :=
    mul_le_mul hr_diff (ha.trans (by linarith)) (abs_nonneg _) (by positivity [pertM1_pos.le])
  have hp2 : r2 * |b - a| ≤ 2 * (6 * pertM1 * α * |ξ| ^ 6) :=
    mul_le_mul hr2_le hb_diff (abs_nonneg _) (by norm_num)
  have hsum : 16 * |(r2 - r₀2) * a + r2 * (b - a)| ≤ 288 * pertM1 * α * |ξ| ^ 6 := by linarith
  have h3 : 288 * |ξ| ^ 3 ≤ 1 := by linarith
  have hle1 : 16 * |(r2 - r₀2) * a + r2 * (b - a)| * |ξ| ^ 3 ≤ pertM1 * α * |ξ| ^ 6 := by
    have hm := mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ |ξ| ^ 3)
    have hm2 := mul_le_mul_of_nonneg_left h3 hMnn
    calc 16 * |(r2 - r₀2) * a + r2 * (b - a)| * |ξ| ^ 3
        ≤ 288 * pertM1 * α * |ξ| ^ 6 * |ξ| ^ 3 := hm
      _ = pertM1 * α * |ξ| ^ 6 * (288 * |ξ| ^ 3) := by ring
      _ ≤ pertM1 * α * |ξ| ^ 6 * 1 := hm2
      _ = pertM1 * α * |ξ| ^ 6 := mul_one _
  exact hle1.trans (le_mul_of_one_le_left hMnn h1_le_n2)

private lemma secondDeriv_term4_le {n : ℕ} {α ξ : ℝ} (hn : 1 ≤ n) (hα₀ : 0 ≤ α)
    (hξ : |ξ| ≤ pertXiMax) {r2 r₀2 : ℝ} (hr2_nn : 0 ≤ r2) (hr2_le : r2 ≤ 2)
    (hr₀2_nn : 0 ≤ r₀2) (hr₀2_le : r₀2 ≤ 1)
    (hr_diff : |r2 - r₀2| ≤ 6 * pertM1 * α * |ξ| ^ 6) :
    |24 * (r2 ^ 3 - r₀2 ^ 3) * ξ ^ 6| ≤ (n : ℝ) ^ 2 * (pertM1 * α * |ξ| ^ 6) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1_le_n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hMnn : 0 ≤ pertM1 * α * |ξ| ^ 6 := by rw [pertM1_def]; positivity
  have hξ6_max : |ξ| ^ 6 ≤ (1 / 200 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq pertXiMax_def) 6
  have hid : r2 ^ 3 - r₀2 ^ 3 = (r2 - r₀2) * (r2 ^ 2 + r2 * r₀2 + r₀2 ^ 2) := by ring
  rw [hid, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_pow]
  have hf : |r2 ^ 2 + r2 * r₀2 + r₀2 ^ 2| ≤ 7 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have hprod : 24 * (|r2 - r₀2| * |r2 ^ 2 + r2 * r₀2 + r₀2 ^ 2|) ≤
      (6 * 7 * 24) * pertM1 * α * |ξ| ^ 6 := by
    have hm := mul_le_mul hr_diff hf (abs_nonneg _) (by positivity [pertM1_pos.le])
    exact (mul_le_mul_of_nonneg_left hm (by norm_num)).trans_eq (by ring)
  have h1008 : 6 * 7 * 24 * |ξ| ^ 6 ≤ 1 := by linarith
  have hle1 : 24 * (|r2 - r₀2| * |r2 ^ 2 + r2 * r₀2 + r₀2 ^ 2|) * |ξ| ^ 6 ≤
      pertM1 * α * |ξ| ^ 6 := by
    have hm := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ |ξ| ^ 6)
    have hm2 := mul_le_mul_of_nonneg_left h1008 hMnn
    calc 24 * (|r2 - r₀2| * |r2 ^ 2 + r2 * r₀2 + r₀2 ^ 2|) * |ξ| ^ 6
        ≤ (6 * 7 * 24) * pertM1 * α * |ξ| ^ 6 * |ξ| ^ 6 := hm
      _ = pertM1 * α * |ξ| ^ 6 * (6 * 7 * 24 * |ξ| ^ 6) := by ring
      _ ≤ pertM1 * α * |ξ| ^ 6 * 1 := hm2
      _ = pertM1 * α * |ξ| ^ 6 := mul_one _
  exact hle1.trans (le_mul_of_one_le_left hMnn h1_le_n2)

private lemma secondDeriv_term5_le {n : ℕ} {α ξ u0 u1 p2 p3 : ℝ} (hn : 1 ≤ n)
    (hα₀ : 0 ≤ α) (hu0 : |u0| ≤ 2) (hu1 : |u1| ≤ 2)
    (hp2 : |p2| ≤ 20000 * α * |ξ| ^ 6) (hp3 : |p3| ≤ 20000 * α * |ξ| ^ 6) :
    |2 * (u0 * p2 + u1 * p3)| ≤ (n : ℝ) ^ 2 * (160000 * α * |ξ| ^ 6) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1_le_n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_add_le (u0 * p2) (u1 * p3)
  rw [abs_mul, abs_mul] at htri
  have hm0 := mul_le_mul hu0 hp2 (abs_nonneg _) (by norm_num)
  have hm1 := mul_le_mul hu1 hp3 (abs_nonneg _) (by norm_num)
  have h1 : 2 * (|u0| * |p2| + |u1| * |p3|) ≤ 160000 * α * |ξ| ^ 6 := by linarith
  exact ((mul_le_mul_of_nonneg_left htri (by norm_num)).trans h1).trans
    (le_mul_of_one_le_left (by positivity) h1_le_n2)

private lemma unpertF0_radial_secondDeriv_exp {n : ℕ} {ξ : ℝ} (w : Fin 4 → ℝ) :
    w 0 * unpertF0 n ξ w 2 + w 2 ^ 2 + w 1 * unpertF0 n ξ w 3 + w 3 ^ 2 =
      -(n : ℝ) ^ 2 * (w 0 ^ 2 + w 1 ^ 2) + (w 2 ^ 2 + w 3 ^ 2) +
        8 * (w 0 ^ 2 + w 1 ^ 2) * (w 0 * w 3 - w 1 * w 2) * ξ ^ 3 +
        12 * (w 0 ^ 2 + w 1 ^ 2) ^ 3 * ξ ^ 6 := by
  rw [unpertF0_apply_two, unpertF0_apply_three]; ring

private lemma secondDeriv_pert_decomp (n ξ p2 p3 x0 x1 x2 x3 y0 y1 y2 y3 : ℝ) :
    2 * ((-(n ^ 2) * (y0 ^ 2 + y1 ^ 2) + (y2 ^ 2 + y3 ^ 2) +
          8 * (y0 ^ 2 + y1 ^ 2) * (y0 * y3 - y1 * y2) * ξ ^ 3 +
          12 * (y0 ^ 2 + y1 ^ 2) ^ 3 * ξ ^ 6) + (y0 * p2 + y1 * p3)) -
        2 * (-(n ^ 2) * (x0 ^ 2 + x1 ^ 2) + (x2 ^ 2 + x3 ^ 2) +
          8 * (x0 ^ 2 + x1 ^ 2) * (x0 * x3 - x1 * x2) * ξ ^ 3 +
          12 * (x0 ^ 2 + x1 ^ 2) ^ 3 * ξ ^ 6) =
      -2 * n ^ 2 * (y0 ^ 2 + y1 ^ 2 - (x0 ^ 2 + x1 ^ 2)) +
        2 * ((y2 ^ 2 + y3 ^ 2) - (x2 ^ 2 + x3 ^ 2)) +
        16 * ((y0 ^ 2 + y1 ^ 2 - (x0 ^ 2 + x1 ^ 2)) * (x0 * x3 - x1 * x2) +
          (y0 ^ 2 + y1 ^ 2) * ((y0 * y3 - y1 * y2) - (x0 * x3 - x1 * x2))) * ξ ^ 3 +
        24 * ((y0 ^ 2 + y1 ^ 2) ^ 3 - (x0 ^ 2 + x1 ^ 2) ^ 3) * ξ ^ 6 +
        2 * (y0 * p2 + y1 * p3) := by
  ring

private lemma secondDeriv_pert_scalar_bound {n : ℕ} {α ξ C : ℝ} (hn : 1 ≤ n)
    (hα₀ : 0 ≤ α) (hM : 30 * pertM1 + 160000 ≤ C) {t1 t2 t3 t4 t5 : ℝ}
    (ht1 : |t1| ≤ (n : ℝ) ^ 2 * (12 * pertM1 * α * |ξ| ^ 6))
    (ht2 : |t2| ≤ (n : ℝ) ^ 2 * (16 * pertM1 * α * |ξ| ^ 6))
    (ht3 : |t3| ≤ (n : ℝ) ^ 2 * (pertM1 * α * |ξ| ^ 6))
    (ht4 : |t4| ≤ (n : ℝ) ^ 2 * (pertM1 * α * |ξ| ^ 6))
    (ht5 : |t5| ≤ (n : ℝ) ^ 2 * (160000 * α * |ξ| ^ 6)) :
    |t1 + t2 + t3 + t4 + t5| ≤ (n : ℝ) ^ 2 * (C * α * |ξ| ^ 6) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h12 := (abs_add_le t1 t2).trans (add_le_add ht1 ht2)
  have h123 := (abs_add_le (t1 + t2) t3).trans (add_le_add h12 ht3)
  have h1234 := (abs_add_le (t1 + t2 + t3) t4).trans (add_le_add h123 ht4)
  have h12345 := (abs_add_le (t1 + t2 + t3 + t4) t5).trans (add_le_add h1234 ht5)
  have hsum : (n : ℝ) ^ 2 * (12 * pertM1 * α * |ξ| ^ 6) +
      (n : ℝ) ^ 2 * (16 * pertM1 * α * |ξ| ^ 6) + (n : ℝ) ^ 2 * (pertM1 * α * |ξ| ^ 6) +
      (n : ℝ) ^ 2 * (pertM1 * α * |ξ| ^ 6) + (n : ℝ) ^ 2 * (160000 * α * |ξ| ^ 6) =
      (30 * pertM1 + 160000) * ((n : ℝ) ^ 2 * α * |ξ| ^ 6) := by ring
  have hfin : (30 * pertM1 + 160000) * ((n : ℝ) ^ 2 * α * |ξ| ^ 6) ≤
      (n : ℝ) ^ 2 * (C * α * |ξ| ^ 6) :=
    (mul_le_mul_of_nonneg_right hM (by positivity)).trans_eq (by ring)
  exact h12345.trans (hsum.le.trans hfin)

private lemma secondDeriv_pert_decomp_vec (n : ℕ) (ξ p2 p3 : ℝ) (z₀ z : Fin 4 → ℝ) {c : ℝ}
    (hz₀_2d : 2 * (z₀ 0 * unpertF0 n ξ z₀ 2 + z₀ 2 ^ 2 +
      z₀ 1 * unpertF0 n ξ z₀ 3 + z₀ 3 ^ 2) = c) :
    2 * (z 0 * (unpertF0 n ξ z 2 + p2) + z 2 ^ 2 +
        z 1 * (unpertF0 n ξ z 3 + p3) + z 3 ^ 2) - c =
      -2 * (n : ℝ) ^ 2 * (z 0 ^ 2 + z 1 ^ 2 - (z₀ 0 ^ 2 + z₀ 1 ^ 2)) +
        2 * ((z 2 ^ 2 + z 3 ^ 2) - (z₀ 2 ^ 2 + z₀ 3 ^ 2)) +
        16 * ((z 0 ^ 2 + z 1 ^ 2 - (z₀ 0 ^ 2 + z₀ 1 ^ 2)) * (z₀ 0 * z₀ 3 - z₀ 1 * z₀ 2) +
          (z 0 ^ 2 + z 1 ^ 2) * ((z 0 * z 3 - z 1 * z 2) - (z₀ 0 * z₀ 3 - z₀ 1 * z₀ 2))) *
            ξ ^ 3 +
        24 * ((z 0 ^ 2 + z 1 ^ 2) ^ 3 - (z₀ 0 ^ 2 + z₀ 1 ^ 2) ^ 3) * ξ ^ 6 +
        2 * (z 0 * p2 + z 1 * p3) := by
  have hzp : z 0 * (unpertF0 n ξ z 2 + p2) + z 2 ^ 2 + z 1 * (unpertF0 n ξ z 3 + p3) + z 3 ^ 2 =
      (z 0 * unpertF0 n ξ z 2 + z 2 ^ 2 + z 1 * unpertF0 n ξ z 3 + z 3 ^ 2) +
        (z 0 * p2 + z 1 * p3) := by ring
  rw [← hz₀_2d, hzp, unpertF0_radial_secondDeriv_exp z, unpertF0_radial_secondDeriv_exp z₀]
  exact secondDeriv_pert_decomp (n : ℝ) ξ p2 p3
    (z₀ 0) (z₀ 1) (z₀ 2) (z₀ 3) (z 0) (z 1) (z 2) (z 3)

private lemma secondDeriv_pert_core {n : ℕ} (hn : 1 ≤ n) {α ξ T p2 p3 : ℝ}
    {z₀ z u : Fin 4 → ℝ} (hz : z = z₀ + u) (hα₀ : 0 ≤ α) (hξ : |ξ| ≤ pertXiMax)
    (hu : weightedStateNorm n u ≤ 2 * pertM1 * α * |ξ| ^ 6)
    (hz₀_0 : |z₀ 0| ≤ 1) (hz₀_1 : |z₀ 1| ≤ 1)
    (hz₀_2 : |z₀ 2| ≤ 2 * (n : ℝ)) (hz₀_3 : |z₀ 3| ≤ 2 * (n : ℝ))
    (hr₀2_le : z₀ 0 ^ 2 + z₀ 1 ^ 2 ≤ 1)
    (hang₀ : |z₀ 0 * z₀ 3 - z₀ 1 * z₀ 2| ≤ 2 * |ξ| ^ 3)
    (hz₀_2d : 2 * (z₀ 0 * unpertF0 n ξ z₀ 2 + z₀ 2 ^ 2 +
      z₀ 1 * unpertF0 n ξ z₀ 3 + z₀ 3 ^ 2) = 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T))
    (hz_sq : z 0 ^ 2 + z 1 ^ 2 ≤ 2)
    (hz2 : |z 2| ≤ 2 * (n : ℝ)) (hz3 : |z 3| ≤ 2 * (n : ℝ))
    (hr_diff : |z 0 ^ 2 + z 1 ^ 2 - (z₀ 0 ^ 2 + z₀ 1 ^ 2)| ≤ 6 * pertM1 * α * |ξ| ^ 6)
    (hp2 : |p2| ≤ 20000 * α * |ξ| ^ 6) (hp3 : |p3| ≤ 20000 * α * |ξ| ^ 6) :
    |2 * (z 0 * (unpertF0 n ξ z 2 + p2) + z 2 ^ 2 +
        z 1 * (unpertF0 n ξ z 3 + p3) + z 3 ^ 2) -
        2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)| ≤
      (n : ℝ) ^ 2 * (radApproxConst2 * α * |ξ| ^ 6) := by
  have hr₀2_nn : 0 ≤ z₀ 0 ^ 2 + z₀ 1 ^ 2 := by positivity
  have hr2_nn : 0 ≤ z 0 ^ 2 + z 1 ^ 2 := by positivity
  have hz_0 : |z 0| ≤ 2 := abs_le.mpr
    ⟨by nlinarith [hz_sq, sq_nonneg (z 1)], by nlinarith [hz_sq, sq_nonneg (z 1)]⟩
  have hz_1 : |z 1| ≤ 2 := abs_le.mpr
    ⟨by nlinarith [hz_sq, sq_nonneg (z 0)], by nlinarith [hz_sq, sq_nonneg (z 0)]⟩
  have ht1 : |-2 * (n : ℝ) ^ 2 * (z 0 ^ 2 + z 1 ^ 2 - (z₀ 0 ^ 2 + z₀ 1 ^ 2))| ≤
      (n : ℝ) ^ 2 * (12 * pertM1 * α * |ξ| ^ 6) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    exact (mul_le_mul_of_nonneg_left hr_diff (by positivity)).trans_eq (by ring)
  have ht2 := secondDeriv_term2_le hn hα₀ hz hz2 hz3 hz₀_2 hz₀_3 hu
  have hang_diff := secondDeriv_ang_diff_le hn hz hz₀_0 hz₀_1 hz2 hz3 hu
  have ht3 := secondDeriv_term3_le hn hα₀ hξ hr2_nn hz_sq hr_diff hang₀ hang_diff
  have ht4 := secondDeriv_term4_le hn hα₀ hξ hr2_nn hz_sq hr₀2_nn hr₀2_le hr_diff
  have ht5 := secondDeriv_term5_le hn hα₀ hz_0 hz_1 hp2 hp3
  have hM : 30 * pertM1 + 160000 ≤ radApproxConst2 := by
    rw [pertM1_def, radApproxConst2_def]; norm_num
  rw [secondDeriv_pert_decomp_vec n ξ p2 p3 z₀ z hz₀_2d]
  exact secondDeriv_pert_scalar_bound hn hα₀ hM ht1 ht2 ht3 ht4 ht5

private lemma abs_scaledSqDistSecondDeriv_pert_sub_le {n : ℕ} (hn : 1 ≤ n)
    {α ξ θ₀ T : ℝ} (p2 p3 : ℝ) {u : Fin 4 → ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hξ : |ξ| ≤ pertXiMax)
    (hu : weightedStateNorm n u ≤ 2 * pertM1 * α * |ξ| ^ 6)
    (hz_sq : (unpertEjection n ξ θ₀ T + u) 0 ^ 2 + (unpertEjection n ξ θ₀ T + u) 1 ^ 2 ≤ 2)
    (hz2 : |(unpertEjection n ξ θ₀ T + u) 2| ≤ 2 * (n : ℝ))
    (hz3 : |(unpertEjection n ξ θ₀ T + u) 3| ≤ 2 * (n : ℝ))
    (hp2 : |p2| ≤ 20000 * α * |ξ| ^ 6) (hp3 : |p3| ≤ 20000 * α * |ξ| ^ 6) :
    |2 * ((unpertEjection n ξ θ₀ T + u) 0 * (unpertF0 n ξ (unpertEjection n ξ θ₀ T + u) 2 + p2) +
        (unpertEjection n ξ θ₀ T + u) 2 ^ 2 +
        (unpertEjection n ξ θ₀ T + u) 1 * (unpertF0 n ξ (unpertEjection n ξ θ₀ T + u) 3 + p3) +
        (unpertEjection n ξ θ₀ T + u) 3 ^ 2) - 2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)| ≤
      (n : ℝ) ^ 2 * (radApproxConst2 * α * |ξ| ^ 6) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hξ3_max : |ξ| ^ 3 ≤ (1 / 200 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq pertXiMax_def) 3
  have hr₀2_le : unpertEjection n ξ θ₀ T 0 ^ 2 + unpertEjection n ξ θ₀ T 1 ^ 2 ≤ 1 :=
    unpertEjection_norm_sq_le_one n ξ θ₀ T
  have hr₀2_nn : 0 ≤ unpertEjection n ξ θ₀ T 0 ^ 2 + unpertEjection n ξ θ₀ T 1 ^ 2 := by
    positivity
  have hz₀_2 : |unpertEjection n ξ θ₀ T 2| ≤ 2 * (n : ℝ) := by
    linarith [abs_unpertEjection_two_le n ξ θ₀ T]
  have hz₀_3 : |unpertEjection n ξ θ₀ T 3| ≤ 2 * (n : ℝ) := by
    linarith [abs_unpertEjection_three_le n ξ θ₀ T]
  have hang₀ : |unpertEjection n ξ θ₀ T 0 * unpertEjection n ξ θ₀ T 3 -
      unpertEjection n ξ θ₀ T 1 * unpertEjection n ξ θ₀ T 2| ≤ 2 * |ξ| ^ 3 := by
    have h0 := unpertEjection_modifiedAngularMomentum_zero n ξ θ₀ T
    have heq : unpertEjection n ξ θ₀ T 0 * unpertEjection n ξ θ₀ T 3 -
        unpertEjection n ξ θ₀ T 1 * unpertEjection n ξ θ₀ T 2 =
        -2 * ξ ^ 3 * (unpertEjection n ξ θ₀ T 0 ^ 2 + unpertEjection n ξ θ₀ T 1 ^ 2) ^ 2 := by
      linarith
    rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_pow]
    have hr4 : |unpertEjection n ξ θ₀ T 0 ^ 2 + unpertEjection n ξ θ₀ T 1 ^ 2| ^ 2 ≤ 1 := by
      rw [abs_of_nonneg hr₀2_nn]; nlinarith
    exact (mul_le_mul_of_nonneg_left hr4 (by positivity)).trans_eq (by ring)
  exact secondDeriv_pert_core hn (z := unpertEjection n ξ θ₀ T + u) rfl hα₀ hξ hu
    (abs_unpertEjection_zero_le_one n ξ θ₀ T) (abs_unpertEjection_one_le_one n ξ θ₀ T)
    hz₀_2 hz₀_3 hr₀2_le hang₀ (unpert_secondDeriv_eq hn ξ θ₀ T) hz_sq hz2 hz3
    (secondDeriv_r_diff_le hn hα₀ hα₁ hξ hu) hp2 hp3

private lemma abs_scaledSqDistDeriv_corot_sub_angle_le {n : ℕ} {α ξ θ₁ θ₂ : ℝ}
    {z₁ z₂ w₁ w₂ : Fin 4 → ℝ} (hn : 1 ≤ n) (hα₀ : 0 ≤ α)
    (hz₁ : z₁ = phaseRot θ₁ w₁) (hz₂ : z₂ = phaseRot θ₂ w₂)
    (hw₁_sq : z₁ 0 ^ 2 + z₁ 1 ^ 2 ≤ 2) (hw₂_2 : |z₂ 2| ≤ 2 * (n : ℝ))
    (hw₂_3 : |z₂ 3| ≤ 2 * (n : ℝ))
    (hdiff : weightedStateNorm n (w₁ - w₂) ≤ pertCorotAngleLip * α * |ξ| ^ 6 * |θ₁ - θ₂|) :
    |scaledSqDistDeriv z₁ - scaledSqDistDeriv z₂| ≤
      radLipConst * α * |ξ| ^ 6 * |θ₁ - θ₂| := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrot1 : scaledSqDistDeriv z₁ = scaledSqDistDeriv w₁ := by
    rw [hz₁, scaledSqDistDeriv_phaseRot]
  have hrot2 : scaledSqDistDeriv z₂ = scaledSqDistDeriv w₂ := by
    rw [hz₂, scaledSqDistDeriv_phaseRot]
  have hw₁_01 : w₁ 0 ^ 2 + w₁ 1 ^ 2 ≤ 2 := by
    have hs := congrArg scaledSqDist hz₁
    rw [scaledSqDist_phaseRot, scaledSqDist_def, scaledSqDist_def] at hs; linarith
  have hw₁_0 : |w₁ 0| ≤ 2 := abs_le.mpr
    ⟨by nlinarith [hw₁_01, sq_nonneg (w₁ 1)], by nlinarith [hw₁_01, sq_nonneg (w₁ 1)]⟩
  have hw₁_1 : |w₁ 1| ≤ 2 := abs_le.mpr
    ⟨by nlinarith [hw₁_01, sq_nonneg (w₁ 0)], by nlinarith [hw₁_01, sq_nonneg (w₁ 0)]⟩
  have hw₂_eq : w₂ = phaseRot (-θ₂) z₂ := by rw [hz₂, phaseRot_neg_cancel]
  have hw₂_v2 : |w₂ 2| ≤ 4 * (n : ℝ) := by
    rw [hw₂_eq, phaseRot_apply_two]
    exact (abs_sub _ _).trans <| by
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul hw₂_2 (Real.abs_cos_le_one (-θ₂)) (abs_nonneg _) (by positivity),
        mul_le_mul hw₂_3 (Real.abs_sin_le_one (-θ₂)) (abs_nonneg _) (by positivity)]
  have hw₂_v3 : |w₂ 3| ≤ 4 * (n : ℝ) := by
    rw [hw₂_eq, phaseRot_apply_three]
    exact (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul hw₂_2 (Real.abs_sin_le_one (-θ₂)) (abs_nonneg _) (by positivity),
        mul_le_mul hw₂_3 (Real.abs_cos_le_one (-θ₂)) (abs_nonneg _) (by positivity)]
  set Δ := w₁ - w₂
  have hΔ_pos : |Δ 0| + |Δ 1| ≤ pertCorotAngleLip * α * |ξ| ^ 6 * |θ₁ - θ₂| / (n : ℝ) :=
    (abs_pos_sum_le_weightedStateNorm hn Δ).trans (div_le_div_of_nonneg_right hdiff hn_pos.le)
  have hΔ_vel : |Δ 2| + |Δ 3| ≤ pertCorotAngleLip * α * |ξ| ^ 6 * |θ₁ - θ₂| :=
    (abs_vel_sum_le_weightedStateNorm n Δ).trans hdiff
  rw [hrot1, hrot2, scaledSqDistDeriv_def, scaledSqDistDeriv_def]
  have heq : 2 * (w₁ 0 * w₁ 2 + w₁ 1 * w₁ 3) - 2 * (w₂ 0 * w₂ 2 + w₂ 1 * w₂ 3) =
      2 * (w₁ 0 * Δ 2 + Δ 0 * w₂ 2 + w₁ 1 * Δ 3 + Δ 1 * w₂ 3) := by
    dsimp [Δ]; ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), radLipConst_def]
  have htri1 := abs_add_le (w₁ 0 * Δ 2 + Δ 0 * w₂ 2 + w₁ 1 * Δ 3) (Δ 1 * w₂ 3)
  have htri2 := abs_add_le (w₁ 0 * Δ 2 + Δ 0 * w₂ 2) (w₁ 1 * Δ 3)
  have htri3 := abs_add_le (w₁ 0 * Δ 2) (Δ 0 * w₂ 2)
  have ha0 : |w₁ 0 * Δ 2| ≤ 2 * |Δ 2| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hw₁_0 (abs_nonneg _)
  have ha1 : |w₁ 1 * Δ 3| ≤ 2 * |Δ 3| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hw₁_1 (abs_nonneg _)
  have hb0 : |Δ 0 * w₂ 2| ≤ 4 * (n : ℝ) * |Δ 0| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hw₂_v2 (abs_nonneg _)
  have hb1 : |Δ 1 * w₂ 3| ≤ 4 * (n : ℝ) * |Δ 1| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hw₂_v3 (abs_nonneg _)
  have hterm_pos : 4 * (n : ℝ) * (|Δ 0| + |Δ 1|) ≤
      4 * pertCorotAngleLip * α * |ξ| ^ 6 * |θ₁ - θ₂| :=
    (mul_le_mul_of_nonneg_left hΔ_pos (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
  have h2_le : 2 * |w₁ 0 * Δ 2 + Δ 0 * w₂ 2 + w₁ 1 * Δ 3 + Δ 1 * w₂ 3| ≤
      12 * pertCorotAngleLip * α * |ξ| ^ 6 * |θ₁ - θ₂| := by linarith
  have hC : 12 * pertCorotAngleLip ≤ 200000000000 := by norm_num [pertCorotAngleLip_def]
  have hnonneg : 0 ≤ α * |ξ| ^ 6 * |θ₁ - θ₂| := by positivity
  have hmul : 12 * pertCorotAngleLip * (α * |ξ| ^ 6 * |θ₁ - θ₂|) ≤
      200000000000 * (α * |ξ| ^ 6 * |θ₁ - θ₂|) := mul_le_mul_of_nonneg_right hC hnonneg
  exact h2_le.trans ((le_of_eq (by ring)).trans (hmul.trans_eq (by ring)))

private lemma abs_scaledSqDistDeriv_pi_pert_sub_le {n : ℕ} {α ξ θ₀ : ℝ} {z : Fin 4 → ℝ}
    (hn : 1 ≤ n) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hξ : |ξ| ≤ pertXiMax)
    (hz0 : |z 0 - pertCoeffU6 α n θ₀ * ξ ^ 6| ≤ pertFullPiConst * (α / (n : ℝ)) * |ξ| ^ 8)
    (hz1 : |z 1 - pertCoeffV6 α n θ₀ * ξ ^ 6| ≤ pertFullPiConst * (α / (n : ℝ)) * |ξ| ^ 8)
    (hz2 : |z 2 - unpertEjection n ξ θ₀ Real.pi 2| ≤ pertFullPiConst * α * |ξ| ^ 8)
    (hz3 : |z 3 - unpertEjection n ξ θ₀ Real.pi 3| ≤ pertFullPiConst * α * |ξ| ^ 8) :
    |scaledSqDistDeriv z -
        (-15 * α * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / 4 * ξ ^ 6)| ≤
      radPiConst * α * |ξ| ^ 8 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set u6 := pertCoeffU6 α n θ₀ * ξ ^ 6; set v6 := pertCoeffV6 α n θ₀ * ξ ^ 6
  set c₀ := (-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ₀
  set s₀ := (-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ₀
  have hlead : 2 * (u6 * c₀ + v6 * s₀) =
      -15 * α * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / 4 * ξ ^ 6 := by
    have h12 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have htrig := cos_sq_mul_quintic_add_sin_sq_mul_quintic θ₀
    dsimp [u6, v6, c₀, s₀]
    rw [pertCoeffU6_def, pertCoeffV6_def]
    calc 2 * ((-15 * (-1 : ℝ) ^ n * α * Real.pi * Real.cos θ₀ * (2 * Real.cos θ₀ ^ 4 - 1) /
          (2 * (n : ℝ)) * ξ ^ 6) * ((-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ₀) +
          (-15 * (-1 : ℝ) ^ n * α * Real.pi * Real.sin θ₀ * (2 * Real.sin θ₀ ^ 4 - 1) /
          (2 * (n : ℝ)) * ξ ^ 6) * ((-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ₀))
        = -15 * α * Real.pi * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((n : ℝ) / (n : ℝ)) *
            (Real.cos θ₀ ^ 2 * (2 * Real.cos θ₀ ^ 4 - 1) +
              Real.sin θ₀ ^ 2 * (2 * Real.sin θ₀ ^ 4 - 1)) * ξ ^ 6 := by ring
      _ = -15 * α * Real.pi * 1 * 1 * ((3 * Real.cos (4 * θ₀) + 1) / 4) * ξ ^ 6 := by
            rw [h12, div_self hn_pos.ne', htrig]
      _ = -15 * α * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / 4 * ξ ^ 6 := by ring
  have hsplit : scaledSqDistDeriv z -
      (-15 * α * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / 4 * ξ ^ 6) =
      2 * ((z 0 - u6) * c₀ + z 0 * (z 2 - c₀) + (z 1 - v6) * s₀ + z 1 * (z 3 - s₀)) := by
    rw [← hlead, scaledSqDistDeriv_def]; ring
  have hc₀_le : |c₀| ≤ (n : ℝ) := by
    dsimp [c₀]; rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hn_pos]
    exact mul_le_of_le_one_right hn_pos.le (Real.abs_cos_le_one _)
  have hs₀_le : |s₀| ≤ (n : ℝ) := by
    dsimp [s₀]; rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hn_pos]
    exact mul_le_of_le_one_right hn_pos.le (Real.abs_sin_le_one _)
  have hu6_le : |u6| ≤ 30 * (α / (n : ℝ)) * |ξ| ^ 6 := by
    dsimp [u6]; rw [pertCoeffU6_def]
    simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_pos hn_pos, abs_of_pos Real.pi_pos, abs_of_nonneg hα₀,
      abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hc4 : |2 * Real.cos θ₀ ^ 4 - 1| ≤ 1 := by
      have h0 : 0 ≤ Real.cos θ₀ ^ 4 := by
        rw [show Real.cos θ₀ ^ 4 = (Real.cos θ₀ ^ 2) ^ 2 by ring]; positivity
      have h1 : Real.cos θ₀ ^ 4 ≤ 1 := by
        calc Real.cos θ₀ ^ 4 = (Real.cos θ₀ ^ 2) ^ 2 := by ring
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (Real.cos_sq_le_one θ₀) 2
          _ = 1 := one_pow 2
      rw [abs_le]; constructor <;> linarith
    have htrig : Real.pi * |Real.cos θ₀| * |2 * Real.cos θ₀ ^ 4 - 1| ≤ 4 := by
      have h3 : |Real.cos θ₀| * |2 * Real.cos θ₀ ^ 4 - 1| ≤ 1 :=
        (mul_le_mul (Real.abs_cos_le_one _) hc4 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      calc Real.pi * |Real.cos θ₀| * |2 * Real.cos θ₀ ^ 4 - 1|
          = Real.pi * (|Real.cos θ₀| * |2 * Real.cos θ₀ ^ 4 - 1|) := by ring
        _ ≤ 4 * 1 := mul_le_mul Real.pi_lt_four.le h3 (by positivity) (by norm_num)
        _ = 4 := mul_one 4
    have h15_30 : 15 * (Real.pi * |Real.cos θ₀| * |2 * Real.cos θ₀ ^ 4 - 1|) / 2 ≤ 30 := by
      linarith
    have hprod := mul_le_mul_of_nonneg_right h15_30 (by positivity : 0 ≤ (α / (n : ℝ)) * |ξ| ^ 6)
    exact (le_of_eq (by ring)).trans (hprod.trans_eq (by ring))
  have hv6_le : |v6| ≤ 30 * (α / (n : ℝ)) * |ξ| ^ 6 := by
    dsimp [v6]; rw [pertCoeffV6_def]
    simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_pos hn_pos, abs_of_pos Real.pi_pos, abs_of_nonneg hα₀,
      abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hs4 : |2 * Real.sin θ₀ ^ 4 - 1| ≤ 1 := by
      have h0 : 0 ≤ Real.sin θ₀ ^ 4 := by
        rw [show Real.sin θ₀ ^ 4 = (Real.sin θ₀ ^ 2) ^ 2 by ring]; positivity
      have h1 : Real.sin θ₀ ^ 4 ≤ 1 := by
        calc Real.sin θ₀ ^ 4 = (Real.sin θ₀ ^ 2) ^ 2 := by ring
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (Real.sin_sq_le_one θ₀) 2
          _ = 1 := one_pow 2
      rw [abs_le]; constructor <;> linarith
    have htrig : Real.pi * |Real.sin θ₀| * |2 * Real.sin θ₀ ^ 4 - 1| ≤ 4 := by
      have h3 : |Real.sin θ₀| * |2 * Real.sin θ₀ ^ 4 - 1| ≤ 1 :=
        (mul_le_mul (Real.abs_sin_le_one _) hs4 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      calc Real.pi * |Real.sin θ₀| * |2 * Real.sin θ₀ ^ 4 - 1|
          = Real.pi * (|Real.sin θ₀| * |2 * Real.sin θ₀ ^ 4 - 1|) := by ring
        _ ≤ 4 * 1 := mul_le_mul Real.pi_lt_four.le h3 (by positivity) (by norm_num)
        _ = 4 := mul_one 4
    have h15_30 : 15 * (Real.pi * |Real.sin θ₀| * |2 * Real.sin θ₀ ^ 4 - 1|) / 2 ≤ 30 := by
      linarith
    have hprod := mul_le_mul_of_nonneg_right h15_30 (by positivity : 0 ≤ (α / (n : ℝ)) * |ξ| ^ 6)
    exact (le_of_eq (by ring)).trans (hprod.trans_eq (by ring))
  have hξ2 : |ξ| ^ 2 ≤ (1 / 200 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq pertXiMax_def) 2
  have hξ6 : |ξ| ^ 6 ≤ (1 / 200 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg ξ) (hξ.trans_eq pertXiMax_def) 6
  have hz0_abs : |z 0| ≤ 1300000 * (α / (n : ℝ)) * |ξ| ^ 6 := by
    have htri := (abs_add_le (z 0 - u6) u6).trans (add_le_add hz0 hu6_le)
    rw [sub_add_cancel] at htri
    have h8_6 : pertFullPiConst * |ξ| ^ 2 ≤ 1250000 := by
      rw [pertFullPiConst_def]; linarith
    have hmul : pertFullPiConst * |ξ| ^ 2 * ((α / (n : ℝ)) * |ξ| ^ 6) ≤
        1250000 * ((α / (n : ℝ)) * |ξ| ^ 6) :=
      mul_le_mul_of_nonneg_right h8_6 (by positivity : 0 ≤ (α / (n : ℝ)) * |ξ| ^ 6)
    have hmul' : pertFullPiConst * (α / (n : ℝ)) * |ξ| ^ 8 ≤
        1250000 * (α / (n : ℝ)) * |ξ| ^ 6 :=
      (le_of_eq (by ring)).trans (hmul.trans_eq (by ring))
    have h30 : 1250000 * (α / (n : ℝ)) * |ξ| ^ 6 + 30 * (α / (n : ℝ)) * |ξ| ^ 6 ≤
        1300000 * (α / (n : ℝ)) * |ξ| ^ 6 := by
      have hnn : 0 ≤ (α / (n : ℝ)) * |ξ| ^ 6 := by positivity
      linarith
    exact htri.trans ((add_le_add hmul' (le_refl _)).trans h30)
  have hz1_abs : |z 1| ≤ 1300000 * (α / (n : ℝ)) * |ξ| ^ 6 := by
    have htri := (abs_add_le (z 1 - v6) v6).trans (add_le_add hz1 hv6_le)
    rw [sub_add_cancel] at htri
    have h8_6 : pertFullPiConst * |ξ| ^ 2 ≤ 1250000 := by
      rw [pertFullPiConst_def]; linarith
    have hmul : pertFullPiConst * |ξ| ^ 2 * ((α / (n : ℝ)) * |ξ| ^ 6) ≤
        1250000 * ((α / (n : ℝ)) * |ξ| ^ 6) :=
      mul_le_mul_of_nonneg_right h8_6 (by positivity : 0 ≤ (α / (n : ℝ)) * |ξ| ^ 6)
    have hmul' : pertFullPiConst * (α / (n : ℝ)) * |ξ| ^ 8 ≤
        1250000 * (α / (n : ℝ)) * |ξ| ^ 6 :=
      (le_of_eq (by ring)).trans (hmul.trans_eq (by ring))
    have h30 : 1250000 * (α / (n : ℝ)) * |ξ| ^ 6 + 30 * (α / (n : ℝ)) * |ξ| ^ 6 ≤
        1300000 * (α / (n : ℝ)) * |ξ| ^ 6 := by
      have hnn : 0 ≤ (α / (n : ℝ)) * |ξ| ^ 6 := by positivity
      linarith
    exact htri.trans ((add_le_add hmul' (le_refl _)).trans h30)
  have hΔc : |z 2 - c₀| ≤ 4 * (n : ℝ) * |ξ| ^ 3 + pertFullPiConst * α * |ξ| ^ 8 := by
    have h0 : |unpertEjection n ξ θ₀ Real.pi 2 - c₀| ≤ 4 * (n : ℝ) * |ξ| ^ 3 := by
      rw [unpertEjection_pi_two]; dsimp [c₀]
      rw [show (-1 : ℝ) ^ n * (n : ℝ) * Real.cos (θ₀ - Real.pi * ξ ^ 3) -
          (-1 : ℝ) ^ n * (n : ℝ) * Real.cos θ₀ =
          ((-1 : ℝ) ^ n * (n : ℝ)) * (Real.cos (θ₀ - Real.pi * ξ ^ 3) - Real.cos θ₀) by ring,
        abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hn_pos]
      have hc1 : |Real.cos (θ₀ - Real.pi * ξ ^ 3) - Real.cos θ₀| ≤ Real.pi * |ξ| ^ 3 := by
        refine (Real.abs_cos_sub_cos_le (θ₀ - Real.pi * ξ ^ 3) θ₀).trans_eq ?_
        rw [show θ₀ - Real.pi * ξ ^ 3 - θ₀ = -(Real.pi * ξ ^ 3) by ring, abs_neg, abs_mul,
          abs_of_pos Real.pi_pos, abs_pow]
      have hc2 : Real.pi * |ξ| ^ 3 ≤ 4 * |ξ| ^ 3 :=
        mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by positivity)
      exact (mul_le_mul_of_nonneg_left (hc1.trans hc2) hn_pos.le).trans_eq (by ring)
    have htri := abs_add_le (z 2 - unpertEjection n ξ θ₀ Real.pi 2)
      (unpertEjection n ξ θ₀ Real.pi 2 - c₀)
    rw [sub_add_sub_cancel] at htri; linarith
  have hΔs : |z 3 - s₀| ≤ 4 * (n : ℝ) * |ξ| ^ 3 + pertFullPiConst * α * |ξ| ^ 8 := by
    have h0 : |unpertEjection n ξ θ₀ Real.pi 3 - s₀| ≤ 4 * (n : ℝ) * |ξ| ^ 3 := by
      rw [unpertEjection_pi_three]; dsimp [s₀]
      rw [show (-1 : ℝ) ^ n * (n : ℝ) * Real.sin (θ₀ - Real.pi * ξ ^ 3) -
          (-1 : ℝ) ^ n * (n : ℝ) * Real.sin θ₀ =
          ((-1 : ℝ) ^ n * (n : ℝ)) * (Real.sin (θ₀ - Real.pi * ξ ^ 3) - Real.sin θ₀) by ring,
        abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hn_pos]
      have hs1 : |Real.sin (θ₀ - Real.pi * ξ ^ 3) - Real.sin θ₀| ≤ Real.pi * |ξ| ^ 3 := by
        refine (Real.abs_sin_sub_sin_le (θ₀ - Real.pi * ξ ^ 3) θ₀).trans_eq ?_
        rw [show θ₀ - Real.pi * ξ ^ 3 - θ₀ = -(Real.pi * ξ ^ 3) by ring, abs_neg, abs_mul,
          abs_of_pos Real.pi_pos, abs_pow]
      have hs2 : Real.pi * |ξ| ^ 3 ≤ 4 * |ξ| ^ 3 :=
        mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by positivity)
      exact (mul_le_mul_of_nonneg_left (hs1.trans hs2) hn_pos.le).trans_eq (by ring)
    have htri := abs_add_le (z 3 - unpertEjection n ξ θ₀ Real.pi 3)
      (unpertEjection n ξ θ₀ Real.pi 3 - s₀)
    rw [sub_add_sub_cancel] at htri; linarith
  have ht1 : |(z 0 - u6) * c₀| ≤ pertFullPiConst * α * |ξ| ^ 8 := by
    rw [abs_mul]
    have hm := mul_le_mul hz0 hc₀_le (abs_nonneg _) (by positivity [pertFullPiConst_pos.le])
    exact hm.trans_eq (by field_simp [hn_pos.ne'])
  have ht3 : |(z 1 - v6) * s₀| ≤ pertFullPiConst * α * |ξ| ^ 8 := by
    rw [abs_mul]
    have hm := mul_le_mul hz1 hs₀_le (abs_nonneg _) (by positivity [pertFullPiConst_pos.le])
    exact hm.trans_eq (by field_simp [hn_pos.ne'])
  have hprod_bound : ∀ {a b : ℝ}, |a| ≤ 1300000 * (α / (n : ℝ)) * |ξ| ^ 6 →
      |b| ≤ 4 * (n : ℝ) * |ξ| ^ 3 + pertFullPiConst * α * |ξ| ^ 8 →
      |a * b| ≤ 100000 * α * |ξ| ^ 8 := fun {a b} ha hb ↦ by
    rw [abs_mul]
    have hm := mul_le_mul ha hb (abs_nonneg _) (by positivity [pertFullPiConst_pos.le])
    have hpow9 : 1300000 * (α / (n : ℝ)) * |ξ| ^ 6 * (4 * (n : ℝ) * |ξ| ^ 3) =
        5200000 * |ξ| * (α * |ξ| ^ 8) := by field_simp [hn_pos.ne']; ring
    have hpow14 : 1300000 * (α / (n : ℝ)) * |ξ| ^ 6 * (pertFullPiConst * α * |ξ| ^ 8) =
        (1300000 * pertFullPiConst * (α / (n : ℝ)) * |ξ| ^ 6) * (α * |ξ| ^ 8) := by ring
    have hξ1 : |ξ| ≤ 1 / 200 := hξ.trans_eq pertXiMax_def
    have hα_n : α / (n : ℝ) ≤ 1 := (div_le_self hα₀ hn1).trans hα₁
    have h1 : 5200000 * |ξ| ≤ 30000 := by linarith
    have h2 : 1300000 * pertFullPiConst * (α / (n : ℝ)) * |ξ| ^ 6 ≤ 2000 := by
      have h6' : 1300000 * pertFullPiConst * |ξ| ^ 6 ≤ 2000 := by
        rw [pertFullPiConst_def]; linarith
      have hm2 := mul_le_mul_of_nonneg_left hα_n
        (by rw [pertFullPiConst_def]; positivity : 0 ≤ 1300000 * pertFullPiConst * |ξ| ^ 6)
      exact (le_of_eq (by ring)).trans ((hm2.trans_eq (by ring)).trans h6')
    have hsum_c : (5200000 * |ξ| + 1300000 * pertFullPiConst * (α / (n : ℝ)) * |ξ| ^ 6) *
        (α * |ξ| ^ 8) ≤ 100000 * (α * |ξ| ^ 8) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [mul_add, hpow9, hpow14] at hm
    exact hm.trans (by linarith [hsum_c])
  have ht2 := hprod_bound hz0_abs hΔc
  have ht4 := hprod_bound hz1_abs hΔs
  rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), radPiConst_def]
  have htri1 := abs_add_le ((z 0 - u6) * c₀ + z 0 * (z 2 - c₀) + (z 1 - v6) * s₀)
    (z 1 * (z 3 - s₀))
  have htri2 := abs_add_le ((z 0 - u6) * c₀ + z 0 * (z 2 - c₀)) ((z 1 - v6) * s₀)
  have htri3 := abs_add_le ((z 0 - u6) * c₀) (z 0 * (z 2 - c₀))
  have hnonneg : 0 ≤ α * |ξ| ^ 8 := by positivity
  rw [pertFullPiConst_def] at ht1 ht3
  linarith

/-! ### 4. Uniform radial asymptotics and Lipschitz bounds for RTBP and Hill -/

/-- Uniform `[0, 2π]` radial distance approximation for `fullEjectionRTBP`. -/
theorem abs_scaledSqDist_fullEjectionRTBP_sub_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Icc 0 (2 * Real.pi)) :
    |scaledSqDist (fullEjectionRTBP μ n ξ θ₀ T) - Real.sin ((n : ℝ) * T) ^ 2| ≤
      radApproxConst0 * μ * |ξ| ^ 6 / (n : ℝ) := by
  have hu := (weightedStateNorm_le_weightedSupNorm n
    (continuousOn_pertFixedPointRTBP μ n ξ θ₀) hT).trans
    (weightedSupNorm_pertFixedPointRTBP_le hμ hn hξ θ₀)
  rw [← abs_pow_six_eq] at hu
  simpa only [fullEjectionRTBP_def] using
    abs_scaledSqDist_pert_sub_le hn hμ.1.le hμ.2.le hξ hu

/-- Uniform `[0, 2π]` radial derivative approximation for `fullEjectionRTBP`. -/
theorem abs_scaledSqDistDeriv_fullEjectionRTBP_sub_le {μ : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1)
    (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {T : ℝ}
    (hT : T ∈ Icc 0 (2 * Real.pi)) :
    |scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₀ T) -
        (n : ℝ) * Real.sin (2 * (n : ℝ) * T)| ≤
      (n : ℝ) * (radApproxConst1 * μ * |ξ| ^ 6) := by
  have hu := (weightedStateNorm_le_weightedSupNorm n
    (continuousOn_pertFixedPointRTBP μ n ξ θ₀) hT).trans
    (weightedSupNorm_pertFixedPointRTBP_le hμ hn hξ θ₀)
  rw [← abs_pow_six_eq] at hu
  simpa only [fullEjectionRTBP_def] using abs_scaledSqDistDeriv_pert_sub_le hn hμ.1.le hu
    (by simpa [fullEjectionRTBP_def] using abs_fullEjectionRTBP_two_le hμ hn hξ θ₀ hT)
    (by simpa [fullEjectionRTBP_def] using abs_fullEjectionRTBP_three_le hμ hn hξ θ₀ hT)

/-- Uniform `[0, 2π]` radial second-derivative approximation for `fullEjectionRTBP`. -/
theorem abs_scaledSqDistSecondDerivRTBP_fullEjectionRTBP_sub_le {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {T : ℝ}
    (hT : T ∈ Icc 0 (2 * Real.pi)) :
    |scaledSqDistSecondDerivRTBP μ n ξ (fullEjectionRTBP μ n ξ θ₀ T) -
        2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)| ≤
      (n : ℝ) ^ 2 * (radApproxConst2 * μ * |ξ| ^ 6) := by
  have hu := (weightedStateNorm_le_weightedSupNorm n
    (continuousOn_pertFixedPointRTBP μ n ξ θ₀) hT).trans
    (weightedSupNorm_pertFixedPointRTBP_le hμ hn hξ θ₀)
  rw [← abs_pow_six_eq] at hu
  have hd_sq := fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₀ hT
  have hd4 : (fullEjectionRTBP μ n ξ θ₀ T 0) ^ 2 + (fullEjectionRTBP μ n ξ θ₀ T 1) ^ 2 ≤ 4 :=
    hd_sq.trans (by norm_num)
  have hp2 : |μ * scaledF1 μ n ξ (fullEjectionRTBP μ n ξ θ₀ T 0)
      (fullEjectionRTBP μ n ξ θ₀ T 1) 2| ≤ 20000 * μ * |ξ| ^ 6 := by
    rw [abs_mul, abs_of_pos hμ.1]
    exact (mul_le_mul_of_nonneg_left
      (abs_scaledF1_le hμ hn hd4 (hξ.trans pertXiMax_le_inv_five) 2) hμ.1.le).trans_eq (by ring)
  have hp3 : |μ * scaledF1 μ n ξ (fullEjectionRTBP μ n ξ θ₀ T 0)
      (fullEjectionRTBP μ n ξ θ₀ T 1) 3| ≤ 20000 * μ * |ξ| ^ 6 := by
    rw [abs_mul, abs_of_pos hμ.1]
    exact (mul_le_mul_of_nonneg_left
      (abs_scaledF1_le hμ hn hd4 (hξ.trans pertXiMax_le_inv_five) 3) hμ.1.le).trans_eq (by ring)
  have hsc := abs_scaledSqDistSecondDeriv_pert_sub_le hn
    (μ * scaledF1 μ n ξ (fullEjectionRTBP μ n ξ θ₀ T 0) (fullEjectionRTBP μ n ξ θ₀ T 1) 2)
    (μ * scaledF1 μ n ξ (fullEjectionRTBP μ n ξ θ₀ T 0) (fullEjectionRTBP μ n ξ θ₀ T 1) 3)
    hμ.1.le hμ.2.le hξ hu
    (by simpa only [fullEjectionRTBP_def] using hd_sq)
    (by simpa only [fullEjectionRTBP_def] using abs_fullEjectionRTBP_two_le hμ hn hξ θ₀ hT)
    (by simpa only [fullEjectionRTBP_def] using abs_fullEjectionRTBP_three_le hμ hn hξ θ₀ hT)
    (by simpa only [fullEjectionRTBP_def] using hp2)
    (by simpa only [fullEjectionRTBP_def] using hp3)
  simpa only [scaledSqDistSecondDerivRTBP_def, scaledRTBPField_two_eq, scaledRTBPField_three_eq,
    unpertF0_apply_two, unpertF0_apply_three, fullEjectionRTBP_def] using hsc

/-- Uniform `[0, 2π]` `θ₀`-Lipschitz bound on `scaledSqDistDeriv ∘ fullEjectionRTBP` with zero
extra factor of `n`. -/
theorem abs_scaledSqDistDeriv_fullEjectionRTBP_sub_angle_le {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₁ θ₂ : ℝ) {T : ℝ}
    (hT : T ∈ Icc 0 (2 * Real.pi)) :
    |scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₁ T) -
        scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₂ T)| ≤
      radLipConst * μ * |ξ| ^ 6 * |θ₁ - θ₂| := by
  have hdec : ∀ θ, fullEjectionRTBP μ n ξ θ T =
      phaseRot θ (unpertEjection n ξ 0 T + corotPertFixedPointRTBP μ n ξ θ T) := fun θ ↦ by
    rw [fullEjectionRTBP_def, unpertEjection_eq_phaseRot n ξ θ T, corotPertFixedPointRTBP_def,
      phaseRot_add_vec, phaseRot_cancel_neg]
  have hc_cor : ∀ θ, ContinuousOn (corotPertFixedPointRTBP μ n ξ θ) (Icc 0 (2 * Real.pi)) :=
    fun θ ↦ by
      rw [funext (corotPertFixedPointRTBP_def μ n ξ θ)]
      exact continuousOn_phaseRot_comp_neg θ (continuousOn_pertFixedPointRTBP μ n ξ θ)
  have hcor := (weightedStateNorm_le_weightedSupNorm n
    ((hc_cor θ₁).sub (hc_cor θ₂)) hT).trans
    (weightedSupNorm_pertFixedPointRTBP_corot_sub_angle_le hμ hn hξ θ₁ θ₂)
  exact abs_scaledSqDistDeriv_corot_sub_angle_le hn hμ.1.le (hdec θ₁) (hdec θ₂)
    (fullEjectionRTBP_norm_sq_le_two hμ hn hξ θ₁ hT)
    (abs_fullEjectionRTBP_two_le hμ hn hξ θ₂ hT)
    (abs_fullEjectionRTBP_three_le hμ hn hξ θ₂ hT)
    (by
      rw [show (unpertEjection n ξ 0 T + corotPertFixedPointRTBP μ n ξ θ₁ T) -
          (unpertEjection n ξ 0 T + corotPertFixedPointRTBP μ n ξ θ₂ T) =
          (corotPertFixedPointRTBP μ n ξ θ₁ - corotPertFixedPointRTBP μ n ξ θ₂) T by
        rw [Pi.sub_apply]; abel]
      exact hcor)
where
  continuousOn_phaseRot_comp_neg (θ : ℝ) {U : ℝ → (Fin 4 → ℝ)}
      (hU : ContinuousOn U (Icc 0 (2 * Real.pi))) :
      ContinuousOn (fun s ↦ phaseRot (-θ) (U s)) (Icc 0 (2 * Real.pi)) := by
    have hc := continuousOn_pi.mp hU; rw [continuousOn_pi]; intro i; fin_cases i
    · change ContinuousOn (fun s ↦ phaseRot (-θ) (U s) 0) _
      simp only [phaseRot_apply_zero]
      exact ((hc 0).mul continuousOn_const).sub ((hc 1).mul continuousOn_const)
    · change ContinuousOn (fun s ↦ phaseRot (-θ) (U s) 1) _
      simp only [phaseRot_apply_one]
      exact ((hc 0).mul continuousOn_const).add ((hc 1).mul continuousOn_const)
    · change ContinuousOn (fun s ↦ phaseRot (-θ) (U s) 2) _
      simp only [phaseRot_apply_two]
      exact ((hc 2).mul continuousOn_const).sub ((hc 3).mul continuousOn_const)
    · change ContinuousOn (fun s ↦ phaseRot (-θ) (U s) 3) _
      simp only [phaseRot_apply_three]
      exact ((hc 2).mul continuousOn_const).add ((hc 3).mul continuousOn_const)

/-- Order-`6` asymptotic expansion of `scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₀ Real.pi)`. -/
theorem abs_scaledSqDistDeriv_fullEjectionRTBP_pi_sub_le {μ : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    |scaledSqDistDeriv (fullEjectionRTBP μ n ξ θ₀ Real.pi) -
        (-15 * μ * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / 4 * ξ ^ 6)| ≤
      radPiConst * μ * |ξ| ^ 8 :=
  abs_scaledSqDistDeriv_pi_pert_sub_le hn hμ.1.le hμ.2.le hξ
    (abs_fullEjectionRTBP_pi_zero_sub_le hμ hn hξ θ₀)
    (abs_fullEjectionRTBP_pi_one_sub_le hμ hn hξ θ₀)
    (abs_fullEjectionRTBP_pi_two_sub_le hμ hn hξ θ₀)
    (abs_fullEjectionRTBP_pi_three_sub_le hμ hn hξ θ₀)

/-- Uniform `[0, 2π]` radial distance approximation for `fullEjectionHill`. -/
theorem abs_scaledSqDist_fullEjectionHill_sub_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Icc 0 (2 * Real.pi)) :
    |scaledSqDist (fullEjectionHill n ξ θ₀ T) - Real.sin ((n : ℝ) * T) ^ 2| ≤
      radApproxConst0 * |ξ| ^ 6 / (n : ℝ) := by
  have hu := (weightedStateNorm_le_weightedSupNorm n
    (continuousOn_pertFixedPointHill n ξ θ₀) hT).trans
    (weightedSupNorm_pertFixedPointHill_le hn hξ θ₀)
  rw [← abs_pow_six_eq] at hu
  simpa only [fullEjectionHill_def, mul_one] using
    abs_scaledSqDist_pert_sub_le hn (α := 1) zero_le_one le_rfl hξ
      (by simpa only [mul_one] using hu)

/-- Uniform `[0, 2π]` radial derivative approximation for `fullEjectionHill`. -/
theorem abs_scaledSqDistDeriv_fullEjectionHill_sub_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Icc 0 (2 * Real.pi)) :
    |scaledSqDistDeriv (fullEjectionHill n ξ θ₀ T) - (n : ℝ) * Real.sin (2 * (n : ℝ) * T)| ≤
      (n : ℝ) * (radApproxConst1 * |ξ| ^ 6) := by
  have hu := (weightedStateNorm_le_weightedSupNorm n
    (continuousOn_pertFixedPointHill n ξ θ₀) hT).trans
    (weightedSupNorm_pertFixedPointHill_le hn hξ θ₀)
  rw [← abs_pow_six_eq] at hu
  simpa only [fullEjectionHill_def, mul_one] using
    abs_scaledSqDistDeriv_pert_sub_le hn (α := 1) zero_le_one (by simpa only [mul_one] using hu)
      (by simpa [fullEjectionHill_def] using abs_fullEjectionHill_two_le hn hξ θ₀ hT)
      (by simpa [fullEjectionHill_def] using abs_fullEjectionHill_three_le hn hξ θ₀ hT)

/-- Uniform `[0, 2π]` radial second-derivative approximation for `fullEjectionHill`. -/
theorem abs_scaledSqDistSecondDerivHill_fullEjectionHill_sub_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) {T : ℝ} (hT : T ∈ Icc 0 (2 * Real.pi)) :
    |scaledSqDistSecondDerivHill n ξ (fullEjectionHill n ξ θ₀ T) -
        2 * (n : ℝ) ^ 2 * Real.cos (2 * (n : ℝ) * T)| ≤
      (n : ℝ) ^ 2 * (radApproxConst2 * |ξ| ^ 6) := by
  have hu := (weightedStateNorm_le_weightedSupNorm n
    (continuousOn_pertFixedPointHill n ξ θ₀) hT).trans
    (weightedSupNorm_pertFixedPointHill_le hn hξ θ₀)
  rw [← abs_pow_six_eq] at hu
  have hd_sq := fullEjectionHill_norm_sq_le_two hn hξ θ₀ hT
  have hd4 : (fullEjectionHill n ξ θ₀ T 0) ^ 2 + (fullEjectionHill n ξ θ₀ T 1) ^ 2 ≤ 4 :=
    hd_sq.trans (by norm_num)
  have hp2 : |leadF1 ξ (fullEjectionHill n ξ θ₀ T 0) (fullEjectionHill n ξ θ₀ T 1) 2| ≤
      20000 * 1 * |ξ| ^ 6 :=
    (abs_leadF1_le hd4 2).trans (by nlinarith [pow_nonneg (abs_nonneg ξ) 6])
  have hp3 : |leadF1 ξ (fullEjectionHill n ξ θ₀ T 0) (fullEjectionHill n ξ θ₀ T 1) 3| ≤
      20000 * 1 * |ξ| ^ 6 :=
    (abs_leadF1_le hd4 3).trans (by nlinarith [pow_nonneg (abs_nonneg ξ) 6])
  have hsc := abs_scaledSqDistSecondDeriv_pert_sub_le hn
    (leadF1 ξ (fullEjectionHill n ξ θ₀ T 0) (fullEjectionHill n ξ θ₀ T 1) 2)
    (leadF1 ξ (fullEjectionHill n ξ θ₀ T 0) (fullEjectionHill n ξ θ₀ T 1) 3)
    zero_le_one le_rfl hξ
    (by simpa only [mul_one] using hu)
    (by simpa only [fullEjectionHill_def] using hd_sq)
    (by simpa only [fullEjectionHill_def] using abs_fullEjectionHill_two_le hn hξ θ₀ hT)
    (by simpa only [fullEjectionHill_def] using abs_fullEjectionHill_three_le hn hξ θ₀ hT)
    (by simpa only [fullEjectionHill_def] using hp2)
    (by simpa only [fullEjectionHill_def] using hp3)
  simpa only [scaledSqDistSecondDerivHill_def, scaledHillField_two_eq, scaledHillField_three_eq,
    unpertF0_apply_two, unpertF0_apply_three, fullEjectionHill_def, mul_one] using hsc

/-- Uniform `[0, 2π]` `θ₀`-Lipschitz bound on `scaledSqDistDeriv ∘ fullEjectionHill` with zero
extra factor of `n`. -/
theorem abs_scaledSqDistDeriv_fullEjectionHill_sub_angle_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₁ θ₂ : ℝ) {T : ℝ} (hT : T ∈ Icc 0 (2 * Real.pi)) :
    |scaledSqDistDeriv (fullEjectionHill n ξ θ₁ T) -
        scaledSqDistDeriv (fullEjectionHill n ξ θ₂ T)| ≤
      radLipConst * |ξ| ^ 6 * |θ₁ - θ₂| := by
  have hdec : ∀ θ, fullEjectionHill n ξ θ T =
      phaseRot θ (unpertEjection n ξ 0 T + corotPertFixedPointHill n ξ θ T) := fun θ ↦ by
    rw [fullEjectionHill_def, unpertEjection_eq_phaseRot n ξ θ T, corotPertFixedPointHill_def,
      phaseRot_add_vec, phaseRot_cancel_neg]
  have hcont : ∀ θ, ContinuousOn (corotPertFixedPointHill n ξ θ) (Icc 0 (2 * Real.pi)) :=
    fun θ ↦ by
      have hc := continuousOn_pi.mp (continuousOn_pertFixedPointHill n ξ θ)
      rw [funext (corotPertFixedPointHill_def n ξ θ)]; rw [continuousOn_pi]; intro i; fin_cases i
      · change ContinuousOn (fun s ↦ phaseRot (-θ) (pertFixedPointHill n ξ θ s) 0) _
        simp only [phaseRot_apply_zero]
        exact ((hc 0).mul continuousOn_const).sub ((hc 1).mul continuousOn_const)
      · change ContinuousOn (fun s ↦ phaseRot (-θ) (pertFixedPointHill n ξ θ s) 1) _
        simp only [phaseRot_apply_one]
        exact ((hc 0).mul continuousOn_const).add ((hc 1).mul continuousOn_const)
      · change ContinuousOn (fun s ↦ phaseRot (-θ) (pertFixedPointHill n ξ θ s) 2) _
        simp only [phaseRot_apply_two]
        exact ((hc 2).mul continuousOn_const).sub ((hc 3).mul continuousOn_const)
      · change ContinuousOn (fun s ↦ phaseRot (-θ) (pertFixedPointHill n ξ θ s) 3) _
        simp only [phaseRot_apply_three]
        exact ((hc 2).mul continuousOn_const).add ((hc 3).mul continuousOn_const)
  have hcor := (weightedStateNorm_le_weightedSupNorm n ((hcont θ₁).sub (hcont θ₂)) hT).trans
    (weightedSupNorm_pertFixedPointHill_corot_sub_angle_le hn hξ θ₁ θ₂)
  simpa only [mul_one] using
    abs_scaledSqDistDeriv_corot_sub_angle_le hn (α := 1) zero_le_one (hdec θ₁) (hdec θ₂)
      (fullEjectionHill_norm_sq_le_two hn hξ θ₁ hT)
      (abs_fullEjectionHill_two_le hn hξ θ₂ hT)
      (abs_fullEjectionHill_three_le hn hξ θ₂ hT)
      (by
        rw [show (unpertEjection n ξ 0 T + corotPertFixedPointHill n ξ θ₁ T) -
            (unpertEjection n ξ 0 T + corotPertFixedPointHill n ξ θ₂ T) =
            (corotPertFixedPointHill n ξ θ₁ - corotPertFixedPointHill n ξ θ₂) T by
          rw [Pi.sub_apply]; abel]
        simpa only [mul_one] using hcor)

/-- Order-`6` asymptotic expansion of `scaledSqDistDeriv (fullEjectionHill n ξ θ₀ Real.pi)`. -/
theorem abs_scaledSqDistDeriv_fullEjectionHill_pi_sub_le {n : ℕ} (hn : 1 ≤ n)
    {ξ : ℝ} (hξ : |ξ| ≤ pertXiMax) (θ₀ : ℝ) :
    |scaledSqDistDeriv (fullEjectionHill n ξ θ₀ Real.pi) -
        (-15 * Real.pi * (3 * Real.cos (4 * θ₀) + 1) / 4 * ξ ^ 6)| ≤
      radPiConst * |ξ| ^ 8 := by
  have h := abs_scaledSqDistDeriv_pi_pert_sub_le hn (α := 1) zero_le_one le_rfl hξ
    (by simpa only [div_eq_mul_inv, one_mul] using abs_fullEjectionHill_pi_zero_sub_le hn hξ θ₀)
    (by simpa only [div_eq_mul_inv, one_mul] using abs_fullEjectionHill_pi_one_sub_le hn hξ θ₀)
    (by simpa only [mul_one] using abs_fullEjectionHill_pi_two_sub_le hn hξ θ₀)
    (by simpa only [mul_one] using abs_fullEjectionHill_pi_three_sub_le hn hξ θ₀)
  simpa only [mul_one] using h

end

end Papers.arxiv_2203_02950

