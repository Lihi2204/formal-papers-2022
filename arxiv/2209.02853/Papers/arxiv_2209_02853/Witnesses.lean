module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Carter, Daozhi Han, Nan Jiang, "Second
   Order, Unconditionally Stable, Linear Ensemble Algorithms for the Magnetohydrodynamics
   Equations", arXiv:2209.02853, https://arxiv.org/abs/2209.02853, DOI:
   https://doi.org/10.1007/s10915-022-02091-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02853.ImplementationBDF2

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Space-Time Norms and Continuous Non-Vacuity Witnesses

Space-time Sobolev norms (`Section 2`) and concrete non-degenerate continuous and LBB witnesses on
canonical bounded domains for `arxiv-2209.02853` under standard Lean axioms:

- Space-time norms (`MHD_submit.tex`, lines 432–439): `spacetimeEssSupNorm`, `spacetimeLpNorm`,
  `spacetimeSupHkNorm`, `spacetimeLpHkNorm`, `spacetimeSupWkpNorm`, `spacetimeLpWkpNorm`.
- Canonical domain and nontrivial finite-dimensional LBB pair: `unitBall2`,
  `witness_exists_lbb_pair` (containing a nonzero element in `discretelyDivFreeSubmodule Xh Qh`).
- Continuous strong-form solution and 3D-ball IBP witnesses: `witness_strong_mhd_2d`
  (`convTest`), `witness_strong_mhd_3d` (`curlReal`), `witness_ibp_energy_identity_ball3`
  (`continuous_ibp_energy_identity_ball3`), and `witness_modified_mhd_and_energy_identity`
  (`stabTest`).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02853

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE NumericalAnalysis
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal SobolevVec Topology

section SpaceTimeNorms

/-- Space-time essential supremum norm `‖v‖_{∞, E} := EssSup_{[0, T]} ‖v(t)‖_E`
(`MHD_submit.tex`, line 437). -/
def spacetimeEssSupNorm {E : Type*} [SeminormedAddCommGroup E] (T : ℝ) (v : ℝ → E) : ℝ :=
  (eLpNormEssSup v (volume.restrict (Set.Icc (0 : ℝ) T))).toReal

theorem spacetimeEssSupNorm_def {E : Type*} [SeminormedAddCommGroup E] (T : ℝ) (v : ℝ → E) :
    spacetimeEssSupNorm T v =
      (eLpNormEssSup v (volume.restrict (Set.Icc (0 : ℝ) T))).toReal := by
  rfl

theorem spacetimeEssSupNorm_nonneg {E : Type*} [SeminormedAddCommGroup E] (T : ℝ) (v : ℝ → E) :
    0 ≤ spacetimeEssSupNorm T v :=
  ENNReal.toReal_nonneg

theorem spacetimeEssSupNorm_le_of_forall_le {E : Type*} [SeminormedAddCommGroup E]
    (T : ℝ) (v : ℝ → E) {C : ℝ} (hC : 0 ≤ C) (hv : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖v t‖ ≤ C) :
    spacetimeEssSupNorm T v ≤ C := by
  rw [spacetimeEssSupNorm_def]
  have hae : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T), ‖v t‖ₑ ≤ ENNReal.ofReal C := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun t ht ↦ ofReal_norm (v t) ▸ ENNReal.ofReal_le_ofReal (hv t ht)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_eNorm_bound hae)).trans_eq (ENNReal.toReal_ofReal hC)

/-- Space-time Bochner `L^m(0, T; E)` norm `‖v‖_{m, E} := (∫₀^T ‖v(t)‖_E^m dt)^{1/m}` for
`1 ≤ m < ∞` (`MHD_submit.tex`, lines 437–438). -/
def spacetimeLpNorm {E : Type*} [SeminormedAddCommGroup E] (m T : ℝ) (v : ℝ → E) : ℝ :=
  (∫ t in Set.Ioo (0 : ℝ) T, ‖v t‖ ^ m) ^ (1 / m)

theorem spacetimeLpNorm_def {E : Type*} [SeminormedAddCommGroup E]
    (m T : ℝ) (v : ℝ → E) :
    spacetimeLpNorm m T v = (∫ t in Set.Ioo (0 : ℝ) T, ‖v t‖ ^ m) ^ (1 / m) := by
  rfl

theorem spacetimeLpNorm_nonneg {E : Type*} [SeminormedAddCommGroup E]
    (m T : ℝ) (v : ℝ → E) :
    0 ≤ spacetimeLpNorm m T v := by
  rw [spacetimeLpNorm_def]
  exact Real.rpow_nonneg
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) m) _

theorem spacetimeLpNorm_le_of_forall_le {E : Type*} [SeminormedAddCommGroup E]
    (m T : ℝ) (v : ℝ → E) {C : ℝ} (hT : 0 ≤ T) (hm : 0 < m) (hC : 0 ≤ C)
    (hint : IntegrableOn (fun t ↦ ‖v t‖ ^ m) (Set.Ioo (0 : ℝ) T))
    (hv : ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖v t‖ ≤ C) :
    spacetimeLpNorm m T v ≤ C * T ^ (1 / m) := by
  rw [spacetimeLpNorm_def]
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ C ^ m) (Set.Ioo (0 : ℝ) T) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hle : ∫ t in Set.Ioo (0 : ℝ) T, ‖v t‖ ^ m ≤ C ^ m * T := by
    refine (setIntegral_mono_on hint hconst_int measurableSet_Ioo fun t ht ↦
      Real.rpow_le_rpow (norm_nonneg _) (hv t ht) hm.le).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT, mul_comm]
  have hrpow := Real.rpow_le_rpow
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) m)
    hle (by positivity : (0 : ℝ) ≤ 1 / m)
  refine hrpow.trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hC m) hT, ← Real.rpow_mul hC,
    mul_one_div_cancel hm.ne', Real.rpow_one]

/-- Space-time `L^∞(0, T; H^k(Ω; ℝ^d))` norm `‖v‖_{∞, k}` on `SobolevHkVec Ω k`. -/
def spacetimeSupHkNorm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (T : ℝ) (v : ℝ → SobolevHkVec Ω k) : ℝ :=
  spacetimeEssSupNorm T v

theorem spacetimeSupHkNorm_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (T : ℝ) (v : ℝ → SobolevHkVec Ω k) :
    spacetimeSupHkNorm Ω k T v = spacetimeEssSupNorm T v := by
  rfl

theorem spacetimeSupHkNorm_nonneg {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (T : ℝ) (v : ℝ → SobolevHkVec Ω k) :
    0 ≤ spacetimeSupHkNorm Ω k T v := by
  rw [spacetimeSupHkNorm_def]
  exact spacetimeEssSupNorm_nonneg T v

theorem spacetimeSupHkNorm_le_of_forall_le {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (T : ℝ) (v : ℝ → SobolevHkVec Ω k) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖v t‖ ≤ C) :
    spacetimeSupHkNorm Ω k T v ≤ C := by
  rw [spacetimeSupHkNorm_def]
  exact spacetimeEssSupNorm_le_of_forall_le T v hC hv

/-- Space-time `L^m(0, T; H^k(Ω; ℝ^d))` norm `‖v‖_{m, k}` on `SobolevHkVec Ω k`. -/
def spacetimeLpHkNorm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (m T : ℝ) (v : ℝ → SobolevHkVec Ω k) : ℝ :=
  spacetimeLpNorm m T v

theorem spacetimeLpHkNorm_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (m T : ℝ) (v : ℝ → SobolevHkVec Ω k) :
    spacetimeLpHkNorm Ω k m T v = spacetimeLpNorm m T v := by
  rfl

theorem spacetimeLpHkNorm_nonneg {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (m T : ℝ) (v : ℝ → SobolevHkVec Ω k) :
    0 ≤ spacetimeLpHkNorm Ω k m T v := by
  rw [spacetimeLpHkNorm_def]
  exact spacetimeLpNorm_nonneg m T v

theorem spacetimeLpHkNorm_le_of_forall_le {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (m T : ℝ) (v : ℝ → SobolevHkVec Ω k) {C : ℝ} (hT : 0 ≤ T) (hm : 0 < m)
    (hC : 0 ≤ C) (hint : IntegrableOn (fun t ↦ ‖v t‖ ^ m) (Set.Ioo (0 : ℝ) T))
    (hv : ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖v t‖ ≤ C) :
    spacetimeLpHkNorm Ω k m T v ≤ C * T ^ (1 / m) := by
  rw [spacetimeLpHkNorm_def]
  exact spacetimeLpNorm_le_of_forall_le m T v hT hm hC hint hv

/-- Scalar space-time `L^∞(0, T; W^{k,2}(Ω))` norm `‖v‖_{∞, k}`. -/
def spacetimeSupWkpNorm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (T : ℝ) (v : ℝ → Wkp volume Ω 2 k) : ℝ :=
  spacetimeEssSupNorm T v

theorem spacetimeSupWkpNorm_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (T : ℝ) (v : ℝ → Wkp volume Ω 2 k) :
    spacetimeSupWkpNorm Ω k T v = spacetimeEssSupNorm T v := by
  rfl

theorem spacetimeSupWkpNorm_nonneg {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (T : ℝ) (v : ℝ → Wkp volume Ω 2 k) :
    0 ≤ spacetimeSupWkpNorm Ω k T v := by
  rw [spacetimeSupWkpNorm_def]
  exact spacetimeEssSupNorm_nonneg T v

theorem spacetimeSupWkpNorm_le_of_forall_le {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (T : ℝ) (v : ℝ → Wkp volume Ω 2 k) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖v t‖ ≤ C) :
    spacetimeSupWkpNorm Ω k T v ≤ C := by
  rw [spacetimeSupWkpNorm_def]
  exact spacetimeEssSupNorm_le_of_forall_le T v hC hv

/-- Scalar space-time `L^m(0, T; W^{k,2}(Ω))` norm `‖v‖_{m, k}`. -/
def spacetimeLpWkpNorm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (m T : ℝ) (v : ℝ → Wkp volume Ω 2 k) : ℝ :=
  spacetimeLpNorm m T v

theorem spacetimeLpWkpNorm_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (m T : ℝ) (v : ℝ → Wkp volume Ω 2 k) :
    spacetimeLpWkpNorm Ω k m T v = spacetimeLpNorm m T v := by
  rfl

theorem spacetimeLpWkpNorm_nonneg {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (m T : ℝ) (v : ℝ → Wkp volume Ω 2 k) :
    0 ≤ spacetimeLpWkpNorm Ω k m T v := by
  rw [spacetimeLpWkpNorm_def]
  exact spacetimeLpNorm_nonneg m T v

theorem spacetimeLpWkpNorm_le_of_forall_le {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (m T : ℝ) (v : ℝ → Wkp volume Ω 2 k) {C : ℝ} (hT : 0 ≤ T) (hm : 0 < m)
    (hC : 0 ≤ C) (hint : IntegrableOn (fun t ↦ ‖v t‖ ^ m) (Set.Ioo (0 : ℝ) T))
    (hv : ∀ t ∈ Set.Ioo (0 : ℝ) T, ‖v t‖ ≤ C) :
    spacetimeLpWkpNorm Ω k m T v ≤ C * T ^ (1 / m) := by
  rw [spacetimeLpWkpNorm_def]
  exact spacetimeLpNorm_le_of_forall_le m T v hT hm hC hint hv

end SpaceTimeNorms

section CanonicalDomainAndLBB

/-- Open unit ball in `ℝ²` used as a concrete nonempty bounded domain. -/
def unitBall2 : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

theorem isBounded_unitBall2 : Bornology.IsBounded (unitBall2 : Set (EuclideanSpace ℝ (Fin 2))) :=
  Metric.isBounded_ball

theorem nonempty_unitBall2 : (unitBall2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨0, Metric.mem_ball_self zero_lt_one⟩

theorem measure_unitBall2_lt_top :
    volume (unitBall2 : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
  isBounded_unitBall2.measure_lt_top

private lemma isGradBabuskaBrezziWith_mono_left {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {X₁ X₂ : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    (hsub : X₁ ≤ X₂) {β : ℝ} (hBB : IsGradBabuskaBrezziWith X₁ Qh β) :
    IsGradBabuskaBrezziWith X₂ Qh β := by
  rw [isGradBabuskaBrezziWith_iff] at hBB ⊢
  refine ⟨hBB.1, fun q ↦ (hBB.2 q).trans ?_⟩
  refine csSup_le_csSup ?_ ⟨0, 0, by simp [formNorm_zero], by simp⟩ ?_
  · refine ⟨Real.sqrt (d : ℝ) * ‖q.1.1‖, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    calc |⟪sobolevDivH10L v.1, q.1.1⟫_ℝ|
      _ ≤ ‖sobolevDivH10L v.1‖ * ‖q.1.1‖ := abs_real_inner_le_norm _ _
      _ ≤ (Real.sqrt (d : ℝ) * formNorm (velocityGradForm Ω) v.1) * ‖q.1.1‖ :=
        mul_le_mul_of_nonneg_right (norm_sobolevDivH10L_le_sqrt_dim_mul_grad v.1) (norm_nonneg _)
      _ ≤ (Real.sqrt (d : ℝ) * 1) * ‖q.1.1‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)) (norm_nonneg _)
      _ = Real.sqrt (d : ℝ) * ‖q.1.1‖ := by rw [mul_one]
  · rintro r ⟨v, hv, rfl⟩
    exact ⟨⟨v.1, hsub v.2⟩, hv, rfl⟩

/-- Explicit finite-dimensional nontrivial LBB-stable pair `(Xh, Qh)` on `unitBall2` possessing
also a nonzero element in `discretelyDivFreeSubmodule Xh Qh`. -/
theorem witness_exists_lbb_pair :
    ∃ (Xh : Submodule ℝ (SobolevH10Vec unitBall2))
      (Qh : Submodule ℝ (l2ZeroMeanSubmodule unitBall2)) (β : ℝ),
      FiniteDimensional ℝ Xh ∧ FiniteDimensional ℝ Qh ∧ Nontrivial Xh ∧ Nontrivial Qh ∧
        0 < β ∧ IsGradBabuskaBrezziWith Xh Qh β ∧
        ∃ u₀ : Xh, u₀ ≠ 0 ∧ u₀ ∈ discretelyDivFreeSubmodule Xh Qh := by
  obtain ⟨X₀, Qh, hFX, hFQ, _, hNQ, β, hβ, hBB⟩ :=
    exists_nontrivial_isGradBabuskaBrezziWith isBounded_unitBall2 (by omega) nonempty_unitBall2
  obtain ⟨uSol, huSol_ne, huSol_mem⟩ :=
    exists_ne_zero_mem_solenoidalH10Submodule (by omega) nonempty_unitBall2
  let Xh : Submodule ℝ (SobolevH10Vec unitBall2) := X₀ ⊔ (ℝ ∙ uSol)
  have : FiniteDimensional ℝ X₀ := hFX
  have : FiniteDimensional ℝ (ℝ ∙ uSol) := inferInstance
  have hFX' : FiniteDimensional ℝ Xh := inferInstance
  let u₀ : Xh := ⟨uSol, Submodule.mem_sup_right (Submodule.mem_span_singleton_self uSol)⟩
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ huSol_ne (congrArg Subtype.val h0)
  have hu₀_div : u₀ ∈ discretelyDivFreeSubmodule Xh Qh := by
    rw [mem_discretelyDivFreeSubmodule_iff]
    intro q _
    rw [(mem_solenoidalH10Submodule_iff uSol).mp huSol_mem, inner_zero_left]
  refine ⟨Xh, Qh, β, hFX', hFQ, ⟨⟨u₀, 0, hu₀_ne⟩⟩, hNQ, hβ,
    isGradBabuskaBrezziWith_mono_left le_sup_left hBB, u₀, hu₀_ne, hu₀_div⟩

end CanonicalDomainAndLBB

section ContinuousWitnesses

private lemma convTestU_eq (ε t : ℝ) :
    convTestU ε t = fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((x 1 ^ 5 + t ^ 2) * (1 + ε)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      ((x 0 ^ 5 + t ^ 2) * (1 + ε)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext x i
  fin_cases i <;> simp [EuclideanSpace.single]

private lemma convTestB_eq (ε t : ℝ) :
    convTestB ε t = fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((Real.sin (Real.pi * x 1) + t ^ 2) * (1 + ε)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      ((Real.sin (Real.pi * x 0) + t ^ 2) * (1 + ε)) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext x i
  fin_cases i <;> simp [EuclideanSpace.single]

private lemma convTestP_eq (ε t : ℝ) :
    convTestP ε t = fun x : EuclideanSpace ℝ (Fin 2) ↦
      10 * (2 * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x - 1) *
        (2 * EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x - 1) * (1 + t ^ 2) * (1 + ε) := by
  ext x
  exact convTestP_apply ε t x

/-- Non-degenerate 2D strong-form MHD witness using the Section 5.1 analytical solution
`convTestU`, `convTestP`, `convTestB` (`MHD_submit.tex`, lines 769–771) with `ε = 1 / 10`. -/
theorem witness_strong_mhd_2d :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T s ν γ : ℝ)
      (f gCurl : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u₀ B₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u B : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (p lam : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < T ∧ 0 < s ∧ 0 < ν ∧ 0 < γ ∧
      (∀ t, ∫ x in boxIcc (0 : Fin 2 → ℝ) 1, p (t, x) = 0) ∧
      u (1, 0) ≠ 0 ∧ B (1, 0) ≠ 0 ∧
      IsStrongMHDSolution Ω T s ν γ f gCurl u₀ B₀ u B p lam := by
  let ε : ℝ := 1 / 10
  let ν : ℝ := 0.5 * (1 + ε)
  let γ : ℝ := 0.5 * (1 + ε)
  let u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q ↦ convTestU ε q.1 q.2
  let B : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q ↦ convTestB ε q.1 q.2
  let p : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ convTestP ε q.1 q.2
  let lam : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let f : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q ↦
    deriv (fun τ ↦ u (τ, q.2)) q.1 +
      directionalConvection (fun y ↦ u (q.1, y)) (fun y ↦ u (q.1, y)) q.2 -
      (1 : ℝ) • directionalConvection (fun y ↦ B (q.1, y)) (fun y ↦ B (q.1, y)) q.2 -
      ν • Δ (fun y ↦ u (q.1, y)) q.2 + ∇ (fun y ↦ p (q.1, y)) q.2
  let gCurl : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q ↦
    deriv (fun τ ↦ B (τ, q.2)) q.1 +
      directionalConvection (fun y ↦ u (q.1, y)) (fun y ↦ B (q.1, y)) q.2 -
      directionalConvection (fun y ↦ B (q.1, y)) (fun y ↦ u (q.1, y)) q.2 -
      γ • Δ (fun y ↦ B (q.1, y)) q.2 + ∇ (fun y ↦ lam (q.1, y)) q.2
  have hu_cd : ∀ t, ContDiff ℝ 2 (fun x ↦ u (t, x)) := fun t ↦ by
    change ContDiff ℝ 2 (convTestU ε t)
    rw [convTestU_eq]
    have h0 : ContDiff ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    exact ((((h1.pow 5).add contDiff_const).mul contDiff_const).smul contDiff_const).add
      ((((h0.pow 5).add contDiff_const).mul contDiff_const).smul contDiff_const)
  have hB_cd : ∀ t, ContDiff ℝ 2 (fun x ↦ B (t, x)) := fun t ↦ by
    change ContDiff ℝ 2 (convTestB ε t)
    rw [convTestB_eq]
    have h0 : ContDiff ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    exact ((((contDiff_const.mul h1).sin.add contDiff_const).mul contDiff_const).smul
      contDiff_const).add
      ((((contDiff_const.mul h0).sin.add contDiff_const).mul contDiff_const).smul contDiff_const)
  have hp_diff : ∀ t, Differentiable ℝ (fun x ↦ p (t, x)) := fun t ↦ by
    change Differentiable ℝ (convTestP ε t)
    rw [convTestP_eq]
    fun_prop
  have hu_t : ∀ t x, DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t := fun t x ↦ by
    have heq : (fun τ ↦ u (τ, x)) = fun τ ↦
        ((x 1 ^ 5 + τ ^ 2) * (1 + ε)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((x 0 ^ 5 + τ ^ 2) * (1 + ε)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      funext fun τ ↦ by simp [u, convTestU_eq]
    rw [heq]
    fun_prop
  have hB_t : ∀ t x, DifferentiableAt ℝ (fun τ ↦ B (τ, x)) t := fun t x ↦ by
    have heq : (fun τ ↦ B (τ, x)) = fun τ ↦
        ((Real.sin (Real.pi * x 1) + τ ^ 2) * (1 + ε)) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((Real.sin (Real.pi * x 0) + τ ^ 2) * (1 + ε)) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      funext fun τ ↦ by simp [B, convTestB_eq]
    rw [heq]
    fun_prop
  refine ⟨Set.univ, 1, 1, ν, γ, f, gCurl, convTestU ε 0, convTestB ε 0, u, B, p, lam,
    zero_lt_one, zero_lt_one, by norm_num [ν, ε], by norm_num [γ, ε],
    fun t ↦ integral_convTestP_unitSquare_eq_zero ε t, ?_, ?_, ?_⟩
  · intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [u, ε] at hval
    norm_num at hval
  · intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [B, ε] at hval
    norm_num at hval
  · rw [isStrongMHDSolution_iff]
    refine ⟨fun t _ ↦ ⟨(hu_cd t).contDiffOn, isClassicalDivergenceFreeOn_convTestU ε t _,
      (hB_cd t).contDiffOn, isClassicalDivergenceFreeOn_convTestB ε t _,
      (hp_diff t).differentiableOn, (differentiable_const (0 : ℝ)).differentiableOn,
      fun x _ ↦ ⟨hu_t t x, hB_t t x, rfl, rfl⟩⟩, fun x _ ↦ ⟨rfl, rfl⟩⟩

private lemma partialDerivReal_proj_single {j k : Fin 3} (c : ℝ) (x : Euclid3) :
    partialDerivReal j (fun y : Euclid3 ↦ c * y k) x = if j = k then c else 0 := by
  rw [partialDerivReal_apply]
  have hd : HasFDerivAt (fun y : Euclid3 ↦ c * y k)
      (c • EuclideanSpace.proj (𝕜 := ℝ) k) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.const_mul c).congr_fderiv rfl
  rw [hd.fderiv, smul_apply, smul_eq_mul]
  change c * (PiLp.proj 2 (fun _ ↦ ℝ) k) (EuclideanSpace.single j (1 : ℝ)) = if j = k then c else 0
  rw [PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

private lemma pointwiseDiv_fin3_basis {f g h : Euclid3 → ℝ} {Lf Lg Lh : Euclid3 →L[ℝ] ℝ}
    {x : Euclid3} (hf : HasFDerivAt f Lf x) (hg : HasFDerivAt g Lg x) (hh : HasFDerivAt h Lh x) :
    pointwiseDiv (fun y ↦ f y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        g y • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        h y • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) x =
      Lf (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
        Lg (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
        Lh (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  have hd : HasFDerivAt (fun y ↦ f y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        g y • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        h y • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (Lf.smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
        Lg.smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
        Lh.smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) x :=
    ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)
  rw [pointwiseDiv_apply, hd.fderiv, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_add, map_add, map_add,
    ContinuousLinearMap.coe_smulRight, ContinuousLinearMap.coe_smulRight,
    ContinuousLinearMap.coe_smulRight,
    LinearMap.trace_smulRight, LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  rfl

/-- Non-degenerate 3D strong-form MHD witness (`IsStrongMHD3DSolution`) using the genuine
3D curl operator `MeasureTheory.curlReal`: `u(t, x) = (x₂² + t, 0, 0)`, `B(t, x) = (0, t, 0)`,
`g(t, x) = -x₀ • e₂` (`curlReal g = (0, 1, 0)`), `p(t, x) = x₀`, `lam = 0`, `f = 0`. -/
theorem witness_strong_mhd_3d :
    ∃ (Ω : Set Euclid3) (T s ν γ : ℝ) (f g : ℝ × Euclid3 → Euclid3)
      (u₀ B₀ : Euclid3 → Euclid3) (u B : ℝ × Euclid3 → Euclid3) (p lam : ℝ × Euclid3 → ℝ),
      0 < T ∧ 0 < s ∧ 0 < ν ∧ 0 < γ ∧
      u (1, 0) ≠ 0 ∧ B (1, 0) ≠ 0 ∧
      MeasureTheory.curlReal (fun y ↦ g (1, y)) 0 ≠ 0 ∧
      IsStrongMHD3DSolution Ω T s ν γ f g u₀ B₀ u B p lam := by
  let e0 : Euclid3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e1 : Euclid3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let e2 : Euclid3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let u : ℝ × Euclid3 → Euclid3 := fun q ↦ (q.2 2 ^ 2 + q.1) • e0
  let B : ℝ × Euclid3 → Euclid3 := fun q ↦ q.1 • e1
  let p : ℝ × Euclid3 → ℝ := fun q ↦ q.2 0
  let lam : ℝ × Euclid3 → ℝ := fun _ ↦ 0
  let g : ℝ × Euclid3 → Euclid3 := fun q ↦ -(q.2 0) • e2
  have hu_cd : ∀ t, ContDiff ℝ 2 (fun x ↦ u (t, x)) := fun t ↦ by
    change ContDiff ℝ 2 fun x : Euclid3 ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) x ^ 2 + t) • e0
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2).add contDiff_const).smul
      contDiff_const
  have hB_cd : ∀ t, ContDiff ℝ 2 (fun x ↦ B (t, x)) := fun _ ↦ by
    dsimp [B]; exact contDiff_const
  have hu_t : ∀ t x, HasDerivAt (fun τ ↦ u (τ, x)) e0 t := fun t x ↦ by
    simpa [u] using (((hasDerivAt_id t).const_add (x 2 ^ 2)).smul_const e0).congr_deriv
      (by simp)
  have hB_t : ∀ t x, HasDerivAt (fun τ ↦ B (τ, x)) e1 t := fun t x ↦ by
    simpa [B] using ((hasDerivAt_id t).smul_const e1).congr_deriv (by simp)
  have h_lap_u : ∀ t x, Δ (fun y ↦ u (t, y)) x = (2 : ℝ) • e0 := fun t x ↦ by
    have heq : (fun y ↦ u (t, y)) = fun y ↦ (y 2 ^ 2 + t) • e0 := rfl
    have hfdiff : Differentiable ℝ (fderiv ℝ (fun y : Euclid3 ↦ (y 2 ^ 2 + t) • e0)) :=
      ((hu_cd t).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    rw [heq, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
      (hfdiff x)]
    have hf1 : fderiv ℝ (fun y : Euclid3 ↦ (y 2 ^ 2 + t) • e0) =
        fun y ↦ ((2 * y 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight e0 := by
      ext y v
      have hdφ : HasFDerivAt (fun z : Euclid3 ↦ z 2 ^ 2 + t)
          ((2 * y 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) y :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.pow 2).add_const t).congr_fderiv
          (by ext w; simp)
      rw [(hdφ.smul_const e0).fderiv]
    have hf_eval (j : Fin 3) :
        (fun y : Euclid3 ↦ (fderiv ℝ (fun z : Euclid3 ↦ (z 2 ^ 2 + t) • e0) y)
          (EuclideanSpace.single j (1 : ℝ))) =
        if j = 2 then (fun y : Euclid3 ↦ (2 * y 2) • e0) else (fun _ ↦ 0) := by
      ext y; rw [hf1]; split_ifs with hj <;> simp [hj, EuclideanSpace.single]
    have hterm : ∀ i : Fin 3,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z : Euclid3 ↦ (z 2 ^ 2 + t) • e0) y
            (EuclideanSpace.basisFun (Fin 3) ℝ i)) x
          (EuclideanSpace.basisFun (Fin 3) ℝ i) =
        if i = 2 then (2 : ℝ) • e0 else 0 := fun i ↦ by
      rw [EuclideanSpace.basisFun_apply, hf_eval i]
      split_ifs with hi
      · subst hi
        have hd2 : HasFDerivAt (fun y : Euclid3 ↦ (2 * y 2) • e0)
            (((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight e0) x :=
          (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul 2).smul_const
            e0).congr_fderiv (by ext w; simp)
        rw [hd2.fderiv]; simp [EuclideanSpace.single]
      · rw [(hasFDerivAt_const (0 : Euclid3) x).fderiv]; simp
    simp_rw [hterm]
    simp
  have h_grad_p : ∀ t x, ∇ (fun y ↦ p (t, y)) x = e0 := fun t x ↦ by
    have hd : HasFDerivAt (fun y ↦ p (t, y)) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    apply (InnerProductSpace.toDual ℝ Euclid3).injective
    ext v
    rw [toDual_gradient, hd.fderiv]
    simp [e0, EuclideanSpace.inner_single_left]
  have h_conv_uu : ∀ t x, directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x = 0 := by
    intro t x
    rw [directionalConvection_apply]
    have hd : HasFDerivAt (fun y ↦ u (t, y))
        (((2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight e0) x := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x).pow 2).add_const t
      exact (h1.smul_const e0).congr_fderiv (by ext v; simp)
    rw [hd.fderiv]
    simp [u, e0, EuclideanSpace.single]
  have h_conv_Bu : ∀ t x, directionalConvection (fun y ↦ B (t, y)) (fun y ↦ u (t, y)) x = 0 := by
    intro t x
    rw [directionalConvection_apply]
    have hd : HasFDerivAt (fun y ↦ u (t, y))
        (((2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight e0) x := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x).pow 2).add_const t
      exact (h1.smul_const e0).congr_fderiv (by ext v; simp)
    rw [hd.fderiv]
    simp [B, e1, EuclideanSpace.single]
  have h_curl : ∀ t x, MeasureTheory.curlReal (fun y ↦ g (t, y)) x = e1 := fun t x ↦ by
    ext i
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [curlReal_apply_zero]
      have hg2 : (fun y : Euclid3 ↦ g (t, y) 2) = fun y ↦ (-1 : ℝ) * y 0 := funext fun y ↦ by
        simp [g, e2, EuclideanSpace.single]
      have hg1 : (fun y : Euclid3 ↦ g (t, y) 1) = fun _ ↦ 0 := funext fun y ↦ by
        simp [g, e2, EuclideanSpace.single]
      rw [hg2, hg1, partialDerivReal_proj_single, partialDerivReal_const]
      simp [e1, EuclideanSpace.single]
    · rw [curlReal_apply_one]
      have hg0 : (fun y : Euclid3 ↦ g (t, y) 0) = fun _ ↦ 0 := funext fun y ↦ by
        simp [g, e2, EuclideanSpace.single]
      have hg2 : (fun y : Euclid3 ↦ g (t, y) 2) = fun y ↦ (-1 : ℝ) * y 0 := funext fun y ↦ by
        simp [g, e2, EuclideanSpace.single]
      rw [hg0, hg2, partialDerivReal_const, partialDerivReal_proj_single]
      simp [e1, EuclideanSpace.single]
    · rw [curlReal_apply_two]
      have hg1 : (fun y : Euclid3 ↦ g (t, y) 1) = fun _ ↦ 0 := funext fun y ↦ by
        simp [g, e2, EuclideanSpace.single]
      have hg0 : (fun y : Euclid3 ↦ g (t, y) 0) = fun _ ↦ 0 := funext fun y ↦ by
        simp [g, e2, EuclideanSpace.single]
      rw [hg1, hg0, partialDerivReal_const, partialDerivReal_const]
      simp [e1, EuclideanSpace.single]
  refine ⟨Set.univ, 1, 1, 1, 1, 0, g, fun x ↦ u (0, x), fun x ↦ B (0, x), u, B, p, lam,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hval := congrArg (fun v : Euclid3 ↦ v 0) h0
    simp [u, e0, EuclideanSpace.single] at hval
  · intro h0
    have hval := congrArg (fun v : Euclid3 ↦ v 1) h0
    simp [B, e1, EuclideanSpace.single] at hval
  · rw [h_curl]
    intro h0
    have hval := congrArg (fun v : Euclid3 ↦ v 1) h0
    simp [e1, EuclideanSpace.single] at hval
  · rw [isStrongMHD3DSolution_iff, isStrongMHDSolution_iff]
    refine ⟨fun t _ ↦ ⟨(hu_cd t).contDiffOn, ?_, (hB_cd t).contDiffOn, ?_, ?_, ?_, ?_⟩,
      fun x _ ↦ ⟨rfl, rfl⟩⟩
    · refine ⟨((hu_cd t).differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)).differentiableOn,
        fun x _ ↦ ?_⟩
      have heq : (fun y ↦ u (t, y)) = fun y ↦ (y 2 ^ 2 + t) • e0 + (0 : ℝ) • e1 + (0 : ℝ) • e2 :=
        funext fun y ↦ by simp [u]
      rw [heq]
      have hd0 : HasFDerivAt (fun y : Euclid3 ↦ y 2 ^ 2 + t)
          ((2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
        have h1 :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x).pow 2).add_const t
        exact h1.congr_fderiv (by ext v; simp)
      rw [pointwiseDiv_fin3_basis hd0 (hasFDerivAt_const _ x) (hasFDerivAt_const _ x)]
      simp [EuclideanSpace.single]
    · refine ⟨((hB_cd t).differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)).differentiableOn,
        fun x _ ↦ ?_⟩
      rw [pointwiseDiv_apply]
      simp [B]
    · have hp_eq : (fun x ↦ p (t, x)) = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) := rfl
      rw [hp_eq]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiable.differentiableOn
    · exact (differentiable_const (0 : ℝ)).differentiableOn
    · intro x _
      have hgrad_lam : ∇ (fun y ↦ lam (t, y)) x = 0 :=
        gradient_eq_zero_iff.mpr (hasFDerivAt_const (0 : ℝ) x).fderiv
      have hlap_B : Δ (fun y ↦ B (t, y)) x = 0 := by simp [B]
      have hconv_BB : directionalConvection (fun y ↦ B (t, y)) (fun y ↦ B (t, y)) x = 0 := by
        simp [B, directionalConvection_apply]
      have hconv_uB : directionalConvection (fun y ↦ u (t, y)) (fun y ↦ B (t, y)) x = 0 := by
        simp [B, directionalConvection_apply]
      refine ⟨(hu_t t x).differentiableAt, (hB_t t x).differentiableAt, ?_, ?_⟩
      · rw [(hu_t t x).deriv, h_conv_uu, hconv_BB, h_lap_u, h_grad_p]
        ext i
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp [e0, EuclideanSpace.single]; norm_num
      · rw [(hB_t t x).deriv, hconv_uB, h_conv_Bu, hlap_B, hgrad_lam, h_curl]
        simp

private lemma stabTestU0_eq (ε : ℝ) :
    stabTestU0 ε = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x 0 ^ 2 * (x 0 - 1) ^ 2 * x 1 * (x 1 - 1) * (2 * x 1 - 1) * (1 + ε)) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
        (x 1 ^ 2 * (x 1 - 1) ^ 2 * x 0 * (x 0 - 1) * (2 * x 0 - 1) * (1 + ε)) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext x i
  fin_cases i <;> simp [EuclideanSpace.single]

private lemma stabTestB0_eq (ε : ℝ) :
    stabTestB0 ε = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) * (1 + ε)) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
        (Real.sin (Real.pi * x 1) * Real.cos (Real.pi * x 0)) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext x i
  fin_cases i <;> simp [EuclideanSpace.single]

private def modTestU (q : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  stabTestU0 q.1 q.2

private def modTestB (q : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  stabTestB0 0 q.2

private def modTestF (q : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (deriv (fun τ ↦ modTestU (τ, q.2)) q.1 -
      ((1 : ℝ) * 1 * 1) • Δ (fun y ↦ deriv (fun τ ↦ modTestU (τ, y)) q.1) q.2) +
    directionalConvection (fun y ↦ modTestU (q.1, y)) (fun y ↦ modTestU (q.1, y)) q.2 -
    (1 : ℝ) •
      directionalConvection (fun y ↦ modTestB (q.1, y)) (fun y ↦ modTestB (q.1, y)) q.2 -
    (1 : ℝ) • Δ (fun y ↦ modTestU (q.1, y)) q.2 + ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) q.2

private def modTestGCurl (q : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (deriv (fun τ ↦ modTestB (τ, q.2)) q.1 -
      ((1 : ℝ) * 1 * 1 * 1) • Δ (fun y ↦ deriv (fun τ ↦ modTestB (τ, y)) q.1) q.2) +
    directionalConvection (fun y ↦ modTestU (q.1, y)) (fun y ↦ modTestB (q.1, y)) q.2 -
    directionalConvection (fun y ↦ modTestB (q.1, y)) (fun y ↦ modTestU (q.1, y)) q.2 -
    (1 : ℝ) • Δ (fun y ↦ modTestB (q.1, y)) q.2 + ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) q.2

/-- Non-degenerate witness for `IsStrongModifiedMHDSolution` (`α, αM, h, k > 0`) and
`continuous_modified_energy_identity` (`quadraticGPAVPair`, `boxIcc 0 1`) using `stabTestU0` and
`stabTestB0 0`. -/
theorem witness_modified_mhd_and_energy_identity :
    ∃ (T s C₀ ν γ α αM h k t δ : ℝ)
      (f gCurl u B : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u₀ B₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (p lam : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < T ∧ 0 < s ∧ 0 < C₀ ∧ 0 < ν ∧ 0 < γ ∧ 0 < α ∧ 0 < αM ∧ 0 < h ∧ 0 < k ∧ 0 < δ ∧
      u (1, (1 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (1 / 4 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ 0 ∧
      IsStrongModifiedMHDSolution Set.univ T s ν γ α αM h k f gCurl u₀ B₀ u B p lam ∧
      (let E : ℝ := strongShiftedEnergy (boxIcc (0 : Fin 2 → ℝ) 1) s C₀
        (fun x ↦ u (t, x)) (fun x ↦ B (t, x))
       let R : ℝ → ℝ := fun τ ↦ quadraticGPAVPair.G
         (strongShiftedEnergy (boxIcc (0 : Fin 2 → ℝ) 1) s C₀
           (fun x ↦ u (τ, x)) (fun x ↦ B (τ, x)))
       let ξ : ℝ := quadraticGPAVPair.F (R t) / E
       let bs : ℝ := boxBoundaryForcingTerm (0 : Fin 2 → ℝ) 1 s ν γ
         (fun x ↦ u (t, x)) (fun x ↦ B (t, x)) (fun x ↦ p (t, x)) (fun x ↦ lam (t, x))
       deriv quadraticGPAVPair.F (R t) * deriv R t =
         ((∫ x in boxIcc (0 : Fin 2 → ℝ) 1, ⟪u (t, x), deriv (fun σ ↦ u (σ, x)) t⟫_ℝ) +
           ∫ x in boxIcc (0 : Fin 2 → ℝ) 1, s * ⟪B (t, x), deriv (fun σ ↦ B (σ, x)) t⟫_ℝ) -
         (∫ x in boxIcc (0 : Fin 2 → ℝ) 1, ⟪u (t, x), ν • Δ (fun y ↦ u (t, y)) x -
           ∇ (fun y ↦ p (t, y)) x + ξ • (s • directionalConvection (fun y ↦ B (t, y))
             (fun y ↦ B (t, y)) x - directionalConvection (fun y ↦ u (t, y))
               (fun y ↦ u (t, y)) x) + f (t, x)⟫_ℝ) -
         (∫ x in boxIcc (0 : Fin 2 → ℝ) 1, s * ⟪B (t, x), γ • Δ (fun y ↦ B (t, y)) x -
           ∇ (fun y ↦ lam (t, y)) x + ξ • (directionalConvection (fun y ↦ B (t, y))
             (fun y ↦ u (t, y)) x - directionalConvection (fun y ↦ u (t, y))
               (fun y ↦ B (t, y)) x) + gCurl (t, x)⟫_ℝ) +
         ξ * (-(∫ x in boxIcc (0 : Fin 2 → ℝ) 1,
             (ν * ∑ i : Fin 2, ‖fderiv ℝ (fun y ↦ u (t, y)) x (EuclideanSpace.single i 1)‖ ^ 2 +
               s * γ * ∑ i : Fin 2,
                 ‖fderiv ℝ (fun y ↦ B (t, y)) x (EuclideanSpace.single i 1)‖ ^ 2)) +
           (∫ x in boxIcc (0 : Fin 2 → ℝ) 1, (⟪f (t, x), u (t, x)⟫_ℝ +
             s * ⟪gCurl (t, x), B (t, x)⟫_ℝ)) + bs) +
         (1 - ξ) * |(∫ x in boxIcc (0 : Fin 2 → ℝ) 1, (⟪f (t, x), u (t, x)⟫_ℝ +
           s * ⟪gCurl (t, x), B (t, x)⟫_ℝ)) + bs|) := by
  have hu_joint : ContDiff ℝ (⊤ : ℕ∞ω) modTestU := by
    have ht : ContDiff ℝ (⊤ : ℕ∞ω) (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.1) := contDiff_fst
    have h0 : ContDiff ℝ (⊤ : ℕ∞ω) (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    have h1 : ContDiff ℝ (⊤ : ℕ∞ω) (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    have heq : modTestU = fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (q.2 0 ^ 2 * (q.2 0 - 1) ^ 2 * q.2 1 * (q.2 1 - 1) * (2 * q.2 1 - 1) * (1 + q.1)) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
          (q.2 1 ^ 2 * (q.2 1 - 1) ^ 2 * q.2 0 * (q.2 0 - 1) * (2 * q.2 0 - 1) * (1 + q.1)) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      funext fun q ↦ by simp [modTestU, stabTestU0_eq]
    rw [heq]
    exact (((((((h0.pow 2).mul ((h0.sub contDiff_const).pow 2)).mul h1).mul
      (h1.sub contDiff_const)).mul ((contDiff_const.mul h1).sub contDiff_const)).mul
      (contDiff_const.add ht)).smul contDiff_const).sub
      (((((((h1.pow 2).mul ((h1.sub contDiff_const).pow 2)).mul h0).mul
      (h0.sub contDiff_const)).mul ((contDiff_const.mul h0).sub contDiff_const)).mul
      (contDiff_const.add ht)).smul contDiff_const)
  have hB_joint : ContDiff ℝ (⊤ : ℕ∞ω) modTestB := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞ω) (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    have h1 : ContDiff ℝ (⊤ : ℕ∞ω) (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    have heq : modTestB = fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (Real.sin (Real.pi * q.2 0) * Real.cos (Real.pi * q.2 1) * (1 + (0 : ℝ))) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
          (Real.sin (Real.pi * q.2 1) * Real.cos (Real.pi * q.2 0)) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      funext fun q ↦ by simp [modTestB, stabTestB0_eq]
    rw [heq]
    exact ((((contDiff_const.mul h0).sin.mul (contDiff_const.mul h1).cos).mul
      contDiff_const).smul contDiff_const).sub
      (((contDiff_const.mul h1).sin.mul (contDiff_const.mul h0).cos).smul contDiff_const)
  have hu_t_deriv : ∀ τ x, deriv (fun σ ↦ modTestU (σ, x)) τ = stabTestU0 0 x := fun τ x ↦ by
    have hlin : (fun σ ↦ modTestU (σ, x)) = fun σ ↦ (1 + σ) • stabTestU0 0 x := funext fun σ ↦ by
      ext i
      fin_cases i <;> simp [modTestU] <;> ring
    rw [hlin]
    have hd : HasDerivAt (fun σ : ℝ ↦ (1 + σ) • stabTestU0 0 x) ((1 : ℝ) • stabTestU0 0 x) τ :=
      ((hasDerivAt_id τ).const_add 1).smul_const (stabTestU0 0 x)
    simpa using hd.deriv
  have hB_t_deriv : ∀ τ x, deriv (fun σ ↦ modTestB (σ, x)) τ = 0 := fun _ _ ↦ by
    simp [modTestB]
  have hu0_cd : ContDiff ℝ 2 (stabTestU0 0) := by
    rw [stabTestU0_eq]
    have h0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    exact (((((((h0.pow 2).mul ((h0.sub contDiff_const).pow 2)).mul h1).mul
      (h1.sub contDiff_const)).mul ((contDiff_const.mul h1).sub contDiff_const)).mul
      contDiff_const).smul contDiff_const).sub
      (((((((h1.pow 2).mul ((h1.sub contDiff_const).pow 2)).mul h0).mul
      (h0.sub contDiff_const)).mul ((contDiff_const.mul h0).sub contDiff_const)).mul
      contDiff_const).smul contDiff_const)
  have hu_sp : ∀ t, ContDiff ℝ 2 (fun x ↦ modTestU (t, x)) := fun t ↦
    (hu_joint.comp (contDiff_const.prodMk contDiff_id)).of_le le_top
  have hB_sp : ∀ t, ContDiff ℝ 2 (fun x ↦ modTestB (t, x)) := fun t ↦
    (hB_joint.comp (contDiff_const.prodMk contDiff_id)).of_le le_top
  have hut_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      deriv (fun σ ↦ modTestU (σ, q.2)) q.1) (Metric.closedBall (1 : ℝ) 1 ×ˢ boxIcc 0 1) := by
    simp_rw [hu_t_deriv]
    exact (hu0_cd.continuous.comp continuous_snd).continuousOn
  have hBt_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      deriv (fun σ ↦ modTestB (σ, q.2)) q.1) (Metric.closedBall (1 : ℝ) 1 ×ˢ boxIcc 0 1) := by
    simp_rw [hB_t_deriv]
    exact continuousOn_const
  have hf_cont : Continuous (fun x ↦ modTestF (1, x)) := by
    have h1 := hu_sp 1
    have h2 := hB_sp 1
    have h1d : Continuous (fderiv ℝ (fun y ↦ modTestU (1, y))) :=
      h1.continuous_fderiv (by norm_num : (2 : ℕ∞ω) ≠ 0)
    have h2d : Continuous (fderiv ℝ (fun y ↦ modTestB (1, y))) :=
      h2.continuous_fderiv (by norm_num : (2 : ℕ∞ω) ≠ 0)
    have hut_c : Continuous (fun y ↦ deriv (fun τ ↦ modTestU (τ, y)) 1) := by
      simp_rw [hu_t_deriv]; exact hu0_cd.continuous
    have hlap_ut : Continuous (Δ (fun y ↦ deriv (fun τ ↦ modTestU (τ, y)) 1)) := by
      simp_rw [show (fun y ↦ deriv (fun τ ↦ modTestU (τ, y)) 1) = stabTestU0 0 from
        funext (hu_t_deriv 1)]
      exact continuousOn_univ.mp (hu0_cd.contDiffOn.continuousOn_laplacian isOpen_univ)
    have hlap_u : Continuous (Δ (fun y ↦ modTestU (1, y))) :=
      continuousOn_univ.mp (h1.contDiffOn.continuousOn_laplacian isOpen_univ)
    have hconv_uu : Continuous (fun x ↦ directionalConvection (fun y ↦ modTestU (1, y))
        (fun y ↦ modTestU (1, y)) x) := by
      simp_rw [directionalConvection_apply]; exact h1d.clm_apply h1.continuous
    have hconv_BB : Continuous (fun x ↦ directionalConvection (fun y ↦ modTestB (1, y))
        (fun y ↦ modTestB (1, y)) x) := by
      simp_rw [directionalConvection_apply]; exact h2d.clm_apply h2.continuous
    have hp_grad : Continuous (∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))) := by
      rw [show (∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))) = 0 from funext fun x ↦ by
        rw [Pi.zero_apply, gradient_eq_zero_iff]
        exact (hasFDerivAt_const (0 : ℝ) x).fderiv]
      exact continuous_const
    change Continuous (fun x ↦
      (deriv (fun τ ↦ modTestU (τ, x)) 1 -
          ((1 : ℝ) * 1 * 1) • Δ (fun y ↦ deriv (fun τ ↦ modTestU (τ, y)) 1) x) +
        directionalConvection (fun y ↦ modTestU (1, y)) (fun y ↦ modTestU (1, y)) x -
        (1 : ℝ) •
          directionalConvection (fun y ↦ modTestB (1, y)) (fun y ↦ modTestB (1, y)) x -
        (1 : ℝ) • Δ (fun y ↦ modTestU (1, y)) x +
        ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x)
    refine Continuous.add ?_ hp_grad
    refine Continuous.sub ?_ (hlap_u.const_smul (1 : ℝ))
    refine Continuous.sub ?_ (hconv_BB.const_smul (1 : ℝ))
    refine Continuous.add ?_ hconv_uu
    exact hut_c.sub (hlap_ut.const_smul ((1 : ℝ) * 1 * 1))
  have hg_cont : Continuous (fun x ↦ modTestGCurl (1, x)) := by
    have h1 := hu_sp 1
    have h2 := hB_sp 1
    have h1d : Continuous (fderiv ℝ (fun y ↦ modTestU (1, y))) :=
      h1.continuous_fderiv (by norm_num : (2 : ℕ∞ω) ≠ 0)
    have h2d : Continuous (fderiv ℝ (fun y ↦ modTestB (1, y))) :=
      h2.continuous_fderiv (by norm_num : (2 : ℕ∞ω) ≠ 0)
    have hBt_c : Continuous (fun y ↦ deriv (fun τ ↦ modTestB (τ, y)) 1) := by
      simp_rw [hB_t_deriv]; exact continuous_const
    have hlap_Bt : Continuous (Δ (fun y ↦ deriv (fun τ ↦ modTestB (τ, y)) 1)) := by
      simp_rw [show (fun y ↦ deriv (fun τ ↦ modTestB (τ, y)) 1) =
          (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) from
        funext (hB_t_deriv 1)]
      simp only [laplacian_const]; exact continuous_const
    have hlap_B : Continuous (Δ (fun y ↦ modTestB (1, y))) :=
      continuousOn_univ.mp (h2.contDiffOn.continuousOn_laplacian isOpen_univ)
    have hconv_uB : Continuous (fun x ↦ directionalConvection (fun y ↦ modTestU (1, y))
        (fun y ↦ modTestB (1, y)) x) := by
      simp_rw [directionalConvection_apply]; exact h2d.clm_apply h1.continuous
    have hconv_Bu : Continuous (fun x ↦ directionalConvection (fun y ↦ modTestB (1, y))
        (fun y ↦ modTestU (1, y)) x) := by
      simp_rw [directionalConvection_apply]; exact h1d.clm_apply h2.continuous
    have hlam_grad : Continuous (∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))) := by
      rw [show (∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))) = 0 from funext fun x ↦ by
        rw [Pi.zero_apply, gradient_eq_zero_iff]
        exact (hasFDerivAt_const (0 : ℝ) x).fderiv]
      exact continuous_const
    change Continuous (fun x ↦
      (deriv (fun τ ↦ modTestB (τ, x)) 1 -
          ((1 : ℝ) * 1 * 1 * 1) • Δ (fun y ↦ deriv (fun τ ↦ modTestB (τ, y)) 1) x) +
        directionalConvection (fun y ↦ modTestU (1, y)) (fun y ↦ modTestB (1, y)) x -
        directionalConvection (fun y ↦ modTestB (1, y)) (fun y ↦ modTestU (1, y)) x -
        (1 : ℝ) • Δ (fun y ↦ modTestB (1, y)) x +
        ∇ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x)
    refine Continuous.add ?_ hlam_grad
    refine Continuous.sub ?_ (hlap_B.const_smul (1 : ℝ))
    refine Continuous.sub ?_ hconv_Bu
    refine Continuous.add ?_ hconv_uB
    exact hBt_c.sub (hlap_Bt.const_smul ((1 : ℝ) * 1 * 1 * 1))
  have hid := continuous_modified_energy_identity quadraticGPAVPair
    (a := (0 : Fin 2 → ℝ)) (b := 1) (by intro i; norm_num) 1 1 1 1 1 1 zero_lt_one
    isOpen_univ (subset_univ _) modTestU modTestB modTestF modTestGCurl (fun _ ↦ 0) (fun _ ↦ 0)
    (hu_joint.continuous.continuousOn) (hB_joint.continuous.continuousOn)
    hut_cont hBt_cont
    (fun x _ τ _ ↦ (hu_joint.differentiable (by norm_num)).comp (differentiable_id.prodMk
      (differentiable_const x)) τ)
    (fun x _ τ _ ↦ (hB_joint.differentiable (by norm_num)).comp (differentiable_id.prodMk
      (differentiable_const x)) τ)
    (hu_sp 1).contDiffOn (hB_sp 1).contDiffOn
    contDiffOn_const contDiffOn_const
    (fun x _ ↦ (isClassicalDivergenceFreeOn_stabTestU0 1 Set.univ).pointwiseDiv_eq_zero trivial)
    (fun x _ ↦ (isClassicalDivergenceFreeOn_stabTestB0_zero Set.univ).pointwiseDiv_eq_zero trivial)
    (hf_cont.continuousOn.integrableOn_compact (isCompact_boxIcc 0 1))
    (hg_cont.continuousOn.integrableOn_compact (isCompact_boxIcc 0 1))
    (fun τ _ ↦ strongShiftedEnergy_pos (boxIcc (0 : Fin 2 → ℝ) 1) zero_le_one zero_lt_one _ _)
    (by
      rw [funext quadraticGPAVPair_G]
      simpa using differentiableAt_id.sqrt
        (strongShiftedEnergy_pos (boxIcc (0 : Fin 2 → ℝ) 1) zero_le_one zero_lt_one _ _).ne')
  refine ⟨2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, modTestF, modTestGCurl, modTestU, modTestB,
    stabTestU0 0, stabTestB0 0, fun _ ↦ 0, fun _ ↦ 0,
    zero_lt_two, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, zero_lt_one, zero_lt_one, ?_, ?_, hid⟩
  · intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [modTestU, EuclideanSpace.single] at hval
    norm_num at hval
  · rw [isStrongModifiedMHDSolution_iff]
    refine ⟨fun t _ ↦ ⟨(hu_sp t).contDiffOn, ?_, isClassicalDivergenceFreeOn_stabTestU0 t _,
      (hB_sp t).contDiffOn, ?_, isClassicalDivergenceFreeOn_stabTestB0_zero _,
      (differentiable_const (0 : ℝ)).differentiableOn,
      (differentiable_const (0 : ℝ)).differentiableOn, fun x _ ↦ ⟨?_, ?_, rfl, rfl⟩⟩,
      fun x _ ↦ ⟨rfl, rfl⟩⟩
    · simp_rw [show (fun y ↦ deriv (fun τ ↦ modTestU (τ, y)) t) = stabTestU0 0 from
        funext (hu_t_deriv t)]
      exact hu0_cd.contDiffOn
    · simp_rw [show (fun y ↦ deriv (fun τ ↦ modTestB (τ, y)) t) =
          (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))) from
        funext (hB_t_deriv t)]
      exact contDiffOn_const
    · exact (hu_joint.differentiable (by norm_num)).comp (differentiable_id.prodMk
        (differentiable_const x)) t
    · exact (hB_joint.differentiable (by norm_num)).comp (differentiable_id.prodMk
        (differentiable_const x)) t

/-- Non-degenerate 3D ball continuous IBP witness exercising `continuous_ibp_energy_identity_ball3`
and `boundaryForcingTerm` on `Metric.ball (0 : Euclid3) 1`. -/
theorem witness_ibp_energy_identity_ball3 :
    ∃ (x₀ : Euclid3) (R s ν γ : ℝ) (u B f gCurl : Euclid3 → Euclid3) (p lam : Euclid3 → ℝ),
      0 < R ∧ 0 < s ∧ 0 < ν ∧ 0 < γ ∧
      u x₀ ≠ 0 ∧ B x₀ ≠ 0 ∧ ∇ p x₀ ≠ 0 ∧
      (∫ x in Metric.ball x₀ R,
          ⟪u x, ν • Δ u x - ∇ p x + s • directionalConvection B B x -
            directionalConvection u u x + f x⟫_ℝ) +
        (∫ x in Metric.ball x₀ R,
          s * ⟪B x, γ • Δ B x - ∇ lam x + directionalConvection B u x -
            directionalConvection u B x + gCurl x⟫_ℝ) =
        -(∫ x in Metric.ball x₀ R,
            (ν * ∑ i : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2 +
              s * γ * ∑ i : Fin 3, ‖fderiv ℝ B x (EuclideanSpace.single i 1)‖ ^ 2)) +
          (∫ x in Metric.ball x₀ R, (⟪f x, u x⟫_ℝ + s * ⟪gCurl x, B x⟫_ℝ)) +
          boundaryForcingTerm (Metric.ball x₀ R) s ν γ
            (fun x ↦ ‖x - x₀‖⁻¹ • (x - x₀)) u B p lam := by
  let e0 : Euclid3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e1 : Euclid3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let e2 : Euclid3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let u : Euclid3 → Euclid3 := fun x ↦ (x 2 ^ 2 + 1) • e0
  let B : Euclid3 → Euclid3 := fun x ↦ (x 0 ^ 2 + 1) • e1
  let p : Euclid3 → ℝ := fun x ↦ x 0
  let lam : Euclid3 → ℝ := fun x ↦ x 1
  let f : Euclid3 → Euclid3 := fun _ ↦ e0
  let gCurl : Euclid3 → Euclid3 := fun _ ↦ e1
  have hu_cd : ContDiff ℝ 2 u :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2).add contDiff_const).smul
      contDiff_const)
  have hB_cd : ContDiff ℝ 2 B :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).add contDiff_const).smul
      contDiff_const)
  have hp_cd : ContDiff ℝ 1 p := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hlam_cd : ContDiff ℝ 1 lam := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hdivU : ∀ x ∈ (Set.univ : Set Euclid3), pointwiseDiv u x = 0 := fun x _ ↦ by
    have heq : u = fun y ↦ (y 2 ^ 2 + 1) • e0 + (0 : ℝ) • e1 + (0 : ℝ) • e2 :=
      funext fun y ↦ by simp [u]
    rw [heq]
    have hd0 : HasFDerivAt (fun y : Euclid3 ↦ y 2 ^ 2 + 1)
        ((2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
      have h1 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x).pow 2).add_const 1
      exact h1.congr_fderiv (by ext v; simp)
    rw [pointwiseDiv_fin3_basis hd0 (hasFDerivAt_const _ x) (hasFDerivAt_const _ x)]
    simp [EuclideanSpace.single]
  have hdivB : ∀ x ∈ (Set.univ : Set Euclid3), pointwiseDiv B x = 0 := fun x _ ↦ by
    have heq : B = fun y ↦ (0 : ℝ) • e0 + (y 0 ^ 2 + 1) • e1 + (0 : ℝ) • e2 :=
      funext fun y ↦ by simp [B]
    rw [heq]
    have hd1 : HasFDerivAt (fun y : Euclid3 ↦ y 0 ^ 2 + 1)
        ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
      have h1 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x).pow 2).add_const 1
      exact h1.congr_fderiv (by ext v; simp)
    rw [pointwiseDiv_fin3_basis (hasFDerivAt_const _ x) hd1 (hasFDerivAt_const _ x)]
    simp [EuclideanSpace.single]
  have hgrad_p : ∇ p 0 = e0 := by
    apply (InnerProductSpace.toDual ℝ Euclid3).injective
    ext v
    rw [toDual_gradient, show p = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) from rfl,
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.fderiv]
    simp [e0, EuclideanSpace.inner_single_left]
  refine ⟨0, 1, 1, 1, 1, u, B, f, gCurl, p, lam, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hval := congrArg (fun v : Euclid3 ↦ v 0) h0
    simp [u, e0, EuclideanSpace.single] at hval
  · intro h0
    have hval := congrArg (fun v : Euclid3 ↦ v 1) h0
    simp [B, e1, EuclideanSpace.single] at hval
  · rw [hgrad_p]
    intro h0
    have hval := congrArg (fun v : Euclid3 ↦ v 0) h0
    simp [e0, EuclideanSpace.single] at hval
  · exact continuous_ibp_energy_identity_ball3 0 zero_lt_one 1 1 1 isOpen_univ (subset_univ _)
      hu_cd.contDiffOn hB_cd.contDiffOn hp_cd.contDiffOn hlam_cd.contDiffOn hdivU hdivB
      ((continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : Euclid3) 1)).mono_set
        ball_subset_closedBall)
      ((continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : Euclid3) 1)).mono_set
        ball_subset_closedBall)

end ContinuousWitnesses

end Papers.arxiv_2209_02853

end
