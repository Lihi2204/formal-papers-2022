module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen G Hart, "Generalised
   Synchronisations, Embeddings, and Approximations for Continuous Time Reservoir Computers",
   arXiv:2211.09515, https://arxiv.org/abs/2211.09515. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.VectorBundle.Riemannian
public import Papers.arxiv_2211_09515.AppendixAnalysis
public import Papers.arxiv_2211_09515.NonlinearGS

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Generalised Synchronisations for Linear Reservoir Systems

Formalization of Section 4.1 (`GS for Linear Reservoir Systems`, Propositions 4.1 and 4.2) and
the fixed-point GS evaluation formula (Section 4.2) of Allen G. Hart, *"Generalised
Synchronisations, Embeddings, and Approximations for Continuous Time Reservoir Computers"*,
`arXiv:2211.09515` (`CC BY 4.0`), under standard Lean axioms.

## Main declarations

- `linearReservoirMap`, `continuous_linearReservoirMap`, `norm_linearReservoirMap_sub_le`,
  `lipschitzWith_linearReservoirMap`: linear reservoir vector field `-A x + z • C`.
- `linearGS`, `integrableOn_linearGS`, `continuous_linearGS`, `norm_linearGS_le`: explicit
  integral representation `∫ τ in Set.Ici 0, (ω (φ (-τ) m)) • e^{-τ A} C`, integrability, and
  continuity for bounded continuous observables `ω`.
- `linearGS_duhamel`, `hasDerivAt_linearDuhamel`, `linearReservoirSol_eq_duhamel`,
  `hasDerivAt_linearReservoirSol`, `linearReservoirSol_eq_linearGS`: closed-form Duhamel ODE
  solution and uniqueness (`Proposition 4.1`).
- `isUniformVGSAmbient_linearGS`, `isUniformVGS_linearGS_closedBall`, `isVGS_linearGS`,
  `lieDeriv_linearGS`, `linearGS_fixedPoint_eq`: uniform `V`-GS on bounded sets and closed
  balls, global pointwise `V`-GS, Lie-derivative identity, and fixed-point evaluation
  `linearGS A C φ ω m = (ω m) • A⁻¹ C`.
- `integrableOn_mvfderiv_linearGS`, `hasMFDerivAt_linearGS`, `mvfderiv_linearGS_eq`,
  `mfderiv_linearGS_eq`, `norm_mvfderiv_linearGS_le`, `contMDiff_linearGS`: `C¹` regularity,
  integral formula, and explicit derivative norm bound for `linearGS` (`Proposition 4.2`).
- `linearGS_nonempty_witness`: concrete non-vacuity witness on `M = ℝ`, `N = 2` with a
  non-diagonal positive definite matrix `A` and non-trivial contracting flow.

## Source correspondence (`elsarticle-template-num.tex`)

- `L497-501`: `linearReservoirMap`.
- `L503-555` (`\label{solution,GS}`, Proposition 4.1): `integrableOn_linearGS`,
  `linearGS_duhamel`, `hasDerivAt_linearReservoirSol`, `linearReservoirSol_eq_linearGS`,
  `continuous_linearGS`, `isUniformVGSAmbient_linearGS`, `isVGS_linearGS`.
- `L558-595` (Proposition 4.2): `integrableOn_mvfderiv_linearGS`, `hasMFDerivAt_linearGS`,
  `mvfderiv_linearGS_eq`, `mfderiv_linearGS_eq`, `norm_mvfderiv_linearGS_le`,
  `contMDiff_linearGS`.
- `L610-613`: `linearGS_fixedPoint_eq`.

## Formalization Notes

- None in Section 4.1 statements beyond the missing minus sign in appendix `\label{eig_lemma}`
  already repaired in `Papers/arxiv_2211_09515/AppendixAnalysis.lean` (the main text of
  Section 4.1 uses the corrected decaying exponential bound).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Bundle Manifold Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2211_09515

/-! ### 1. Linear Reservoir Map and Integral Representation -/

section LinearDefs

/-- Linear reservoir map `F(x, z) = -A x + z • C` on `EuclideanSpace ℝ (Fin N)`. -/
@[expose] def linearReservoirMap {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (z : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  -(A.toEuclideanLin x) + z • C

/-- Defining equality for `linearReservoirMap`. -/
theorem linearReservoirMap_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C x : EuclideanSpace ℝ (Fin N)) (z : ℝ) :
    linearReservoirMap A C x z = -(A.toEuclideanLin x) + z • C := rfl

/-- Evaluation lemma for `linearReservoirMap`. -/
@[simp] theorem linearReservoirMap_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C x : EuclideanSpace ℝ (Fin N)) (z : ℝ) :
    linearReservoirMap A C x z = -(A.toEuclideanLin x) + z • C := rfl

/-- Joint continuity of `(x, z) ↦ linearReservoirMap A C x z`. -/
theorem continuous_linearReservoirMap {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) :
    Continuous (Function.uncurry (linearReservoirMap A C)) := by
  have hlin : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ -(A.toEuclideanLin x)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.neg
  exact (hlin.comp continuous_fst).add (continuous_snd.smul continuous_const)

/-- Spatial Lipschitz bound for `linearReservoirMap` with constant `‖A‖` (L2 operator norm). -/
theorem norm_linearReservoirMap_sub_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (z : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    ‖linearReservoirMap A C x z - linearReservoirMap A C y z‖ ≤ ‖A‖ * ‖x - y‖ := by
  have hsub : linearReservoirMap A C x z - linearReservoirMap A C y z =
      -(Matrix.toEuclideanCLM (𝕜 := ℝ) A (x - y)) := by
    simp only [linearReservoirMap_apply, Matrix.toEuclideanCLM_apply, map_sub]
    abel
  rw [hsub, norm_neg, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (x - y)

/-- Spatial `LipschitzWith` certificate for `linearReservoirMap` with constant `‖A‖₊`. -/
theorem lipschitzWith_linearReservoirMap {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (z : ℝ) :
    LipschitzWith ‖A‖₊ (fun x ↦ linearReservoirMap A C x z) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [dist_eq_norm, coe_nnNorm] using
      norm_linearReservoirMap_sub_le A C z x y

/-- Closed-form generalised synchronisation
`f(m) = ∫ τ in Set.Ici 0, (ω (φ (-τ) m)) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C`
for the linear reservoir system `-A x + C ω(φ^t m)`. -/
@[expose] def linearGS {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (ω : M → ℝ) (m : M) : EuclideanSpace ℝ (Fin N) :=
  ∫ τ in Set.Ici (0 : ℝ),
    (ω (φ (-τ) m)) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C

/-- Defining equality for `linearGS`. -/
theorem linearGS_def {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (ω : M → ℝ) (m : M) :
    linearGS A C φ ω m =
      ∫ τ in Set.Ici (0 : ℝ),
        (ω (φ (-τ) m)) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C := rfl

end LinearDefs

/-! ### 2. Proposition 4.1: Integrability, Closed-Form Solution, V-GS, and Fixed Points -/

section Prop41

private lemma continuous_exp_neg_smul_toEuclideanLin {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N)) :
    Continuous (fun τ : ℝ ↦ (NormedSpace.exp ((-τ) • A)).toEuclideanLin C) := by
  have h1 : Continuous
      (fun τ : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((-τ) • A))) :=
    Matrix.continuous_toEuclideanCLM.comp (continuous_exp_neg_smul A)
  simpa only [Matrix.toEuclideanCLM_apply] using h1.clm_apply continuous_const

private lemma continuous_linearGS_integrand {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω : M → ℝ} (hω : Continuous ω) :
    Continuous (fun p : M × ℝ ↦
      (ω (φ (-p.2) p.1)) • (NormedSpace.exp ((-p.2) • A)).toEuclideanLin C) :=
  (hω.comp (φ.continuous continuous_snd.neg continuous_fst)).smul
    ((continuous_exp_neg_smul_toEuclideanLin A C).comp continuous_snd)

/-- Integrability on `[0, ∞)` of the `linearGS` integrand for positive definite `A` and
bounded continuous `ω`. -/
theorem integrableOn_linearGS {M : Type*} [TopologicalSpace M] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω : M → ℝ} (hω_cont : Continuous ω)
    (hω_bdd : ∃ B : ℝ, ∀ m : M, |ω m| ≤ B) (m : M) :
    IntegrableOn (fun τ : ℝ ↦
      (ω (φ (-τ) m)) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C) (Set.Ici 0) := by
  by_cases hN : N = 0
  · subst hN
    have hzero : (fun τ : ℝ ↦
        (ω (φ (-τ) m)) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C) = 0 :=
      funext fun τ ↦ Subsingleton.elim _ _
    rw [hzero]; exact integrableOn_zero
  have : NeZero N := ⟨hN⟩
  obtain ⟨B, hB⟩ := hω_bdd
  have hB0 : 0 ≤ B := (abs_nonneg (ω m)).trans (hB m)
  refine integrableOn_Ici_of_norm_le
    (((continuous_linearGS_integrand A C φ hω_cont).comp
      (continuous_const.prodMk continuous_id)).continuousOn.aestronglyMeasurable
      measurableSet_Ici)
    ((integrableOn_exp_neg_minEigenvalue_Ici hA).const_mul (B * ‖C‖))
    fun τ hτ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc |ω (φ (-τ) m)| * ‖(NormedSpace.exp ((-τ) • A)).toEuclideanLin C‖
    _ ≤ B * (Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖) :=
        mul_le_mul (hB _) (norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian hτ C)
          (norm_nonneg _) hB0
    _ = B * ‖C‖ * Real.exp (-τ * hA.isHermitian.minEigenvalue) := by ring

/-- Continuity of `linearGS A C φ ω : M → EuclideanSpace ℝ (Fin N)` via the Weierstrass
M-test (`continuous_integral_Ici_of_norm_le`). -/
theorem continuous_linearGS {M : Type*} [TopologicalSpace M] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω : M → ℝ} (hω_cont : Continuous ω)
    (hω_bdd : ∃ B : ℝ, ∀ m : M, |ω m| ≤ B) :
    Continuous (linearGS A C φ ω) := by
  by_cases hN : N = 0
  · subst hN
    exact (continuous_const (y := (0 : EuclideanSpace ℝ (Fin 0)))).congr
      fun _ ↦ Subsingleton.elim _ _
  have : NeZero N := ⟨hN⟩
  obtain ⟨B, hB⟩ := hω_bdd
  let B' : ℝ := max B 0
  have hB' : ∀ m : M, |ω m| ≤ B' := fun m ↦ (hB m).trans (le_max_left B 0)
  have hB'0 : 0 ≤ B' := le_max_right B 0
  exact (continuous_integral_Ici_of_norm_le
    (g := fun m τ ↦ (ω (φ (-τ) m)) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C)
    (b := fun τ ↦ B' * ‖C‖ * Real.exp (-τ * hA.isHermitian.minEigenvalue))
    (continuous_linearGS_integrand A C φ hω_cont).continuousOn
    ((integrableOn_exp_neg_minEigenvalue_Ici hA).const_mul (B' * ‖C‖))
    fun m τ hτ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      calc |ω (φ (-τ) m)| * ‖(NormedSpace.exp ((-τ) • A)).toEuclideanLin C‖
        _ ≤ B' * (Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖) :=
            mul_le_mul (hB' _) (norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian hτ C)
              (norm_nonneg _) hB'0
        _ = B' * ‖C‖ * Real.exp (-τ * hA.isHermitian.minEigenvalue) := by ring).2

/-- Uniform norm bound `‖linearGS A C φ ω m‖ ≤ B * ‖C‖ / λ_min(A)` when `∀ m, |ω m| ≤ B`. -/
theorem norm_linearGS_le {M : Type*} [TopologicalSpace M] {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω : M → ℝ} (hω_cont : Continuous ω)
    {B : ℝ} (hB : ∀ m : M, |ω m| ≤ B) (m : M) :
    ‖linearGS A C φ ω m‖ ≤ B * ‖C‖ / hA.isHermitian.minEigenvalue := by
  have hB0 : 0 ≤ B := (abs_nonneg (ω m)).trans (hB m)
  have h1 : ‖linearGS A C φ ω m‖ ≤
      ∫ τ in Set.Ici (0 : ℝ), ‖(ω (φ (-τ) m)) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C‖ :=
    norm_integral_le_integral_norm _
  have h2 : ∫ τ in Set.Ici (0 : ℝ),
        ‖(ω (φ (-τ) m)) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C‖ ≤
      ∫ τ in Set.Ici (0 : ℝ), B * ‖C‖ * Real.exp (-τ * hA.isHermitian.minEigenvalue) := by
    refine setIntegral_mono_on
      (integrableOn_linearGS hA C φ hω_cont ⟨B, hB⟩ m).norm
      ((integrableOn_exp_neg_minEigenvalue_Ici hA).const_mul (B * ‖C‖))
      measurableSet_Ici fun τ hτ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc |ω (φ (-τ) m)| * ‖(NormedSpace.exp ((-τ) • A)).toEuclideanLin C‖
      _ ≤ B * (Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖) :=
          mul_le_mul (hB _) (norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian hτ C)
            (norm_nonneg _) hB0
      _ = B * ‖C‖ * Real.exp (-τ * hA.isHermitian.minEigenvalue) := by ring
  have h3 : ∫ τ in Set.Ici (0 : ℝ), B * ‖C‖ * Real.exp (-τ * hA.isHermitian.minEigenvalue) =
      B * ‖C‖ / hA.isHermitian.minEigenvalue := by
    rw [integral_const_mul, integral_exp_neg_minEigenvalue_Ici hA, div_eq_mul_inv]
  exact (h1.trans h2).trans_eq h3

private lemma toEuclideanLin_mul_apply {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  have h := congrArg (fun L ↦ L v) (Matrix.toLpLin_mul_same (R := ℝ) 2 A B)
  simpa only [LinearMap.comp_apply] using h

private lemma exp_add_smul_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (s r : ℝ) :
    NormedSpace.exp ((s + r) • A) =
      NormedSpace.exp (s • A) * NormedSpace.exp (r • A) := by
  let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute
    (Commute.smul_left (Commute.smul_right (Commute.refl A) r) s)

private def toEuclideanCLMHom (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
  { toFun := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)
    map_add' := map_add (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ))
    map_smul' := fun c A ↦ by
      ext x i
      simp only [RingHom.id_apply, Matrix.toEuclideanCLM_apply, FunLike.coe_smul,
        Pi.smul_apply, map_smul]
    cont := Matrix.continuous_toEuclideanCLM }

/-- Duhamel algebraic equivalence (`\label{solution,GS}`, `L506`, `L527–536`) for all `t : ℝ`. -/
theorem linearGS_duhamel {M : Type*} [TopologicalSpace M] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω : M → ℝ} (hω_cont : Continuous ω)
    (hω_bdd : ∃ B : ℝ, ∀ m : M, |ω m| ≤ B) (m : M) (x₀ : EuclideanSpace ℝ (Fin N))
    (t : ℝ) :
    linearGS A C φ ω (φ t m) +
        (NormedSpace.exp ((-t) • A)).toEuclideanLin (x₀ - linearGS A C φ ω m) =
      (NormedSpace.exp ((-t) • A)).toEuclideanLin x₀ +
        ∫ u in (0 : ℝ)..t,
          (NormedSpace.exp ((u - t) • A)).toEuclideanLin ((ω (φ u m)) • C) := by
  let H : ℝ → EuclideanSpace ℝ (Fin N) := fun σ ↦
    (ω (φ (-σ) m)) • ((NormedSpace.exp ((-t) • A) *
      NormedSpace.exp ((-σ) • A)).toEuclideanLin C)
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((-t) • A))
  have hInt0 : IntegrableOn H (Set.Ici 0) := by
    have h_eq : H = fun σ ↦ L ((ω (φ (-σ) m)) •
        (NormedSpace.exp ((-σ) • A)).toEuclideanLin C) := by
      ext σ i
      simp only [H, L, map_smul, Matrix.toEuclideanCLM_apply, toEuclideanLin_mul_apply]
    rw [h_eq]
    exact L.integrable_comp (integrableOn_linearGS hA C φ hω_cont hω_bdd m)
  have hF_int : IntegrableOn (fun τ : ℝ ↦
      (ω (φ (-τ) (φ t m))) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C) (Set.Ici 0) :=
    integrableOn_linearGS hA C φ hω_cont hω_bdd (φ t m)
  have hF_eq : ∀ σ : ℝ,
      (ω (φ (-(σ + t)) (φ t m))) • (NormedSpace.exp ((-(σ + t)) • A)).toEuclideanLin C =
        H σ := fun σ ↦ by
    have hflow : φ (-(σ + t)) (φ t m) = φ (-σ) m := by
      rw [← φ.map_add, show -(σ + t) + t = -σ by ring]
    have hexp : NormedSpace.exp ((-(σ + t)) • A) =
        NormedSpace.exp ((-t) • A) * NormedSpace.exp ((-σ) • A) := by
      rw [show -(σ + t) = -t + -σ by ring, exp_add_smul_eq]
    rw [hflow, hexp]
  have hmp := measurePreserving_add_right volume t
  have hemb := measurableEmbedding_addRight t
  have hpre : (fun σ : ℝ ↦ σ + t) ⁻¹' Set.Ici 0 = Set.Ici (-t) := by
    ext σ; simp [Set.mem_Ici, neg_le_iff_add_nonneg']
  have hInt_neg : IntegrableOn H (Set.Ici (-t)) := by
    have hcomp : IntegrableOn (fun σ : ℝ ↦
        (ω (φ (-(σ + t)) (φ t m))) • (NormedSpace.exp ((-(σ + t)) • A)).toEuclideanLin C)
        (Set.Ici (-t)) := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage hemb).mpr hF_int
    exact hcomp.congr_fun (fun σ _ ↦ hF_eq σ) measurableSet_Ici
  have hGS_t : linearGS A C φ ω (φ t m) = ∫ σ in Set.Ici (-t), H σ := by
    rw [linearGS_def, ← hmp.setIntegral_preimage_emb hemb _ (Set.Ici 0), hpre]
    exact setIntegral_congr_fun measurableSet_Ici fun σ _ ↦ hF_eq σ
  have hL_GS : (NormedSpace.exp ((-t) • A)).toEuclideanLin (linearGS A C φ ω m) =
      ∫ σ in Set.Ici 0, H σ := by
    have hcomm := L.integral_comp_comm (integrableOn_linearGS hA C φ hω_cont hω_bdd m)
    rw [← Matrix.toEuclideanCLM_apply (NormedSpace.exp ((-t) • A))]
    change L (linearGS A C φ ω m) = ∫ σ in Set.Ici 0, H σ
    rw [linearGS_def, ← hcomm]
    refine setIntegral_congr_fun measurableSet_Ici fun σ _ ↦ ?_
    simp only [H, L, map_smul, Matrix.toEuclideanCLM_apply, toEuclideanLin_mul_apply]
  have hdiff : linearGS A C φ ω (φ t m) -
      (NormedSpace.exp ((-t) • A)).toEuclideanLin (linearGS A C φ ω m) =
      ∫ u in (0 : ℝ)..t,
        (NormedSpace.exp ((u - t) • A)).toEuclideanLin ((ω (φ u m)) • C) := by
    rw [hGS_t, hL_GS, intervalIntegral.integral_Ici_sub_Ici' hInt_neg hInt0]
    have hneg : ∫ σ in (-t)..(0 : ℝ), H σ = ∫ u in (0 : ℝ)..t, H (-u) := by
      have h1 := intervalIntegral.integral_comp_neg H (a := (0 : ℝ)) (b := t)
      simpa only [neg_zero] using h1.symm
    rw [hneg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [H, neg_neg, map_smul]
    rw [← exp_add_smul_eq, show -t + u = u - t by ring]
  calc linearGS A C φ ω (φ t m) +
        (NormedSpace.exp ((-t) • A)).toEuclideanLin (x₀ - linearGS A C φ ω m)
    _ = (NormedSpace.exp ((-t) • A)).toEuclideanLin x₀ +
          (linearGS A C φ ω (φ t m) -
            (NormedSpace.exp ((-t) • A)).toEuclideanLin (linearGS A C φ ω m)) := by
        rw [map_sub]; abel
    _ = (NormedSpace.exp ((-t) • A)).toEuclideanLin x₀ +
          ∫ u in (0 : ℝ)..t,
            (NormedSpace.exp ((u - t) • A)).toEuclideanLin ((ω (φ u m)) • C) := by
        rw [hdiff]

/-- The Duhamel variation-of-constants curve solves
`x'(t) = linearReservoirMap A C (x t) (ω (φ t m))` with initial state `x 0 = x₀`
for any matrix `A` and continuous `ω`. -/
theorem hasDerivAt_linearDuhamel {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω : M → ℝ} (hω_cont : Continuous ω) (m : M)
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    let x : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦
      (NormedSpace.exp ((-t) • A)).toEuclideanLin x₀ +
        ∫ u in (0 : ℝ)..t,
          (NormedSpace.exp ((u - t) • A)).toEuclideanLin ((ω (φ u m)) • C)
    x 0 = x₀ ∧
      ∀ t : ℝ, HasDerivAt x (linearReservoirMap A C (x t) (ω (φ t m))) t := by
  intro x
  let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
  let g : ℝ → EuclideanSpace ℝ (Fin N) := fun u ↦
    (NormedSpace.exp (u • A)).toEuclideanLin ((ω (φ u m)) • C)
  have hg_cont : Continuous g := by
    have h1 : Continuous fun u : ℝ ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (u • A)) := by
      have h1' :=
        (Matrix.continuous_toEuclideanCLM.comp (continuous_exp_neg_smul A)).comp continuous_neg
      refine h1'.congr fun u ↦ ?_
      simp only [Function.comp_apply, neg_neg]
    have h2 : Continuous fun u : ℝ ↦ (ω (φ u m)) • C :=
      (hω_cont.comp (φ.continuous continuous_id continuous_const)).smul continuous_const
    exact h1.clm_apply h2
  let J : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ ∫ u in (0 : ℝ)..t, g u
  have hJ_deriv : ∀ t : ℝ, HasDerivAt J (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have hx_eq : ∀ t : ℝ,
      x t = Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((-t) • A)) (x₀ + J t) :=
    fun t ↦ by
      let L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
        Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((-t) • A))
      have hcomm :=
        (L.intervalIntegral_comp_comm (hg_cont.intervalIntegrable (μ := volume) 0 t)).symm
      have hint : ∫ u in (0 : ℝ)..t, L (g u) =
          ∫ u in (0 : ℝ)..t,
            (NormedSpace.exp ((u - t) • A)).toEuclideanLin ((ω (φ u m)) • C) := by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        simp only [L, g, Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply,
          ← exp_add_smul_eq, show -t + u = u - t by ring]
      dsimp only [x, J]
      rw [map_add, Matrix.toEuclideanCLM_apply, ← hint, hcomm]
  refine ⟨by simp [x], fun t ↦ ?_⟩
  have hfun : x = fun s ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((-s) • A)) (x₀ + J s) :=
    funext hx_eq
  have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
  have hexp := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A (-t)).scomp t hneg
  have hCLM := (toEuclideanCLMHom N).hasFDerivAt.comp_hasDerivAt t hexp
  have hd := hCLM.clm_apply ((hJ_deriv t).const_add x₀)
  dsimp only [Function.comp_def] at hd
  have hfirst : ((toEuclideanCLMHom N) ((-1 : ℝ) • (A * NormedSpace.exp ((-t) • A))))
      (x₀ + J t) = -(A.toEuclideanLin (x t)) := by
    rw [hx_eq t]
    simp only [toEuclideanCLMHom, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, neg_one_smul, map_neg, neg_apply, Matrix.toEuclideanCLM_apply,
      toEuclideanLin_mul_apply]
  have hsecond : ((toEuclideanCLMHom N) (NormedSpace.exp ((-t) • A))) (g t) =
      (ω (φ t m)) • C := by
    simp only [g, toEuclideanCLMHom, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply,
      ← exp_add_smul_eq, neg_add_cancel, zero_smul, NormedSpace.exp_zero,
      Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hfirst, hsecond] at hd
  rw [linearReservoirMap_apply, hfun]
  simpa only [toEuclideanCLMHom, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, hx_eq t] using hd

/-- Identification of `reservoirSol (linearReservoirMap A C)` with the Duhamel formula. -/
theorem linearReservoirSol_eq_duhamel {M : Type*} [TopologicalSpace M] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω : M → ℝ} (hω_cont : Continuous ω) (m : M)
    (x₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    reservoirSol (linearReservoirMap A C) (fun s ↦ ω (φ s m)) x₀ t =
      (NormedSpace.exp ((-t) • A)).toEuclideanLin x₀ +
        ∫ u in (0 : ℝ)..t,
          (NormedSpace.exp ((u - t) • A)).toEuclideanLin ((ω (φ u m)) • C) := by
  obtain ⟨hx0, hx_deriv⟩ := hasDerivAt_linearDuhamel A C φ hω_cont m x₀
  exact (eq_reservoirSol_flow_of_hasDerivAt (continuous_linearReservoirMap A C)
    (fun z x y ↦ norm_linearReservoirMap_sub_le A C z x y) φ hω_cont m hx0 hx_deriv t).symm

/-- **Proposition 4.1 (ODE verification)**: the explicit formula
`t ↦ linearGS A C φ ω (φ t m) + e^{-t A}(x₀ - linearGS A C φ ω m)` satisfies `x(0) = x₀` and
`x'(t) = linearReservoirMap A C (x t) (ω (φ t m))` for all `t : ℝ`. -/
theorem hasDerivAt_linearReservoirSol {M : Type*} [TopologicalSpace M] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω : M → ℝ} (hω_cont : Continuous ω)
    (hω_bdd : ∃ B : ℝ, ∀ m : M, |ω m| ≤ B) (m : M) (x₀ : EuclideanSpace ℝ (Fin N)) :
    let x : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦
      linearGS A C φ ω (φ t m) +
        (NormedSpace.exp ((-t) • A)).toEuclideanLin (x₀ - linearGS A C φ ω m)
    x 0 = x₀ ∧
      ∀ t : ℝ, HasDerivAt x (linearReservoirMap A C (x t) (ω (φ t m))) t := by
  intro x
  have hcongr : x = fun t ↦
      (NormedSpace.exp ((-t) • A)).toEuclideanLin x₀ +
        ∫ u in (0 : ℝ)..t,
          (NormedSpace.exp ((u - t) • A)).toEuclideanLin ((ω (φ u m)) • C) :=
    funext fun t ↦ linearGS_duhamel hA C φ hω_cont hω_bdd m x₀ t
  rw [hcongr]
  exact hasDerivAt_linearDuhamel A C φ hω_cont m x₀

/-- **Proposition 4.1 (closed-form unique solution)**:
`reservoirSol (linearReservoirMap A C) (fun s ↦ ω (φ s m)) x₀ t =
  linearGS A C φ ω (φ t m) +
    (NormedSpace.exp ((-t) • A)).toEuclideanLin (x₀ - linearGS A C φ ω m)`. -/
theorem linearReservoirSol_eq_linearGS {M : Type*} [TopologicalSpace M] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω : M → ℝ} (hω_cont : Continuous ω)
    (hω_bdd : ∃ B : ℝ, ∀ m : M, |ω m| ≤ B) (m : M) (x₀ : EuclideanSpace ℝ (Fin N))
    (t : ℝ) :
    reservoirSol (linearReservoirMap A C) (fun s ↦ ω (φ s m)) x₀ t =
      linearGS A C φ ω (φ t m) +
        (NormedSpace.exp ((-t) • A)).toEuclideanLin (x₀ - linearGS A C φ ω m) := by
  rw [linearReservoirSol_eq_duhamel A C φ hω_cont m x₀ t,
    ← linearGS_duhamel hA C φ hω_cont hω_bdd m x₀ t]

/-- **Proposition 4.1 (ambient uniform `V`-GS)**: for any bounded set `V`, `linearGS A C φ ω`
is a uniform ambient `V`-generalised synchronisation for `linearReservoirMap A C`. -/
theorem isUniformVGSAmbient_linearGS {M : Type*} [TopologicalSpace M] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω : M → ℝ} (hω_cont : Continuous ω)
    (hω_bdd : ∃ B : ℝ, ∀ m : M, |ω m| ≤ B) {V : Set (EuclideanSpace ℝ (Fin N))}
    (hV_bdd : Bornology.IsBounded V) :
    IsUniformVGSAmbient (linearReservoirMap A C) φ ω V (linearGS A C φ ω) := by
  rw [isUniformVGSAmbient_def]
  refine ⟨continuous_linearGS hA C φ hω_cont hω_bdd, ?_⟩
  by_cases hN : N = 0
  · subst hN
    refine ⟨fun t ↦ Real.exp (-t), fun _ _ ↦ Real.exp_pos _, ?_, fun r _ m t _ ↦ ?_⟩
    · exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    · rw [Subsingleton.elim (linearGS A C φ ω (φ t m))
        (reservoirSol (linearReservoirMap A C) (fun s ↦ ω (φ s m)) r t), sub_self, norm_zero]
      exact (Real.exp_pos _).le
  have : NeZero N := ⟨hN⟩
  have ⟨B, hB⟩ := hω_bdd
  obtain ⟨R, hR⟩ := hV_bdd.subset_closedBall 0
  let B' : ℝ := max B 0
  have hB' : ∀ m : M, |ω m| ≤ B' := fun m ↦ (hB m).trans (le_max_left B 0)
  let R' : ℝ := max R 0
  let M₀ : ℝ := B' * ‖C‖ / hA.isHermitian.minEigenvalue + R' + 1
  have hM₀ : 0 < M₀ := by
    have h1 : 0 ≤ B' * ‖C‖ / hA.isHermitian.minEigenvalue :=
      div_nonneg (mul_nonneg (le_max_right B 0) (norm_nonneg C)) hA.minEigenvalue_pos.le
    linarith [le_max_right R 0]
  refine ⟨fun t ↦ M₀ * Real.exp (-t * hA.isHermitian.minEigenvalue),
    fun t _ ↦ mul_pos hM₀ (Real.exp_pos _), ?_, fun r hr m t ht ↦ ?_⟩
  · have h_eq : (fun t : ℝ ↦ Real.exp (-t * hA.isHermitian.minEigenvalue)) =
        fun t ↦ Real.exp (-hA.isHermitian.minEigenvalue * t) := funext fun t ↦ by ring_nf
    have hmul : Tendsto (fun t : ℝ ↦ -hA.isHermitian.minEigenvalue * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hA.minEigenvalue_pos)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t * hA.isHermitian.minEigenvalue))
        atTop (𝓝 0) := by
      rw [h_eq]; exact Real.tendsto_exp_atBot.comp hmul
    simpa only [mul_zero] using hexp.const_mul M₀
  · rw [linearReservoirSol_eq_linearGS hA C φ hω_cont hω_bdd m r t,
      sub_add_cancel_left, norm_neg]
    have hr_norm : ‖r‖ ≤ R' := by
      have hmem := hR hr
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left R 0)
    have hgs_norm : ‖linearGS A C φ ω m‖ ≤ B' * ‖C‖ / hA.isHermitian.minEigenvalue :=
      norm_linearGS_le hA C φ hω_cont hB' m
    have hdiff_le : ‖r - linearGS A C φ ω m‖ ≤ M₀ := by
      calc ‖r - linearGS A C φ ω m‖
        _ ≤ ‖r‖ + ‖linearGS A C φ ω m‖ := norm_sub_le _ _
        _ ≤ R' + B' * ‖C‖ / hA.isHermitian.minEigenvalue := add_le_add hr_norm hgs_norm
        _ ≤ M₀ := by dsimp [M₀]; linarith
    calc ‖(NormedSpace.exp ((-t) • A)).toEuclideanLin (r - linearGS A C φ ω m)‖
      _ ≤ Real.exp (-t * hA.isHermitian.minEigenvalue) * ‖r - linearGS A C φ ω m‖ :=
          norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian ht _
      _ ≤ Real.exp (-t * hA.isHermitian.minEigenvalue) * M₀ :=
          mul_le_mul_of_nonneg_left hdiff_le (Real.exp_pos _).le
      _ = M₀ * Real.exp (-t * hA.isHermitian.minEigenvalue) := mul_comm _ _

/-- **Proposition 4.1 (uniform `V`-GS on a closed ball)**: for `R ≥ B * ‖C‖ / λ_min(A)`,
`linearGS A C φ ω` maps into `Metric.closedBall 0 R` and is a uniform `V`-GS on it. -/
theorem isUniformVGS_linearGS_closedBall {M : Type*} [TopologicalSpace M] {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω : M → ℝ} (hω_cont : Continuous ω)
    {B : ℝ} (hB : ∀ m : M, |ω m| ≤ B) {R : ℝ}
    (hR : B * ‖C‖ / hA.isHermitian.minEigenvalue ≤ R) :
    IsUniformVGS (linearReservoirMap A C) φ ω (Metric.closedBall 0 R) (linearGS A C φ ω) := by
  have hV := isUniformVGSAmbient_linearGS hA C φ hω_cont ⟨B, hB⟩
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin N))) (r := R))
  rw [isUniformVGSAmbient_def] at hV
  rw [isUniformVGS_def]
  refine ⟨hV.1, fun m ↦ ?_, hV.2⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_linearGS_le hA C φ hω_cont hB m).trans hR

/-- **Proposition 4.1 (global pointwise `V`-GS)**: `linearGS A C φ ω` attracts every initial
state `x₀ ∈ EuclideanSpace ℝ (Fin N)` as `t → ∞`. -/
theorem isVGS_linearGS {M : Type*} [TopologicalSpace M] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω : M → ℝ} (hω_cont : Continuous ω)
    (hω_bdd : ∃ B : ℝ, ∀ m : M, |ω m| ≤ B) :
    IsVGS (linearReservoirMap A C) φ ω Set.univ (linearGS A C φ ω) := by
  rw [isVGS_def]
  intro r _ m
  have h := (isUniformVGSAmbient_linearGS hA C φ hω_cont hω_bdd
    (Bornology.isBounded_singleton (x := r))).isVGS
  rw [isVGS_def] at h
  exact h r (Set.mem_singleton r) m

/-- Lie-derivative identity for `linearGS`:
`lieDeriv φ (linearGS A C φ ω) m = linearReservoirMap A C (linearGS A C φ ω m) (ω m)`. -/
theorem lieDeriv_linearGS {M : Type*} [TopologicalSpace M] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) {ω : M → ℝ} (hω_cont : Continuous ω)
    (hω_bdd : ∃ B : ℝ, ∀ m : M, |ω m| ≤ B) (m : M) :
    HasDerivAt (fun t ↦ linearGS A C φ ω (φ t m))
        (linearReservoirMap A C (linearGS A C φ ω m) (ω m)) 0 ∧
      lieDeriv φ (linearGS A C φ ω) m =
        linearReservoirMap A C (linearGS A C φ ω m) (ω m) :=
  hasDerivAt_of_isUniformVGSAmbient (continuous_linearReservoirMap A C)
    (fun z x y ↦ norm_linearReservoirMap_sub_le A C z x y) hω_cont
    ⟨0, Set.mem_singleton 0⟩
    (isUniformVGSAmbient_linearGS hA C φ hω_cont hω_bdd Bornology.isBounded_singleton) m

/-- Fixed-point evaluation (`L612`): if `∀ τ, φ τ m = m`, then
`linearGS A C φ ω m = (ω m) • (A⁻¹.toEuclideanLin C)`. -/
theorem linearGS_fixedPoint_eq {M : Type*} [TopologicalSpace M] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (ω : M → ℝ) {m : M} (hfix : ∀ τ : ℝ, φ τ m = m) :
    linearGS A C φ ω m = (ω m) • (A⁻¹.toEuclideanLin C) := by
  by_cases hN : N = 0
  · subst hN; exact Subsingleton.elim _ _
  have : NeZero N := ⟨hN⟩
  have hcongr : (fun τ : ℝ ↦
      (ω (φ (-τ) m)) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C) =
      fun τ : ℝ ↦ (ω m) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C := by
    ext τ i; rw [hfix (-τ)]
  rw [linearGS_def, hcongr, integral_smul]
  congr 1
  let : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℝ) := .restrictScalars ℚ ℝ _
  let F : ℝ → EuclideanSpace ℝ (Fin N) := fun τ ↦
    (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹))
      ((toEuclideanCLMHom N) (NormedSpace.exp ((-τ) • A)) C)
  have hF_deriv : ∀ τ : ℝ,
      HasDerivAt F ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C) τ := fun τ ↦ by
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) τ := (hasDerivAt_id τ).neg
    have hexp := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A (-τ)).scomp τ hneg
    have hCLM := (toEuclideanCLMHom N).hasFDerivAt.comp_hasDerivAt τ hexp
    have hL := hCLM.clm_apply (hasDerivAt_const τ C)
    have hneg_inv := (-(Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹)).hasFDerivAt.comp_hasDerivAt τ hL
    dsimp only [Function.comp_def] at hneg_inv
    have heq : ((-(Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹))
        (((toEuclideanCLMHom N) ((-1 : ℝ) • (A * NormedSpace.exp ((-τ) • A)))) C +
          ((toEuclideanCLMHom N) (NormedSpace.exp ((-τ) • A))) 0)) =
        (NormedSpace.exp ((-τ) • A)).toEuclideanLin C := by
      simp only [toEuclideanCLMHom, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, neg_one_smul, map_zero, add_zero, neg_apply, Matrix.toEuclideanCLM_apply,
        map_neg, neg_neg, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul A hA.det_pos.ne'.isUnit, Matrix.one_mul]
    rw [heq] at hneg_inv
    simpa only [F] using hneg_inv
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun τ : ℝ ↦ (NormedSpace.exp ((-τ) • A)).toEuclideanLin C)
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have h_eq : (fun τ : ℝ ↦ Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖) =
          fun τ ↦ Real.exp (-hA.isHermitian.minEigenvalue * τ) * ‖C‖ :=
        funext fun τ ↦ by ring_nf
      have hmul : Tendsto (fun τ : ℝ ↦ -hA.isHermitian.minEigenvalue * τ) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hA.minEigenvalue_pos)
      have h0 : Tendsto (fun τ : ℝ ↦ Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖)
          atTop (𝓝 0) := by
        rw [h_eq]
        simpa only [Function.comp_def, zero_mul] using
          (Real.tendsto_exp_atBot.comp hmul).mul_const ‖C‖
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop 0).mono fun τ hτ ↦
          norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian hτ C)
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin N) ↦
        -(A⁻¹.toEuclideanLin v)) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹).continuous.neg
    have hlim := (hcont.continuousAt (x := 0)).tendsto.comp hexp
    have hF_eq : F = fun τ ↦
        -(A⁻¹.toEuclideanLin ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C)) :=
      funext fun _ ↦ by
        simp only [F, toEuclideanCLMHom, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk, neg_apply, Matrix.toEuclideanCLM_apply]
    rw [hF_eq]
    simpa only [Function.comp_def, map_zero, neg_zero] using hlim
  have hint_exp : IntegrableOn (fun τ : ℝ ↦ (NormedSpace.exp ((-τ) • A)).toEuclideanLin C)
      (Set.Ioi 0) := by
    have h1 := (continuous_exp_neg_smul_toEuclideanLin A C).aestronglyMeasurable
      (μ := volume.restrict (Set.Ioi 0))
    refine (integrableOn_exp_neg_minEigenvalue_Ici hA |>.mono_set Set.Ioi_subset_Ici_self
      |>.const_mul ‖C‖).mono' h1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hle := norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian hτ.le C
    simpa only [mul_comm] using hle
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun τ _ ↦ hF_deriv τ) hint_exp hF_tend]
  simp [F, toEuclideanCLMHom, Matrix.toEuclideanCLM_apply]

end Prop41

/-! ### 3. Proposition 4.2: C¹ Regularity and Derivative Formula for `linearGS` -/

section Prop42

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma aestronglyMeasurable_fderiv_of_continuous {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F] [MeasurableSpace F]
    [BorelSpace F] {G : E → ℝ → F} (hG_cont : ∀ y : E, Continuous (G y)) {x : E}
    (hG_diff : ∀ τ : ℝ, DifferentiableAt ℝ (fun y ↦ G y τ) x)
    (μ : Measure ℝ) :
    AEStronglyMeasurable (fun τ : ℝ ↦ fderiv ℝ (fun y ↦ G y τ) x) μ := by
  have h_pt : ∀ v : E, Measurable (fun τ : ℝ ↦ fderiv ℝ (fun y ↦ G y τ) x v) := fun v ↦ by
    have h_tend : ∀ τ : ℝ, Tendsto
        (fun n : ℕ ↦ ((n : ℝ) + 1) • (G (x + ((n : ℝ) + 1)⁻¹ • v) τ - G x τ))
        atTop (𝓝 (fderiv ℝ (fun y ↦ G y τ) x v)) := fun τ ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ G (x + t • v) τ)
          (fderiv ℝ (fun y ↦ G y τ) x v) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
          simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
        have hG' :
            HasFDerivAt (fun y ↦ G y τ) (fderiv ℝ (fun y ↦ G y τ) x) (x + (0 : ℝ) • v) := by
          simpa only [zero_smul, add_zero] using (hG_diff τ).hasFDerivAt
        exact hG'.comp_hasDerivAt 0 h1
      have hsl := (hasDerivAt_iff_tendsto_slope).mp hline
      have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
      refine (hsl.comp hseq).congr fun n ↦ ?_
      simp only [Function.comp_apply, slope_def_module, sub_zero, inv_inv, zero_smul, add_zero]
    refine measurable_of_tendsto_metrizable (fun n ↦ ?_) (tendsto_pi_nhds.mpr h_tend)
    exact (continuous_const.smul ((hG_cont _).sub (hG_cont _))).measurable
  let b := Module.finBasis ℝ E
  let Φ : (Fin (Module.finrank ℝ E) → F) → (E →L[ℝ] F) := fun u ↦
    ∑ i : Fin (Module.finrank ℝ E),
      ((b.coord i).toContinuousLinearMap).smulRight (u i)
  have hΦ_cont : Continuous Φ := by fun_prop
  have heq : (fun τ : ℝ ↦ fderiv ℝ (fun y ↦ G y τ) x) =
      fun τ ↦ Φ (fun i ↦ fderiv ℝ (fun y ↦ G y τ) x (b i)) := by
    ext τ v
    simp only [Φ, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply]
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul]
  rw [heq]
  exact hΦ_cont.comp_aestronglyMeasurable
    (measurable_pi_iff.mpr fun i ↦ h_pt (b i)).aestronglyMeasurable

omit [IsManifold I 1 M] [BoundarylessManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma aestronglyMeasurable_tangentCLM_of_eq {N : ℕ}
    {m₀ : M} {μ : Measure ℝ}
    {L_T : ℝ → (TangentSpace I m₀ →L[ℝ] EuclideanSpace ℝ (Fin N))}
    {L_E : ℝ → (E →L[ℝ] EuclideanSpace ℝ (Fin N))}
    (hL_meas : AEStronglyMeasurable L_E μ)
    (heq : ∀ τ : ℝ, ∀ v : E, L_T τ v = L_E τ v) :
    AEStronglyMeasurable L_T μ := by
  let b := Module.finBasis ℝ E
  let bT : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I m₀) := b
  let Φ : (Fin (Module.finrank ℝ E) → EuclideanSpace ℝ (Fin N)) →
      (TangentSpace I m₀ →L[ℝ] EuclideanSpace ℝ (Fin N)) := fun u ↦
    ∑ i : Fin (Module.finrank ℝ E),
      ((bT.coord i).toContinuousLinearMap).smulRight (u i)
  have hΦ_cont : Continuous Φ := by fun_prop
  have hL_eq : L_T = fun τ ↦ Φ (fun i ↦ L_E τ (b i)) := by
    ext1 τ
    ext1 v
    have hv : v = ∑ i : Fin (Module.finrank ℝ E), (bT.repr v i) • bT i := (bT.sum_repr v).symm
    conv_lhs => rw [hv, map_sum]
    simp only [Φ, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg (fun w ↦ bT.repr v i • w) (heq τ (b i))
  have hcomp : AEStronglyMeasurable (fun τ ↦ fun i ↦ L_E τ (b i)) μ := by
    let evalB : (E →L[ℝ] EuclideanSpace ℝ (Fin N)) →
        (Fin (Module.finrank ℝ E) → EuclideanSpace ℝ (Fin N)) := fun f i ↦ f (b i)
    have hevalB : Continuous evalB := continuous_pi fun i ↦
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) (b i)).continuous
    exact hevalB.comp_aestronglyMeasurable hL_meas
  rw [hL_eq]
  exact hΦ_cont.comp_aestronglyMeasurable hcomp

private lemma exp_decay_integrable {c lamMin : ℝ} (hc : c < 1) (hlam : 0 < lamMin) (Aconst : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ Aconst * Real.exp (-τ * ((1 - c) * lamMin))) (Set.Ici 0) :=
  (integrableOn_exp_neg_mul_Ici' (mul_pos (sub_pos.mpr hc) hlam)).const_mul Aconst

private lemma linearGS_chart_fderiv_and_contDiffAt {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {ω : M → ℝ} (hω : ContMDiff I 𝓘(ℝ) 1 ω)
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    {B₀ B₁ : ℝ} (hB₀ : ∀ m : M, |ω m| ≤ B₀) (hB₁ : ∀ m : M, ‖mvfderiv I ω m‖ ≤ B₁)
    (m₀ : M) :
    let x₀ : E := extChartAt I m₀ m₀
    let G : E → ℝ → EuclideanSpace ℝ (Fin N) := fun y τ ↦
      (ω (φ (-τ) ((extChartAt I m₀).symm y))) • (NormedSpace.exp ((-τ) • A)).toEuclideanLin C
    AEStronglyMeasurable (fun τ : ℝ ↦ fderiv ℝ (fun y ↦ G y τ) x₀)
        (volume.restrict (Set.Ici 0)) ∧
      IntegrableOn (fun τ : ℝ ↦ fderiv ℝ (fun y ↦ G y τ) x₀) (Set.Ici 0) ∧
      (∀ τ : ℝ, ∀ v : E,
        fderiv ℝ (fun y ↦ G y τ) x₀ v =
          (((mvfderiv I ω (φ (-τ) m₀)).comp (mfderiv I I (φ (-τ)) m₀)).smulRight
            ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C)) v) ∧
      HasFDerivAt (fun y ↦ linearGS A C φ ω ((extChartAt I m₀).symm y))
        (∫ τ in Set.Ici (0 : ℝ), fderiv ℝ (fun y ↦ G y τ) x₀) x₀ ∧
      ContDiffAt ℝ 1 (fun y ↦ linearGS A C φ ω ((extChartAt I m₀).symm y)) x₀ := by
  intro x₀ G
  have hint_pos : I.IsInteriorPoint m₀ := BoundarylessManifold.isInteriorPoint
  have hx₀_int : x₀ ∈ interior (extChartAt I m₀).target :=
    ModelWithCorners.isInteriorPoint_iff.mp hint_pos
  obtain ⟨M₀, hM₀_pos, hM₀_ev⟩ :=
    eventually_norm_symmL_trivializationAt_lt E (fun x : M ↦ TangentSpace I x) m₀
  have hm_nhds : ∀ᶠ m in 𝓝 m₀, m ∈ (chartAt H m₀).source ∧
      ‖(trivializationAt E (fun x : M ↦ TangentSpace I x) m₀).symmL ℝ m‖ < M₀ :=
    Eventually.and (chart_source_mem_nhds H m₀) hM₀_ev
  have hy_nhds : ∀ᶠ y in 𝓝 x₀, (extChartAt I m₀).symm y ∈ (chartAt H m₀).source ∧
      ‖(trivializationAt E (fun x : M ↦ TangentSpace I x) m₀).symmL ℝ
        ((extChartAt I m₀).symm y)‖ < M₀ :=
    (continuousAt_extChartAt_symm (I := I) m₀).tendsto.eventually
      (by simpa only [x₀, extChartAt_to_inv] using hm_nhds)
  have hu_mem : (interior (extChartAt I m₀).target ∩
      {y | (extChartAt I m₀).symm y ∈ (chartAt H m₀).source ∧
        ‖(trivializationAt E (fun x : M ↦ TangentSpace I x) m₀).symmL ℝ
          ((extChartAt I m₀).symm y)‖ < M₀}) ∈ 𝓝 x₀ :=
    inter_mem (isOpen_interior.mem_nhds hx₀_int) hy_nhds
  obtain ⟨u, hu_sub, hu_open, hx₀_u⟩ := mem_nhds_iff.mp hu_mem
  have hu_target : u ⊆ (extChartAt I m₀).target := fun y hy ↦ interior_subset (hu_sub hy).1
  have hu_range : ∀ y ∈ u, Set.range I ∈ 𝓝 y := fun y hy ↦ by
    rw [mem_nhds_iff]
    exact ⟨u, hu_target.trans (extChartAt_target_subset_range m₀), hu_open, hy⟩
  have h_symm_c1 : ∀ y ∈ u, ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I m₀).symm y := fun y hy ↦
    (contMDiffOn_extChartAt_symm m₀).contMDiffAt
      (mem_of_superset (hu_open.mem_nhds hy) hu_target)
  have h_scalar_c1 : ∀ y ∈ u, ∀ τ : ℝ,
      ContDiffAt ℝ 1 (fun z ↦ ω (φ (-τ) ((extChartAt I m₀).symm z))) y := fun y hy τ ↦ by
    have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1
        (ω ∘ φ (-τ) ∘ (extChartAt I m₀).symm) y :=
      (hω.contMDiffAt.comp _ (hφ (-τ)).contMDiffAt).comp y (h_symm_c1 y hy)
    exact contMDiffAt_iff_contDiffAt.mp hcomp
  have hG_diff : ∀ y ∈ u, ∀ τ : ℝ, DifferentiableAt ℝ (fun z ↦ G z τ) y := fun y hy τ ↦
    ((h_scalar_c1 y hy τ).differentiableAt one_ne_zero).smul_const _
  have hG_cont : ∀ y : E, Continuous (G y) := fun y ↦
    (hω.continuous.comp (φ.continuous continuous_neg continuous_const)).smul
      (continuous_exp_neg_smul_toEuclideanLin A C)
  have hG_meas : ∀ y ∈ u, AEStronglyMeasurable (fun τ : ℝ ↦ fderiv ℝ (fun z ↦ G z τ) y)
      (volume.restrict (Set.Ici 0)) := fun y hy ↦
    aestronglyMeasurable_fderiv_of_continuous hG_cont (fun τ ↦ hG_diff y hy τ) _
  let B₀' : ℝ := max B₀ 0
  have hB₀' : ∀ m : M, |ω m| ≤ B₀' := fun m ↦ (hB₀ m).trans (le_max_left B₀ 0)
  let B₁' : ℝ := max B₁ 0
  have hB₁' : ∀ m : M, ‖mvfderiv I ω m‖ ≤ B₁' := fun m ↦ (hB₁ m).trans (le_max_left B₁ 0)
  have hB₁'0 : 0 ≤ B₁' := le_max_right B₁ 0
  let Mbound : ℝ := M₀ * B₁' * K * ‖C‖
  let b : ℝ → ℝ := fun τ ↦ Mbound * Real.exp (-τ * ((1 - c) * hA.isHermitian.minEigenvalue))
  have hb_int : IntegrableOn b (Set.Ici 0) :=
    exp_decay_integrable hc.2 hA.minEigenvalue_pos Mbound
  have h_bound : ∀ y ∈ u, ∀ τ ∈ Set.Ici (0 : ℝ),
      ‖fderiv ℝ (fun z ↦ G z τ) y‖ ≤ b τ := fun y hy τ hτ ↦ by
    have hfd : fderiv ℝ (fun z ↦ G z τ) y =
        (fderiv ℝ (fun z ↦ ω (φ (-τ) ((extChartAt I m₀).symm z))) y).smulRight
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C) :=
      fderiv_smul_const ((h_scalar_c1 y hy τ).differentiableAt one_ne_zero) _
    rw [hfd, ContinuousLinearMap.norm_smulRight_apply]
    have h_symm_eq : mfderiv[Set.range I] (extChartAt I m₀).symm y =
        mfderiv 𝓘(ℝ, E) I (extChartAt I m₀).symm y := by
      refine mfderivWithin_eq_mfderiv ?_ ((h_symm_c1 y hy).mdifferentiableAt one_ne_zero)
      rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact (hu_open.uniqueDiffWithinAt hy).mono_nhds (by
        rw [nhdsWithin_eq_nhds.mpr (hu_open.mem_nhds hy), nhdsWithin_eq_nhds.mpr (hu_range y hy)])
    let m : M := (extChartAt I m₀).symm y
    have hm_src : m ∈ (chartAt H m₀).source := (hu_sub hy).2.1
    have h_symm_norm :
        ‖(trivializationAt E (fun x : M ↦ TangentSpace I x) m₀).symmL ℝ m‖ ≤ M₀ :=
      (hu_sub hy).2.2.le
    have h_ext_m : extChartAt I m₀ m = y := (extChartAt I m₀).right_inv (hu_target hy)
    have h_symm_apply : ∀ v : E,
        mfderiv 𝓘(ℝ, E) I (extChartAt I m₀).symm y (v : TangentSpace 𝓘(ℝ, E) y) =
          (trivializationAt E (fun x : M ↦ TangentSpace I x) m₀).symmL ℝ m v := fun v ↦ by
      have htriv : (trivializationAt E (fun x : M ↦ TangentSpace I x) m₀).symmL ℝ m =
          mfderiv[Set.range I] (extChartAt I m₀).symm (extChartAt I m₀ m) :=
        TangentBundle.symmL_trivializationAt hm_src
      have hL := congrArg (fun (L : E →L[ℝ] TangentSpace I m) ↦ L v) htriv
      have hcongr : ∀ {a b : E}, a = b →
          mfderiv[Set.range I] (extChartAt I m₀).symm a v =
            mfderiv[Set.range I] (extChartAt I m₀).symm b v := by
        rintro a _ rfl; rfl
      rw [← h_symm_eq, ← hcongr h_ext_m]
      exact hL.symm
    have h_scalar_eq : ∀ v : E,
        fderiv ℝ (fun z ↦ ω (φ (-τ) ((extChartAt I m₀).symm z))) y v =
          mvfderiv I ω (φ (-τ) m) (mfderiv I I (φ (-τ)) m
            (mfderiv 𝓘(ℝ, E) I (extChartAt I m₀).symm y (v : TangentSpace 𝓘(ℝ, E) y))) :=
      fun v ↦ by
        let vT : TangentSpace 𝓘(ℝ, E) y := v
        rw [← TauCeti.mvfderiv_eq_fderiv_apply (𝕜 := ℝ)
          (fun z ↦ ω (φ (-τ) ((extChartAt I m₀).symm z))) y vT]
        rw [mvfderiv_apply_eq_mfderiv_apply]
        have hcomp1 : MDifferentiableAt I 𝓘(ℝ) (ω ∘ φ (-τ)) m :=
          (hω.mdifferentiableAt one_ne_zero).comp m ((hφ (-τ)).mdifferentiableAt one_ne_zero)
        have hcomp2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) ((ω ∘ φ (-τ)) ∘ (extChartAt I m₀).symm) y =
            (mfderiv I 𝓘(ℝ) (ω ∘ φ (-τ)) m).comp
              (mfderiv 𝓘(ℝ, E) I (extChartAt I m₀).symm y) :=
          mfderiv_comp y hcomp1 ((h_symm_c1 y hy).mdifferentiableAt one_ne_zero)
        have hcomp3 : mfderiv I 𝓘(ℝ) (ω ∘ φ (-τ)) m =
            (mfderiv I 𝓘(ℝ) ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m) :=
          mfderiv_comp m (hω.mdifferentiableAt one_ne_zero)
            ((hφ (-τ)).mdifferentiableAt one_ne_zero)
        change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) ((ω ∘ φ (-τ)) ∘ (extChartAt I m₀).symm) y vT = _
        rw [hcomp2, ContinuousLinearMap.comp_apply, hcomp3, ContinuousLinearMap.comp_apply,
          ← mvfderiv_apply_eq_mfderiv_apply]
    have h_scalar_norm :
        ‖fderiv ℝ (fun z ↦ ω (φ (-τ) ((extChartAt I m₀).symm z))) y‖ ≤
          M₀ * B₁' * K * Real.exp (τ * (c * hA.isHermitian.minEigenvalue)) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by
        exact mul_nonneg (mul_nonneg (mul_nonneg hM₀_pos.le hB₁'0) hK.le) (Real.exp_pos _).le)
        fun v ↦ ?_
      rw [h_scalar_eq v]
      let vT : TangentSpace 𝓘(ℝ, E) y := v
      calc ‖mvfderiv I ω (φ (-τ) m) (mfderiv I I (φ (-τ)) m
              (mfderiv 𝓘(ℝ, E) I (extChartAt I m₀).symm y vT))‖
        _ ≤ ‖mvfderiv I ω (φ (-τ) m)‖ *
              ‖mfderiv I I (φ (-τ)) m (mfderiv 𝓘(ℝ, E) I (extChartAt I m₀).symm y vT)‖ :=
            (mvfderiv I ω (φ (-τ) m)).le_opNorm _
        _ ≤ B₁' * (‖mfderiv I I (φ (-τ)) m‖ *
              ‖mfderiv 𝓘(ℝ, E) I (extChartAt I m₀).symm y vT‖) := by
            refine mul_le_mul (hB₁' _) ((mfderiv I I (φ (-τ)) m).le_opNorm _)
              (norm_nonneg _) hB₁'0
        _ ≤ B₁' * ((K * Real.exp (τ * (c * hA.isHermitian.minEigenvalue))) * (M₀ * ‖v‖)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (hφ_bound τ hτ m) ?_
              (norm_nonneg _) (mul_nonneg hK.le (Real.exp_pos _).le)) hB₁'0
            rw [show mfderiv 𝓘(ℝ, E) I (extChartAt I m₀).symm y vT =
                (trivializationAt E (fun x : M ↦ TangentSpace I x) m₀).symmL ℝ m v from
              h_symm_apply v]
            exact ((trivializationAt E (fun x : M ↦ TangentSpace I x) m₀).symmL ℝ m).le_opNorm v
              |>.trans (mul_le_mul_of_nonneg_right h_symm_norm (norm_nonneg v))
        _ = M₀ * B₁' * K * Real.exp (τ * (c * hA.isHermitian.minEigenvalue)) * ‖v‖ := by ring
    have hexp_norm := norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian hτ C
    calc ‖fderiv ℝ (fun z ↦ ω (φ (-τ) ((extChartAt I m₀).symm z))) y‖ *
          ‖(NormedSpace.exp ((-τ) • A)).toEuclideanLin C‖
      _ ≤ (M₀ * B₁' * K * Real.exp (τ * (c * hA.isHermitian.minEigenvalue))) *
            (Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖) :=
          mul_le_mul h_scalar_norm hexp_norm (norm_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg hM₀_pos.le hB₁'0) hK.le) (Real.exp_pos _).le)
      _ = Mbound * (Real.exp (τ * (c * hA.isHermitian.minEigenvalue)) *
            Real.exp (-τ * hA.isHermitian.minEigenvalue)) := by
          dsimp only [Mbound]; ring
      _ = b τ := by
          dsimp only [b]; rw [← Real.exp_add]; congr 2; ring
  have h_hasFDeriv : ∀ y ∈ u,
      HasFDerivAt (fun z ↦ linearGS A C φ ω ((extChartAt I m₀).symm z))
        (∫ τ in Set.Ici (0 : ℝ), fderiv ℝ (fun z ↦ G z τ) y) y := fun y hy ↦ by
    refine hasFDerivAt_integral_Ici_of_dominated (hu_open.mem_nhds hy)
      (Eventually.of_forall fun z ↦ (integrableOn_linearGS hA C φ hω.continuous ⟨B₀', hB₀'⟩
        ((extChartAt I m₀).symm z)).aestronglyMeasurable)
      (integrableOn_linearGS hA C φ hω.continuous ⟨B₀', hB₀'⟩ ((extChartAt I m₀).symm y))
      (hG_meas y hy) (fun z hz τ hτ ↦ h_bound z hz τ hτ) hb_int
      fun z hz τ _ ↦ (hG_diff z hz τ).hasFDerivAt
  have hx₀_eq : ∀ τ : ℝ, ∀ v : E,
      fderiv ℝ (fun y ↦ G y τ) x₀ v =
        (((mvfderiv I ω (φ (-τ) m₀)).comp (mfderiv I I (φ (-τ)) m₀)).smulRight
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C)) v := fun τ v ↦ by
    have hfd : fderiv ℝ (fun y ↦ G y τ) x₀ =
        (fderiv ℝ (fun y ↦ ω (φ (-τ) ((extChartAt I m₀).symm y))) x₀).smulRight
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C) :=
      fderiv_smul_const ((h_scalar_c1 x₀ hx₀_u τ).differentiableAt one_ne_zero) _
    rw [hfd, ContinuousLinearMap.smulRight_apply]
    let vM : TangentSpace I m₀ := v
    change (fderiv ℝ (fun y ↦ ω (φ (-τ) ((extChartAt I m₀).symm y))) x₀) v •
        (NormedSpace.exp ((-τ) • A)).toEuclideanLin C =
      (((mvfderiv I ω (φ (-τ) m₀)).comp (mfderiv I I (φ (-τ)) m₀)).smulRight
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C)) vM
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
    congr 1
    let ψ : E → ℝ := fun z ↦ ω (φ (-τ) ((extChartAt I m₀).symm z))
    have h_ev : ψ ∘ extChartAt I m₀ =ᶠ[𝓝 m₀] ω ∘ φ (-τ) := by
      filter_upwards [extChartAt_source_mem_nhds (I := I) m₀] with m hm
      simp only [ψ, Function.comp_apply, (extChartAt I m₀).left_inv hm]
    have h_mvf : mvfderiv I (ψ ∘ extChartAt I m₀) m₀ vM = mvfderiv I (ω ∘ φ (-τ)) m₀ vM := by
      rw [h_ev.mvfderiv_eq]
    have h_comp_ext : mfderiv I 𝓘(ℝ) (ψ ∘ extChartAt I m₀) m₀ vM =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ) ψ x₀ (mfderiv I 𝓘(ℝ, E) (extChartAt I m₀) m₀ vM) := by
      have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) ψ x₀ :=
        ((h_scalar_c1 x₀ hx₀_u τ).contMDiffAt).mdifferentiableAt one_ne_zero
      rw [mfderiv_comp m₀ h1 (mdifferentiableAt_extChartAt (mem_chart_source H m₀))]
      rfl
    have h_comp_flow : mvfderiv I (ω ∘ φ (-τ)) m₀ vM =
        mvfderiv I ω (φ (-τ) m₀) (mfderiv I I (φ (-τ)) m₀ vM) := by
      rw [mvfderiv_apply_eq_mfderiv_apply,
        mfderiv_comp m₀ (hω.mdifferentiableAt one_ne_zero)
          ((hφ (-τ)).mdifferentiableAt one_ne_zero),
        ContinuousLinearMap.comp_apply, ← mvfderiv_apply_eq_mfderiv_apply]
    have h_fderiv_eq : fderiv ℝ ψ x₀ v = mfderiv I 𝓘(ℝ) (ψ ∘ extChartAt I m₀) m₀ vM := by
      have h1 : mfderiv I 𝓘(ℝ, E) (extChartAt I m₀) m₀ vM = (v : TangentSpace 𝓘(ℝ, E) x₀) := by
        rw [TauCeti.mfderiv_extChartAt_eq_id m₀]; rfl
      rw [h_comp_ext, h1]
      exact (TauCeti.mvfderiv_eq_fderiv_apply ψ x₀ v).symm.trans
        (mvfderiv_apply_eq_mfderiv_apply ψ x₀ v)
    rw [h_fderiv_eq, ← mvfderiv_apply_eq_mfderiv_apply, h_mvf, h_comp_flow]
  have h_cont_fderiv : ContinuousOn
      (fun y ↦ ∫ τ in Set.Ici (0 : ℝ), fderiv ℝ (fun z ↦ G z τ) y) u := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_integral_filter_of_dominated_convergence b
      (Eventually.mono (hu_open.mem_nhds hy) fun z hz ↦ hG_meas z hz)
      (Eventually.mono (hu_open.mem_nhds hy) fun z hz ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
        exact h_bound z hz τ hτ)
      hb_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with τ _
    have hc1 : ContinuousAt (fderiv ℝ (fun z ↦ G z τ)) y := by
      have hGc1 : ContDiffAt ℝ 1 (fun z ↦ G z τ) y :=
        (h_scalar_c1 y hy τ).smul contDiffAt_const
      exact hGc1.continuousAt_fderiv one_ne_zero
    exact hc1.tendsto
  have hInt_E : IntegrableOn (fun τ : ℝ ↦ fderiv ℝ (fun y ↦ G y τ) x₀) (Set.Ici 0) :=
    integrableOn_Ici_of_norm_le (hG_meas x₀ hx₀_u) hb_int fun τ hτ ↦ h_bound x₀ hx₀_u τ hτ
  refine ⟨hG_meas x₀ hx₀_u, hInt_E, fun τ v ↦ hx₀_eq τ v, h_hasFDeriv x₀ hx₀_u, ?_⟩
  exact contDiffAt_one_iff.mpr
    ⟨fun y ↦ ∫ τ in Set.Ici (0 : ℝ), fderiv ℝ (fun z ↦ G z τ) y, u,
      hu_open.mem_nhds hx₀_u, h_cont_fderiv, h_hasFDeriv⟩

/-- **Proposition 4.2 (integrability of spatial derivative, `L580–594`)**: under the hypotheses
of Proposition 4.2, the derivative integrand
`τ ↦ ((mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)).smulRight (e^{-τ A} C)`
is Bochner integrable on `[0, ∞)`. -/
theorem integrableOn_mvfderiv_linearGS {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {ω : M → ℝ} (hω : ContMDiff I 𝓘(ℝ) 1 ω)
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    (hω_bdd : ∃ B₀ : ℝ, ∀ m : M, |ω m| ≤ B₀)
    (hω'_bdd : ∃ B₁ : ℝ, ∀ m : M, ‖mvfderiv I ω m‖ ≤ B₁) (m : M) :
    IntegrableOn (fun τ : ℝ ↦
      ((mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)).smulRight
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C)) (Set.Ici 0) := by
  obtain ⟨B₀, hB₀⟩ := hω_bdd
  obtain ⟨B₁, hB₁⟩ := hω'_bdd
  let B₁' : ℝ := max B₁ 0
  have hB₁' : ∀ x : M, ‖mvfderiv I ω x‖ ≤ B₁' := fun x ↦ (hB₁ x).trans (le_max_left B₁ 0)
  have hB₁'0 : 0 ≤ B₁' := le_max_right B₁ 0
  have hchart := linearGS_chart_fderiv_and_contDiffAt hA C φ hφ hω hc hK hφ_bound hB₀ hB₁ m
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦
      ((mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)).smulRight
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C))
      (volume.restrict (Set.Ici 0)) :=
    aestronglyMeasurable_tangentCLM_of_eq hchart.1 fun τ v ↦ (hchart.2.2.1 τ v).symm
  refine integrableOn_Ici_of_norm_le hmeas
    (exp_decay_integrable hc.2 hA.minEigenvalue_pos (B₁' * K * ‖C‖)) fun τ hτ ↦ ?_
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have hcomp : ‖(mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)‖ ≤
      B₁' * (K * Real.exp (τ * (c * hA.isHermitian.minEigenvalue))) :=
    ((mvfderiv I ω (φ (-τ) m)).opNorm_comp_le _).trans
      (mul_le_mul (hB₁' _) (hφ_bound τ hτ m) (norm_nonneg _) hB₁'0)
  calc ‖(mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)‖ *
        ‖(NormedSpace.exp ((-τ) • A)).toEuclideanLin C‖
    _ ≤ (B₁' * (K * Real.exp (τ * (c * hA.isHermitian.minEigenvalue)))) *
          (Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖) :=
        mul_le_mul hcomp (norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian hτ C)
          (norm_nonneg _) (mul_nonneg hB₁'0 (mul_nonneg hK.le (Real.exp_pos _).le))
    _ = B₁' * K * ‖C‖ * (Real.exp (τ * (c * hA.isHermitian.minEigenvalue)) *
          Real.exp (-τ * hA.isHermitian.minEigenvalue)) := by ring
    _ = B₁' * K * ‖C‖ * Real.exp (-τ * ((1 - c) * hA.isHermitian.minEigenvalue)) := by
        rw [← Real.exp_add]; congr 2; ring

/-- **Proposition 4.2 (`HasMFDerivAt` integral formula)**: `linearGS A C φ ω` is
manifold-differentiable at every `m : M` with derivative given by the `[0, ∞)` Bochner
integral of `((mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)).smulRight (e^{-τ A} C)`. -/
theorem hasMFDerivAt_linearGS {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {ω : M → ℝ} (hω : ContMDiff I 𝓘(ℝ) 1 ω)
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    (hω_bdd : ∃ B₀ : ℝ, ∀ m : M, |ω m| ≤ B₀)
    (hω'_bdd : ∃ B₁ : ℝ, ∀ m : M, ‖mvfderiv I ω m‖ ≤ B₁) (m : M) :
    HasMFDerivAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (linearGS A C φ ω) m
      ((NormedSpace.fromTangentSpace (linearGS A C φ ω m)).symm.toContinuousLinearMap.comp
        (∫ τ in Set.Ici (0 : ℝ),
          ((mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)).smulRight
            ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C))) := by
  have ⟨B₀, hB₀⟩ := hω_bdd
  have ⟨B₁, hB₁⟩ := hω'_bdd
  have hchart := linearGS_chart_fderiv_and_contDiffAt hA C φ hφ hω hc hK hφ_bound hB₀ hB₁ m
  have hint_T := integrableOn_mvfderiv_linearGS hA C φ hφ hω hc hK hφ_bound hω_bdd hω'_bdd m
  have hint_E := hchart.2.1
  have h_hasF := hchart.2.2.2.1
  refine ⟨(continuous_linearGS hA C φ hω.continuous hω_bdd).continuousAt, ?_⟩
  have h_eq : ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (linearGS A C φ ω m)) ∘L
      (((NormedSpace.fromTangentSpace (linearGS A C φ ω m)).symm.toContinuousLinearMap.comp
        (∫ τ in Set.Ici (0 : ℝ),
          ((mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)).smulRight
            ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C))) ∘L
      (tangentSpaceCastModel I m).symm)) =
      ∫ τ in Set.Ici (0 : ℝ), fderiv ℝ (fun y ↦
        (ω (φ (-τ) ((extChartAt I m).symm y))) •
          (NormedSpace.exp ((-τ) • A)).toEuclideanLin C) (extChartAt I m m) := by
    ext1 v
    have hv_T : (∫ τ in Set.Ici (0 : ℝ),
        ((mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)).smulRight
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C)) v =
        (∫ τ in Set.Ici (0 : ℝ), fderiv ℝ (fun y ↦
          (ω (φ (-τ) ((extChartAt I m).symm y))) •
            (NormedSpace.exp ((-τ) • A)).toEuclideanLin C) (extChartAt I m m)) v := by
      rw [ContinuousLinearMap.integral_apply hint_T v,
        ContinuousLinearMap.integral_apply hint_E v]
      refine setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ ?_
      exact (hchart.2.2.1 τ v).symm
    change ((NormedSpace.fromTangentSpace (linearGS A C φ ω m)).symm
        ((∫ τ in Set.Ici (0 : ℝ),
          ((mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)).smulRight
            ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C)) v)) = _
    rw [NormedSpace.fromTangentSpace_symm_apply]
    exact hv_T
  rw [h_eq]
  exact h_hasF.hasFDerivWithinAt

/-- **Proposition 4.2 (`mvfderiv` integral formula)**: exact formula for the vector-valued
differential `mvfderiv I (linearGS A C φ ω) m`. -/
theorem mvfderiv_linearGS_eq {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {ω : M → ℝ} (hω : ContMDiff I 𝓘(ℝ) 1 ω)
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    (hω_bdd : ∃ B₀ : ℝ, ∀ m : M, |ω m| ≤ B₀)
    (hω'_bdd : ∃ B₁ : ℝ, ∀ m : M, ‖mvfderiv I ω m‖ ≤ B₁) (m : M) :
    mvfderiv I (linearGS A C φ ω) m =
      ∫ τ in Set.Ici (0 : ℝ),
        ((mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)).smulRight
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C) := by
  have hmf := (hasMFDerivAt_linearGS hA C φ hφ hω hc hK hφ_bound hω_bdd hω'_bdd m).mfderiv
  ext v
  rw [mvfderiv_apply_eq_mfderiv_apply, hmf]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    NormedSpace.fromTangentSpace_symm_apply]

/-- **Proposition 4.2 (`mfderiv` integral formula)**: exact formula for
`mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (linearGS A C φ ω) m`. -/
theorem mfderiv_linearGS_eq {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {ω : M → ℝ} (hω : ContMDiff I 𝓘(ℝ) 1 ω)
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    (hω_bdd : ∃ B₀ : ℝ, ∀ m : M, |ω m| ≤ B₀)
    (hω'_bdd : ∃ B₁ : ℝ, ∀ m : M, ‖mvfderiv I ω m‖ ≤ B₁) (m : M) :
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (linearGS A C φ ω) m =
      (NormedSpace.fromTangentSpace (linearGS A C φ ω m)).symm.toContinuousLinearMap.comp
        (∫ τ in Set.Ici (0 : ℝ),
          ((mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)).smulRight
            ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C)) :=
  (hasMFDerivAt_linearGS hA C φ hφ hω hc hK hφ_bound hω_bdd hω'_bdd m).mfderiv

/-- **Proposition 4.2 (explicit derivative norm bound, `L593`)**:
`‖mvfderiv I (linearGS A C φ ω) m‖ ≤ B₁ * K * ‖C‖ / ((1 - c) * λ_min(A))`. -/
theorem norm_mvfderiv_linearGS_le {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {ω : M → ℝ} (hω : ContMDiff I 𝓘(ℝ) 1 ω)
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    (hω_bdd : ∃ B₀ : ℝ, ∀ m : M, |ω m| ≤ B₀)
    {B₁ : ℝ} (hB₁ : ∀ m : M, ‖mvfderiv I ω m‖ ≤ B₁) (m : M) :
    ‖mvfderiv I (linearGS A C φ ω) m‖ ≤
      B₁ * K * ‖C‖ / ((1 - c) * hA.isHermitian.minEigenvalue) := by
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ m)
  rw [mvfderiv_linearGS_eq hA C φ hφ hω hc hK hφ_bound hω_bdd ⟨B₁, hB₁⟩ m]
  have hint_T := integrableOn_mvfderiv_linearGS hA C φ hφ hω hc hK hφ_bound hω_bdd ⟨B₁, hB₁⟩ m
  have h1 : ‖∫ τ in Set.Ici (0 : ℝ),
      ((mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)).smulRight
        ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C)‖ ≤
      ∫ τ in Set.Ici (0 : ℝ),
        ‖((mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)).smulRight
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C)‖ :=
    norm_integral_le_integral_norm _
  have h2 : ∫ τ in Set.Ici (0 : ℝ),
        ‖((mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)).smulRight
          ((NormedSpace.exp ((-τ) • A)).toEuclideanLin C)‖ ≤
      ∫ τ in Set.Ici (0 : ℝ),
        B₁ * K * ‖C‖ * Real.exp (-τ * ((1 - c) * hA.isHermitian.minEigenvalue)) := by
    refine setIntegral_mono_on hint_T.norm
      (exp_decay_integrable hc.2 hA.minEigenvalue_pos (B₁ * K * ‖C‖))
      measurableSet_Ici fun τ hτ ↦ ?_
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have hcomp : ‖(mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)‖ ≤
        B₁ * (K * Real.exp (τ * (c * hA.isHermitian.minEigenvalue))) :=
      ((mvfderiv I ω (φ (-τ) m)).opNorm_comp_le _).trans
        (mul_le_mul (hB₁ _) (hφ_bound τ hτ m) (norm_nonneg _) hB₁0)
    calc ‖(mvfderiv I ω (φ (-τ) m)).comp (mfderiv I I (φ (-τ)) m)‖ *
          ‖(NormedSpace.exp ((-τ) • A)).toEuclideanLin C‖
      _ ≤ (B₁ * (K * Real.exp (τ * (c * hA.isHermitian.minEigenvalue)))) *
            (Real.exp (-τ * hA.isHermitian.minEigenvalue) * ‖C‖) :=
          mul_le_mul hcomp (norm_exp_neg_smul_toEuclideanLin_le hA.isHermitian hτ C)
            (norm_nonneg _) (mul_nonneg hB₁0 (mul_nonneg hK.le (Real.exp_pos _).le))
      _ = B₁ * K * ‖C‖ * (Real.exp (τ * (c * hA.isHermitian.minEigenvalue)) *
            Real.exp (-τ * hA.isHermitian.minEigenvalue)) := by ring
      _ = B₁ * K * ‖C‖ * Real.exp (-τ * ((1 - c) * hA.isHermitian.minEigenvalue)) := by
          rw [← Real.exp_add]; congr 2; ring
  have h3 : ∫ τ in Set.Ici (0 : ℝ),
        B₁ * K * ‖C‖ * Real.exp (-τ * ((1 - c) * hA.isHermitian.minEigenvalue)) =
      B₁ * K * ‖C‖ / ((1 - c) * hA.isHermitian.minEigenvalue) := by
    rw [integral_const_mul,
      integral_exp_neg_mul_Ici' (mul_pos (sub_pos.mpr hc.2) hA.minEigenvalue_pos),
      div_eq_mul_inv]
  exact (h1.trans h2).trans_eq h3

/-- **Proposition 4.2 (`C¹` regularity, `L558–595`)**: under the exponential growth bound on
`‖T_m φ^{-t}‖` with exponent `c * λ_min(A)` (`c ∈ (0, 1)`) and uniform bounds on `ω` and
`mvfderiv I ω`, `linearGS A C φ ω` is `C¹` (`ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1`). -/
theorem contMDiff_linearGS {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) (C : EuclideanSpace ℝ (Fin N))
    (φ : Flow ℝ M) (hφ : ∀ t : ℝ, ContMDiff I I 1 (φ t))
    {ω : M → ℝ} (hω : ContMDiff I 𝓘(ℝ) 1 ω)
    {c K : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K)
    (hφ_bound : ∀ t ≥ 0, ∀ m : M,
      ‖mfderiv I I (φ (-t)) m‖ ≤ K * Real.exp (t * (c * hA.isHermitian.minEigenvalue)))
    (hω_bdd : ∃ B₀ : ℝ, ∀ m : M, |ω m| ≤ B₀)
    (hω'_bdd : ∃ B₁ : ℝ, ∀ m : M, ‖mvfderiv I ω m‖ ≤ B₁) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 (linearGS A C φ ω) := fun m₀ ↦ by
  obtain ⟨B₀, hB₀⟩ := hω_bdd
  obtain ⟨B₁, hB₁⟩ := hω'_bdd
  have hchart := linearGS_chart_fderiv_and_contDiffAt hA C φ hφ hω hc hK hφ_bound hB₀ hB₁ m₀
  have hc1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1
      (fun y ↦ linearGS A C φ ω ((extChartAt I m₀).symm y)) (extChartAt I m₀ m₀) :=
    hchart.2.2.2.2.contMDiffAt
  have hcomp : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1
      ((fun y ↦ linearGS A C φ ω ((extChartAt I m₀).symm y)) ∘ extChartAt I m₀) m₀ :=
    hc1.comp m₀ contMDiffAt_extChartAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) m₀] with m hm
  simp only [Function.comp_apply, (extChartAt I m₀).left_inv hm]

end Prop42

/-! ### 4. Non-Vacuity Witness on `M = ℝ`, `N = 2` -/

section NonVacuity

private lemma witness_matrix_props :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let C : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    ∃ hA : A.PosDef,
      hA.isHermitian.minEigenvalue = 1 ∧
      A⁻¹.toEuclideanLin C = WithLp.toLp 2 ![0, 1] := by
  intro A C
  have hAs : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAtr : A.trace = 4 := by simp [A, Matrix.trace_fin_two]; norm_num
  have hAdet : A.det = 3 := by simp [A, Matrix.det_fin_two]; norm_num
  have hsq : A.trace ^ 2 - 4 * A.det = (2 : ℝ) ^ 2 := by rw [hAtr, hAdet]; norm_num
  have hA : A.PosDef := (Matrix.isHermitian_iff_isSymm.mpr hAs)
    |>.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by rw [hAtr, hAdet]; norm_num)
  have hAmin : hA.isHermitian.minEigenvalue = 1 := by
    rw [Matrix.minEigenvalue_fin_two_of_isSymm hAs, hsq, Real.sqrt_sq (by norm_num), hAtr]
    norm_num
  have hAC : A⁻¹.toEuclideanLin C = WithLp.toLp 2 ![0, 1] := by
    have hl : A.toEuclideanLin (WithLp.toLp 2 ![0, 1]) = C := by
      ext i
      fin_cases i <;> simp [A, C, Matrix.toLpLin_apply]
    rw [← hl, ← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul A hA.det_pos.ne'.isUnit,
      Matrix.toLpLin_one, LinearMap.id_apply]
  exact ⟨hA, hAmin, hAC⟩

/-- Concrete non-vacuity witness on `M = ℝ`, `N = 2`, non-diagonal positive definite matrix
`A = ![![2, 1], ![1, 2]]`, `C = ![1, 2]`, contracting flow `φ t m = exp (-t / 2) * m`, and
bounded `C¹` observable `ω m = Real.cos m`: jointly satisfies every hypothesis of
Propositions 4.1–4.2 and the fixed-point evaluation identity, yielding non-zero `linearGS` at
the fixed point `m = 0`. -/
theorem linearGS_nonempty_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let C : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let φ : Flow ℝ ℝ :=
      { toFun := fun t m ↦ Real.exp (-(1 / 2 : ℝ) * t) * m
        cont' := (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
          continuous_snd
        map_add' := fun t₁ t₂ m ↦ by
          rw [mul_add, Real.exp_add]; ring
        map_zero' := fun m ↦ by simp }
    let ω : ℝ → ℝ := Real.cos
    ∃ hA : A.PosDef,
      hA.isHermitian.minEigenvalue = 1 ∧
      (∀ t : ℝ, ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (φ t)) ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 ω ∧
      (∀ t ≥ 0, ∀ m v : ℝ,
        ‖NormedSpace.fromTangentSpace (φ (-t) m)
            (mfderiv 𝓘(ℝ) 𝓘(ℝ) (φ (-t)) m v)‖ ≤
          1 * Real.exp (t * ((1 / 2 : ℝ) * hA.isHermitian.minEigenvalue)) * ‖v‖) ∧
      (∀ m : ℝ, |ω m| ≤ 1) ∧
      (∀ m v : ℝ, ‖mvfderiv 𝓘(ℝ) ω m v‖ ≤ 1 * ‖v‖) ∧
      IsUniformVGS (linearReservoirMap A C) φ ω (Metric.closedBall 0 ‖C‖)
        (linearGS A C φ ω) ∧
      IsVGS (linearReservoirMap A C) φ ω Set.univ (linearGS A C φ ω) ∧
      (∀ m : ℝ, lieDeriv φ (linearGS A C φ ω) m =
        linearReservoirMap A C (linearGS A C φ ω m) (ω m)) ∧
      (∀ m : ℝ, ∀ x₀ : EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
        reservoirSol (linearReservoirMap A C) (fun s ↦ ω (φ s m)) x₀ t =
          linearGS A C φ ω (φ t m) +
            (NormedSpace.exp ((-t) • A)).toEuclideanLin (x₀ - linearGS A C φ ω m)) ∧
      linearGS A C φ ω 0 = (ω 0) • (A⁻¹.toEuclideanLin C) ∧
      linearGS A C φ ω 0 = WithLp.toLp 2 ![0, 1] ∧
      linearGS A C φ ω 0 ≠ 0 ∧
      ContMDiff 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 (linearGS A C φ ω) ∧
      (∀ m v : ℝ, ‖mvfderiv 𝓘(ℝ) (linearGS A C φ ω) m v‖ ≤
        (1 * 1 * ‖C‖ / ((1 - (1 / 2 : ℝ)) * hA.isHermitian.minEigenvalue)) * ‖v‖) := by
  intro A C φ ω
  obtain ⟨hA, hAmin, hAC⟩ := witness_matrix_props
  have : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
    ⟨⟨(riemannianMetricVectorSpace ℝ).inner,
      (riemannianMetricVectorSpace ℝ).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  have hφ_c1 : ∀ t : ℝ, ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (φ t) := fun t ↦
    (contDiff_const.mul contDiff_id).contMDiff
  have hω_c1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 ω := Real.contDiff_cos.contMDiff
  have hφ_deriv_val : ∀ t m v : ℝ,
      NormedSpace.fromTangentSpace (φ (-t) m) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (φ (-t)) m v) =
        Real.exp (t * (1 / 2 : ℝ)) * v := fun t m v ↦ by
    have hfun : φ (-t) = fun x : ℝ ↦ Real.exp (t * (1 / 2 : ℝ)) * x := by
      ext x; simp only [φ]; ring_nf
    let vT : TangentSpace 𝓘(ℝ) m := v
    have h1 : NormedSpace.fromTangentSpace (φ (-t) m) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (φ (-t)) m vT) =
        mvfderiv 𝓘(ℝ) (φ (-t)) m vT := by
      rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply]
    let L : ℝ →L[ℝ] ℝ := (Real.exp (t * (1 / 2 : ℝ))) • ContinuousLinearMap.id ℝ ℝ
    have hL : (fun x : ℝ ↦ L x) = fun x : ℝ ↦ Real.exp (t * (1 / 2 : ℝ)) * x :=
      funext fun x ↦ by simp [L]
    rw [h1, TauCeti.mvfderiv_eq_fderiv_apply, hfun, ← hL, L.hasFDerivAt.fderiv,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  have hφ_pt : ∀ t ≥ 0, ∀ m v : ℝ,
      ‖NormedSpace.fromTangentSpace (φ (-t) m) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (φ (-t)) m v)‖ ≤
        1 * Real.exp (t * ((1 / 2 : ℝ) * hA.isHermitian.minEigenvalue)) * ‖v‖ :=
    fun t _ m v ↦ by
      rw [hφ_deriv_val, hAmin, mul_one, one_mul, norm_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
  have hφ_bound : ∀ t ≥ 0, ∀ m : ℝ,
      ‖mfderiv 𝓘(ℝ) 𝓘(ℝ) (φ (-t)) m‖ ≤
        1 * Real.exp (t * ((1 / 2 : ℝ) * hA.isHermitian.minEigenvalue)) := fun t ht m ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg zero_le_one (Real.exp_pos _).le) fun (vT : TangentSpace 𝓘(ℝ) m) ↦ ?_
    let v : ℝ := NormedSpace.fromTangentSpace m vT
    have hv_norm : ‖vT‖ = ‖v‖ := norm_tangentSpace_vectorSpace
    have hout_norm : ‖mfderiv 𝓘(ℝ) 𝓘(ℝ) (φ (-t)) m vT‖ =
        ‖NormedSpace.fromTangentSpace (φ (-t) m) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (φ (-t)) m vT)‖ :=
      norm_tangentSpace_vectorSpace
    rw [hout_norm, hv_norm]
    exact hφ_pt t ht m v
  have hω_bdd : ∀ m : ℝ, |ω m| ≤ 1 := Real.abs_cos_le_one
  have hω'_pt : ∀ m v : ℝ, ‖mvfderiv 𝓘(ℝ) ω m v‖ ≤ 1 * ‖v‖ := fun m v ↦ by
    let vT : TangentSpace 𝓘(ℝ) m := v
    have hd : HasDerivAt ω (-Real.sin m) m := Real.hasDerivAt_cos m
    change ‖mvfderiv 𝓘(ℝ) ω m vT‖ ≤ 1 * ‖v‖
    rw [TauCeti.mvfderiv_eq_fderiv_apply, hd.hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, norm_mul, norm_neg,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.abs_sin_le_one m) (abs_nonneg v)
  have hω'_bdd : ∀ m : ℝ, ‖mvfderiv 𝓘(ℝ) ω m‖ ≤ 1 := fun m ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun (vT : TangentSpace 𝓘(ℝ) m) ↦ ?_
    let v : ℝ := NormedSpace.fromTangentSpace m vT
    have hv_norm : ‖vT‖ = ‖v‖ := norm_tangentSpace_vectorSpace
    rw [hv_norm]
    exact hω'_pt m v
  have hR_le : 1 * ‖C‖ / hA.isHermitian.minEigenvalue ≤ ‖C‖ := by
    rw [hAmin, one_mul, div_one]
  have hfix : linearGS A C φ ω 0 = (ω 0) • (A⁻¹.toEuclideanLin C) :=
    linearGS_fixedPoint_eq hA C φ ω fun τ ↦ by simp [φ]
  have hval : linearGS A C φ ω 0 = WithLp.toLp 2 ![0, 1] := by
    rw [hfix, hAC]
    simp [ω]
  have hne : linearGS A C φ ω 0 ≠ 0 := by
    intro hzero
    rw [hval] at hzero
    have h1 : (WithLp.toLp 2 ![0, (1 : ℝ)]).ofLp 1 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) hzero
    simp at h1
  have hc_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hC1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 (linearGS A C φ ω) :=
    contMDiff_linearGS hA C φ hφ_c1 hω_c1 hc_mem one_pos hφ_bound ⟨1, hω_bdd⟩ ⟨1, hω'_bdd⟩
  have hnorm_GS : ∀ m v : ℝ, ‖mvfderiv 𝓘(ℝ) (linearGS A C φ ω) m v‖ ≤
      (1 * 1 * ‖C‖ / ((1 - (1 / 2 : ℝ)) * hA.isHermitian.minEigenvalue)) * ‖v‖ :=
    fun m v ↦ by
      let vT : TangentSpace 𝓘(ℝ) m := v
      have hv_norm : ‖vT‖ = ‖v‖ := by
        rw [norm_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply]
      have h1 : ‖mvfderiv 𝓘(ℝ) (linearGS A C φ ω) m vT‖ ≤
          ‖mvfderiv 𝓘(ℝ) (linearGS A C φ ω) m‖ * ‖vT‖ :=
        (mvfderiv 𝓘(ℝ) (linearGS A C φ ω) m).le_opNorm vT
      have h2 := norm_mvfderiv_linearGS_le hA C φ hφ_c1 hω_c1 hc_mem one_pos
        hφ_bound ⟨1, hω_bdd⟩ hω'_bdd m
      rw [hv_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
  refine ⟨hA, hAmin, hφ_c1, hω_c1, hφ_pt, hω_bdd, hω'_pt,
    isUniformVGS_linearGS_closedBall hA C φ hω_c1.continuous hω_bdd hR_le,
    isVGS_linearGS hA C φ hω_c1.continuous ⟨1, hω_bdd⟩,
    fun m ↦ (lieDeriv_linearGS hA C φ hω_c1.continuous ⟨1, hω_bdd⟩ m).2,
    fun m x₀ t ↦ linearReservoirSol_eq_linearGS hA C φ hω_c1.continuous ⟨1, hω_bdd⟩ m x₀ t,
    hfix, hval, hne, hC1, hnorm_GS⟩

end NonVacuity

end Papers.arxiv_2211_09515
