module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Sprung, "La matrice de logarithme
   en termes de chiffres $p$-adiques (The logarithm matrix in terms of $p$-adic digits)",
   arXiv:2211.08334, https://arxiv.org/abs/2211.08334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Character
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Transform
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Padics.Basic

/-!
# Distribution Matrices, Ball Indicators, and Finite Fourier Inversion

This module formalizes the analytic distribution matrix definitions and finite Fourier inversion
from Florian Sprung's `arXiv:2211.08334`, built on `TauCeti.LocallyAnalyticDistribution` and
`PowerSeries.OnOpenDisc`:
- distribution matrices and their entrywise Amice--Mahler transform and evaluation;
- locally analytic ball indicator functions $\mathbf{1}_{b + p^n \mathbb{Z}_p}$ and ball
  evaluations $\mu(b + p^n \mathbb{Z}_p)$;
- the character integral identity $A_\mu(t) = \int_{\mathbb{Z}_p} (1 + t)^x \, \mu(x)$ for
  $\|t\| < r_h$;
- Fourier expansion of $\mathbf{1}_{b + p^n \mathbb{Z}_p}(x) =
  \frac{1}{p^n} \sum_{\zeta \in \mu_{p^n}} \zeta^{x - b}$ and finite Fourier inversion for
  $\mu(b + p^n \mathbb{Z}_p)$.

## Main declarations

- `Papers.«arxiv-2211.08334».DistributionMatrix`: $n \times n$ matrices of locally analytic
  distributions on $\mathbb{Z}_p$.
- `Papers.«arxiv-2211.08334».matrixAmiceTransform` and
  `Papers.«arxiv-2211.08334».matrixEvalDistribution`: entrywise Amice--Mahler transform and
  evaluation on locally analytic functions.
- `Papers.«arxiv-2211.08334».ballStageIndicator`, `Papers.«arxiv-2211.08334».ballIndicator`,
  `Papers.«arxiv-2211.08334».evalBall`, and `Papers.«arxiv-2211.08334».matrixEvalBall`:
  characteristic functions of $p$-adic balls $b + p^n \mathbb{Z}_p$ and their integrals.
- `Papers.«arxiv-2211.08334».stage_addCharExpansion_eq_evalAt`,
  `Papers.«arxiv-2211.08334».ballIndicator_eq_inv_pow_mul_sum`, and
  `Papers.«arxiv-2211.08334».evalBall_eq_inv_pow_mul_sum_evalAt_amiceTransform`: character integral
  and Fourier inversion formulas for $A_\mu(t)$ and $\mu(b + p^n \mathbb{Z}_p)$.

## Source correspondence

- Section 3 (`arXiv:2211.08334`, p. 3): Amice--Mahler transform, distribution matrices, and
  matrix Amice--Mahler transform.
- Section 4 (`arXiv:2211.08334`, p. 3–4): Fourier expansion of $\mathbf{1}_{b + p^n \mathbb{Z}_p}$
  over $p^n$-th roots of unity and character integral inversion.
-/

public section

open Filter Polynomial
open scoped Topology ZeroAtInfty

namespace Papers.arxiv_2211_08334

/-! ### Scoped `ℤ_[p]`-algebra instances for `ℂ_[p]` -/

/-- Scoped `ℤ_[p]`-algebra structure on `ℂ_[p]` via `TauCeti.padicIntAlgebraMap`, reusing the
completion `SMul` instance to avoid diamond mismatches. -/
noncomputable scoped instance instAlgebraPadicIntPadicComplex (p : ℕ) [Fact p.Prime] :
    Algebra ℤ_[p] ℂ_[p] where
  algebraMap := TauCeti.padicIntAlgebraMap p ℂ_[p]
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by
    have : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) := ⟨fun s ↦ by
      have hfun : (fun a : PadicAlgCl p ↦ (s : ℚ_[p]) • a) = fun a ↦ s • a := by
        ext a
        rw [Algebra.smul_def, Algebra.smul_def,
          IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (PadicAlgCl p), RingHom.comp_apply,
          PadicInt.algebraMap_apply]
      exact hfun ▸ uniformContinuous_const_smul (X := PadicAlgCl p) (s : ℚ_[p])⟩
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (continuous_const_smul r) (continuous_const.mul continuous_id)
    | ih a =>
      rw [← UniformSpace.Completion.coe_smul, Algebra.smul_def,
        IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (PadicAlgCl p), RingHom.comp_apply,
        PadicInt.algebraMap_apply, UniformSpace.Completion.coe_mul, PadicComplex.coe_eq,
        ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p],
        TauCeti.padicIntAlgebraMap_apply]

/-- Scoped multiplicative norm action of `ℤ_[p]` on `ℂ_[p]`. -/
scoped instance instNormSMulClassPadicIntPadicComplex (p : ℕ) [Fact p.Prime] :
    NormSMulClass ℤ_[p] ℂ_[p] where
  norm_smul r x := by
    rw [Algebra.smul_def]
    change ‖TauCeti.padicIntAlgebraMap p ℂ_[p] r * x‖ = ‖r‖ * ‖x‖
    rw [norm_mul, TauCeti.norm_padicIntAlgebraMap]

/-! ### Distribution matrices and entrywise Amice--Mahler transform -/

section DistributionMatrices

/-- An $n \times n$ matrix of locally analytic $K$-valued distributions on $\mathbb{Z}_p$. -/
abbrev DistributionMatrix (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]
    (n : ℕ) :=
  Matrix (Fin n) (Fin n) (TauCeti.LocallyAnalyticDistribution p K)

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

/-- Entrywise Amice--Mahler transform mapping a matrix of locally analytic distributions to a
matrix of formal power series over $K$. -/
noncomputable def matrixAmiceTransform {ι κ : Type*} :
    Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K) →ₗ[K] Matrix ι κ (PowerSeries K) where
  toFun μ := Matrix.of fun i j ↦ TauCeti.LocallyAnalyticDistribution.amiceTransform (μ i j)
  map_add' μ ν := by ext i j; simp
  map_smul' c μ := by ext i j; simp

/-- Entrywise formula for `matrixAmiceTransform`. -/
@[simp]
theorem matrixAmiceTransform_apply {ι κ : Type*}
    (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K)) (i : ι) (j : κ) :
    matrixAmiceTransform μ i j =
      TauCeti.LocallyAnalyticDistribution.amiceTransform (μ i j) := by
  rfl

/-- A matrix of locally analytic distributions is uniquely determined by its entrywise
Amice--Mahler transform. -/
theorem matrixAmiceTransform_injective {ι κ : Type*} :
    Function.Injective (matrixAmiceTransform (p := p) (K := K) (ι := ι) (κ := κ)) := by
  intro μ ν h
  have hij : ∀ i j, TauCeti.LocallyAnalyticDistribution.amiceTransform (μ i j) =
      TauCeti.LocallyAnalyticDistribution.amiceTransform (ν i j) := fun i j ↦ by
    simpa using congrArg (fun M ↦ M i j) h
  have hmem : ∀ i j, μ i j = ν i j := fun i j ↦
    TauCeti.LocallyAnalyticDistribution.amiceTransform_injective (hij i j)
  exact Matrix.ext fun i j ↦ hmem i j

/-- Entrywise evaluation of a matrix of locally analytic distributions on a locally analytic
function $f \in \mathrm{LA}(\mathbb{Z}_p, K)$. -/
noncomputable def matrixEvalDistribution {ι κ : Type*} :
    Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K) →ₗ[K]
      TauCeti.LocallyAnalytic p K K →ₗ[K] Matrix ι κ K where
  toFun μ :=
    { toFun := fun f ↦
        Matrix.of fun i j ↦ (μ i j : Module.Dual K (TauCeti.LocallyAnalytic p K K)) f
      map_add' := fun f g ↦ by ext i j; simp
      map_smul' := fun c f ↦ by ext i j; simp }
  map_add' μ ν := by ext f i j; simp
  map_smul' c μ := by ext f i j; simp

/-- Entrywise formula for `matrixEvalDistribution`. -/
@[simp]
theorem matrixEvalDistribution_apply {ι κ : Type*}
    (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K))
    (f : TauCeti.LocallyAnalytic p K K) (i : ι) (j : κ) :
    matrixEvalDistribution μ f i j =
      (μ i j : Module.Dual K (TauCeti.LocallyAnalytic p K K)) f := by
  rfl

/-- Additivity of `matrixEvalDistribution` in the distribution matrix argument. -/
theorem matrixEvalDistribution_add_left {ι κ : Type*}
    (μ ν : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K))
    (f : TauCeti.LocallyAnalytic p K K) :
    matrixEvalDistribution (μ + ν) f =
      matrixEvalDistribution μ f + matrixEvalDistribution ν f := by
  simp

/-- Scalar linearity of `matrixEvalDistribution` in the distribution matrix argument. -/
theorem matrixEvalDistribution_smul_left {ι κ : Type*} (c : K)
    (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K))
    (f : TauCeti.LocallyAnalytic p K K) :
    matrixEvalDistribution (c • μ) f = c • matrixEvalDistribution μ f := by
  simp

/-- Additivity of `matrixEvalDistribution` in the locally analytic function argument. -/
theorem matrixEvalDistribution_add_right {ι κ : Type*}
    (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K))
    (f g : TauCeti.LocallyAnalytic p K K) :
    matrixEvalDistribution μ (f + g) =
      matrixEvalDistribution μ f + matrixEvalDistribution μ g := by
  simp

/-- Scalar linearity of `matrixEvalDistribution` in the locally analytic function argument. -/
theorem matrixEvalDistribution_smul_right {ι κ : Type*}
    (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K))
    (c : K) (f : TauCeti.LocallyAnalytic p K K) :
    matrixEvalDistribution μ (c • f) = c • matrixEvalDistribution μ f := by
  simp

end DistributionMatrices

/-! ### Ball indicators $\mathbf{1}_{b + p^n \mathbb{Z}_p}$ and ball evaluations -/

section BallIndicators

/-- Stage-$n$ coefficient vector representing the characteristic function
$\mathbf{1}_{b + p^n \mathbb{Z}_p}$ on $\mathbb{Z}_p$. -/
noncomputable def ballStageIndicator (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
    (b : ℤ_[p]) (n : ℕ) : TauCeti.AnalyticStage p n K :=
  ZeroAtInftyContinuousMap.single (PadicInt.toZModPow n b, 0) 1

/-- Unfolding lemma for `ballStageIndicator`. -/
theorem ballStageIndicator_def (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
    (b : ℤ_[p]) (n : ℕ) :
    ballStageIndicator p K b n =
      ZeroAtInftyContinuousMap.single (PadicInt.toZModPow n b, 0) 1 := by
  rfl

/-- Evaluation of `ballStageIndicator` at a stage coordinate `(a, m)`. -/
@[simp]
theorem ballStageIndicator_apply {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    (b : ℤ_[p]) (n : ℕ) (i : ZMod (p ^ n) × ℕ) :
    ballStageIndicator p K b n i =
      if i = (PadicInt.toZModPow n b, 0) then 1 else 0 := by
  rw [ballStageIndicator_def, ZeroAtInftyContinuousMap.single_apply]

/-- Congruence invariance of `ballStageIndicator` modulo $p^n$. -/
theorem ballStageIndicator_congr {p : ℕ} [Fact p.Prime] (K : Type*) [NormedField K]
    {b₁ b₂ : ℤ_[p]} {n : ℕ} (h : PadicInt.toZModPow n b₁ = PadicInt.toZModPow n b₂) :
    ballStageIndicator p K b₁ n = ballStageIndicator p K b₂ n := by
  rw [ballStageIndicator_def, ballStageIndicator_def, h]

/-- For $a \in \mathbb{Z} / p^n \mathbb{Z}$, the ball stage indicator centred at `a.val` is the
coordinate basis vector at `(a, 0)`. -/
theorem ballStageIndicator_natCast_val {p : ℕ} [Fact p.Prime] (K : Type*) [NormedField K]
    (n : ℕ) (a : ZMod (p ^ n)) :
    ballStageIndicator p K (a.val : ℤ_[p]) n = ZeroAtInftyContinuousMap.single (a, 0) 1 := by
  rw [ballStageIndicator_def, map_natCast, ZMod.natCast_zmod_val]

/-- Locally analytic indicator function $\mathbf{1}_{b + p^n \mathbb{Z}_p}$ in
$\mathrm{LA}(\mathbb{Z}_p, K)$. -/
noncomputable def ballIndicator (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]
    (b : ℤ_[p]) (n : ℕ) : TauCeti.LocallyAnalytic p K K :=
  TauCeti.LocallyAnalytic.ofStage K n (ballStageIndicator p K b n)

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

/-- Pointwise evaluation of `ballStageIndicator` as a continuous function on $\mathbb{Z}_p$. -/
theorem eval_ballStageIndicator_apply (b : ℤ_[p]) (n : ℕ) (x : ℤ_[p]) :
    TauCeti.AnalyticStage.eval K (ballStageIndicator p K b n) x =
      if PadicInt.toZModPow n x = PadicInt.toZModPow n b then 1 else 0 := by
  rw [TauCeti.AnalyticStage.eval_apply,
    tsum_eq_single 0 fun m hm ↦ by simp [ballStageIndicator_apply, hm]]
  simp [ballStageIndicator_apply]

/-- Unfolding lemma for `ballIndicator`. -/
theorem ballIndicator_def (b : ℤ_[p]) (n : ℕ) :
    ballIndicator p K b n =
      TauCeti.LocallyAnalytic.ofStage K n (ballStageIndicator p K b n) := by
  rfl

/-- `ballIndicator p K b n` evaluates on $\mathbb{Z}_p$ to the characteristic function of the
coset $b + p^n \mathbb{Z}_p$. -/
theorem eval_ballIndicator_apply (b : ℤ_[p]) (n : ℕ) (x : ℤ_[p]) :
    TauCeti.LocallyAnalytic.eval K (ballIndicator p K b n) x =
      if PadicInt.toZModPow n x = PadicInt.toZModPow n b then 1 else 0 := by
  rw [ballIndicator_def, TauCeti.LocallyAnalytic.eval_ofStage, eval_ballStageIndicator_apply]

/-- Congruence invariance of `ballIndicator` modulo $p^n$. -/
theorem ballIndicator_congr {b₁ b₂ : ℤ_[p]} {n : ℕ}
    (h : PadicInt.toZModPow n b₁ = PadicInt.toZModPow n b₂) :
    ballIndicator p K b₁ n = ballIndicator p K b₂ n := by
  rw [ballIndicator_def, ballIndicator_def, ballStageIndicator_congr K h]

/-- Evaluation $\mu(b + p^n \mathbb{Z}_p)$ of a locally analytic distribution $\mu$ on the ball
$b + p^n \mathbb{Z}_p$. -/
noncomputable def evalBall (μ : TauCeti.LocallyAnalyticDistribution p K) (b : ℤ_[p]) (n : ℕ) :
    K :=
  (μ : Module.Dual K (TauCeti.LocallyAnalytic p K K)) (ballIndicator p K b n)

/-- Unfolding lemma for `evalBall`. -/
theorem evalBall_def (μ : TauCeti.LocallyAnalyticDistribution p K) (b : ℤ_[p]) (n : ℕ) :
    evalBall μ b n =
      (μ : Module.Dual K (TauCeti.LocallyAnalytic p K K)) (ballIndicator p K b n) := by
  rfl

/-- `evalBall μ b n` coincides with the stage-$n$ functional applied to `ballStageIndicator`. -/
theorem evalBall_eq_stage (μ : TauCeti.LocallyAnalyticDistribution p K) (b : ℤ_[p]) (n : ℕ) :
    evalBall μ b n =
      TauCeti.LocallyAnalyticDistribution.stage n μ (ballStageIndicator p K b n) := by
  rw [evalBall_def, ballIndicator_def, TauCeti.LocallyAnalyticDistribution.stage_apply]

/-- Congruence invariance of `evalBall` modulo $p^n$. -/
theorem evalBall_congr (μ : TauCeti.LocallyAnalyticDistribution p K) {b₁ b₂ : ℤ_[p]} {n : ℕ}
    (h : PadicInt.toZModPow n b₁ = PadicInt.toZModPow n b₂) :
    evalBall μ b₁ n = evalBall μ b₂ n := by
  rw [evalBall_def, evalBall_def, ballIndicator_congr h]

/-- Ball evaluation of the zero distribution is zero. -/
@[simp]
theorem evalBall_zero (b : ℤ_[p]) (n : ℕ) :
    evalBall (0 : TauCeti.LocallyAnalyticDistribution p K) b n = 0 := by
  simp [evalBall_eq_stage]

/-- Additivity of `evalBall` in the distribution. -/
@[simp]
theorem evalBall_add (μ ν : TauCeti.LocallyAnalyticDistribution p K) (b : ℤ_[p]) (n : ℕ) :
    evalBall (μ + ν) b n = evalBall μ b n + evalBall ν b n := by
  simp [evalBall_eq_stage]

/-- Subtraction compatibility of `evalBall` in the distribution. -/
@[simp]
theorem evalBall_sub (μ ν : TauCeti.LocallyAnalyticDistribution p K) (b : ℤ_[p]) (n : ℕ) :
    evalBall (μ - ν) b n = evalBall μ b n - evalBall ν b n := by
  simp [evalBall_eq_stage]

/-- Scalar linearity of `evalBall` in the distribution. -/
@[simp]
theorem evalBall_smul (c : K) (μ : TauCeti.LocallyAnalyticDistribution p K) (b : ℤ_[p])
    (n : ℕ) :
    evalBall (c • μ) b n = c * evalBall μ b n := by
  simp [evalBall_eq_stage]

/-- Entrywise evaluation $\mu(b + p^n \mathbb{Z}_p)$ of a matrix of locally analytic
distributions on the ball $b + p^n \mathbb{Z}_p$. -/
noncomputable def matrixEvalBall {ι κ : Type*}
    (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K)) (b : ℤ_[p]) (n : ℕ) :
    Matrix ι κ K :=
  Matrix.of fun i j ↦ evalBall (μ i j) b n

/-- Unfolding lemma for `matrixEvalBall`. -/
theorem matrixEvalBall_def {ι κ : Type*}
    (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K)) (b : ℤ_[p]) (n : ℕ) :
    matrixEvalBall μ b n = Matrix.of fun i j ↦ evalBall (μ i j) b n := by
  rfl

/-- Entrywise formula for `matrixEvalBall`. -/
@[simp]
theorem matrixEvalBall_apply {ι κ : Type*}
    (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K)) (b : ℤ_[p]) (n : ℕ)
    (i : ι) (j : κ) :
    matrixEvalBall μ b n i j = evalBall (μ i j) b n := by
  rfl

/-- `matrixEvalBall` equals `matrixEvalDistribution` applied to `ballIndicator`. -/
theorem matrixEvalBall_eq_matrixEvalDistribution {ι κ : Type*}
    (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K)) (b : ℤ_[p]) (n : ℕ) :
    matrixEvalBall μ b n = matrixEvalDistribution μ (ballIndicator p K b n) := by
  ext i j
  rw [matrixEvalBall_apply, matrixEvalDistribution_apply, evalBall_def]

/-- Congruence invariance of `matrixEvalBall` modulo $p^n$. -/
theorem matrixEvalBall_congr {ι κ : Type*}
    (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K)) {b₁ b₂ : ℤ_[p]} {n : ℕ}
    (h : PadicInt.toZModPow n b₁ = PadicInt.toZModPow n b₂) :
    matrixEvalBall μ b₁ n = matrixEvalBall μ b₂ n := by
  ext i j
  exact evalBall_congr (μ i j) h

end BallIndicators

/-! ### Character integral identity $A_\mu(t) = \int_{\mathbb{Z}_p} (1 + t)^x \mu(x)$ -/

section CharacterIntegral

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

/-- Integrating the stage-$h$ expansion of the character $x \mapsto (1 + t)^x$ against a locally
analytic distribution $\mu$ equals the evaluation $A_\mu(t)$ of its Amice--Mahler transform for
$\|t\| < r_h$. -/
theorem stage_addCharExpansion_eq_evalAt (μ : TauCeti.LocallyAnalyticDistribution p K)
    {h : ℕ} {t : K} (ht : ‖t‖ < TauCeti.amiceRadius p h) :
    TauCeti.LocallyAnalyticDistribution.stage h μ
        (TauCeti.AnalyticStage.addCharExpansion p h t ht) =
      (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).evalAt t := by
  let c : C₀(ℕ, K) :=
    ZeroAtInftyContinuousMap.mkOfDiscrete (TauCeti.amiceCharCoeff p h t) <| by
      rw [Nat.cofinite_eq_atTop]
      exact TauCeti.tendsto_amiceCharCoeff ht
  have hexp : TauCeti.AnalyticStage.addCharExpansion p h t ht =
      TauCeti.AnalyticStage.amiceMap p h K c := by
    ext i
    rw [TauCeti.AnalyticStage.addCharExpansion_apply, TauCeti.AnalyticStage.amiceMap_apply,
      ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
  have hsum_stage :
      HasSum (fun m ↦ (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).coeff m • t ^ m)
        (TauCeti.LocallyAnalyticDistribution.stage h μ
          (TauCeti.AnalyticStage.addCharExpansion p h t ht)) := by
    rw [hexp]
    refine ((TauCeti.LocallyAnalyticDistribution.stage h μ).hasSum
      (TauCeti.AnalyticStage.hasSum_amiceMap K c)).congr_fun fun m ↦ ?_
    rw [TauCeti.LocallyAnalyticDistribution.stage_amiceTerm,
      ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
    have hfac : (Nat.factorial (m / p ^ h) : K) * TauCeti.amiceCharCoeff p h t m = t ^ m := by
      rw [← nsmul_eq_mul, TauCeti.factorial_smul_amiceCharCoeff]
    rw [smul_eq_mul, ← hfac]
    ring
  have hsum_eval :
      HasSum (fun m ↦ (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).coeff m • t ^ m)
        ((TauCeti.LocallyAnalyticDistribution.amiceTransform μ).evalAt t) :=
    (TauCeti.LocallyAnalyticDistribution.onOpenDisc_amiceTransform μ).hasSum_evalAt
      (ht.trans (TauCeti.amiceRadius_lt_one h))
  exact hsum_stage.unique hsum_eval

/-- Matrix version of the character integral identity: evaluating `matrixAmiceTransform μ` entrywise
at $t$ with $\|t\| < r_h$ agrees with integrating the character $(1 + t)^x$ against $\mu$. -/
theorem matrix_stage_addCharExpansion_eq_evalAt {ι κ : Type*}
    (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K))
    {h : ℕ} {t : K} (ht : ‖t‖ < TauCeti.amiceRadius p h) :
    (Matrix.of fun i j ↦
        TauCeti.LocallyAnalyticDistribution.stage h (μ i j)
          (TauCeti.AnalyticStage.addCharExpansion p h t ht)) =
      (matrixAmiceTransform μ).map fun F ↦ F.evalAt t := by
  ext i j
  exact stage_addCharExpansion_eq_evalAt (μ i j) ht

/-! ### Cyclotomic characters at $p^n$-th roots of unity and Fourier inversion -/

omit [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K] in
private theorem isSMulRegular_padicInt_prime : IsSMulRegular K (p : ℤ_[p]) := by
  intro x y hxy
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ_[p] K).injective
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hmul : (p : K) * x = (p : K) * y := by
    simpa only [Algebra.smul_def, map_natCast] using hxy
  exact mul_left_cancel₀ hp0 hmul

omit [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [CompleteSpace K] in
/-- Any $p^n$-th root of unity $\zeta \in K$ satisfies $\|\zeta - 1\| < r_n$. -/
theorem norm_sub_one_lt_amiceRadius_of_pow_eq_one {n : ℕ} {ζ : K} (hζ : ζ ^ (p ^ n) = 1) :
    ‖ζ - 1‖ < TauCeti.amiceRadius p n := by
  refine (TauCeti.norm_one_add_pow_sub_one_lt_iff (p := p) (h := n) (t := ζ - 1)).mp ?_
  rw [add_sub_cancel, hζ, sub_self, norm_zero]
  exact TauCeti.amiceRadius_pos 0

/-- Expansion of a finite-order cyclotomic character $x \mapsto \zeta^x$ ($\zeta^{p^n} = 1$) in
the stage-$n$ indicator basis of cosets modulo $p^n$. -/
theorem addCharExpansion_sub_one_eq_sum_ballStageIndicator {n : ℕ} {ζ : K}
    (hζ : ζ ^ (p ^ n) = 1) :
    TauCeti.AnalyticStage.addCharExpansion p n (ζ - 1)
        (norm_sub_one_lt_amiceRadius_of_pow_eq_one hζ) =
      ∑ a : ZMod (p ^ n), ζ ^ a.val • ZeroAtInftyContinuousMap.single (a, 0) (1 : K) := by
  set ht := norm_sub_one_lt_amiceRadius_of_pow_eq_one hζ
  have hr : Tendsto ((ζ - 1) ^ ·) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (ht.trans (TauCeti.amiceRadius_lt_one n))
  let κ : AddChar ℤ_[p] K := PadicInt.addChar_of_value_at_one (ζ - 1) hr
  have hκ_eq : ⇑(TauCeti.AnalyticStage.eval K
      (TauCeti.AnalyticStage.addCharExpansion p n (ζ - 1) ht)) = κ :=
    TauCeti.AnalyticStage.eval_addCharExpansion K ht hr
  have hκ_cont : Continuous κ := by
    rw [← hκ_eq]
    exact (TauCeti.AnalyticStage.eval K _).continuous
  have hκ_one : κ 1 = ζ := by
    change PadicInt.addChar_of_value_at_one (ζ - 1) hr 1 = ζ
    rw [PadicInt.addChar_of_value_at_one_def, add_sub_cancel]
  have hκ_nat (m : ℕ) : κ (m : ℤ_[p]) = ζ ^ m := by
    rw [← nsmul_one m, AddChar.map_nsmul_eq_pow, hκ_one]
  have hκ_pow_mul (w : ℤ_[p]) : κ ((p : ℤ_[p]) ^ n * w) = 1 := by
    have heq : (fun z : ℤ_[p] ↦ κ ((p : ℤ_[p]) ^ n * z)) = fun _ ↦ (1 : K) := by
      refine PadicInt.denseRange_natCast.equalizer
        (hκ_cont.comp (continuous_const.mul continuous_id)) continuous_const ?_
      ext m
      change κ ((p : ℤ_[p]) ^ n * (m : ℤ_[p])) = 1
      rw [← Nat.cast_pow, ← Nat.cast_mul, hκ_nat, pow_mul, hζ, one_pow]
    exact congrFun heq w
  refine TauCeti.AnalyticStage.eval_injective K isSMulRegular_padicInt_prime ?_
  ext x
  have hlhs : TauCeti.AnalyticStage.eval K
      (TauCeti.AnalyticStage.addCharExpansion p n (ζ - 1) ht) x =
      ζ ^ (PadicInt.toZModPow n x).val := by
    rw [congrFun hκ_eq x]
    have hx := PadicInt.natCast_val_toZModPow_add_mul_snd_discHomeomorph_symm n x
    conv_lhs => rw [← hx]
    rw [AddChar.map_add_eq_mul, hκ_nat, hκ_pow_mul, mul_one]
  rw [hlhs, map_sum]
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, map_smul, ContinuousMap.coe_smul,
    Pi.smul_apply, smul_eq_mul, ← ballStageIndicator_natCast_val K n,
    eval_ballStageIndicator_apply, map_natCast, ZMod.natCast_zmod_val]
  simp

/-- At any $p^n$-th root of unity $\zeta \in K$, the Amice--Mahler transform evaluates to the
finite Fourier sum $\sum_{a \in \mathbb{Z}/p^n\mathbb{Z}} \zeta^a \mu(a + p^n \mathbb{Z}_p)$. -/
theorem evalAt_amiceTransform_sub_one_eq_sum_evalBall
    (μ : TauCeti.LocallyAnalyticDistribution p K) {n : ℕ} {ζ : K} (hζ : ζ ^ (p ^ n) = 1) :
    (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).evalAt (ζ - 1) =
      ∑ a : ZMod (p ^ n), ζ ^ a.val * evalBall μ (a.val : ℤ_[p]) n := by
  rw [← stage_addCharExpansion_eq_evalAt μ (norm_sub_one_lt_amiceRadius_of_pow_eq_one hζ),
    addCharExpansion_sub_one_eq_sum_ballStageIndicator hζ, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← ballStageIndicator_natCast_val K n a, evalBall_eq_stage]

/-- Matrix version of `evalAt_amiceTransform_sub_one_eq_sum_evalBall`. -/
theorem matrix_evalAt_amiceTransform_sub_one_eq_sum_matrixEvalBall {ι κ : Type*}
    (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K)) {n : ℕ} {ζ : K}
    (hζ : ζ ^ (p ^ n) = 1) :
    ((matrixAmiceTransform μ).map fun F ↦ F.evalAt (ζ - 1)) =
      ∑ a : ZMod (p ^ n), ζ ^ a.val • matrixEvalBall μ (a.val : ℤ_[p]) n := by
  ext i j
  simp [evalAt_amiceTransform_sub_one_eq_sum_evalBall (μ i j) hζ, Matrix.sum_apply]

omit [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] in
/-- Orthogonality of characters over `Polynomial.nthRootsFinset (p ^ n) (1 : K)` when $K$ contains
a primitive $p^n$-th root of unity. -/
theorem sum_nthRootsFinset_pow_mul_inv_pow {n : ℕ} {ζ₀ : K}
    (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ n)) (c a : ZMod (p ^ n)) :
    (∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K), ζ ^ c.val * (ζ⁻¹) ^ a.val) =
      if c = a then (p : K) ^ n else 0 := by
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  let S := Polynomial.nthRootsFinset (p ^ n) (1 : K)
  by_cases hca : c = a
  · subst hca
    have hcard : Finset.card S = p ^ n := by
      have hprod := Polynomial.X_pow_sub_one_eq_prod hpos hζ₀
      have hdeg := congrArg Polynomial.natDegree hprod
      rw [← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C,
        Polynomial.natDegree_prod_of_monic _ _ fun ζ _ ↦ Polynomial.monic_X_sub_C ζ] at hdeg
      simpa using hdeg.symm
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hterm : ∀ ζ ∈ S, ζ ^ c.val * (ζ⁻¹) ^ c.val = 1 := by
      intro ζ hζS
      have hζ1 : ζ ^ (p ^ n) = 1 := (Polynomial.mem_nthRootsFinset hpos 1).mp hζS
      have hζ0' : ζ ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow hpos.ne'] at hζ1
        exact zero_ne_one hζ1
      rw [← mul_pow, mul_inv_cancel₀ hζ0', one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_one, Nat.cast_pow]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hca]
    let ξ : K := ζ₀ ^ c.val * (ζ₀⁻¹) ^ a.val
    have hζ₀_ne : ζ₀ ≠ 0 := hζ₀.ne_zero hpos.ne'
    have hξ_ne : ξ ≠ 1 := by
      intro hξ1
      have hpow_eq : ζ₀ ^ c.val = ζ₀ ^ a.val := by
        calc ζ₀ ^ c.val
            = ξ * ζ₀ ^ a.val := by
                dsimp only [ξ]
                rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ₀_ne, one_pow, mul_one]
          _ = ζ₀ ^ a.val := by rw [hξ1, one_mul]
      have hval_eq : c.val = a.val := by
        have hne : p ^ n ≠ 0 := hpos.ne'
        have : NeZero (p ^ n) := ⟨hne⟩
        exact hζ₀.pow_inj (ZMod.val_lt c) (ZMod.val_lt a) hpow_eq
      exact hca (ZMod.val_injective (p ^ n) hval_eq)
    have hshift : (∑ ζ ∈ S, ζ ^ c.val * (ζ⁻¹) ^ a.val) =
        ξ * ∑ ζ ∈ S, ζ ^ c.val * (ζ⁻¹) ^ a.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun ζ ↦ ζ₀⁻¹ * ζ) (fun ζ ↦ ζ₀ * ζ) ?_ ?_ ?_ ?_ ?_
      · intro ζ hζS
        rw [Polynomial.mem_nthRootsFinset hpos] at hζS ⊢
        rw [mul_pow, inv_pow, hζ₀.pow_eq_one, inv_one, hζS, one_mul]
      · intro ζ hζS
        rw [Polynomial.mem_nthRootsFinset hpos] at hζS ⊢
        rw [mul_pow, hζ₀.pow_eq_one, hζS, one_mul]
      · intro ζ _; exact mul_inv_cancel_left₀ hζ₀_ne ζ
      · intro ζ _; exact inv_mul_cancel_left₀ hζ₀_ne ζ
      · intro ζ _
        dsimp only [ξ]
        rw [mul_inv_rev, inv_inv, mul_pow, mul_pow]
        calc ζ ^ c.val * (ζ⁻¹) ^ a.val
            = (ζ₀ ^ c.val * ζ₀⁻¹ ^ c.val) * (ζ₀⁻¹ ^ a.val * ζ₀ ^ a.val) *
                (ζ ^ c.val * (ζ⁻¹) ^ a.val) := by
              rw [← mul_pow, mul_inv_cancel₀ hζ₀_ne, one_pow,
                ← mul_pow, inv_mul_cancel₀ hζ₀_ne, one_pow, one_mul, one_mul]
          _ = ζ₀ ^ c.val * ζ₀⁻¹ ^ a.val *
                (ζ₀⁻¹ ^ c.val * ζ ^ c.val * (ζ⁻¹ ^ a.val * ζ₀ ^ a.val)) := by ring
    have hzero : (ξ - 1) * ∑ ζ ∈ S, ζ ^ c.val * (ζ⁻¹) ^ a.val = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hξ_ne)

/-- Stage-$n$ Fourier expansion of the ball indicator:
$\mathbf{1}_{b + p^n \mathbb{Z}_p} = \frac{1}{p^n} \sum_{\zeta \in \mu_{p^n}} \zeta^{-b} \zeta^x$
inside `TauCeti.AnalyticStage p n K`. -/
theorem ballStageIndicator_eq_inv_pow_mul_sum_addCharExpansion (b : ℤ_[p]) {n : ℕ} {ζ₀ : K}
    (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ n)) :
    ballStageIndicator p K b n =
      ((p : K) ^ n)⁻¹ •
        ∑ ζ ∈ (Polynomial.nthRootsFinset (p ^ n) (1 : K)).attach,
          ((ζ.1⁻¹) ^ (PadicInt.toZModPow n b).val) •
            TauCeti.AnalyticStage.addCharExpansion p n (ζ.1 - 1)
              (norm_sub_one_lt_amiceRadius_of_pow_eq_one
                ((Polynomial.mem_nthRootsFinset (pow_pos hp.out.pos n) 1).mp ζ.2)) := by
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ_[p] K).injective
  have hp0 : (p : K) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  let a : ZMod (p ^ n) := PadicInt.toZModPow n b
  have hsum_char :
      ∑ ζ ∈ (Polynomial.nthRootsFinset (p ^ n) (1 : K)).attach,
          ((ζ.1⁻¹) ^ a.val) •
            TauCeti.AnalyticStage.addCharExpansion p n (ζ.1 - 1)
              (norm_sub_one_lt_amiceRadius_of_pow_eq_one
                ((Polynomial.mem_nthRootsFinset hpos 1).mp ζ.2)) =
        (p : K) ^ n • ZeroAtInftyContinuousMap.single (a, 0) (1 : K) := by
    have hrewrite :
        ∑ ζ ∈ (Polynomial.nthRootsFinset (p ^ n) (1 : K)).attach,
            ((ζ.1⁻¹) ^ a.val) •
              TauCeti.AnalyticStage.addCharExpansion p n (ζ.1 - 1)
                (norm_sub_one_lt_amiceRadius_of_pow_eq_one
                  ((Polynomial.mem_nthRootsFinset hpos 1).mp ζ.2)) =
          ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K),
            ∑ c : ZMod (p ^ n),
              (ζ ^ c.val * (ζ⁻¹) ^ a.val) • ZeroAtInftyContinuousMap.single (c, 0) (1 : K) := by
      rw [← Finset.sum_attach (Polynomial.nthRootsFinset (p ^ n) (1 : K))]
      refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      have hζ1 : ζ.1 ^ (p ^ n) = 1 := (Polynomial.mem_nthRootsFinset hpos 1).mp ζ.2
      rw [addCharExpansion_sub_one_eq_sum_ballStageIndicator hζ1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [smul_smul, mul_comm (ζ.1 ^ c.val)]
    rw [hrewrite, Finset.sum_comm]
    have hcoeff : ∀ c : ZMod (p ^ n),
        (∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K),
          (ζ ^ c.val * (ζ⁻¹) ^ a.val) • ZeroAtInftyContinuousMap.single (c, 0) (1 : K)) =
          if c = a then (p : K) ^ n • ZeroAtInftyContinuousMap.single (a, 0) (1 : K) else 0 := by
      intro c
      rw [← Finset.sum_smul, sum_nthRootsFinset_pow_mul_inv_pow hζ₀ c a]
      split_ifs with hca
      · subst hca; rfl
      · rw [zero_smul]
    rw [Finset.sum_congr rfl fun c _ ↦ hcoeff c]
    simp
  rw [hsum_char, smul_smul, inv_mul_cancel₀ hp0, one_smul, ballStageIndicator_def]

/-- Locally analytic Fourier expansion of the ball indicator:
$\mathbf{1}_{b + p^n \mathbb{Z}_p} = \frac{1}{p^n} \sum_{\zeta \in \mu_{p^n}} \zeta^{-b} \zeta^x$
inside `TauCeti.LocallyAnalytic p K K`. -/
theorem ballIndicator_eq_inv_pow_mul_sum (b : ℤ_[p]) {n : ℕ} {ζ₀ : K}
    (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ n)) :
    ballIndicator p K b n =
      ((p : K) ^ n)⁻¹ •
        ∑ ζ ∈ (Polynomial.nthRootsFinset (p ^ n) (1 : K)).attach,
          ((ζ.1⁻¹) ^ (PadicInt.toZModPow n b).val) •
            TauCeti.LocallyAnalytic.ofStage K n
              (TauCeti.AnalyticStage.addCharExpansion p n (ζ.1 - 1)
                (norm_sub_one_lt_amiceRadius_of_pow_eq_one
                  ((Polynomial.mem_nthRootsFinset (pow_pos hp.out.pos n) 1).mp ζ.2))) := by
  rw [ballIndicator_def, ballStageIndicator_eq_inv_pow_mul_sum_addCharExpansion b hζ₀,
    map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [map_smul]

/-- Finite Fourier inversion expressing $\mu(b + p^n \mathbb{Z}_p)$ as
$\frac{1}{p^n} \sum_{\zeta \in \mu_{p^n}} \zeta^{-b} A_\mu(\zeta - 1)$ whenever $K$ contains a
primitive $p^n$-th root of unity. -/
theorem evalBall_eq_inv_pow_mul_sum_evalAt_amiceTransform
    (μ : TauCeti.LocallyAnalyticDistribution p K) (b : ℤ_[p]) {n : ℕ} {ζ₀ : K}
    (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ n)) :
    evalBall μ b n =
      ((p : K) ^ n)⁻¹ *
        ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K),
          (ζ⁻¹) ^ (PadicInt.toZModPow n b).val *
            (TauCeti.LocallyAnalyticDistribution.amiceTransform μ).evalAt (ζ - 1) := by
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  rw [evalBall_def, ballIndicator_eq_inv_pow_mul_sum b hζ₀, map_smul, map_sum, smul_eq_mul]
  congr 1
  rw [← Finset.sum_attach (Polynomial.nthRootsFinset (p ^ n) (1 : K))]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  have hζ1 : ζ.1 ^ (p ^ n) = 1 := (Polynomial.mem_nthRootsFinset hpos 1).mp ζ.2
  rw [map_smul, smul_eq_mul, ← TauCeti.LocallyAnalyticDistribution.stage_apply,
    stage_addCharExpansion_eq_evalAt μ (norm_sub_one_lt_amiceRadius_of_pow_eq_one hζ1)]

/-- Matrix version of `evalBall_eq_inv_pow_mul_sum_evalAt_amiceTransform`. -/
theorem matrixEvalBall_eq_inv_pow_mul_sum_evalAt_amiceTransform {ι κ : Type*}
    (μ : Matrix ι κ (TauCeti.LocallyAnalyticDistribution p K)) (b : ℤ_[p]) {n : ℕ} {ζ₀ : K}
    (hζ₀ : IsPrimitiveRoot ζ₀ (p ^ n)) :
    matrixEvalBall μ b n =
      ((p : K) ^ n)⁻¹ •
        ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K),
          ((ζ⁻¹) ^ (PadicInt.toZModPow n b).val) •
            ((matrixAmiceTransform μ).map fun F ↦ F.evalAt (ζ - 1)) := by
  ext i j
  simp only [matrixEvalBall_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply,
    matrixAmiceTransform_apply, smul_eq_mul]
  rw [evalBall_eq_inv_pow_mul_sum_evalAt_amiceTransform (μ i j) b hζ₀]

end CharacterIntegral

end Papers.arxiv_2211_08334

end
