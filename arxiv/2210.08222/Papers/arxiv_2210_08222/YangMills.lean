/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vaclav Zatloukal and Simon Vedl, "The role of shape operator in gauge theories",
arXiv:2210.08222, https://arxiv.org/abs/2210.08222, DOI: 10.1142/S0219887824502712.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2210_08222.CoordCalculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Yang-Mills Shape Operator, Rotating Blade, and Gauge Invariance

This module formalizes Section 1 (Eqs. (1)–(3)) and Section 3 (Eqs. (8)–(14), footnote 6) of
Zatloukal and Vedl (`arXiv:2210.08222`). Cartan-decomposition gauge fixing (Eqs. (15)–(16)) and
Section 3.1 (*Shape gauge*, Eqs. (17)–(18)) live in `ShapeGauge.lean`.

* Standard $U(n)$ gauge theory on $\mathbb{R}^d$: covariant derivative
  $D_\mu \psi = \partial_\mu \psi + i A_\mu \psi$ (Eq. (1)), adjoint covariant derivative
  $D_\mu M = \partial_\mu M + i [A_\mu, M]$ (footnote 6), and curvature / field strength
  $F_{\mu\nu} = \partial_\mu A_\nu - \partial_\nu A_\mu + i[A_\mu, A_\nu] = -i[D_\mu, D_\nu]$
  (Eq. (2)), together with its Abelian ($n = 1$) Faraday tensor specialization
  $F_{\mu\nu} = \partial_\mu A_\nu - \partial_\nu A_\mu$.
* Universal-connection frame $V : \mathbb{R}^d \to \mathbb{C}^{N \times n}$ satisfying
  $V^\dagger V = I_n$ and $V^\dagger \partial_\mu V = i A_\mu$ (Eq. (3)): Hermiticity of
  $A_\mu$ and $\mathfrak{u}(n)$ skew-Hermiticity of $i A_\mu$, lifting of the covariant
  derivative $D_\mu \psi = V^\dagger \partial_\mu (V \psi)$ (Eq. (8)), projector $P = V V^\dagger$,
  normal projector $P_\perp = I_N - P$, rotating blade $R = 2P - I_N$, ambient covariant
  derivative
  $\mathcal{D}_\mu \Psi = P \partial_\mu (P \Psi) + P_\perp \partial_\mu (P_\perp \Psi)
  = \partial_\mu \Psi + i S_\mu \Psi$ (Eq. (9)), and Yang-Mills shape operator
  $S_\mu = -\tfrac{i}{2} R \partial_\mu R$ (Eq. (10)).
* Reduction $\mathcal{D}_\mu (V \psi) = V D_\mu \psi$, Hermiticity of $S_\mu$, anticommutation
  $R S_\mu = -S_\mu R$, covariant constancy $\mathcal{D}_\mu R = 0$, integrability equation
  $\partial_\mu S_\nu - \partial_\nu S_\mu = -2i[S_\mu, S_\nu]$ (Eq. (12)) and its covariant
  form $\mathcal{D}_\mu S_\nu = \mathcal{D}_\nu S_\mu$ (Eq. (13)), and the four-way curvature
  identity
  $\Omega_{\mu\nu} = -i[\mathcal{D}_\mu, \mathcal{D}_\nu] = -i[S_\mu, S_\nu] =
  -\tfrac{i}{4}[\partial_\mu R, \partial_\nu R] = -i[\partial_\mu P, \partial_\nu P]$ (Eq. (11)).
* Small $U(n)$ gauge transformations $\psi' = u \psi$, $A'_\mu = u A_\mu u^\dagger -
  i u \partial_\mu u^\dagger$, $F'_{\mu\nu} = u F_{\mu\nu} u^\dagger$, $V' = V u^\dagger$
  (Eq. (14)), and $M' = u M u^\dagger$ (footnote 6), compatibility with Eq. (3), covariance of
  $D_\mu$ on fundamental and adjoint fields, and manifest gauge invariance of $P$, $R$,
  $S_\mu$, $\mathcal{D}_\mu$, $\Omega_{\mu\nu}$, and the lifted matter field $\Psi = V \psi$.

## Main declarations

* `Papers.arxiv_2210_08222.YangMills.covDeriv`,
  `Papers.arxiv_2210_08222.YangMills.adjCovDeriv`,
  `Papers.arxiv_2210_08222.YangMills.fieldStrength`,
  `Papers.arxiv_2210_08222.YangMills.fieldStrength_fin1`,
  `Papers.arxiv_2210_08222.YangMills.neg_I_smul_covDeriv_comm`: Eqs. (1), (2), and footnote 6.
* `Papers.arxiv_2210_08222.YangMills.potOfFrame`,
  `Papers.arxiv_2210_08222.YangMills.I_smul_potOfFrame_skewHermitian`,
  `Papers.arxiv_2210_08222.YangMills.proj`,
  `Papers.arxiv_2210_08222.YangMills.rotatingBlade`,
  `Papers.arxiv_2210_08222.YangMills.shapeOp`,
  `Papers.arxiv_2210_08222.YangMills.ambientCovDeriv`,
  `Papers.arxiv_2210_08222.YangMills.ambientAdjCovDeriv`,
  `Papers.arxiv_2210_08222.YangMills.ambientCurvature`,
  `Papers.arxiv_2210_08222.YangMills.neg_I_smul_ambientCovDeriv_comm`: Eqs. (3), (8)–(11).
* `Papers.arxiv_2210_08222.YangMills.gaugeTransformPot`,
  `Papers.arxiv_2210_08222.YangMills.gaugeTransformFrame`,
  `Papers.arxiv_2210_08222.YangMills.gaugeTransformMat`,
  `Papers.arxiv_2210_08222.YangMills.ambientCovDeriv_gaugeTransform`,
  `Papers.arxiv_2210_08222.YangMills.adjCovDeriv_gaugeTransform`:
  Eq. (14), footnote 6, and gauge invariance theorems.

## Source correspondence

* `ShapeOp.tex` (Section 1 Eqs. `\label{CovDerYM}`; Section 3 `\label{sec:ShapeOpYM}`,
  Eqs. `\label{CovDerV}`,
  (12)–(14), footnote 5, footnote 6).

## Formalization Notes

None (in this module; Cartan-decomposition uniqueness in Section 3 is treated in `ShapeGauge.lean`).
-/

@[expose] public section

open Matrix Complex
open scoped Matrix Matrix.Norms.Elementwise ContDiff

namespace Papers.arxiv_2210_08222.YangMills

variable {d : ℕ}

/-! ### Standard Yang-Mills covariant derivative and curvature (Section 1, Eqs. 1–2) -/

section StandardYM

variable {κ : Type*} [Fintype κ]

/-- Yang-Mills covariant derivative `D_μ ψ = ∂_μ ψ + i A_μ ψ` on `ℂ^n`-valued fields (Eq. 1). -/
noncomputable def covDeriv (A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ) (μ : Fin d)
    (ψ : (Fin d → ℝ) → (κ → ℂ)) (x : Fin d → ℝ) : κ → ℂ :=
  partialDeriv μ ψ x + (I : ℂ) • (A μ x *ᵥ ψ x)

/-- Adjoint Yang-Mills covariant derivative `D_μ M = ∂_μ M + i [A_μ, M]` on matrix-valued fields
(footnote 6). -/
noncomputable def adjCovDeriv (A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ) (μ : Fin d)
    (M : (Fin d → ℝ) → Matrix κ κ ℂ) (x : Fin d → ℝ) : Matrix κ κ ℂ :=
  partialDeriv μ M x + (I : ℂ) • matComm (A μ x) (M x)

/-- Yang-Mills field strength / curvature two-form components
`F_{μν} = ∂_μ A_ν - ∂_ν A_μ + i [A_μ, A_ν]` (Eq. 2). -/
noncomputable def fieldStrength (A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ)
    (μ ν : Fin d) (x : Fin d → ℝ) : Matrix κ κ ℂ :=
  partialDeriv μ (A ν) x - partialDeriv ν (A μ) x + (I : ℂ) • matComm (A μ x) (A ν x)

theorem covDeriv_def (A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ) (μ : Fin d)
    (ψ : (Fin d → ℝ) → (κ → ℂ)) (x : Fin d → ℝ) :
    covDeriv A μ ψ x = partialDeriv μ ψ x + (I : ℂ) • (A μ x *ᵥ ψ x) := rfl

theorem adjCovDeriv_def (A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ) (μ : Fin d)
    (M : (Fin d → ℝ) → Matrix κ κ ℂ) (x : Fin d → ℝ) :
    adjCovDeriv A μ M x = partialDeriv μ M x + (I : ℂ) • matComm (A μ x) (M x) := rfl

theorem fieldStrength_def (A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ)
    (μ ν : Fin d) (x : Fin d → ℝ) :
    fieldStrength A μ ν x =
      partialDeriv μ (A ν) x - partialDeriv ν (A μ) x + (I : ℂ) • matComm (A μ x) (A ν x) := rfl

/-- In the Abelian case `n = 1` (electromagnetism), the field strength reduces to the Faraday
tensor `F_{μν} = ∂_μ A_ν - ∂_ν A_μ` (Section 1, right after Eq. 2). -/
theorem fieldStrength_fin1 (A : Fin d → (Fin d → ℝ) → Matrix (Fin 1) (Fin 1) ℂ)
    (μ ν : Fin d) (x : Fin d → ℝ) :
    fieldStrength A μ ν x 0 0 =
      partialDeriv μ (A ν) x 0 0 - partialDeriv ν (A μ) x 0 0 := by
  simp only [fieldStrength, matComm_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, smul_eq_mul, mul_comm, sub_self,
    mul_zero, add_zero]

/-- Field strength is antisymmetric: `F_{μν} = -F_{νμ}`. -/
theorem fieldStrength_antisymm (A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ)
    (μ ν : Fin d) (x : Fin d → ℝ) :
    fieldStrength A μ ν x = -fieldStrength A ν μ x := by
  simp only [fieldStrength, matComm_antisymm (A μ x) (A ν x), smul_neg]
  abel

/-- If `A_μ` is Hermitian near `x`, then `F_{μν}` is Hermitian at `x`. -/
theorem fieldStrength_conjTranspose {A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ}
    {x : Fin d → ℝ} (hA : ∀ α, DifferentiableAt ℝ (A α) x)
    (hHerm : ∀ α, ∀ᶠ y in nhds x, (A α y)ᴴ = A α y) (μ ν : Fin d) :
    (fieldStrength A μ ν x)ᴴ = fieldStrength A μ ν x := by
  have hHμ : (A μ x)ᴴ = A μ x := (hHerm μ).self_of_nhds
  have hHν : (A ν x)ᴴ = A ν x := (hHerm ν).self_of_nhds
  have hdμ : (partialDeriv μ (A ν) x)ᴴ = partialDeriv μ (A ν) x := by
    rw [← partialDeriv_conjTranspose (hA ν) μ, partialDeriv_congr_of_eventuallyEq (hHerm ν) μ]
  have hdν : (partialDeriv ν (A μ) x)ᴴ = partialDeriv ν (A μ) x := by
    rw [← partialDeriv_conjTranspose (hA μ) ν, partialDeriv_congr_of_eventuallyEq (hHerm μ) ν]
  simp only [fieldStrength, matComm_def, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, star_def, Complex.conj_I,
    hdμ, hdν, hHμ, hHν, neg_smul, smul_sub]
  abel

/-- Eq. (2): commutator of covariant derivatives equals `i F_{μν}`, i.e.
`-i [D_μ, D_ν] ψ = F_{μν} ψ`. -/
theorem neg_I_smul_covDeriv_comm {A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ}
    {ψ : (Fin d → ℝ) → (κ → ℂ)} {x : Fin d → ℝ} {μ ν : Fin d}
    (hAμ : DifferentiableAt ℝ (A μ) x) (hAν : DifferentiableAt ℝ (A ν) x)
    (hψ : ContDiffAt ℝ 2 ψ x) :
    (-I : ℂ) • (covDeriv A μ (covDeriv A ν ψ) x - covDeriv A ν (covDeriv A μ ψ) x) =
      fieldStrength A μ ν x *ᵥ ψ x := by
  have hψdiff : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by simp)
  have hdψ : ∀ α : Fin d, DifferentiableAt ℝ (partialDeriv α ψ) x := fun α ↦
    differentiableAt_partialDeriv hψ α
  have hIAμ : DifferentiableAt ℝ (fun y ↦ (I : ℂ) • (A μ y *ᵥ ψ y)) x :=
    (differentiableAt_mulVec hAμ hψdiff).const_smul (I : ℂ)
  have hIAν : DifferentiableAt ℝ (fun y ↦ (I : ℂ) • (A ν y *ᵥ ψ y)) x :=
    (differentiableAt_mulVec hAν hψdiff).const_smul (I : ℂ)
  have hμν : covDeriv A μ (covDeriv A ν ψ) x =
      partialDeriv μ (partialDeriv ν ψ) x +
        (I : ℂ) • (partialDeriv μ (A ν) x *ᵥ ψ x) +
        (I : ℂ) • (A ν x *ᵥ partialDeriv μ ψ x) +
        (I : ℂ) • (A μ x *ᵥ partialDeriv ν ψ x) -
        (A μ x * A ν x) *ᵥ ψ x := by
    change partialDeriv μ (fun y ↦ partialDeriv ν ψ y + (I : ℂ) • (A ν y *ᵥ ψ y)) x +
      (I : ℂ) • (A μ x *ᵥ (partialDeriv ν ψ x + (I : ℂ) • (A ν x *ᵥ ψ x))) = _
    rw [partialDeriv_add (hdψ ν) hIAν μ,
      partialDeriv_const_smul (I : ℂ) (differentiableAt_mulVec hAν hψdiff) μ,
      partialDeriv_mulVec hAν hψdiff μ,
      smul_add, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul,
      Complex.I_mul_I, neg_one_smul, Matrix.mulVec_mulVec]
    abel
  have hνμ : covDeriv A ν (covDeriv A μ ψ) x =
      partialDeriv ν (partialDeriv μ ψ) x +
        (I : ℂ) • (partialDeriv ν (A μ) x *ᵥ ψ x) +
        (I : ℂ) • (A μ x *ᵥ partialDeriv ν ψ x) +
        (I : ℂ) • (A ν x *ᵥ partialDeriv μ ψ x) -
        (A ν x * A μ x) *ᵥ ψ x := by
    change partialDeriv ν (fun y ↦ partialDeriv μ ψ y + (I : ℂ) • (A μ y *ᵥ ψ y)) x +
      (I : ℂ) • (A ν x *ᵥ (partialDeriv μ ψ x + (I : ℂ) • (A μ x *ᵥ ψ x))) = _
    rw [partialDeriv_add (hdψ μ) hIAμ ν,
      partialDeriv_const_smul (I : ℂ) (differentiableAt_mulVec hAμ hψdiff) ν,
      partialDeriv_mulVec hAμ hψdiff ν,
      smul_add, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul,
      Complex.I_mul_I, neg_one_smul, Matrix.mulVec_mulVec]
    abel
  rw [hμν, hνμ, partialDeriv_comm hψ μ ν]
  have hdiff :
      (partialDeriv ν (partialDeriv μ ψ) x + (I : ℂ) • (partialDeriv μ (A ν) x *ᵥ ψ x) +
        (I : ℂ) • (A ν x *ᵥ partialDeriv μ ψ x) + (I : ℂ) • (A μ x *ᵥ partialDeriv ν ψ x) -
        (A μ x * A ν x) *ᵥ ψ x) -
      (partialDeriv ν (partialDeriv μ ψ) x + (I : ℂ) • (partialDeriv ν (A μ) x *ᵥ ψ x) +
        (I : ℂ) • (A μ x *ᵥ partialDeriv ν ψ x) + (I : ℂ) • (A ν x *ᵥ partialDeriv μ ψ x) -
        (A ν x * A μ x) *ᵥ ψ x) =
      (I : ℂ) • ((partialDeriv μ (A ν) x - partialDeriv ν (A μ) x) *ᵥ ψ x) -
        matComm (A μ x) (A ν x) *ᵥ ψ x := by
    simp only [matComm_def, Matrix.sub_mulVec, smul_sub]
    abel
  rw [hdiff, smul_sub, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
    fieldStrength, Matrix.add_mulVec, Matrix.smul_mulVec, neg_smul, sub_neg_eq_add]

end StandardYM

/-! ### Frame `V`, projector `P`, rotating blade `R`, and shape operator `S_μ` -/

section FrameOperators

variable {ι κ : Type*} [Fintype κ]

/-- The gauge potential associated with an isometric frame `V : ℝ^d → ℂ^{N × n}` via Eq. (3):
`A_μ = -i V† ∂_μ V`, so that `i A_μ = V† ∂_μ V`. -/
noncomputable def potOfFrame [Fintype ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ) (μ : Fin d)
    (x : Fin d → ℝ) : Matrix κ κ ℂ :=
  (-I : ℂ) • ((V x)ᴴ * partialDeriv μ V x)

/-- Projector `P = V V†` onto the `n`-dimensional subspace spanned by the columns of `V`. -/
def proj (V : (Fin d → ℝ) → Matrix ι κ ℂ) (x : Fin d → ℝ) : Matrix ι ι ℂ :=
  V x * (V x)ᴴ

/-- Normal projector `P_⊥ = I - P` onto the orthogonal complement of the rotating blade. -/
def normalProj [DecidableEq ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ) (x : Fin d → ℝ) :
    Matrix ι ι ℂ :=
  1 - proj V x

/-- Yang-Mills rotating blade `R = 2 P - I = 2 V V† - I`. -/
def rotatingBlade [DecidableEq ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ) (x : Fin d → ℝ) :
    Matrix ι ι ℂ :=
  (2 : ℂ) • proj V x - 1

/-- Yang-Mills shape operator `S_μ = -(i/2) R ∂_μ R` (Eq. 10). -/
noncomputable def shapeOp [Fintype ι] [DecidableEq ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ)
    (μ : Fin d) (x : Fin d → ℝ) : Matrix ι ι ℂ :=
  (-(I / 2) : ℂ) • (rotatingBlade V x * partialDeriv μ (rotatingBlade V) x)

/-- Ambient covariant derivative `𝒟_μ Ψ = ∂_μ Ψ + i S_μ Ψ` on `ℂ^N`-valued fields (Eq. 9). -/
noncomputable def ambientCovDeriv [Fintype ι] [DecidableEq ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ)
    (μ : Fin d) (Ψ : (Fin d → ℝ) → (ι → ℂ)) (x : Fin d → ℝ) : ι → ℂ :=
  covDeriv (shapeOp V) μ Ψ x

/-- Ambient adjoint covariant derivative `𝒟_μ M = ∂_μ M + i [S_μ, M]` on `ℂ^{N × N}`-valued
fields. -/
noncomputable def ambientAdjCovDeriv [Fintype ι] [DecidableEq ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ)
    (μ : Fin d) (M : (Fin d → ℝ) → Matrix ι ι ℂ) (x : Fin d → ℝ) : Matrix ι ι ℂ :=
  adjCovDeriv (shapeOp V) μ M x

/-- Ambient curvature `Ω_{μν} = ∂_μ S_ν - ∂_ν S_μ + i [S_μ, S_ν]` of `𝒟_μ` (Eq. 11). -/
noncomputable def ambientCurvature [Fintype ι] [DecidableEq ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ)
    (μ ν : Fin d) (x : Fin d → ℝ) : Matrix ι ι ℂ :=
  fieldStrength (shapeOp V) μ ν x

theorem potOfFrame_def [Fintype ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ) (μ : Fin d)
    (x : Fin d → ℝ) :
    potOfFrame V μ x = (-I : ℂ) • ((V x)ᴴ * partialDeriv μ V x) := rfl

theorem proj_def (V : (Fin d → ℝ) → Matrix ι κ ℂ) (x : Fin d → ℝ) :
    proj V x = V x * (V x)ᴴ := rfl

theorem normalProj_def [DecidableEq ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ) (x : Fin d → ℝ) :
    normalProj V x = 1 - proj V x := rfl

theorem rotatingBlade_def [DecidableEq ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ) (x : Fin d → ℝ) :
    rotatingBlade V x = (2 : ℂ) • proj V x - 1 := rfl

theorem shapeOp_def [Fintype ι] [DecidableEq ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ) (μ : Fin d)
    (x : Fin d → ℝ) :
    shapeOp V μ x =
      (-(I / 2) : ℂ) • (rotatingBlade V x * partialDeriv μ (rotatingBlade V) x) := rfl

theorem ambientCovDeriv_def [Fintype ι] [DecidableEq ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ)
    (μ : Fin d) (Ψ : (Fin d → ℝ) → (ι → ℂ)) (x : Fin d → ℝ) :
    ambientCovDeriv V μ Ψ x = covDeriv (shapeOp V) μ Ψ x := rfl

theorem ambientAdjCovDeriv_def [Fintype ι] [DecidableEq ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ)
    (μ : Fin d) (M : (Fin d → ℝ) → Matrix ι ι ℂ) (x : Fin d → ℝ) :
    ambientAdjCovDeriv V μ M x = adjCovDeriv (shapeOp V) μ M x := rfl

theorem ambientCurvature_def [Fintype ι] [DecidableEq ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ)
    (μ ν : Fin d) (x : Fin d → ℝ) :
    ambientCurvature V μ ν x = fieldStrength (shapeOp V) μ ν x := rfl

/-- Footnote 5: `P` is uniquely recovered from the rotating blade `R = 2 P - I` via
`P = (1/2) (R + I)`. -/
theorem proj_eq_of_rotatingBlade [DecidableEq ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ)
    (x : Fin d → ℝ) :
    proj V x = (1 / 2 : ℂ) • (rotatingBlade V x + 1) := by
  ext i j
  simp only [rotatingBlade, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul]
  ring

/-- Eq. (3): `i A_μ = V† ∂_μ V` for `A_μ = potOfFrame V μ`. -/
theorem I_smul_potOfFrame [Fintype ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ) (μ : Fin d)
    (x : Fin d → ℝ) :
    (I : ℂ) • potOfFrame V μ x = (V x)ᴴ * partialDeriv μ V x := by
  simp [potOfFrame, smul_smul]

/-- For an isometric frame `V† V = I` near `x`, `A_μ = -i V† ∂_μ V` is Hermitian. -/
theorem potOfFrame_hermitian [Fintype ι] [DecidableEq κ] {V : (Fin d → ℝ) → Matrix ι κ ℂ}
    {x : Fin d → ℝ} (hV : DifferentiableAt ℝ V x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (μ : Fin d) :
    (potOfFrame V μ x)ᴴ = potOfFrame V μ x := by
  have h0 := partialDeriv_conjTranspose_mul_self_of_unitary hV hIso μ
  have heq : (partialDeriv μ V x)ᴴ * V x = -((V x)ᴴ * partialDeriv μ V x) :=
    eq_neg_of_add_eq_zero_left h0
  rw [potOfFrame, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, heq, star_def, map_neg, Complex.conj_I, neg_neg,
    smul_neg, neg_smul]

/-- Canonical `Matrix.IsHermitian` formulation of Hermiticity of `A_μ = potOfFrame V μ x`
(Section 1, p. 1). -/
theorem potOfFrame_isHermitian [Fintype ι] [DecidableEq κ] {V : (Fin d → ℝ) → Matrix ι κ ℂ}
    {x : Fin d → ℝ} (hV : DifferentiableAt ℝ V x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (μ : Fin d) :
    (potOfFrame V μ x).IsHermitian :=
  potOfFrame_hermitian hV hIso μ

/-- Section 1 (p. 1): for an isometric frame `V† V = I` near `x`, `i A_μ(x)` is skew-Hermitian,
i.e., belongs to the unitary Lie algebra `𝔲(n) = skewAdjoint (Matrix κ κ ℂ)`. -/
theorem I_smul_potOfFrame_skewHermitian [Fintype ι] [DecidableEq κ]
    {V : (Fin d → ℝ) → Matrix ι κ ℂ} {x : Fin d → ℝ} (hV : DifferentiableAt ℝ V x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (μ : Fin d) :
    ((I : ℂ) • potOfFrame V μ x) ∈ skewAdjoint (Matrix κ κ ℂ) := by
  rw [skewAdjoint.mem_iff, star_eq_conjTranspose, Matrix.conjTranspose_smul,
    potOfFrame_hermitian hV hIso μ, star_def, Complex.conj_I, neg_smul]

end FrameOperators

/-! ### Algebraic properties of `proj V`, `normalProj V`, and `rotatingBlade V` -/

section ProjectorAlgebra

variable {ι κ : Type*} [Fintype κ]
  {V : (Fin d → ℝ) → Matrix ι κ ℂ} {x : Fin d → ℝ}

@[simp]
theorem proj_conjTranspose (V : (Fin d → ℝ) → Matrix ι κ ℂ) (x : Fin d → ℝ) :
    (proj V x)ᴴ = proj V x := by
  simp [proj, Matrix.conjTranspose_mul]

theorem proj_idempotent [Fintype ι] [DecidableEq κ] (hIso : (V x)ᴴ * V x = 1) :
    proj V x * proj V x = proj V x := by
  simp only [proj, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (V x)ᴴ (V x), hIso, Matrix.one_mul]

theorem proj_mul_frame [Fintype ι] [DecidableEq κ] (hIso : (V x)ᴴ * V x = 1) :
    proj V x * V x = V x := by
  simp [proj, Matrix.mul_assoc, hIso]

theorem normalProj_mul_frame [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (hIso : (V x)ᴴ * V x = 1) :
    normalProj V x * V x = 0 := by
  rw [normalProj, Matrix.sub_mul, Matrix.one_mul, proj_mul_frame hIso, sub_self]

theorem proj_add_normalProj [DecidableEq ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ) (x : Fin d → ℝ) :
    proj V x + normalProj V x = 1 := by
  simp [normalProj]

theorem normalProj_idempotent [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (hIso : (V x)ᴴ * V x = 1) :
    normalProj V x * normalProj V x = normalProj V x := by
  simp only [normalProj, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, proj_idempotent hIso]
  abel

theorem rotatingBlade_conjTranspose [DecidableEq ι] (V : (Fin d → ℝ) → Matrix ι κ ℂ)
    (x : Fin d → ℝ) :
    (rotatingBlade V x)ᴴ = rotatingBlade V x := by
  simp [rotatingBlade, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, proj_conjTranspose]

theorem rotatingBlade_sq [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (hIso : (V x)ᴴ * V x = 1) :
    rotatingBlade V x * rotatingBlade V x = 1 := by
  simp only [rotatingBlade, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, proj_idempotent hIso, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

theorem differentiableAt_proj [Finite ι] (hV : DifferentiableAt ℝ V x) :
    DifferentiableAt ℝ (proj V) x :=
  differentiableAt_matrix_mul hV (differentiableAt_conjTranspose hV)

theorem contDiffAt_proj [Fintype ι] {k : ℕ∞ω} (hV : ContDiffAt ℝ k V x) :
    ContDiffAt ℝ k (proj V) x :=
  contDiffAt_matrix_mul hV (contDiffAt_conjTranspose hV)

theorem differentiableAt_normalProj [Finite ι] [DecidableEq ι] (hV : DifferentiableAt ℝ V x) :
    DifferentiableAt ℝ (normalProj V) x := by
  have := Fintype.ofFinite ι
  exact (differentiableAt_const (1 : Matrix ι ι ℂ)).fun_sub (differentiableAt_proj hV)

theorem differentiableAt_rotatingBlade [Finite ι] [DecidableEq ι] (hV : DifferentiableAt ℝ V x) :
    DifferentiableAt ℝ (rotatingBlade V) x := by
  have := Fintype.ofFinite ι
  exact ((differentiableAt_proj hV).const_smul (2 : ℂ)).fun_sub
    (differentiableAt_const (1 : Matrix ι ι ℂ))

theorem contDiffAt_rotatingBlade [Fintype ι] [DecidableEq ι] {k : ℕ∞ω} (hV : ContDiffAt ℝ k V x) :
    ContDiffAt ℝ k (rotatingBlade V) x :=
  ((contDiffAt_proj hV).const_smul (2 : ℂ)).sub contDiffAt_const

theorem partialDeriv_rotatingBlade [Fintype ι] [DecidableEq ι] (hV : DifferentiableAt ℝ V x)
    (μ : Fin d) :
    partialDeriv μ (rotatingBlade V) x = (2 : ℂ) • partialDeriv μ (proj V) x := by
  have h1 : DifferentiableAt ℝ (fun y ↦ (2 : ℂ) • proj V y) x :=
    (differentiableAt_proj hV).const_smul (2 : ℂ)
  change partialDeriv μ (fun y ↦ (2 : ℂ) • proj V y - 1) x = _
  rw [partialDeriv_sub h1 (differentiableAt_const 1),
    partialDeriv_const_smul (2 : ℂ) (differentiableAt_proj hV), partialDeriv_const, sub_zero]

theorem partialDeriv_normalProj [Fintype ι] [DecidableEq ι] (hV : DifferentiableAt ℝ V x)
    (μ : Fin d) :
    partialDeriv μ (normalProj V) x = -partialDeriv μ (proj V) x := by
  change partialDeriv μ (fun y ↦ 1 - proj V y) x = _
  rw [partialDeriv_sub (differentiableAt_const 1) (differentiableAt_proj hV),
    partialDeriv_const, zero_sub]

/-- Differentiating `R^2 = I` gives `∂_μ R * R + R * ∂_μ R = 0`. -/
theorem partialDeriv_rotatingBlade_anticomm [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (hV : DifferentiableAt ℝ V x) (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (μ : Fin d) :
    partialDeriv μ (rotatingBlade V) x * rotatingBlade V x +
      rotatingBlade V x * partialDeriv μ (rotatingBlade V) x = 0 := by
  have hR := differentiableAt_rotatingBlade hV
  have hsq : ∀ᶠ y in nhds x, rotatingBlade V y * rotatingBlade V y = 1 :=
    hIso.mono fun y hy ↦ rotatingBlade_sq hy
  have h1 : partialDeriv μ (fun y ↦ rotatingBlade V y * rotatingBlade V y) x = 0 := by
    rw [partialDeriv_congr_of_eventuallyEq hsq μ, partialDeriv_const]
  rw [partialDeriv_matrix_mul hR hR μ] at h1
  exact h1

end ProjectorAlgebra

/-! ### Core Yang-Mills shape operator identities (Section 3, Eqs. 8–13) -/

section ShapeOpIdentities

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {V : (Fin d → ℝ) → Matrix ι κ ℂ} {x : Fin d → ℝ}

/-- Eq. (8): for `A_μ` solving `V† ∂_μ V = i A_μ` (`V† V = I`),
the covariant derivative lifts as `D_μ ψ = V† ∂_μ (V ψ)`. -/
theorem covDeriv_eq_frame_lift [DecidableEq κ] {A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ}
    {ψ : (Fin d → ℝ) → (κ → ℂ)} {μ : Fin d}
    (hV : DifferentiableAt ℝ V x) (hψ : DifferentiableAt ℝ ψ x)
    (hIso : (V x)ᴴ * V x = 1)
    (hVeq : (V x)ᴴ * partialDeriv μ V x = (I : ℂ) • A μ x) :
    covDeriv A μ ψ x = (V x)ᴴ *ᵥ partialDeriv μ (fun y ↦ V y *ᵥ ψ y) x := by
  rw [partialDeriv_mulVec hV hψ μ, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hIso, Matrix.one_mulVec, hVeq, Matrix.smul_mulVec, covDeriv, add_comm]

/-- Variant of Eq. (8) directly for `potOfFrame V`. -/
theorem covDeriv_potOfFrame_eq_frame_lift [DecidableEq κ] {ψ : (Fin d → ℝ) → (κ → ℂ)}
    (hV : DifferentiableAt ℝ V x) (hψ : DifferentiableAt ℝ ψ x)
    (hIso : (V x)ᴴ * V x = 1) (μ : Fin d) :
    covDeriv (potOfFrame V) μ ψ x = (V x)ᴴ *ᵥ partialDeriv μ (fun y ↦ V y *ᵥ ψ y) x :=
  covDeriv_eq_frame_lift hV hψ hIso (I_smul_potOfFrame V μ x).symm

/-- Footnote 6 (second line): adjoint covariant derivative via frame lift,
`D_μ M = V† ∂_μ(V M V†) V` when `V† V = I` and `V† ∂_μ V = i A_μ`. -/
theorem adjCovDeriv_eq_frame_lift [DecidableEq κ] {A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ}
    {M : (Fin d → ℝ) → Matrix κ κ ℂ} {μ : Fin d}
    (hV : DifferentiableAt ℝ V x) (hM : DifferentiableAt ℝ M x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1)
    (hVeq : (V x)ᴴ * partialDeriv μ V x = (I : ℂ) • A μ x) :
    adjCovDeriv A μ M x =
      (V x)ᴴ * partialDeriv μ (fun y ↦ V y * M y * (V y)ᴴ) x * V x := by
  have hIsox : (V x)ᴴ * V x = 1 := hIso.self_of_nhds
  have h0 := partialDeriv_conjTranspose_mul_self_of_unitary hV hIso μ
  have hVt : (partialDeriv μ V x)ᴴ * V x = -((I : ℂ) • A μ x) := by
    rw [eq_neg_of_add_eq_zero_left h0, hVeq]
  rw [partialDeriv_matrix_mul (differentiableAt_matrix_mul hV hM)
      (differentiableAt_conjTranspose hV) μ,
    partialDeriv_matrix_mul hV hM μ, partialDeriv_conjTranspose hV μ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have h1 : (V x)ᴴ * (partialDeriv μ V x * (M x * ((V x)ᴴ * V x))) =
      ((V x)ᴴ * partialDeriv μ V x) * M x := by
    rw [hIsox, Matrix.mul_one, Matrix.mul_assoc]
  have h2 : (V x)ᴴ * (V x * (partialDeriv μ M x * ((V x)ᴴ * V x))) = partialDeriv μ M x := by
    rw [hIsox, Matrix.mul_one, ← Matrix.mul_assoc (V x)ᴴ (V x), hIsox, Matrix.one_mul]
  have h3 : (V x)ᴴ * (V x * (M x * ((partialDeriv μ V x)ᴴ * V x))) =
      M x * ((partialDeriv μ V x)ᴴ * V x) := by
    rw [← Matrix.mul_assoc (V x)ᴴ (V x), hIsox, Matrix.one_mul]
  rw [h1, h2, h3, hVeq, hVt, adjCovDeriv, matComm_def]
  simp only [Matrix.smul_mul, Matrix.mul_neg, Matrix.mul_smul, smul_sub]
  abel

/-- Projector formula for `i S_μ`: `i S_μ = P ∂_μ P + P_⊥ ∂_μ P_⊥`. -/
theorem I_smul_shapeOp_eq_proj_formula [DecidableEq ι]
    (hV : DifferentiableAt ℝ V x) (μ : Fin d) :
    (I : ℂ) • shapeOp V μ x =
      proj V x * partialDeriv μ (proj V) x +
        normalProj V x * partialDeriv μ (normalProj V) x := by
  rw [shapeOp, smul_smul, partialDeriv_rotatingBlade hV μ, partialDeriv_normalProj hV μ,
    rotatingBlade, normalProj]
  have hcoeff : (I : ℂ) * -(I / 2) = (1 / 2 : ℂ) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hcoeff]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.neg_apply, Matrix.one_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Eq. (9): the ambient covariant derivative equals the projected
derivative `P ∂_μ(P Ψ) + P_⊥ ∂_μ(P_⊥ Ψ) = ∂_μ Ψ + i S_μ Ψ = 𝒟_μ Ψ`. -/
theorem ambientCovDeriv_eq_proj [DecidableEq ι] [DecidableEq κ] (hV : DifferentiableAt ℝ V x)
    (hIso : (V x)ᴴ * V x = 1) {Ψ : (Fin d → ℝ) → (ι → ℂ)}
    (hΨ : DifferentiableAt ℝ Ψ x) (μ : Fin d) :
    proj V x *ᵥ partialDeriv μ (fun y ↦ proj V y *ᵥ Ψ y) x +
      normalProj V x *ᵥ partialDeriv μ (fun y ↦ normalProj V y *ᵥ Ψ y) x =
      ambientCovDeriv V μ Ψ x := by
  have hP := differentiableAt_proj hV
  have hPn := differentiableAt_normalProj hV
  rw [partialDeriv_mulVec hP hΨ μ, partialDeriv_mulVec hPn hΨ μ,
    Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    proj_idempotent hIso, normalProj_idempotent hIso, ambientCovDeriv, covDeriv,
    ← Matrix.smul_mulVec, I_smul_shapeOp_eq_proj_formula hV μ, Matrix.add_mulVec]
  have hsum : proj V x *ᵥ partialDeriv μ Ψ x + normalProj V x *ᵥ partialDeriv μ Ψ x =
      partialDeriv μ Ψ x := by
    rw [← Matrix.add_mulVec, proj_add_normalProj, Matrix.one_mulVec]
  have hcomb :
      (proj V x * partialDeriv μ (proj V) x) *ᵥ Ψ x + proj V x *ᵥ partialDeriv μ Ψ x +
      ((normalProj V x * partialDeriv μ (normalProj V) x) *ᵥ Ψ x +
        normalProj V x *ᵥ partialDeriv μ Ψ x) =
      (proj V x *ᵥ partialDeriv μ Ψ x + normalProj V x *ᵥ partialDeriv μ Ψ x) +
      ((proj V x * partialDeriv μ (proj V) x) *ᵥ Ψ x +
        (normalProj V x * partialDeriv μ (normalProj V) x) *ᵥ Ψ x) := by abel
  rw [hcomb, hsum]

/-- Reduction of `𝒟_μ` on lifted matter fields: for `Ψ = V ψ`, `𝒟_μ (V ψ) = V D_μ ψ`
(Section 3, right after Eq. 9). -/
theorem ambientCovDeriv_lift [DecidableEq ι] [DecidableEq κ]
    {A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ}
    {ψ : (Fin d → ℝ) → (κ → ℂ)} {μ : Fin d}
    (hV : DifferentiableAt ℝ V x) (hψ : DifferentiableAt ℝ ψ x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1)
    (hVeq : (V x)ᴴ * partialDeriv μ V x = (I : ℂ) • A μ x) :
    ambientCovDeriv V μ (fun y ↦ V y *ᵥ ψ y) x = V x *ᵥ covDeriv A μ ψ x := by
  have hIsox : (V x)ᴴ * V x = 1 := hIso.self_of_nhds
  rw [← ambientCovDeriv_eq_proj hV hIsox (differentiableAt_mulVec hV hψ) μ]
  have hPψ : ∀ᶠ y in nhds x, proj V y *ᵥ (V y *ᵥ ψ y) = V y *ᵥ ψ y :=
    hIso.mono fun y hy ↦ by rw [Matrix.mulVec_mulVec, proj_mul_frame hy]
  have hPnψ : ∀ᶠ y in nhds x, normalProj V y *ᵥ (V y *ᵥ ψ y) = 0 :=
    hIso.mono fun y hy ↦ by rw [Matrix.mulVec_mulVec, normalProj_mul_frame hy, Matrix.zero_mulVec]
  rw [partialDeriv_congr_of_eventuallyEq hPψ μ,
    partialDeriv_congr_of_eventuallyEq hPnψ μ, partialDeriv_const, Matrix.mulVec_zero, add_zero,
    covDeriv_eq_frame_lift hV hψ hIsox hVeq, Matrix.mulVec_mulVec, ← proj_def]

/-- The Yang-Mills shape operator anticommutes with the rotating blade: `R S_μ = -S_μ R`. -/
theorem rotatingBlade_mul_shapeOp [DecidableEq ι] [DecidableEq κ] (hV : DifferentiableAt ℝ V x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (μ : Fin d) :
    rotatingBlade V x * shapeOp V μ x = -(shapeOp V μ x * rotatingBlade V x) := by
  have hIsox : (V x)ᴴ * V x = 1 := hIso.self_of_nhds
  have hRsq : rotatingBlade V x * rotatingBlade V x = 1 := rotatingBlade_sq hIsox
  have hanti := partialDeriv_rotatingBlade_anticomm hV hIso μ
  have hanti' : partialDeriv μ (rotatingBlade V) x * rotatingBlade V x =
      -(rotatingBlade V x * partialDeriv μ (rotatingBlade V) x) :=
    eq_neg_of_add_eq_zero_left hanti
  simp only [shapeOp, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hRsq, Matrix.one_mul]
  rw [Matrix.mul_assoc, hanti', Matrix.mul_neg, ← Matrix.mul_assoc, hRsq, Matrix.one_mul,
    smul_neg, neg_neg]

/-- The Yang-Mills shape operator is Hermitian: `S_μ† = S_μ`. -/
theorem shapeOp_hermitian [DecidableEq ι] [DecidableEq κ] (hV : DifferentiableAt ℝ V x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (μ : Fin d) :
    (shapeOp V μ x)ᴴ = shapeOp V μ x := by
  have hR := differentiableAt_rotatingBlade hV
  have hRherm : ∀ᶠ y in nhds x, (rotatingBlade V y)ᴴ = rotatingBlade V y :=
    Filter.Eventually.of_forall (rotatingBlade_conjTranspose V)
  have hdRherm : (partialDeriv μ (rotatingBlade V) x)ᴴ = partialDeriv μ (rotatingBlade V) x := by
    rw [← partialDeriv_conjTranspose hR μ, partialDeriv_congr_of_eventuallyEq hRherm μ]
  have hanti := partialDeriv_rotatingBlade_anticomm hV hIso μ
  have hanti' : partialDeriv μ (rotatingBlade V) x * rotatingBlade V x =
      -(rotatingBlade V x * partialDeriv μ (rotatingBlade V) x) :=
    eq_neg_of_add_eq_zero_left hanti
  rw [shapeOp, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    hdRherm, rotatingBlade_conjTranspose, hanti', star_def, map_neg, map_div₀,
    Complex.conj_I, map_ofNat, neg_div, neg_neg, smul_neg, neg_smul]

/-- Covariant constancy of the rotating blade: `𝒟_μ R = 0` (Section 3, after Eq. 10). -/
theorem ambientAdjCovDeriv_rotatingBlade [DecidableEq ι] [DecidableEq κ]
    (hV : DifferentiableAt ℝ V x) (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (μ : Fin d) :
    ambientAdjCovDeriv V μ (rotatingBlade V) x = 0 := by
  have hIsox : (V x)ᴴ * V x = 1 := hIso.self_of_nhds
  have hRsq : rotatingBlade V x * rotatingBlade V x = 1 := rotatingBlade_sq hIsox
  have hRS := rotatingBlade_mul_shapeOp hV hIso μ
  have hcomm : matComm (shapeOp V μ x) (rotatingBlade V x) =
      (2 : ℂ) • (shapeOp V μ x * rotatingBlade V x) := by
    rw [matComm_def, hRS, sub_neg_eq_add, two_smul]
  rw [ambientAdjCovDeriv, adjCovDeriv, hcomm, smul_smul, shapeOp, Matrix.smul_mul, smul_smul]
  have hcoeff : (I : ℂ) * (2 : ℂ) * -(I / 2) = 1 := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hcoeff, one_smul]
  have hanti := partialDeriv_rotatingBlade_anticomm hV hIso μ
  have hanti' : partialDeriv μ (rotatingBlade V) x * rotatingBlade V x =
      -(rotatingBlade V x * partialDeriv μ (rotatingBlade V) x) :=
    eq_neg_of_add_eq_zero_left hanti
  rw [Matrix.mul_assoc, hanti', Matrix.mul_neg, ← Matrix.mul_assoc, hRsq, Matrix.one_mul,
    add_neg_cancel]

/-- Covariant constancy of the projector: `𝒟_μ P = 0`. -/
theorem ambientAdjCovDeriv_proj [DecidableEq ι] [DecidableEq κ] (hV : DifferentiableAt ℝ V x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (μ : Fin d) :
    ambientAdjCovDeriv V μ (proj V) x = 0 := by
  have hR0 := ambientAdjCovDeriv_rotatingBlade hV hIso μ
  rw [ambientAdjCovDeriv, adjCovDeriv, partialDeriv_rotatingBlade hV μ, rotatingBlade] at hR0
  have hcomm : matComm (shapeOp V μ x) ((2 : ℂ) • proj V x - 1) =
      (2 : ℂ) • matComm (shapeOp V μ x) (proj V x) := by
    rw [sub_eq_add_neg, matComm_add_right, matComm_neg_right, matComm_one_right,
      neg_zero, add_zero, matComm_smul_right]
  rw [hcomm, smul_comm (I : ℂ) (2 : ℂ), ← smul_add] at hR0
  exact (smul_eq_zero.mp hR0).resolve_left (by norm_num)

/-- Differentiability of the Yang-Mills shape operator `S_μ` for a `C^2` frame `V`. -/
theorem differentiableAt_shapeOp [DecidableEq ι]
    {V : (Fin d → ℝ) → Matrix ι κ ℂ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ 2 V x) (μ : Fin d) :
    DifferentiableAt ℝ (shapeOp V μ) x := by
  have hR : ContDiffAt ℝ 2 (rotatingBlade V) x := contDiffAt_rotatingBlade hV
  have hRd : DifferentiableAt ℝ (rotatingBlade V) x := hR.differentiableAt (by simp)
  have hdR : DifferentiableAt ℝ (partialDeriv μ (rotatingBlade V)) x :=
    differentiableAt_partialDeriv hR μ
  exact (differentiableAt_matrix_mul hRd hdR).const_smul (-(I / 2) : ℂ)

/-- Eq. (12): integrability equation for the Yang-Mills shape operator,
`∂_μ S_ν - ∂_ν S_μ = -2i [S_μ, S_ν]`. -/
theorem shapeOp_integrability [DecidableEq ι] [DecidableEq κ] (hV : ContDiffAt ℝ 2 V x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (μ ν : Fin d) :
    partialDeriv μ (shapeOp V ν) x - partialDeriv ν (shapeOp V μ) x =
      (-2 * I : ℂ) • matComm (shapeOp V μ x) (shapeOp V ν x) := by
  have hR : ContDiffAt ℝ 2 (rotatingBlade V) x := contDiffAt_rotatingBlade hV
  have hRdiff : DifferentiableAt ℝ (rotatingBlade V) x := hR.differentiableAt (by simp)
  have hdRμ : DifferentiableAt ℝ (partialDeriv μ (rotatingBlade V)) x :=
    differentiableAt_partialDeriv hR μ
  have hdRν : DifferentiableAt ℝ (partialDeriv ν (rotatingBlade V)) x :=
    differentiableAt_partialDeriv hR ν
  have hμSν : partialDeriv μ (shapeOp V ν) x =
      (-(I / 2) : ℂ) •
        (partialDeriv μ (rotatingBlade V) x * partialDeriv ν (rotatingBlade V) x +
          rotatingBlade V x * partialDeriv μ (partialDeriv ν (rotatingBlade V)) x) := by
    change partialDeriv μ (fun y ↦ (-(I / 2) : ℂ) •
      (rotatingBlade V y * partialDeriv ν (rotatingBlade V) y)) x = _
    rw [partialDeriv_const_smul (-(I / 2) : ℂ) (differentiableAt_matrix_mul hRdiff hdRν) μ,
      partialDeriv_matrix_mul hRdiff hdRν μ]
  have hνSμ : partialDeriv ν (shapeOp V μ) x =
      (-(I / 2) : ℂ) •
        (partialDeriv ν (rotatingBlade V) x * partialDeriv μ (rotatingBlade V) x +
          rotatingBlade V x * partialDeriv ν (partialDeriv μ (rotatingBlade V)) x) := by
    change partialDeriv ν (fun y ↦ (-(I / 2) : ℂ) •
      (rotatingBlade V y * partialDeriv μ (rotatingBlade V) y)) x = _
    rw [partialDeriv_const_smul (-(I / 2) : ℂ) (differentiableAt_matrix_mul hRdiff hdRμ) ν,
      partialDeriv_matrix_mul hRdiff hdRμ ν]
  rw [hμSν, hνSμ, partialDeriv_comm hR μ ν]
  have hIsox : (V x)ᴴ * V x = 1 := hIso.self_of_nhds
  have hRsq : rotatingBlade V x * rotatingBlade V x = 1 := rotatingBlade_sq hIsox
  have hVdiff : DifferentiableAt ℝ V x := hV.differentiableAt (by simp)
  have hmul : ∀ α β : Fin d,
      shapeOp V α x * shapeOp V β x =
        (1 / 4 : ℂ) •
          (partialDeriv α (rotatingBlade V) x * partialDeriv β (rotatingBlade V) x) := by
    intro α β
    have hanti : rotatingBlade V x * partialDeriv α (rotatingBlade V) x =
        -(partialDeriv α (rotatingBlade V) x * rotatingBlade V x) :=
      eq_neg_of_add_eq_zero_right (partialDeriv_rotatingBlade_anticomm hVdiff hIso α)
    simp only [shapeOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hprod : rotatingBlade V x * partialDeriv α (rotatingBlade V) x *
        (rotatingBlade V x * partialDeriv β (rotatingBlade V) x) =
        -(partialDeriv α (rotatingBlade V) x * partialDeriv β (rotatingBlade V) x) := by
      rw [hanti, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rotatingBlade V x),
        hRsq, Matrix.one_mul]
    rw [hprod, smul_neg]
    have hc : -((-(I / 2) : ℂ) * -(I / 2)) = (1 / 4 : ℂ) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [← neg_smul, hc]
  rw [matComm_def, hmul μ ν, hmul ν μ]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Eq. (13): covariant symmetry of the shape operator, `𝒟_μ S_ν = 𝒟_ν S_μ`. -/
theorem ambientAdjCovDeriv_shapeOp_symm [DecidableEq ι] [DecidableEq κ] (hV : ContDiffAt ℝ 2 V x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (μ ν : Fin d) :
    ambientAdjCovDeriv V μ (shapeOp V ν) x = ambientAdjCovDeriv V ν (shapeOp V μ) x := by
  have hint := shapeOp_integrability hV hIso μ ν
  rw [ambientAdjCovDeriv, ambientAdjCovDeriv, adjCovDeriv, adjCovDeriv,
    matComm_antisymm (shapeOp V ν x) (shapeOp V μ x), smul_neg]
  have hsub : partialDeriv μ (shapeOp V ν) x + (I : ℂ) • matComm (shapeOp V μ x) (shapeOp V ν x) -
      (partialDeriv ν (shapeOp V μ) x - (I : ℂ) • matComm (shapeOp V μ x) (shapeOp V ν x)) = 0 := by
    have h1 : partialDeriv μ (shapeOp V ν) x +
          (I : ℂ) • matComm (shapeOp V μ x) (shapeOp V ν x) -
        (partialDeriv ν (shapeOp V μ) x -
          (I : ℂ) • matComm (shapeOp V μ x) (shapeOp V ν x)) =
        (partialDeriv μ (shapeOp V ν) x - partialDeriv ν (shapeOp V μ) x) +
          (2 * I : ℂ) • matComm (shapeOp V μ x) (shapeOp V ν x) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h1, hint]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  exact sub_eq_zero.mp hsub

/-- Eq. (11) (first equality): commutator of ambient covariant derivatives
equals `i Ω_{μν}`, i.e. `-i [𝒟_μ, 𝒟_ν] Ψ = Ω_{μν} Ψ`. -/
theorem neg_I_smul_ambientCovDeriv_comm [DecidableEq ι] {Ψ : (Fin d → ℝ) → (ι → ℂ)}
    {μ ν : Fin d} (hV : ContDiffAt ℝ 2 V x) (hΨ : ContDiffAt ℝ 2 Ψ x) :
    (-I : ℂ) •
        (ambientCovDeriv V μ (ambientCovDeriv V ν Ψ) x -
          ambientCovDeriv V ν (ambientCovDeriv V μ Ψ) x) =
      ambientCurvature V μ ν x *ᵥ Ψ x :=
  neg_I_smul_covDeriv_comm (differentiableAt_shapeOp hV μ) (differentiableAt_shapeOp hV ν) hΨ

/-- Eq. (11a): ambient curvature equals `-i [S_μ, S_ν]`. -/
theorem ambientCurvature_eq_neg_I_comm_shapeOp [DecidableEq ι] [DecidableEq κ]
    (hV : ContDiffAt ℝ 2 V x) (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (μ ν : Fin d) :
    ambientCurvature V μ ν x = (-I : ℂ) • matComm (shapeOp V μ x) (shapeOp V ν x) := by
  rw [ambientCurvature, fieldStrength, shapeOp_integrability hV hIso μ ν]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Eq. (11b): ambient curvature equals `-(i/4) [∂_μ R, ∂_ν R]`. -/
theorem ambientCurvature_eq_comm_rotatingBlade [DecidableEq ι] [DecidableEq κ]
    (hV : ContDiffAt ℝ 2 V x) (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (μ ν : Fin d) :
    ambientCurvature V μ ν x =
      (-(I / 4) : ℂ) • matComm (partialDeriv μ (rotatingBlade V) x)
        (partialDeriv ν (rotatingBlade V) x) := by
  rw [ambientCurvature_eq_neg_I_comm_shapeOp hV hIso μ ν]
  have hIsox : (V x)ᴴ * V x = 1 := hIso.self_of_nhds
  have hRsq : rotatingBlade V x * rotatingBlade V x = 1 := rotatingBlade_sq hIsox
  have hVdiff : DifferentiableAt ℝ V x := hV.differentiableAt (by simp)
  have hmul : ∀ α β : Fin d,
      shapeOp V α x * shapeOp V β x =
        (1 / 4 : ℂ) •
          (partialDeriv α (rotatingBlade V) x * partialDeriv β (rotatingBlade V) x) := by
    intro α β
    have hanti : rotatingBlade V x * partialDeriv α (rotatingBlade V) x =
        -(partialDeriv α (rotatingBlade V) x * rotatingBlade V x) :=
      eq_neg_of_add_eq_zero_right (partialDeriv_rotatingBlade_anticomm hVdiff hIso α)
    simp only [shapeOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hprod : rotatingBlade V x * partialDeriv α (rotatingBlade V) x *
        (rotatingBlade V x * partialDeriv β (rotatingBlade V) x) =
        -(partialDeriv α (rotatingBlade V) x * partialDeriv β (rotatingBlade V) x) := by
      rw [hanti, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rotatingBlade V x),
        hRsq, Matrix.one_mul]
    rw [hprod, smul_neg]
    have hc : -((-(I / 2) : ℂ) * -(I / 2)) = (1 / 4 : ℂ) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [← neg_smul, hc]
  rw [matComm_def, matComm_def, hmul μ ν, hmul ν μ]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Eq. (11c): ambient curvature equals `-i [∂_μ P, ∂_ν P]`. -/
theorem ambientCurvature_eq_comm_proj [DecidableEq ι] [DecidableEq κ] (hV : ContDiffAt ℝ 2 V x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (μ ν : Fin d) :
    ambientCurvature V μ ν x =
      (-I : ℂ) • matComm (partialDeriv μ (proj V) x) (partialDeriv ν (proj V) x) := by
  have hVdiff : DifferentiableAt ℝ V x := hV.differentiableAt (by simp)
  rw [ambientCurvature_eq_comm_rotatingBlade hV hIso μ ν,
    partialDeriv_rotatingBlade hVdiff μ, partialDeriv_rotatingBlade hVdiff ν,
    matComm_smul_left, matComm_smul_right, smul_smul, smul_smul]
  have hc : (-(I / 4) : ℂ) * 2 * 2 = -I := by ring
  rw [hc]

end ShapeOpIdentities

/-! ### Small `U(n)` gauge transformations and gauge invariance (Eq. 14, footnote 6) -/

section GaugeTransform

variable {ι κ : Type*} [Fintype κ]
  {u : (Fin d → ℝ) → Matrix κ κ ℂ} {x : Fin d → ℝ}

/-- Transformed matter field `ψ' = u ψ` (Eq. 14a). -/
def gaugeTransformField (u : (Fin d → ℝ) → Matrix κ κ ℂ)
    (ψ : (Fin d → ℝ) → (κ → ℂ)) (x : Fin d → ℝ) : κ → ℂ :=
  u x *ᵥ ψ x

/-- Transformed gauge potential `A'_μ = u A_μ u† - i u ∂_μ u†` (Eq. 14b). -/
noncomputable def gaugeTransformPot (u : (Fin d → ℝ) → Matrix κ κ ℂ)
    (A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ) (μ : Fin d)
    (x : Fin d → ℝ) : Matrix κ κ ℂ :=
  u x * A μ x * (u x)ᴴ - (I : ℂ) • (u x * partialDeriv μ (fun y ↦ (u y)ᴴ) x)

/-- Transformed frame `V' = V u†` (Eq. 14d). -/
def gaugeTransformFrame (u : (Fin d → ℝ) → Matrix κ κ ℂ)
    (V : (Fin d → ℝ) → Matrix ι κ ℂ) (x : Fin d → ℝ) : Matrix ι κ ℂ :=
  V x * (u x)ᴴ

/-- Transformed adjoint matrix field `M' = u M u†` (footnote 6). -/
def gaugeTransformMat (u : (Fin d → ℝ) → Matrix κ κ ℂ)
    (M : (Fin d → ℝ) → Matrix κ κ ℂ) (x : Fin d → ℝ) : Matrix κ κ ℂ :=
  u x * M x * (u x)ᴴ

theorem gaugeTransformField_def (u : (Fin d → ℝ) → Matrix κ κ ℂ)
    (ψ : (Fin d → ℝ) → (κ → ℂ)) (x : Fin d → ℝ) :
    gaugeTransformField u ψ x = u x *ᵥ ψ x := rfl

theorem gaugeTransformPot_def (u : (Fin d → ℝ) → Matrix κ κ ℂ)
    (A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ) (μ : Fin d) (x : Fin d → ℝ) :
    gaugeTransformPot u A μ x =
      u x * A μ x * (u x)ᴴ - (I : ℂ) • (u x * partialDeriv μ (fun y ↦ (u y)ᴴ) x) := rfl

theorem gaugeTransformFrame_def (u : (Fin d → ℝ) → Matrix κ κ ℂ)
    (V : (Fin d → ℝ) → Matrix ι κ ℂ) (x : Fin d → ℝ) :
    gaugeTransformFrame u V x = V x * (u x)ᴴ := rfl

theorem gaugeTransformMat_def (u : (Fin d → ℝ) → Matrix κ κ ℂ)
    (M : (Fin d → ℝ) → Matrix κ κ ℂ) (x : Fin d → ℝ) :
    gaugeTransformMat u M x = u x * M x * (u x)ᴴ := rfl

/-- Gauge covariance of the covariant derivative: `D'_μ (u ψ) = u (D_μ ψ)`. -/
theorem covDeriv_gaugeTransform [DecidableEq κ] {A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ}
    {ψ : (Fin d → ℝ) → (κ → ℂ)}
    (hu : DifferentiableAt ℝ u x) (hψ : DifferentiableAt ℝ ψ x)
    (hUnit : ∀ᶠ y in nhds x, u y * (u y)ᴴ = 1) (μ : Fin d) :
    covDeriv (gaugeTransformPot u A) μ (gaugeTransformField u ψ) x =
      u x *ᵥ covDeriv A μ ψ x := by
  have hUnitx : u x * (u x)ᴴ = 1 := hUnit.self_of_nhds
  have hUnitL : (u x)ᴴ * u x = 1 := mul_eq_one_comm.mp hUnitx
  have hdu := partialDeriv_mul_conjTranspose_self_of_unitary hu hUnit μ
  change partialDeriv μ (fun y ↦ u y *ᵥ ψ y) x +
      (I : ℂ) • (gaugeTransformPot u A μ x *ᵥ (u x *ᵥ ψ x)) = u x *ᵥ covDeriv A μ ψ x
  rw [covDeriv, gaugeTransformPot,
    partialDeriv_mulVec hu hψ μ, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub, smul_smul, Complex.I_mul_I,
    neg_one_smul, sub_neg_eq_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (u x * A μ x), hUnitL, Matrix.mul_one,
    partialDeriv_conjTranspose hu μ, Matrix.mul_assoc (u x)]
  have hcancel : partialDeriv μ u x + u x * ((partialDeriv μ u x)ᴴ * u x) = 0 := by
    calc partialDeriv μ u x + u x * ((partialDeriv μ u x)ᴴ * u x)
        = partialDeriv μ u x * ((u x)ᴴ * u x) + u x * ((partialDeriv μ u x)ᴴ * u x) := by
          rw [hUnitL, Matrix.mul_one]
      _ = (partialDeriv μ u x * (u x)ᴴ + u x * (partialDeriv μ u x)ᴴ) * u x := by
          rw [add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = 0 := by rw [hdu, Matrix.zero_mul]
  have hre : partialDeriv μ u x *ᵥ ψ x + u x *ᵥ partialDeriv μ ψ x +
      ((I : ℂ) • ((u x * A μ x) *ᵥ ψ x) +
        (u x * ((partialDeriv μ u x)ᴴ * u x)) *ᵥ ψ x) =
      (partialDeriv μ u x + u x * ((partialDeriv μ u x)ᴴ * u x)) *ᵥ ψ x +
        (u x *ᵥ partialDeriv μ ψ x + (I : ℂ) • (u x *ᵥ (A μ x *ᵥ ψ x))) := by
    rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
    abel
  rw [hre, hcancel, Matrix.zero_mulVec, zero_add]

/-- Footnote 6: gauge covariance of the adjoint covariant derivative on matrix-valued fields,
`D'_μ (u M u†) = u (D_μ M) u†`. -/
theorem adjCovDeriv_gaugeTransform [DecidableEq κ] {A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ}
    {M : (Fin d → ℝ) → Matrix κ κ ℂ}
    (hu : DifferentiableAt ℝ u x) (hM : DifferentiableAt ℝ M x)
    (hUnit : ∀ᶠ y in nhds x, u y * (u y)ᴴ = 1) (μ : Fin d) :
    adjCovDeriv (gaugeTransformPot u A) μ (gaugeTransformMat u M) x =
      gaugeTransformMat u (adjCovDeriv A μ M) x := by
  have huH : DifferentiableAt ℝ (fun y ↦ (u y)ᴴ) x := differentiableAt_conjTranspose hu
  have hUnitx : u x * (u x)ᴴ = 1 := hUnit.self_of_nhds
  have hUnitL : (u x)ᴴ * u x = 1 := mul_eq_one_comm.mp hUnitx
  have hdu : u x * (partialDeriv μ u x)ᴴ = -(partialDeriv μ u x * (u x)ᴴ) :=
    eq_neg_of_add_eq_zero_right (partialDeriv_mul_conjTranspose_self_of_unitary hu hUnit μ)
  have hdM' : partialDeriv μ (gaugeTransformMat u M) x =
      partialDeriv μ u x * M x * (u x)ᴴ +
        u x * partialDeriv μ M x * (u x)ᴴ +
        u x * M x * (partialDeriv μ u x)ᴴ := by
    change partialDeriv μ (fun y ↦ u y * M y * (u y)ᴴ) x = _
    rw [partialDeriv_matrix_mul (differentiableAt_matrix_mul hu hM) huH μ,
      partialDeriv_matrix_mul hu hM μ, partialDeriv_conjTranspose hu μ, add_mul]
  have hA' : gaugeTransformPot u A μ x =
      u x * A μ x * (u x)ᴴ - (I : ℂ) • (u x * (partialDeriv μ u x)ᴴ) := by
    rw [gaugeTransformPot_def, partialDeriv_conjTranspose hu μ]
  rw [adjCovDeriv_def, hdM', hA', gaugeTransformMat_def, gaugeTransformMat_def,
    adjCovDeriv_def, matComm_def, matComm_def]
  have h1 : (u x * A μ x * (u x)ᴴ - (I : ℂ) • (u x * (partialDeriv μ u x)ᴴ)) *
        (u x * M x * (u x)ᴴ) =
      u x * (A μ x * M x) * (u x)ᴴ +
        (I : ℂ) • (partialDeriv μ u x * M x * (u x)ᴴ) := by
    rw [sub_mul, Matrix.smul_mul]
    have ha : u x * A μ x * (u x)ᴴ * (u x * M x * (u x)ᴴ) = u x * (A μ x * M x) * (u x)ᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (u x)ᴴ (u x), hUnitL, Matrix.one_mul]
    have hb : u x * (partialDeriv μ u x)ᴴ * (u x * M x * (u x)ᴴ) =
        -(partialDeriv μ u x * M x * (u x)ᴴ) := by
      rw [hdu, Matrix.neg_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (u x)ᴴ (u x), hUnitL, Matrix.one_mul]
    rw [ha, hb, smul_neg, sub_neg_eq_add]
  have h2 : (u x * M x * (u x)ᴴ) *
        (u x * A μ x * (u x)ᴴ - (I : ℂ) • (u x * (partialDeriv μ u x)ᴴ)) =
      u x * (M x * A μ x) * (u x)ᴴ -
        (I : ℂ) • (u x * M x * (partialDeriv μ u x)ᴴ) := by
    rw [mul_sub, Matrix.mul_smul]
    have ha : u x * M x * (u x)ᴴ * (u x * A μ x * (u x)ᴴ) = u x * (M x * A μ x) * (u x)ᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (u x)ᴴ (u x), hUnitL, Matrix.one_mul]
    have hb : u x * M x * (u x)ᴴ * (u x * (partialDeriv μ u x)ᴴ) =
        u x * M x * (partialDeriv μ u x)ᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (u x)ᴴ (u x), hUnitL, Matrix.one_mul]
    rw [ha, hb]
  rw [h1, h2]
  simp only [mul_add, add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

/-- Eq. (14c): gauge covariance of the field strength, `F'_{μν} = u F_{μν} u†`. -/
theorem fieldStrength_gaugeTransform [DecidableEq κ] {A : Fin d → (Fin d → ℝ) → Matrix κ κ ℂ}
    {μ ν : Fin d}
    (hu : ContDiffAt ℝ 2 u x) (hAμ : DifferentiableAt ℝ (A μ) x) (hAν : DifferentiableAt ℝ (A ν) x)
    (hUnit : ∀ᶠ y in nhds x, u y * (u y)ᴴ = 1) :
    fieldStrength (gaugeTransformPot u A) μ ν x = u x * fieldStrength A μ ν x * (u x)ᴴ := by
  have hud : DifferentiableAt ℝ u x := hu.differentiableAt (by simp)
  have huH : ContDiffAt ℝ 2 (fun y ↦ (u y)ᴴ) x := contDiffAt_conjTranspose hu
  have huHd : DifferentiableAt ℝ (fun y ↦ (u y)ᴴ) x := huH.differentiableAt (by simp)
  have hUnitx : u x * (u x)ᴴ = 1 := hUnit.self_of_nhds
  have hUnitL : (u x)ᴴ * u x = 1 := mul_eq_one_comm.mp hUnitx
  have hdu : ∀ α : Fin d, partialDeriv α u x * (u x)ᴴ = -(u x * (partialDeriv α u x)ᴴ) := fun α ↦
    eq_neg_of_add_eq_zero_left (partialDeriv_mul_conjTranspose_self_of_unitary hud hUnit α)
  -- Differentiate `A'_β = u A_β u† - i u ∂_β u†` in direction `α`
  have hdA' : ∀ α β : Fin d, DifferentiableAt ℝ (A β) x →
      partialDeriv α (gaugeTransformPot u A β) x =
        partialDeriv α u x * A β x * (u x)ᴴ +
        u x * partialDeriv α (A β) x * (u x)ᴴ +
        u x * A β x * (partialDeriv α u x)ᴴ -
        (I : ℂ) • (partialDeriv α u x * (partialDeriv β u x)ᴴ +
          u x * partialDeriv α (partialDeriv β (fun y ↦ (u y)ᴴ)) x) := by
    intro α β hAβ
    have hdβ : DifferentiableAt ℝ (partialDeriv β (fun y ↦ (u y)ᴴ)) x :=
      differentiableAt_partialDeriv huH β
    have hterm2 : DifferentiableAt ℝ
        (fun y ↦ (I : ℂ) • (u y * partialDeriv β (fun z ↦ (u z)ᴴ) y)) x :=
      (differentiableAt_matrix_mul hud hdβ).const_smul (I : ℂ)
    change partialDeriv α (fun y ↦ u y * A β y * (u y)ᴴ -
      (I : ℂ) • (u y * partialDeriv β (fun z ↦ (u z)ᴴ) y)) x = _
    rw [partialDeriv_sub (differentiableAt_matrix_mul (differentiableAt_matrix_mul hud hAβ) huHd)
        hterm2 α,
      partialDeriv_matrix_mul (differentiableAt_matrix_mul hud hAβ) huHd α,
      partialDeriv_matrix_mul hud hAβ α,
      partialDeriv_conjTranspose hud α,
      partialDeriv_const_smul (I : ℂ) (differentiableAt_matrix_mul hud hdβ) α,
      partialDeriv_matrix_mul hud hdβ α,
      partialDeriv_conjTranspose hud β,
      add_mul]
  rw [fieldStrength, hdA' μ ν hAν, hdA' ν μ hAμ, partialDeriv_comm huH μ ν]
  -- Expand the commutator `i [A'_μ, A'_ν]`
  have hA'eq : ∀ α : Fin d,
      gaugeTransformPot u A α x =
        u x * A α x * (u x)ᴴ - (I : ℂ) • (u x * (partialDeriv α u x)ᴴ) := fun α ↦ by
    rw [gaugeTransformPot, partialDeriv_conjTranspose hud α]
  rw [hA'eq μ, hA'eq ν]
  -- Helper identities for products of transformed potentials
  have hprod : ∀ α β : Fin d,
      (u x * A α x * (u x)ᴴ - (I : ℂ) • (u x * (partialDeriv α u x)ᴴ)) *
        (u x * A β x * (u x)ᴴ - (I : ℂ) • (u x * (partialDeriv β u x)ᴴ)) =
      u x * A α x * A β x * (u x)ᴴ -
        (I : ℂ) • (u x * A α x * (partialDeriv β u x)ᴴ) +
        (I : ℂ) • (partialDeriv α u x * A β x * (u x)ᴴ) +
        partialDeriv α u x * (partialDeriv β u x)ᴴ := by
    intro α β
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
    have t1 : u x * A α x * (u x)ᴴ * (u x * A β x * (u x)ᴴ) =
        u x * A α x * A β x * (u x)ᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (u x)ᴴ (u x), hUnitL, Matrix.one_mul]
    have t2 : u x * A α x * (u x)ᴴ * (u x * (partialDeriv β u x)ᴴ) =
        u x * A α x * (partialDeriv β u x)ᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (u x)ᴴ (u x), hUnitL, Matrix.one_mul]
    have t3 : u x * (partialDeriv α u x)ᴴ * (u x * A β x * (u x)ᴴ) =
        -(partialDeriv α u x * A β x * (u x)ᴴ) := by
      have h' : u x * (partialDeriv α u x)ᴴ = -(partialDeriv α u x * (u x)ᴴ) := by
        rw [hdu α, neg_neg]
      rw [h', Matrix.neg_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (u x)ᴴ (u x), hUnitL, Matrix.one_mul]
    have t4 : u x * (partialDeriv α u x)ᴴ * (u x * (partialDeriv β u x)ᴴ) =
        -(partialDeriv α u x * (partialDeriv β u x)ᴴ) := by
      have h' : u x * (partialDeriv α u x)ᴴ = -(partialDeriv α u x * (u x)ᴴ) := by
        rw [hdu α, neg_neg]
      rw [h', Matrix.neg_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (u x)ᴴ (u x), hUnitL, Matrix.one_mul]
    rw [t1, t2, t3, t4, smul_neg, sub_neg_eq_add]
    abel
  rw [matComm_def, hprod μ ν, hprod ν μ, fieldStrength, matComm_def]
  simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, Matrix.mul_assoc]
  abel

/-- Compatibility of `V' = V u†` with the isometry constraint `V'† V' = I`. -/
theorem gaugeTransformFrame_iso [Fintype ι] [DecidableEq κ] {V : (Fin d → ℝ) → Matrix ι κ ℂ}
    (hIso : (V x)ᴴ * V x = 1) (hUnit : u x * (u x)ᴴ = 1) :
    (gaugeTransformFrame u V x)ᴴ * gaugeTransformFrame u V x = 1 := by
  simp only [gaugeTransformFrame, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (V x)ᴴ (V x), hIso, Matrix.one_mul, hUnit]

/-- Compatibility of `V' = V u†` with Eq. (3):
`potOfFrame (V u†) = gaugeTransformPot u (potOfFrame V)`. -/
theorem potOfFrame_gaugeTransform [Fintype ι] [DecidableEq κ] {V : (Fin d → ℝ) → Matrix ι κ ℂ}
    (hV : DifferentiableAt ℝ V x) (hu : DifferentiableAt ℝ u x)
    (hIso : (V x)ᴴ * V x = 1) (μ : Fin d) :
    potOfFrame (gaugeTransformFrame u V) μ x = gaugeTransformPot u (potOfFrame V) μ x := by
  have huH := differentiableAt_conjTranspose hu
  rw [potOfFrame, gaugeTransformPot, potOfFrame]
  change (-I : ℂ) • ((V x * (u x)ᴴ)ᴴ * partialDeriv μ (fun y ↦ V y * (u y)ᴴ) x) = _
  rw [partialDeriv_matrix_mul hV huH μ, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_add, smul_add, Matrix.mul_smul, Matrix.smul_mul]
  have h1 : (-I : ℂ) • (u x * (V x)ᴴ * (partialDeriv μ V x * (u x)ᴴ)) =
      (-I : ℂ) • (u x * ((V x)ᴴ * partialDeriv μ V x) * (u x)ᴴ) := by
    simp only [Matrix.mul_assoc]
  have h2 : (-I : ℂ) • (u x * (V x)ᴴ * (V x * partialDeriv μ (fun y ↦ (u y)ᴴ) x)) =
      -((I : ℂ) • (u x * partialDeriv μ (fun y ↦ (u y)ᴴ) x)) := by
    simp only [Matrix.mul_assoc, neg_smul]
    rw [← Matrix.mul_assoc (V x)ᴴ (V x), hIso, Matrix.one_mul]
  rw [h1, h2, sub_eq_add_neg]

/-- Manifest `U(n)` gauge invariance of the projector `P = V V†`. -/
theorem proj_gaugeTransform [DecidableEq κ] {V : (Fin d → ℝ) → Matrix ι κ ℂ}
    (hUnit : (u x)ᴴ * u x = 1) :
    proj (gaugeTransformFrame u V) x = proj V x := by
  simp only [proj, gaugeTransformFrame, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (u x)ᴴ (u x), hUnit, Matrix.one_mul]

/-- Manifest `U(n)` gauge invariance of the rotating blade `R = 2 V V† - I`. -/
theorem rotatingBlade_gaugeTransform [DecidableEq ι] [DecidableEq κ]
    {V : (Fin d → ℝ) → Matrix ι κ ℂ} (hUnit : (u x)ᴴ * u x = 1) :
    rotatingBlade (gaugeTransformFrame u V) x = rotatingBlade V x := by
  rw [rotatingBlade, rotatingBlade, proj_gaugeTransform hUnit]

/-- Manifest `U(n)` gauge invariance of the lifted matter field `Ψ = V ψ`. -/
theorem liftedField_gaugeTransform [DecidableEq κ] {V : (Fin d → ℝ) → Matrix ι κ ℂ}
    {ψ : (Fin d → ℝ) → (κ → ℂ)} (hUnit : (u x)ᴴ * u x = 1) :
    gaugeTransformFrame u V x *ᵥ gaugeTransformField u ψ x = V x *ᵥ ψ x := by
  rw [gaugeTransformFrame, gaugeTransformField, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, hUnit, Matrix.mul_one]

/-- Manifest `U(n)` gauge invariance of the Yang-Mills shape operator `S_μ`. -/
theorem shapeOp_gaugeTransform [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {V : (Fin d → ℝ) → Matrix ι κ ℂ} (hUnit : ∀ᶠ y in nhds x, (u y)ᴴ * u y = 1) (μ : Fin d) :
    shapeOp (gaugeTransformFrame u V) μ x = shapeOp V μ x := by
  have hR : ∀ᶠ y in nhds x,
      rotatingBlade (gaugeTransformFrame u V) y = rotatingBlade V y :=
    hUnit.mono fun y hy ↦ rotatingBlade_gaugeTransform hy
  rw [shapeOp, shapeOp, hR.self_of_nhds, partialDeriv_congr_of_eventuallyEq hR μ]

/-- Manifest `U(n)` gauge invariance of the ambient covariant derivative `𝒟_μ`:
`𝒟'_μ Ψ = 𝒟_μ Ψ` under `V' = V u†`. -/
theorem ambientCovDeriv_gaugeTransform [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {V : (Fin d → ℝ) → Matrix ι κ ℂ} {Ψ : (Fin d → ℝ) → (ι → ℂ)}
    (hUnit : ∀ᶠ y in nhds x, (u y)ᴴ * u y = 1) (μ : Fin d) :
    ambientCovDeriv (gaugeTransformFrame u V) μ Ψ x = ambientCovDeriv V μ Ψ x := by
  rw [ambientCovDeriv, ambientCovDeriv, covDeriv, covDeriv, shapeOp_gaugeTransform hUnit μ]

/-- Manifest `U(n)` gauge invariance of `𝒟_μ (V ψ)` under `V' = V u†`, `ψ' = u ψ`. -/
theorem ambientCovDeriv_liftedField_gaugeTransform [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {V : (Fin d → ℝ) → Matrix ι κ ℂ} {ψ : (Fin d → ℝ) → (κ → ℂ)}
    (hUnit : ∀ᶠ y in nhds x, (u y)ᴴ * u y = 1) (μ : Fin d) :
    ambientCovDeriv (gaugeTransformFrame u V) μ
        (fun y ↦ gaugeTransformFrame u V y *ᵥ gaugeTransformField u ψ y) x =
      ambientCovDeriv V μ (fun y ↦ V y *ᵥ ψ y) x := by
  have hΨ : (fun y ↦ gaugeTransformFrame u V y *ᵥ gaugeTransformField u ψ y) =ᶠ[nhds x]
      (fun y ↦ V y *ᵥ ψ y) :=
    hUnit.mono fun y hy ↦ liftedField_gaugeTransform hy
  rw [ambientCovDeriv_gaugeTransform hUnit μ, ambientCovDeriv, ambientCovDeriv,
    covDeriv, covDeriv, partialDeriv_congr_of_eventuallyEq hΨ μ,
    liftedField_gaugeTransform hUnit.self_of_nhds]

/-- Manifest `U(n)` gauge invariance of the ambient curvature `Ω_{μν}`. -/
theorem ambientCurvature_gaugeTransform [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {V : (Fin d → ℝ) → Matrix ι κ ℂ} (hUnit : ∀ᶠ y in nhds x, (u y)ᴴ * u y = 1) (μ ν : Fin d) :
    ambientCurvature (gaugeTransformFrame u V) μ ν x = ambientCurvature V μ ν x := by
  have hS : ∀ α : Fin d, ∀ᶠ y in nhds x,
      shapeOp (gaugeTransformFrame u V) α y = shapeOp V α y := fun α ↦ by
    filter_upwards [eventually_eventually_nhds.mpr hUnit] with y hy
    exact shapeOp_gaugeTransform hy α
  rw [ambientCurvature, ambientCurvature, fieldStrength, fieldStrength,
    partialDeriv_congr_of_eventuallyEq (hS ν) μ,
    partialDeriv_congr_of_eventuallyEq (hS μ) ν,
    (hS μ).self_of_nhds, (hS ν).self_of_nhds]

end GaugeTransform

end Papers.arxiv_2210_08222.YangMills
