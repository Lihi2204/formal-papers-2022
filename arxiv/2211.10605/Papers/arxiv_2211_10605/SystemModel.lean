module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu, Derrick
   Wing Kwan Ng, "ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating Sensing,
   Communication, and Powering", arXiv:2211.10605 (v2), https://arxiv.org/abs/2211.10605v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multi-Functional MIMO System Model and C-R-E Region Characterization

This module formalizes Section II (System Model) and Section III (C-R-E Region Characterization) of
Yilong Chen, Haocheng Hua, Jie Xu, and Derrick Wing Kwan Ng, *"ISAC Meets SWIPT: Multi-functional
Wireless Systems Integrating Sensing, Communication, and Powering"* (`arXiv:2211.10605v2`) in Lean
with standard axioms.

## Main declarations

* `Papers.arxiv_2211_10605.ulaPhaseOffset`, `ulaSteeringVec`, `ulaSteeringDerivVec`,
  `hasDerivAt_ulaSteeringVec`, `dotProduct_star_ulaSteeringVec_ulaSteeringDerivVec`:
  centered half-wavelength ULA phase offsets, steering vectors, angular derivatives, exact
  angular differentiability, and ULA symmetry orthogonality.
* `Papers.arxiv_2211_10605.pointTargetSteeringMatrix`, `pointTargetResponseMatrix`,
  `pointTargetDerivMatrix`:
  point-target steering matrix, response matrix, angular derivative, and Gram identities.
* `Papers.arxiv_2211_10605.echoSignal`, `pointTargetCRB`, `pointTargetCRB_vecMulVec`:
  radar echo signal model, point-target CRB $\mathrm{CRB}_1(\boldsymbol{S})$, and rank-one
  reduction.
* `Papers.arxiv_2211_10605.extendedTargetResponseMatrix`, `extendedTargetFIM`,
  `extendedTargetCRB`, `re_trace_inv_extendedTargetFIM`:
  extended-target response matrix, Fisher information matrix, and scalar CRB metric
  $\mathrm{CRB}_2(\boldsymbol{S})$.
* `Papers.arxiv_2211_10605.idReceivedSignal`, `achievableRate`, `harvestedEnergy`,
  `creRegionPoint`, `creRegionExtended`:
  ID received signal, achievable rate $R(\boldsymbol{S})$, harvested RF energy $E(\boldsymbol{S})$,
  and achievable C-R-E regions $\mathcal{C}_1, \mathcal{C}_2$.
* `Papers.arxiv_2211_10605.ehMaxCovariance`, `ehMaxCovarianceLiteralSqrt`,
  `pointCMinCovariance`, `pointCMinValue`, `extendedCMinCovariance`, `extendedCMinValue`:
  E-max and C-min vertex covariances, closed-form CRB minima, optimality theorems, and the
  counterexample for the literal $\sqrt{P}$ prefactor in the E-max covariance formula.
* `Papers.arxiv_2211_10605.IsFeasibleP1`, `IsFeasibleP2`, `IsOptimalP1`, `IsOptimalP2`,
  `IsFeasibleCREdge1`, `IsFeasibleCREdge2`, `IsFeasibleREEdge`, `IsFeasibleCEEdge1`,
  `IsFeasibleCEEdge2`:
  feasibility and optimality predicates for Pareto edges and problems $(\mathrm{P}1)$,
  $(\mathrm{P}2)$.

## Source correspondence

* Section II, eqs. (2)–(4), Footnote 4: `echoSignal`,
  `ulaPhaseOffset`, `ulaSteeringVec`, `ulaSteeringDerivVec`, `pointTargetSteeringMatrix`,
  `pointTargetResponseMatrix`, `pointTargetDerivMatrix`, `pointTargetCRB`,
  `pointTargetCRB_vecMulVec`
* Section II, eqs. (5)–(6): `extendedTargetResponseMatrix`, `extendedTargetFIM`,
  `extendedTargetCRB`, `re_trace_inv_extendedTargetFIM`
* Section II, eqs. (7)–(10): `idReceivedSignal`,
  `achievableRate`, `harvestedEnergy`, `creRegionPoint`, `creRegionExtended`
* Section III-A, Footnote 7: `ehMaxCovariance`,
  `harvestedEnergy_le_ehMaxCovariance`, `ehMaxCovarianceLiteralSqrt`,
  `ehMaxCovarianceLiteralSqrt_counterexample_M6_P10`, `pointCMinCovariance`, `pointCMinValue`,
  `pointTargetCRB_pointCMinCovariance`, `quadratic_le_of_posSemidef_trace_le`,
  `extendedCMinCovariance`, `extendedCMinValue`, `extendedTargetCRB_extendedCMinCovariance`,
  `extendedCMinValue_le_of_diagonal`
* Section III-B & III-C, eqs. (11a)–(11d)
  (`\label{R}`–`\label{Rc}`): `IsFeasibleP1`, `IsFeasibleP2`, `IsOptimalP1`, `IsOptimalP2`,
  `IsFeasibleCREdge1`, `IsFeasibleCREdge2`, `IsFeasibleREEdge`, `IsFeasibleCEEdge1`,
  `IsFeasibleCEEdge2`

## Formalization Notes

* Section III-A, line 160 displays $\boldsymbol{S}_{\mathrm{EH}} =
  \sqrt{P}\boldsymbol{v}_{\mathrm{EH},1}\boldsymbol{v}_{\mathrm{EH},1}^H$ for a unit dominant
  right singular vector $\boldsymbol{v}_{\mathrm{EH},1}$ of $\boldsymbol{H}_{\mathrm{EH}}$. That
  literal expression has trace $\sqrt{P}$ rather than $P$ and is strictly suboptimal for $P > 1$
  (`ehMaxCovarianceLiteralSqrt_counterexample_M6_P10`); the power-budget-saturating E-max covariance
  is $\boldsymbol{S}_{\mathrm{EH}} = P\boldsymbol{v}_{\mathrm{EH},1}
  \boldsymbol{v}_{\mathrm{EH},1}^H$ (`ehMaxCovariance`, `harvestedEnergy_le_ehMaxCovariance`).
-/

@[expose] public section

namespace Papers.arxiv_2211_10605

open Matrix
open scoped ComplexOrder Kronecker

/-! ### Section II: Uniform Linear Array (ULA) Steering Vectors and Angular Derivatives -/

/-- Centered half-wavelength ULA phase offset $\big(k - \frac{N-1}{2}\big)\pi$ at index `k`. -/
noncomputable def ulaPhaseOffset (N : ℕ) (k : Fin N) : ℝ :=
  ((k : ℝ) - ((N : ℝ) - 1) / 2) * Real.pi
theorem ulaPhaseOffset_def (N : ℕ) (k : Fin N) :
    ulaPhaseOffset N k = ((k : ℝ) - ((N : ℝ) - 1) / 2) * Real.pi := rfl
@[simp, grind =]
theorem ulaPhaseOffset_apply (N : ℕ) (k : Fin N) :
    ulaPhaseOffset N k = ((k : ℝ) - ((N : ℝ) - 1) / 2) * Real.pi := rfl

/-- Centered half-wavelength ULA steering vector $\boldsymbol{a}(\theta) \in \mathbb{C}^N$ with
entries $a_k(\theta) = \exp\big(j (k - \frac{N-1}{2})\pi \sin\theta\big)$. -/
noncomputable def ulaSteeringVec (N : ℕ) (θ : ℝ) : Fin N → ℂ :=
  fun k ↦ Complex.exp (Complex.I * ((ulaPhaseOffset N k * Real.sin θ : ℝ) : ℂ))
theorem ulaSteeringVec_def (N : ℕ) (θ : ℝ) :
    ulaSteeringVec N θ =
      fun k ↦ Complex.exp (Complex.I * ((ulaPhaseOffset N k * Real.sin θ : ℝ) : ℂ)) := rfl
@[simp, grind =]
theorem ulaSteeringVec_apply (N : ℕ) (θ : ℝ) (k : Fin N) :
    ulaSteeringVec N θ k =
      Complex.exp (Complex.I * ((ulaPhaseOffset N k * Real.sin θ : ℝ) : ℂ)) := rfl

/-- Angular derivative $\boldsymbol{\dot{a}}(\theta) = \frac{\partial \boldsymbol{a}(\theta)}
{\partial \theta} \in \mathbb{C}^N$ of the centered half-wavelength ULA steering vector. -/
noncomputable def ulaSteeringDerivVec (N : ℕ) (θ : ℝ) : Fin N → ℂ :=
  fun k ↦ Complex.I * ((ulaPhaseOffset N k * Real.cos θ : ℝ) : ℂ) * ulaSteeringVec N θ k
theorem ulaSteeringDerivVec_def (N : ℕ) (θ : ℝ) :
    ulaSteeringDerivVec N θ =
      fun k ↦ Complex.I * ((ulaPhaseOffset N k * Real.cos θ : ℝ) : ℂ) * ulaSteeringVec N θ k := rfl
@[simp, grind =]
theorem ulaSteeringDerivVec_apply (N : ℕ) (θ : ℝ) (k : Fin N) :
    ulaSteeringDerivVec N θ k =
      Complex.I * ((ulaPhaseOffset N k * Real.cos θ : ℝ) : ℂ) * ulaSteeringVec N θ k := rfl

private theorem hasDerivAt_cexp_I_mul_sin (c θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((c * Real.sin t : ℝ) : ℂ)))
      (Complex.I * ((c * Real.cos θ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((c * Real.sin θ : ℝ) : ℂ))) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c * Real.sin t) (c * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul c
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.I * ((c * Real.sin t : ℝ) : ℂ))
      (Complex.I * ((c * Real.cos θ : ℝ) : ℂ)) θ := h1.ofReal_comp.const_mul Complex.I
  simpa only [mul_comm] using! h2.cexp

/-- Each entry of `ulaSteeringVec N t` has angular derivative `ulaSteeringDerivVec N θ k` at `θ`. -/
theorem hasDerivAt_ulaSteeringVec (N : ℕ) (θ : ℝ) (k : Fin N) :
    HasDerivAt (fun t ↦ ulaSteeringVec N t k) (ulaSteeringDerivVec N θ k) θ :=
  hasDerivAt_cexp_I_mul_sin (ulaPhaseOffset N k) θ

/-- Each entry of the ULA steering vector has unit modulus $|a_k(\theta)| = 1$. -/
theorem norm_ulaSteeringVec_apply (N : ℕ) (θ : ℝ) (k : Fin N) :
    ‖ulaSteeringVec N θ k‖ = 1 := by
  rw [ulaSteeringVec_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (ulaPhaseOffset N k * Real.sin θ)

/-- Product of the conjugate of any ULA steering vector entry with itself equals $1$. -/
theorem star_ulaSteeringVec_mul_self (N : ℕ) (θ : ℝ) (k : Fin N) :
    star (ulaSteeringVec N θ k) * ulaSteeringVec N θ k = 1 := by
  rw [RCLike.star_def, Complex.conj_mul', norm_ulaSteeringVec_apply, Complex.ofReal_one, one_pow]

/-- Product of any ULA steering vector entry with its conjugate equals $1$. -/
theorem ulaSteeringVec_mul_star_self (N : ℕ) (θ : ℝ) (k : Fin N) :
    ulaSteeringVec N θ k * star (ulaSteeringVec N θ k) = 1 := by
  rw [mul_comm, star_ulaSteeringVec_mul_self]

/-- The squared Euclidean norm $\boldsymbol{a}^H(\theta)\boldsymbol{a}(\theta)$ equals $N$. -/
@[simp]
theorem dotProduct_star_ulaSteeringVec_self (N : ℕ) (θ : ℝ) :
    star (ulaSteeringVec N θ) ⬝ᵥ ulaSteeringVec N θ = (N : ℂ) := by
  simp only [dotProduct, Pi.star_apply, star_ulaSteeringVec_mul_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The dot product $\boldsymbol{a}^T(\theta)\boldsymbol{a}^\dag(\theta)$ equals $N$. -/
@[simp]
theorem dotProduct_ulaSteeringVec_star_self (N : ℕ) (θ : ℝ) :
    ulaSteeringVec N θ ⬝ᵥ star (ulaSteeringVec N θ) = (N : ℂ) := by
  simp only [dotProduct, Pi.star_apply, ulaSteeringVec_mul_star_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Under index reversal `Fin.rev`, the centered ULA phase offset negates. -/
theorem ulaPhaseOffset_rev (N : ℕ) (k : Fin N) :
    ulaPhaseOffset N (Fin.rev k) = -ulaPhaseOffset N k := by
  have hrev : ((Fin.rev k : ℕ) : ℝ) = (N : ℝ) - 1 - (k : ℝ) := by
    have hk : (k : ℕ) + 1 ≤ N := k.isLt
    rw [Fin.val_rev, Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
    ring
  simp only [ulaPhaseOffset_apply, hrev]
  ring

/-- The sum of centered ULA phase offsets over all array elements vanishes by array symmetry. -/
theorem sum_ulaPhaseOffset_eq_zero (N : ℕ) :
    ∑ k : Fin N, ulaPhaseOffset N k = 0 := by
  have h1 : ∑ k : Fin N, ulaPhaseOffset N k = ∑ k : Fin N, ulaPhaseOffset N (Fin.rev k) :=
    (Equiv.sum_comp Fin.revPerm (fun k ↦ ulaPhaseOffset N k)).symm
  have h2 : ∑ k : Fin N, ulaPhaseOffset N (Fin.rev k) = -∑ k : Fin N, ulaPhaseOffset N k := by
    simp only [ulaPhaseOffset_rev, Finset.sum_neg_distrib]
  linarith

/-- ULA symmetry orthogonality: $\boldsymbol{a}^H(\theta)\boldsymbol{\dot{a}}(\theta) = 0$. -/
@[simp]
theorem dotProduct_star_ulaSteeringVec_ulaSteeringDerivVec (N : ℕ) (θ : ℝ) :
    star (ulaSteeringVec N θ) ⬝ᵥ ulaSteeringDerivVec N θ = 0 := by
  have hterm : ∀ k : Fin N,
      star (ulaSteeringVec N θ k) * ulaSteeringDerivVec N θ k =
        Complex.I * (Real.cos θ : ℂ) * (ulaPhaseOffset N k : ℂ) := fun k ↦ by
    calc
      star (ulaSteeringVec N θ k) * ulaSteeringDerivVec N θ k
        = Complex.I * ((ulaPhaseOffset N k * Real.cos θ : ℝ) : ℂ) *
            (star (ulaSteeringVec N θ k) * ulaSteeringVec N θ k) := by
          rw [ulaSteeringDerivVec_apply]; ring
      _ = Complex.I * (Real.cos θ : ℂ) * (ulaPhaseOffset N k : ℂ) := by
          rw [star_ulaSteeringVec_mul_self, Complex.ofReal_mul]; ring
  simp only [dotProduct, Pi.star_apply, hterm, ← Finset.mul_sum, ← Complex.ofReal_sum,
    sum_ulaPhaseOffset_eq_zero, Complex.ofReal_zero, mul_zero]

/-- Conjugate ULA symmetry orthogonality:
$\boldsymbol{\dot{a}}^H(\theta)\boldsymbol{a}(\theta) = 0$. -/
@[simp]
theorem dotProduct_star_ulaSteeringDerivVec_ulaSteeringVec (N : ℕ) (θ : ℝ) :
    star (ulaSteeringDerivVec N θ) ⬝ᵥ ulaSteeringVec N θ = 0 := by
  have h := congrArg star (dotProduct_star_ulaSteeringVec_ulaSteeringDerivVec N θ)
  rwa [star_dotProduct, star_star, star_zero] at h

/-- Conjugate-transposed ULA symmetry orthogonality:
$\boldsymbol{\dot{a}}^T(\theta)\boldsymbol{a}^\dag(\theta) = 0$. -/
@[simp]
theorem dotProduct_ulaSteeringDerivVec_star_ulaSteeringVec (N : ℕ) (θ : ℝ) :
    ulaSteeringDerivVec N θ ⬝ᵥ star (ulaSteeringVec N θ) = 0 := by
  rw [dotProduct_comm, dotProduct_star_ulaSteeringVec_ulaSteeringDerivVec]

/-- Transposed ULA symmetry orthogonality:
$\boldsymbol{a}^T(\theta)\boldsymbol{\dot{a}}^\dag(\theta) = 0$. -/
@[simp]
theorem dotProduct_ulaSteeringVec_star_ulaSteeringDerivVec (N : ℕ) (θ : ℝ) :
    ulaSteeringVec N θ ⬝ᵥ star (ulaSteeringDerivVec N θ) = 0 := by
  rw [dotProduct_comm, dotProduct_star_ulaSteeringDerivVec_ulaSteeringVec]

/-- Squared Euclidean norm $\boldsymbol{\dot{a}}^H(\theta)\boldsymbol{\dot{a}}(\theta)$ of the ULA
angular derivative vector. -/
theorem dotProduct_star_ulaSteeringDerivVec_self (N : ℕ) (θ : ℝ) :
    star (ulaSteeringDerivVec N θ) ⬝ᵥ ulaSteeringDerivVec N θ =
      ((∑ k : Fin N, (ulaPhaseOffset N k * Real.cos θ) ^ 2 : ℝ) : ℂ) := by
  have hterm : ∀ k : Fin N,
      star (ulaSteeringDerivVec N θ k) * ulaSteeringDerivVec N θ k =
        (((ulaPhaseOffset N k * Real.cos θ) ^ 2 : ℝ) : ℂ) := fun k ↦ by
    rw [ulaSteeringDerivVec_apply, RCLike.star_def, Complex.conj_mul', norm_mul, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, norm_ulaSteeringVec_apply, mul_one,
      Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
  simp only [dotProduct, Pi.star_apply, hterm, Complex.ofReal_sum]

/-- Variant of `dotProduct_star_ulaSteeringDerivVec_self` with `ulaSteeringDerivVec` on the left. -/
theorem dotProduct_ulaSteeringDerivVec_star_self (N : ℕ) (θ : ℝ) :
    ulaSteeringDerivVec N θ ⬝ᵥ star (ulaSteeringDerivVec N θ) =
      ((∑ k : Fin N, (ulaPhaseOffset N k * Real.cos θ) ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct_comm, dotProduct_star_ulaSteeringDerivVec_self]

/-! ### Section II: Point-Target Response Matrix and Gram Identities -/

/-- Point-target steering matrix $\boldsymbol{A}(\theta) = \boldsymbol{a}_r(\theta)
\boldsymbol{a}_t^T(\theta) \in \mathbb{C}^{N_{\mathrm{S}} \times M}$. -/
noncomputable def pointTargetSteeringMatrix (M N_S : ℕ) (θ : ℝ) : Matrix (Fin N_S) (Fin M) ℂ :=
  Matrix.vecMulVec (ulaSteeringVec N_S θ) (ulaSteeringVec M θ)
theorem pointTargetSteeringMatrix_def (M N_S : ℕ) (θ : ℝ) :
    pointTargetSteeringMatrix M N_S θ =
      Matrix.vecMulVec (ulaSteeringVec N_S θ) (ulaSteeringVec M θ) := rfl
@[simp, grind =]
theorem pointTargetSteeringMatrix_apply (M N_S : ℕ) (θ : ℝ) (i : Fin N_S) (j : Fin M) :
    pointTargetSteeringMatrix M N_S θ i j = ulaSteeringVec N_S θ i * ulaSteeringVec M θ j := rfl

/-- Point-target response matrix $\boldsymbol{H}_{\mathrm{S}} = \alpha \boldsymbol{A}(\theta) \in
\mathbb{C}^{N_{\mathrm{S}} \times M}$ with reflection coefficient $\alpha \in \mathbb{C}$. -/
noncomputable def pointTargetResponseMatrix (M N_S : ℕ) (α : ℂ) (θ : ℝ) :
    Matrix (Fin N_S) (Fin M) ℂ := α • pointTargetSteeringMatrix M N_S θ
theorem pointTargetResponseMatrix_def (M N_S : ℕ) (α : ℂ) (θ : ℝ) :
    pointTargetResponseMatrix M N_S α θ = α • pointTargetSteeringMatrix M N_S θ := rfl
@[simp, grind =]
theorem pointTargetResponseMatrix_apply (M N_S : ℕ) (α : ℂ) (θ : ℝ) (i : Fin N_S) (j : Fin M) :
    pointTargetResponseMatrix M N_S α θ i j =
      α * (ulaSteeringVec N_S θ i * ulaSteeringVec M θ j) := rfl

/-- Angular derivative $\boldsymbol{\dot{A}}(\theta) =
\boldsymbol{a}_r(\theta)\boldsymbol{\dot{a}}_t^T(\theta) +
\boldsymbol{\dot{a}}_r(\theta)\boldsymbol{a}_t^T(\theta)$ of the point-target steering matrix. -/
noncomputable def pointTargetDerivMatrix (M N_S : ℕ) (θ : ℝ) : Matrix (Fin N_S) (Fin M) ℂ :=
  Matrix.vecMulVec (ulaSteeringVec N_S θ) (ulaSteeringDerivVec M θ) +
    Matrix.vecMulVec (ulaSteeringDerivVec N_S θ) (ulaSteeringVec M θ)
theorem pointTargetDerivMatrix_def (M N_S : ℕ) (θ : ℝ) :
    pointTargetDerivMatrix M N_S θ =
      Matrix.vecMulVec (ulaSteeringVec N_S θ) (ulaSteeringDerivVec M θ) +
        Matrix.vecMulVec (ulaSteeringDerivVec N_S θ) (ulaSteeringVec M θ) := rfl
@[simp, grind =]
theorem pointTargetDerivMatrix_apply (M N_S : ℕ) (θ : ℝ) (i : Fin N_S) (j : Fin M) :
    pointTargetDerivMatrix M N_S θ i j =
      ulaSteeringVec N_S θ i * ulaSteeringDerivVec M θ j +
        ulaSteeringDerivVec N_S θ i * ulaSteeringVec M θ j := rfl

/-- Entrywise angular derivative of `pointTargetSteeringMatrix` is `pointTargetDerivMatrix`. -/
theorem hasDerivAt_pointTargetSteeringMatrix (M N_S : ℕ) (θ : ℝ) (i : Fin N_S) (j : Fin M) :
    HasDerivAt (fun t ↦ pointTargetSteeringMatrix M N_S t i j)
      (pointTargetDerivMatrix M N_S θ i j) θ := by
  have h := (hasDerivAt_ulaSteeringVec N_S θ i).mul (hasDerivAt_ulaSteeringVec M θ j)
  rw [add_comm] at h
  exact h

private theorem conjTranspose_vecMulVec_mul_vecMulVec {m n : ℕ}
    (u₁ u₂ : Fin n → ℂ) (v₁ v₂ : Fin m → ℂ) :
    (Matrix.vecMulVec u₁ v₁)ᴴ * Matrix.vecMulVec u₂ v₂ =
      (star u₁ ⬝ᵥ u₂) • Matrix.vecMulVec (star v₁) v₂ := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply, star_mul, Pi.star_apply,
    dotProduct]
  change ∑ k : Fin n, (star (v₁ i) * star (u₁ k)) * (u₂ k * v₂ j) =
    (∑ k : Fin n, star (u₁ k) * u₂ k) * (star (v₁ i) * v₂ j)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Gram matrix identity $\boldsymbol{A}^H(\theta)\boldsymbol{A}(\theta) =
N_{\mathrm{S}}\boldsymbol{a}_t^\dag(\theta)\boldsymbol{a}_t^T(\theta)$. -/
theorem conjTranspose_mul_pointTargetSteeringMatrix (M N_S : ℕ) (θ : ℝ) :
    (pointTargetSteeringMatrix M N_S θ)ᴴ * pointTargetSteeringMatrix M N_S θ =
      (N_S : ℂ) • Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ) := by
  rw [pointTargetSteeringMatrix_def, conjTranspose_vecMulVec_mul_vecMulVec,
    dotProduct_star_ulaSteeringVec_self]

/-- Cross-Gram matrix identity $\boldsymbol{\dot{A}}^H(\theta)\boldsymbol{A}(\theta) =
N_{\mathrm{S}}\boldsymbol{\dot{a}}_t^\dag(\theta)\boldsymbol{a}_t^T(\theta)$. -/
theorem conjTranspose_pointTargetDerivMatrix_mul_pointTargetSteeringMatrix (M N_S : ℕ) (θ : ℝ) :
    (pointTargetDerivMatrix M N_S θ)ᴴ * pointTargetSteeringMatrix M N_S θ =
      (N_S : ℂ) • Matrix.vecMulVec (star (ulaSteeringDerivVec M θ)) (ulaSteeringVec M θ) := by
  rw [pointTargetDerivMatrix_def, pointTargetSteeringMatrix_def, conjTranspose_add, Matrix.add_mul,
    conjTranspose_vecMulVec_mul_vecMulVec, conjTranspose_vecMulVec_mul_vecMulVec,
    dotProduct_star_ulaSteeringVec_self, dotProduct_star_ulaSteeringDerivVec_ulaSteeringVec,
    zero_smul, add_zero]

/-- Cross-Gram matrix identity $\boldsymbol{A}^H(\theta)\boldsymbol{\dot{A}}(\theta) =
N_{\mathrm{S}}\boldsymbol{a}_t^\dag(\theta)\boldsymbol{\dot{a}}_t^T(\theta)$. -/
theorem conjTranspose_pointTargetSteeringMatrix_mul_pointTargetDerivMatrix (M N_S : ℕ) (θ : ℝ) :
    (pointTargetSteeringMatrix M N_S θ)ᴴ * pointTargetDerivMatrix M N_S θ =
      (N_S : ℂ) • Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringDerivVec M θ) := by
  rw [pointTargetSteeringMatrix_def, pointTargetDerivMatrix_def, Matrix.mul_add,
    conjTranspose_vecMulVec_mul_vecMulVec, conjTranspose_vecMulVec_mul_vecMulVec,
    dotProduct_star_ulaSteeringVec_self, dotProduct_star_ulaSteeringVec_ulaSteeringDerivVec,
    zero_smul, add_zero]

/-- Derivative Gram matrix identity $\boldsymbol{\dot{A}}^H(\theta)\boldsymbol{\dot{A}}(\theta) =
N_{\mathrm{S}}\boldsymbol{\dot{a}}_t^\dag(\theta)\boldsymbol{\dot{a}}_t^T(\theta) +
\|\boldsymbol{\dot{a}}_r(\theta)\|^2 \boldsymbol{a}_t^\dag(\theta)\boldsymbol{a}_t^T(\theta)$. -/
theorem conjTranspose_mul_pointTargetDerivMatrix (M N_S : ℕ) (θ : ℝ) :
    (pointTargetDerivMatrix M N_S θ)ᴴ * pointTargetDerivMatrix M N_S θ =
      (N_S : ℂ) • Matrix.vecMulVec (star (ulaSteeringDerivVec M θ)) (ulaSteeringDerivVec M θ) +
        (star (ulaSteeringDerivVec N_S θ) ⬝ᵥ ulaSteeringDerivVec N_S θ) •
          Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ) := by
  rw [pointTargetDerivMatrix_def, conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, conjTranspose_vecMulVec_mul_vecMulVec, conjTranspose_vecMulVec_mul_vecMulVec,
    conjTranspose_vecMulVec_mul_vecMulVec, conjTranspose_vecMulVec_mul_vecMulVec,
    dotProduct_star_ulaSteeringVec_self, dotProduct_star_ulaSteeringVec_ulaSteeringDerivVec,
    dotProduct_star_ulaSteeringDerivVec_ulaSteeringVec, zero_smul, add_zero, zero_smul, zero_add]

/-! ### Section II: Radar Echo Signal and Point-Target CRB -/

/-- Received radar echo signal $\boldsymbol{Y}_{\mathrm{S}} = \boldsymbol{H}_{\mathrm{S}}
\boldsymbol{X} + \boldsymbol{Z}_{\mathrm{S}} \in \mathbb{C}^{N_{\mathrm{S}} \times L}$. -/
def echoSignal {M N_S L : ℕ} (H_S : Matrix (Fin N_S) (Fin M) ℂ)
    (X : Matrix (Fin M) (Fin L) ℂ) (Z_S : Matrix (Fin N_S) (Fin L) ℂ) :
    Matrix (Fin N_S) (Fin L) ℂ := H_S * X + Z_S
theorem echoSignal_def {M N_S L : ℕ} (H_S : Matrix (Fin N_S) (Fin M) ℂ)
    (X : Matrix (Fin M) (Fin L) ℂ) (Z_S : Matrix (Fin N_S) (Fin L) ℂ) :
    echoSignal H_S X Z_S = H_S * X + Z_S := rfl
@[simp, grind =]
theorem echoSignal_apply {M N_S L : ℕ} (H_S : Matrix (Fin N_S) (Fin M) ℂ)
    (X : Matrix (Fin M) (Fin L) ℂ) (Z_S : Matrix (Fin N_S) (Fin L) ℂ) (i : Fin N_S) (l : Fin L) :
    echoSignal H_S X Z_S i l = (H_S * X) i l + Z_S i l := rfl

/-- Real trace functional
$\mathrm{Re}\,\mathrm{tr}(\boldsymbol{A}^H\boldsymbol{A}\boldsymbol{S})$. -/
noncomputable def crb1TraceAA {M N_S : ℕ} (A : Matrix (Fin N_S) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) : ℝ := RCLike.re (Aᴴ * A * S).trace
theorem crb1TraceAA_def {M N_S : ℕ} (A : Matrix (Fin N_S) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) : crb1TraceAA A S = RCLike.re (Aᴴ * A * S).trace := rfl
@[simp, grind =]
theorem crb1TraceAA_apply {M N_S : ℕ} (A : Matrix (Fin N_S) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) : crb1TraceAA A S = RCLike.re (Aᴴ * A * S).trace := rfl

/-- Real trace functional $\mathrm{Re}\,\mathrm{tr}(\boldsymbol{\dot{A}}^H\boldsymbol{\dot{A}}
\boldsymbol{S})$. -/
noncomputable def crb1TraceAdotAdot {M N_S : ℕ} (Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) : ℝ := RCLike.re (Adotᴴ * Adot * S).trace
theorem crb1TraceAdotAdot_def {M N_S : ℕ} (Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    crb1TraceAdotAdot Adot S = RCLike.re (Adotᴴ * Adot * S).trace := rfl
@[simp, grind =]
theorem crb1TraceAdotAdot_apply {M N_S : ℕ} (Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    crb1TraceAdotAdot Adot S = RCLike.re (Adotᴴ * Adot * S).trace := rfl

/-- Complex cross-trace functional
$\mathrm{tr}(\boldsymbol{\dot{A}}^H\boldsymbol{A}\boldsymbol{S})$. -/
noncomputable def crb1TraceAdotA {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) : ℂ := (Adotᴴ * A * S).trace
theorem crb1TraceAdotA_def {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) : crb1TraceAdotA A Adot S = (Adotᴴ * A * S).trace := rfl
@[simp, grind =]
theorem crb1TraceAdotA_apply {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) : crb1TraceAdotA A Adot S = (Adotᴴ * A * S).trace := rfl

/-- Denominator $\mathrm{tr}(\boldsymbol{\dot{A}}^H\boldsymbol{\dot{A}}\boldsymbol{S})
\mathrm{tr}(\boldsymbol{A}^H\boldsymbol{A}\boldsymbol{S}) -
|\mathrm{tr}(\boldsymbol{\dot{A}}^H\boldsymbol{A}\boldsymbol{S})|^2$ of the point-target CRB. -/
noncomputable def crb1Denom {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  crb1TraceAdotAdot Adot S * crb1TraceAA A S - ‖crb1TraceAdotA A Adot S‖ ^ 2
theorem crb1Denom_def {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    crb1Denom A Adot S =
      crb1TraceAdotAdot Adot S * crb1TraceAA A S - ‖crb1TraceAdotA A Adot S‖ ^ 2 := rfl
@[simp, grind =]
theorem crb1Denom_apply {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    crb1Denom A Adot S =
      crb1TraceAdotAdot Adot S * crb1TraceAA A S - ‖crb1TraceAdotA A Adot S‖ ^ 2 := rfl

/-- Point-target angle estimation Cramér–Rao bound
$\mathrm{CRB}_1(\boldsymbol{S}) = \frac{\frac{\sigma_{\mathrm{S}}^2}{2|\alpha|^2 L}
\mathrm{tr}(\boldsymbol{A}^H\boldsymbol{A}\boldsymbol{S})}{\mathrm{tr}(\boldsymbol{\dot{A}}^H
\boldsymbol{\dot{A}}\boldsymbol{S})\mathrm{tr}(\boldsymbol{A}^H\boldsymbol{A}\boldsymbol{S}) -
|\mathrm{tr}(\boldsymbol{\dot{A}}^H\boldsymbol{A}\boldsymbol{S})|^2}$. -/
noncomputable def pointTargetCRB {M N_S : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (S : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ((σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ))) * crb1TraceAA A S) / crb1Denom A Adot S
theorem pointTargetCRB_def {M N_S : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (S : Matrix (Fin M) (Fin M) ℂ) :
    pointTargetCRB σ_S_sq α L A Adot S =
      ((σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ))) * crb1TraceAA A S) / crb1Denom A Adot S := rfl
@[simp, grind =]
theorem pointTargetCRB_apply {M N_S : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (S : Matrix (Fin M) (Fin M) ℂ) :
    pointTargetCRB σ_S_sq α L A Adot S =
      ((σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ))) * crb1TraceAA A S) / crb1Denom A Adot S := rfl

/-- Trace of $\boldsymbol{u}^\dag\boldsymbol{v}^T\boldsymbol{S}$ equals
$\boldsymbol{v}^T\boldsymbol{S}\boldsymbol{u}^\dag$. -/
theorem trace_vecMulVec_star_mul {M : ℕ} (u v : Fin M → ℂ) (S : Matrix (Fin M) (Fin M) ℂ) :
    (Matrix.vecMulVec (star u) v * S).trace = v ⬝ᵥ (S *ᵥ star u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply,
    dotProduct, mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem trace_vecMulVec_star_mul_vecMulVec_star {M : ℕ} (u v s : Fin M → ℂ) :
    (Matrix.vecMulVec (star u) v * Matrix.vecMulVec s (star s)).trace =
      (v ⬝ᵥ s) * star (u ⬝ᵥ s) := by
  rw [trace_vecMulVec_star_mul]
  simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, star_sum, star_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For $\boldsymbol{S} = \boldsymbol{s}\boldsymbol{s}^H$,
$\mathrm{tr}(\boldsymbol{A}^H\boldsymbol{A}\boldsymbol{S}) =
N_{\mathrm{S}}|\boldsymbol{a}_t^T(\theta)\boldsymbol{s}|^2$. -/
theorem crb1TraceAA_pointTarget_vecMulVec {M N_S : ℕ} (θ : ℝ) (s : Fin M → ℂ) :
    crb1TraceAA (pointTargetSteeringMatrix M N_S θ) (Matrix.vecMulVec s (star s)) =
      (N_S : ℝ) * ‖ulaSteeringVec M θ ⬝ᵥ s‖ ^ 2 := by
  rw [crb1TraceAA_def, conjTranspose_mul_pointTargetSteeringMatrix, Matrix.smul_mul,
    Matrix.trace_smul, trace_vecMulVec_star_mul_vecMulVec_star, RCLike.star_def,
    Complex.mul_conj', smul_eq_mul, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]

/-- For $\boldsymbol{S} = \boldsymbol{s}\boldsymbol{s}^H$,
$\mathrm{tr}(\boldsymbol{\dot{A}}^H\boldsymbol{A}\boldsymbol{S}) =
N_{\mathrm{S}}(\boldsymbol{a}_t^T(\theta)\boldsymbol{s})
(\boldsymbol{\dot{a}}_t^T(\theta)\boldsymbol{s})^\dag$. -/
theorem crb1TraceAdotA_pointTarget_vecMulVec {M N_S : ℕ} (θ : ℝ) (s : Fin M → ℂ) :
    crb1TraceAdotA (pointTargetSteeringMatrix M N_S θ) (pointTargetDerivMatrix M N_S θ)
      (Matrix.vecMulVec s (star s)) =
      (N_S : ℂ) * ((ulaSteeringVec M θ ⬝ᵥ s) * star (ulaSteeringDerivVec M θ ⬝ᵥ s)) := by
  rw [crb1TraceAdotA_def, conjTranspose_pointTargetDerivMatrix_mul_pointTargetSteeringMatrix,
    Matrix.smul_mul, Matrix.trace_smul, trace_vecMulVec_star_mul_vecMulVec_star, smul_eq_mul]

/-- For $\boldsymbol{S} = \boldsymbol{s}\boldsymbol{s}^H$,
$\mathrm{tr}(\boldsymbol{\dot{A}}^H\boldsymbol{\dot{A}}\boldsymbol{S}) =
N_{\mathrm{S}}|\boldsymbol{\dot{a}}_t^T(\theta)\boldsymbol{s}|^2 +
\|\boldsymbol{\dot{a}}_r(\theta)\|^2 |\boldsymbol{a}_t^T(\theta)\boldsymbol{s}|^2$. -/
theorem crb1TraceAdotAdot_pointTarget_vecMulVec {M N_S : ℕ} (θ : ℝ) (s : Fin M → ℂ) :
    crb1TraceAdotAdot (pointTargetDerivMatrix M N_S θ) (Matrix.vecMulVec s (star s)) =
      (N_S : ℝ) * ‖ulaSteeringDerivVec M θ ⬝ᵥ s‖ ^ 2 +
        (∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) *
          ‖ulaSteeringVec M θ ⬝ᵥ s‖ ^ 2 := by
  rw [crb1TraceAdotAdot_def, conjTranspose_mul_pointTargetDerivMatrix, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_vecMulVec_star_mul_vecMulVec_star, trace_vecMulVec_star_mul_vecMulVec_star,
    dotProduct_star_ulaSteeringDerivVec_self, RCLike.star_def, Complex.mul_conj',
    Complex.mul_conj', smul_eq_mul, smul_eq_mul, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]

/-- For $\boldsymbol{S} = \boldsymbol{s}\boldsymbol{s}^H$, the denominator of
$\mathrm{CRB}_1(\boldsymbol{S})$ simplifies to
$N_{\mathrm{S}}\|\boldsymbol{\dot{a}}_r(\theta)\|^2
|\boldsymbol{a}_t^T(\theta)\boldsymbol{s}|^4$. -/
theorem crb1Denom_pointTarget_vecMulVec {M N_S : ℕ} (θ : ℝ) (s : Fin M → ℂ) :
    crb1Denom (pointTargetSteeringMatrix M N_S θ) (pointTargetDerivMatrix M N_S θ)
      (Matrix.vecMulVec s (star s)) =
      (N_S : ℝ) * (∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) *
        (‖ulaSteeringVec M θ ⬝ᵥ s‖ ^ 2) ^ 2 := by
  rw [crb1Denom_def, crb1TraceAdotAdot_pointTarget_vecMulVec, crb1TraceAA_pointTarget_vecMulVec,
    crb1TraceAdotA_pointTarget_vecMulVec, norm_mul, norm_mul, Complex.norm_natCast, norm_star,
    mul_pow, mul_pow]
  ring

/-- Rank-one reduction of the point-target CRB: when $\boldsymbol{S} = \boldsymbol{s}
\boldsymbol{s}^H$, $\mathrm{CRB}_1(\boldsymbol{S}) =
\frac{\sigma_{\mathrm{S}}^2}{2|\alpha|^2 L \|\boldsymbol{\dot{a}}_r(\theta)\|^2
|\boldsymbol{a}_t^T(\theta)\boldsymbol{s}|^2}$. -/
theorem pointTargetCRB_vecMulVec {M N_S : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ) (θ : ℝ)
    (s : Fin M → ℂ) (hNS : 0 < N_S) (hs : ulaSteeringVec M θ ⬝ᵥ s ≠ 0) :
    pointTargetCRB σ_S_sq α L (pointTargetSteeringMatrix M N_S θ)
      (pointTargetDerivMatrix M N_S θ) (Matrix.vecMulVec s (star s)) =
      σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ) *
        (∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) *
        ‖ulaSteeringVec M θ ⬝ᵥ s‖ ^ 2) := by
  have hNS_ne : (N_S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNS.ne'
  have hs_ne : ‖ulaSteeringVec M θ ⬝ᵥ s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hs)
  rw [pointTargetCRB_def, crb1TraceAA_pointTarget_vecMulVec, crb1Denom_pointTarget_vecMulVec]
  set c_r := ∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2
  set z := ‖ulaSteeringVec M θ ⬝ᵥ s‖ ^ 2
  calc
    (σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ)) * ((N_S : ℝ) * z)) / ((N_S : ℝ) * c_r * z ^ 2)
      = ((N_S : ℝ) * z) * (σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ))) /
          (((N_S : ℝ) * z) * (c_r * z)) := by congr 1 <;> ring
    _ = (σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ))) / (c_r * z) :=
        mul_div_mul_left _ _ (mul_ne_zero hNS_ne hs_ne)
    _ = σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ) * c_r * z) := by rw [div_div, ← mul_assoc]

/-! ### Section II: Extended-Target Response Matrix, FIM, and CRB -/

/-- Extended-target response matrix $\boldsymbol{H}_{\mathrm{S}} = \sum_{q=1}^Q \alpha_q
\boldsymbol{a}_r(\theta_q)\boldsymbol{a}_t^T(\theta_q) \in \mathbb{C}^{N_{\mathrm{S}} \times M}$. -/
noncomputable def extendedTargetResponseMatrix (M N_S Q : ℕ) (α : Fin Q → ℂ) (θ : Fin Q → ℝ) :
    Matrix (Fin N_S) (Fin M) ℂ :=
  ∑ q : Fin Q, α q • pointTargetSteeringMatrix M N_S (θ q)
theorem extendedTargetResponseMatrix_def (M N_S Q : ℕ) (α : Fin Q → ℂ) (θ : Fin Q → ℝ) :
    extendedTargetResponseMatrix M N_S Q α θ =
      ∑ q : Fin Q, α q • pointTargetSteeringMatrix M N_S (θ q) := rfl
@[simp, grind =]
theorem extendedTargetResponseMatrix_apply (M N_S Q : ℕ) (α : Fin Q → ℂ) (θ : Fin Q → ℝ)
    (i : Fin N_S) (j : Fin M) :
    extendedTargetResponseMatrix M N_S Q α θ i j =
      ∑ q : Fin Q, α q * pointTargetSteeringMatrix M N_S (θ q) i j := by
  simp only [extendedTargetResponseMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Fisher information matrix $\boldsymbol{J} = \frac{L}{\sigma_{\mathrm{S}}^2}
\boldsymbol{S}^T \otimes \boldsymbol{I}_{N_{\mathrm{S}}}$ for extended-target estimation. -/
noncomputable def extendedTargetFIM {M : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (S : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M × Fin N_S) (Fin M × Fin N_S) ℂ :=
  ((L : ℂ) / (σ_S_sq : ℂ)) • (Sᵀ ⊗ₖ (1 : Matrix (Fin N_S) (Fin N_S) ℂ))
theorem extendedTargetFIM_def {M : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    extendedTargetFIM N_S σ_S_sq L S =
      ((L : ℂ) / (σ_S_sq : ℂ)) • (Sᵀ ⊗ₖ (1 : Matrix (Fin N_S) (Fin N_S) ℂ)) := rfl
@[simp, grind =]
theorem extendedTargetFIM_apply {M : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (S : Matrix (Fin M) (Fin M) ℂ) (i j : Fin M × Fin N_S) :
    extendedTargetFIM N_S σ_S_sq L S i j =
      ((L : ℂ) / (σ_S_sq : ℂ)) * (S j.1 i.1 * (1 : Matrix (Fin N_S) (Fin N_S) ℂ) i.2 j.2) := rfl

/-- Scalar extended-target CRB performance metric
$\mathrm{CRB}_2(\boldsymbol{S}) = \frac{\sigma_{\mathrm{S}}^2 N_{\mathrm{S}}}{L}
\mathrm{Re}\,\mathrm{tr}(\boldsymbol{S}^{-1})$. -/
noncomputable def extendedTargetCRB {M : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (S : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  (σ_S_sq * (N_S : ℝ) / (L : ℝ)) * RCLike.re S⁻¹.trace
theorem extendedTargetCRB_def {M : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    extendedTargetCRB N_S σ_S_sq L S =
      (σ_S_sq * (N_S : ℝ) / (L : ℝ)) * RCLike.re S⁻¹.trace := rfl
@[simp, grind =]
theorem extendedTargetCRB_apply {M : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    extendedTargetCRB N_S σ_S_sq L S =
      (σ_S_sq * (N_S : ℝ) / (L : ℝ)) * RCLike.re S⁻¹.trace := rfl

private theorem matrix_inv_smul_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (hc : c ≠ 0) (A : Matrix n n ℂ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · have h := Matrix.inv_smul' A (Units.mk0 c hc) hA
    simpa [Units.smul_def] using h
  · have hA0 : A.det = 0 := not_imp_comm.mp isUnit_iff_ne_zero.mpr hA
    have hcA : ¬IsUnit (c • A).det := by
      rw [Matrix.det_smul, hA0, mul_zero]; exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hA, Matrix.nonsing_inv_apply_not_isUnit _ hcA,
      smul_zero]

/-- The inverse of `extendedTargetFIM` equals
$\frac{\sigma_{\mathrm{S}}^2}{L}(\boldsymbol{S}^{-1})^T \otimes \boldsymbol{I}_{N_{\mathrm{S}}}$. -/
theorem inv_extendedTargetFIM {M : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (S : Matrix (Fin M) (Fin M) ℂ) (hσ : 0 < σ_S_sq) (hL : 0 < L) :
    (extendedTargetFIM N_S σ_S_sq L S)⁻¹ =
      ((σ_S_sq : ℂ) / (L : ℂ)) • ((S⁻¹)ᵀ ⊗ₖ (1 : Matrix (Fin N_S) (Fin N_S) ℂ)) := by
  have hc : ((L : ℂ) / (σ_S_sq : ℂ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hL.ne') (Complex.ofReal_ne_zero.mpr hσ.ne')
  rw [extendedTargetFIM_def, matrix_inv_smul_of_ne_zero _ hc, inv_div, Matrix.inv_kronecker,
    Matrix.transpose_nonsing_inv, inv_one]

/-- The trace of the inverse Fisher information matrix equals $\mathrm{CRB}_2(\boldsymbol{S})$. -/
theorem re_trace_inv_extendedTargetFIM {M : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (S : Matrix (Fin M) (Fin M) ℂ) (hσ : 0 < σ_S_sq) (hL : 0 < L) :
    RCLike.re (extendedTargetFIM N_S σ_S_sq L S)⁻¹.trace =
      extendedTargetCRB N_S σ_S_sq L S := by
  rw [inv_extendedTargetFIM N_S σ_S_sq L S hσ hL, Matrix.trace_smul, Matrix.trace_kronecker,
    Matrix.trace_transpose, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hcast : ((σ_S_sq : ℂ) / (L : ℂ)) * (S⁻¹.trace * (N_S : ℂ)) =
      (((σ_S_sq * (N_S : ℝ) / (L : ℝ) : ℝ) : ℂ) * S⁻¹.trace) := by push_cast; ring
  rw [hcast, RCLike.re_to_complex, Complex.re_ofReal_mul]
  rfl

/-! ### Section II: MIMO Communication Rate, Harvested Energy, and C-R-E Regions -/

/-- Received signal $\boldsymbol{y}_{\mathrm{ID}} = \boldsymbol{H}_{\mathrm{ID}}\boldsymbol{x} +
\boldsymbol{z}_{\mathrm{ID}} \in \mathbb{C}^{N_{\mathrm{ID}}}$ at the ID receiver. -/
def idReceivedSignal {M N_ID : ℕ} (H_ID : Matrix (Fin N_ID) (Fin M) ℂ)
    (x : Fin M → ℂ) (z_ID : Fin N_ID → ℂ) : Fin N_ID → ℂ := H_ID *ᵥ x + z_ID
theorem idReceivedSignal_def {M N_ID : ℕ} (H_ID : Matrix (Fin N_ID) (Fin M) ℂ)
    (x : Fin M → ℂ) (z_ID : Fin N_ID → ℂ) : idReceivedSignal H_ID x z_ID = H_ID *ᵥ x + z_ID := rfl
@[simp, grind =]
theorem idReceivedSignal_apply {M N_ID : ℕ} (H_ID : Matrix (Fin N_ID) (Fin M) ℂ)
    (x : Fin M → ℂ) (z_ID : Fin N_ID → ℂ) (i : Fin N_ID) :
    idReceivedSignal H_ID x z_ID i = (H_ID *ᵥ x) i + z_ID i := rfl

/-- Achievable MIMO communication data rate $R(\boldsymbol{S}) = \log_2 \det\big(\boldsymbol{I} +
\frac{1}{\sigma_{\mathrm{ID}}^2}\boldsymbol{H}_{\mathrm{ID}}\boldsymbol{S}
\boldsymbol{H}_{\mathrm{ID}}^H\big)$ in bps/Hz. -/
noncomputable def achievableRate {M N_ID : ℕ} (σ_ID_sq : ℝ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (S : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  Real.logb 2 (RCLike.re (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ)).det)
theorem achievableRate_def {M N_ID : ℕ} (σ_ID_sq : ℝ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (S : Matrix (Fin M) (Fin M) ℂ) :
    achievableRate σ_ID_sq H_ID S =
      Real.logb 2 (RCLike.re (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ)).det) := rfl
@[simp, grind =]
theorem achievableRate_apply {M N_ID : ℕ} (σ_ID_sq : ℝ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (S : Matrix (Fin M) (Fin M) ℂ) :
    achievableRate σ_ID_sq H_ID S =
      Real.logb 2 (RCLike.re (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ)).det) := rfl

/-- Harvested RF power $E(\boldsymbol{S}) = \mathrm{Re}\,\mathrm{tr}(\boldsymbol{H}_{\mathrm{EH}}
\boldsymbol{S}\boldsymbol{H}_{\mathrm{EH}}^H)$ at the EH receiver. -/
noncomputable def harvestedEnergy {M N_EH : ℕ}
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (S : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  RCLike.re (H_EH * S * H_EHᴴ).trace
theorem harvestedEnergy_def {M N_EH : ℕ}
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (S : Matrix (Fin M) (Fin M) ℂ) :
    harvestedEnergy H_EH S = RCLike.re (H_EH * S * H_EHᴴ).trace := rfl
@[simp, grind =]
theorem harvestedEnergy_apply {M N_EH : ℕ}
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (S : Matrix (Fin M) (Fin M) ℂ) :
    harvestedEnergy H_EH S = RCLike.re (H_EH * S * H_EHᴴ).trace := rfl

/-- Cyclic trace reformulation of harvested energy:
$E(\boldsymbol{S}) = \mathrm{Re}\,\mathrm{tr}(\boldsymbol{H}_{\mathrm{EH}}^H
\boldsymbol{H}_{\mathrm{EH}}\boldsymbol{S})$. -/
theorem harvestedEnergy_eq_trace_conjTranspose_mul {M N_EH : ℕ}
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (S : Matrix (Fin M) (Fin M) ℂ) :
    harvestedEnergy H_EH S = RCLike.re (H_EHᴴ * H_EH * S).trace := by
  rw [harvestedEnergy_def, Matrix.trace_mul_cycle, Matrix.mul_assoc]

/-- The harvested energy $E(\boldsymbol{S})$ is non-negative for $\boldsymbol{S} \succeq
\boldsymbol{0}$. -/
theorem harvestedEnergy_nonneg {M N_EH : ℕ}
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) : 0 ≤ harvestedEnergy H_EH S :=
  (RCLike.nonneg_iff.mp (hS.mul_mul_conjTranspose_same H_EH).trace_nonneg).1

/-- For any positive semidefinite matrix $\boldsymbol{Q} \succeq \boldsymbol{0}$,
$\det(\boldsymbol{I} + \boldsymbol{Q}) \ge 1$. -/
theorem one_le_re_det_one_add_of_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.PosSemidef) : 1 ≤ RCLike.re (1 + Q).det := by
  let U : Matrix (Fin n) (Fin n) ℂ := hQ.isHermitian.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hQ.isHermitian.eigenvectorUnitary
  have hD : 1 + Q =
      U * Matrix.diagonal (fun i : Fin n ↦ ((1 + hQ.isHermitian.eigenvalues i : ℝ) : ℂ)) *
        star U := by
    conv_lhs => rw [hQ.isHermitian.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    calc
      1 + U * Matrix.diagonal (RCLike.ofReal ∘ hQ.isHermitian.eigenvalues) * star U
        = U * 1 * star U +
            U * Matrix.diagonal (RCLike.ofReal ∘ hQ.isHermitian.eigenvalues) * star U := by
          rw [Matrix.mul_one, hU_mul]
      _ = U * (1 + Matrix.diagonal (RCLike.ofReal ∘ hQ.isHermitian.eigenvalues)) * star U := by
          rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i : Fin n ↦ ((1 + hQ.isHermitian.eigenvalues i : ℝ) : ℂ)) *
            star U := by
          congr 2; rw [← Matrix.diagonal_one, Matrix.diagonal_add]; ext i j; simp
  have hdet : (1 + Q).det =
      (((∏ i : Fin n, (1 + hQ.isHermitian.eigenvalues i) : ℝ) : ℂ)) := by
    rw [hD, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_mul,
      Matrix.det_one, one_mul, Matrix.det_diagonal]
    simp
  rw [hdet]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  exact Finset.one_le_prod₀ fun i _ ↦ le_add_of_nonneg_right (hQ.eigenvalues_nonneg i)

/-- The achievable communication rate $R(\boldsymbol{S})$ is non-negative for $\boldsymbol{S}
\succeq \boldsymbol{0}$ and $\sigma_{\mathrm{ID}}^2 > 0$. -/
theorem achievableRate_nonneg {M N_ID : ℕ} {σ_ID_sq : ℝ}
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosSemidef) (hσ : 0 < σ_ID_sq) :
    0 ≤ achievableRate σ_ID_sq H_ID S := by
  rw [achievableRate_def]
  have hQ : (((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ)).PosSemidef := by
    change ((1 / σ_ID_sq : ℝ) • (H_ID * S * H_IDᴴ)).PosSemidef
    exact (hS.mul_mul_conjTranspose_same H_ID).smul (one_div_nonneg.mpr hσ.le)
  exact Real.logb_nonneg one_lt_two (one_le_re_det_one_add_of_posSemidef hQ)

/-- Achievable C-R-E region $\mathcal{C}_1$ for the point-target sensing case ($i = 1$). -/
def creRegionPoint {M N_S N_ID N_EH : ℕ} (σ_S_sq σ_ID_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (P : ℝ) :
    Set (ℝ × ℝ × ℝ) :=
  {cre | ∃ S : Matrix (Fin M) (Fin M) ℂ,
    S.PosSemidef ∧ RCLike.re S.trace ≤ P ∧ 0 < crb1Denom A Adot S ∧
    pointTargetCRB σ_S_sq α L A Adot S ≤ cre.1 ∧
    cre.2.1 ≤ achievableRate σ_ID_sq H_ID S ∧ cre.2.2 ≤ harvestedEnergy H_EH S}
theorem creRegionPoint_def {M N_S N_ID N_EH : ℕ} (σ_S_sq σ_ID_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (P : ℝ) :
    creRegionPoint σ_S_sq σ_ID_sq α L A Adot H_ID H_EH P =
      {cre | ∃ S : Matrix (Fin M) (Fin M) ℂ,
        S.PosSemidef ∧ RCLike.re S.trace ≤ P ∧ 0 < crb1Denom A Adot S ∧
        pointTargetCRB σ_S_sq α L A Adot S ≤ cre.1 ∧
        cre.2.1 ≤ achievableRate σ_ID_sq H_ID S ∧ cre.2.2 ≤ harvestedEnergy H_EH S} := rfl
@[simp, grind =]
theorem mem_creRegionPoint_iff {M N_S N_ID N_EH : ℕ} (σ_S_sq σ_ID_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (P : ℝ)
    (cre : ℝ × ℝ × ℝ) :
    cre ∈ creRegionPoint σ_S_sq σ_ID_sq α L A Adot H_ID H_EH P ↔
      ∃ S : Matrix (Fin M) (Fin M) ℂ,
        S.PosSemidef ∧ RCLike.re S.trace ≤ P ∧ 0 < crb1Denom A Adot S ∧
        pointTargetCRB σ_S_sq α L A Adot S ≤ cre.1 ∧
        cre.2.1 ≤ achievableRate σ_ID_sq H_ID S ∧ cre.2.2 ≤ harvestedEnergy H_EH S := Iff.rfl

/-- Achievable C-R-E region $\mathcal{C}_2$ for the extended-target sensing case ($i = 2$). -/
def creRegionExtended {M N_ID N_EH : ℕ} (N_S : ℕ) (σ_S_sq σ_ID_sq : ℝ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (P : ℝ) :
    Set (ℝ × ℝ × ℝ) :=
  {cre | ∃ S : Matrix (Fin M) (Fin M) ℂ,
    S.PosDef ∧ RCLike.re S.trace ≤ P ∧ extendedTargetCRB N_S σ_S_sq L S ≤ cre.1 ∧
    cre.2.1 ≤ achievableRate σ_ID_sq H_ID S ∧ cre.2.2 ≤ harvestedEnergy H_EH S}
theorem creRegionExtended_def {M N_ID N_EH : ℕ} (N_S : ℕ) (σ_S_sq σ_ID_sq : ℝ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (P : ℝ) :
    creRegionExtended N_S σ_S_sq σ_ID_sq L H_ID H_EH P =
      {cre | ∃ S : Matrix (Fin M) (Fin M) ℂ,
        S.PosDef ∧ RCLike.re S.trace ≤ P ∧ extendedTargetCRB N_S σ_S_sq L S ≤ cre.1 ∧
        cre.2.1 ≤ achievableRate σ_ID_sq H_ID S ∧ cre.2.2 ≤ harvestedEnergy H_EH S} := rfl
@[simp, grind =]
theorem mem_creRegionExtended_iff {M N_ID N_EH : ℕ} (N_S : ℕ) (σ_S_sq σ_ID_sq : ℝ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (P : ℝ)
    (cre : ℝ × ℝ × ℝ) :
    cre ∈ creRegionExtended N_S σ_S_sq σ_ID_sq L H_ID H_EH P ↔
      ∃ S : Matrix (Fin M) (Fin M) ℂ,
        S.PosDef ∧ RCLike.re S.trace ≤ P ∧ extendedTargetCRB N_S σ_S_sq L S ≤ cre.1 ∧
        cre.2.1 ≤ achievableRate σ_ID_sq H_ID S ∧ cre.2.2 ≤ harvestedEnergy H_EH S := Iff.rfl

/-! ### Section III-A: Three Vertices of the Pareto Boundary -/

open scoped MatrixOrder in
/-- The trace of the product of two positive semidefinite matrices has non-negative real part. -/
theorem re_trace_mul_nonneg_of_posSemidef {M : ℕ} {A S : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) (hS : S.PosSemidef) : 0 ≤ RCLike.re (A * S).trace := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (RCLike.nonneg_iff.mp (hA.mul_mul_conjTranspose_same X).trace_nonneg).1

/-- Power-budget-saturating rank-one E-max transmit covariance matrix
$\boldsymbol{S}_{\mathrm{EH}} =
P \boldsymbol{v}_{\mathrm{EH},1}\boldsymbol{v}_{\mathrm{EH},1}^H$. -/
noncomputable def ehMaxCovariance {M : ℕ} (P : ℝ) (v_EH : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (P : ℂ) • Matrix.vecMulVec v_EH (star v_EH)
theorem ehMaxCovariance_def {M : ℕ} (P : ℝ) (v_EH : Fin M → ℂ) :
    ehMaxCovariance P v_EH = (P : ℂ) • Matrix.vecMulVec v_EH (star v_EH) := rfl
@[simp, grind =]
theorem ehMaxCovariance_apply {M : ℕ} (P : ℝ) (v_EH : Fin M → ℂ) (i j : Fin M) :
    ehMaxCovariance P v_EH i j = (P : ℂ) * (v_EH i * star (v_EH j)) := rfl

/-- `ehMaxCovariance P v_EH` is positive semidefinite for $P \ge 0$. -/
theorem posSemidef_ehMaxCovariance {M : ℕ} {P : ℝ} (hP : 0 ≤ P) (v_EH : Fin M → ℂ) :
    (ehMaxCovariance P v_EH).PosSemidef := by
  change (P • Matrix.vecMulVec v_EH (star v_EH)).PosSemidef
  exact (posSemidef_vecMulVec_self_star v_EH).smul hP

/-- For any unit vector $\boldsymbol{v}_{\mathrm{EH}}$, $\mathrm{tr}(\boldsymbol{S}_{\mathrm{EH}})
= P$. -/
theorem trace_ehMaxCovariance {M : ℕ} (P : ℝ) {v_EH : Fin M → ℂ}
    (hv : star v_EH ⬝ᵥ v_EH = 1) :
    RCLike.re (ehMaxCovariance P v_EH).trace = P := by
  have htr : (Matrix.vecMulVec v_EH (star v_EH)).trace = 1 := by
    rw [← dotProduct_comm] at hv; exact hv
  simp [ehMaxCovariance_def, htr]

/-- Closed-form harvested energy at `ehMaxCovariance P v_EH`. -/
theorem harvestedEnergy_ehMaxCovariance {M N_EH : ℕ} (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (P : ℝ) (v_EH : Fin M → ℂ) :
    harvestedEnergy H_EH (ehMaxCovariance P v_EH) =
      P * RCLike.re (star v_EH ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ v_EH)) := by
  rw [harvestedEnergy_eq_trace_conjTranspose_mul, ehMaxCovariance_def, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul,
    Matrix.trace_mul_comm]
  have h : (Matrix.vecMulVec v_EH (star v_EH) * (H_EHᴴ * H_EH)).trace =
      star v_EH ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ v_EH) := by
    simpa using trace_vecMulVec_star_mul (star v_EH) (star v_EH) (H_EHᴴ * H_EH)
  rw [h]; rfl

/-- Optimality of `ehMaxCovariance P v_EH` for the E-max problem when
$\boldsymbol{v}_{\mathrm{EH}}$ is a unit dominant right singular vector of
$\boldsymbol{H}_{\mathrm{EH}}$. -/
theorem harvestedEnergy_le_ehMaxCovariance {M N_EH : ℕ}
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) {P : ℝ} {v_EH : Fin M → ℂ}
    (hv_dom : ((star v_EH ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ v_EH)) • (1 : Matrix (Fin M) (Fin M) ℂ) -
      H_EHᴴ * H_EH).PosSemidef)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef) (hTr : RCLike.re S.trace ≤ P) :
    harvestedEnergy H_EH S ≤ harvestedEnergy H_EH (ehMaxCovariance P v_EH) := by
  have hdiff := re_trace_mul_nonneg_of_posSemidef hv_dom hS
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] at hdiff
  have hlam_nonneg : 0 ≤ star v_EH ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ v_EH) :=
    (posSemidef_conjTranspose_mul_self H_EH).dotProduct_mulVec_nonneg v_EH
  have hlam_im : (star v_EH ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ v_EH)).im = 0 :=
    (Complex.nonneg_iff.mp hlam_nonneg).2.symm
  have hlam_re : 0 ≤ RCLike.re (star v_EH ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ v_EH)) :=
    (Complex.nonneg_iff.mp hlam_nonneg).1
  have hS_im : S.trace.im = 0 := (Complex.nonneg_iff.mp hS.trace_nonneg).2.symm
  have hmul_re :
      RCLike.re ((star v_EH ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ v_EH)) * S.trace) =
        RCLike.re (star v_EH ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ v_EH)) * RCLike.re S.trace := by
    change ((star v_EH ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ v_EH)) * S.trace).re = _
    rw [Complex.mul_re, hlam_im, hS_im, mul_zero, sub_zero]; rfl
  rw [map_sub, hmul_re, sub_nonneg] at hdiff
  rw [harvestedEnergy_eq_trace_conjTranspose_mul, harvestedEnergy_ehMaxCovariance]
  calc
    RCLike.re (H_EHᴴ * H_EH * S).trace
      ≤ RCLike.re (star v_EH ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ v_EH)) * RCLike.re S.trace := hdiff
    _ ≤ RCLike.re (star v_EH ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ v_EH)) * P :=
        mul_le_mul_of_nonneg_left hTr hlam_re
    _ = P * RCLike.re (star v_EH ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ v_EH)) := mul_comm _ _

/-- Literal $\sqrt{P}\boldsymbol{v}_{\mathrm{EH},1}\boldsymbol{v}_{\mathrm{EH},1}^H$ expression
printed in Section III-A, line 160. -/
noncomputable def ehMaxCovarianceLiteralSqrt {M : ℕ} (P : ℝ) (v_EH : Fin M → ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  (Real.sqrt P : ℂ) • Matrix.vecMulVec v_EH (star v_EH)
theorem ehMaxCovarianceLiteralSqrt_def {M : ℕ} (P : ℝ) (v_EH : Fin M → ℂ) :
    ehMaxCovarianceLiteralSqrt P v_EH =
      (Real.sqrt P : ℂ) • Matrix.vecMulVec v_EH (star v_EH) := rfl
@[simp, grind =]
theorem ehMaxCovarianceLiteralSqrt_apply {M : ℕ} (P : ℝ) (v_EH : Fin M → ℂ) (i j : Fin M) :
    ehMaxCovarianceLiteralSqrt P v_EH i j =
      (Real.sqrt P : ℂ) * (v_EH i * star (v_EH j)) := rfl

/-- The literal $\sqrt{P}$ formula equals `ehMaxCovariance (Real.sqrt P) v_EH`. -/
theorem ehMaxCovarianceLiteralSqrt_eq_ehMaxCovariance_sqrt {M : ℕ} (P : ℝ) (v_EH : Fin M → ℂ) :
    ehMaxCovarianceLiteralSqrt P v_EH = ehMaxCovariance (Real.sqrt P) v_EH := rfl

/-- On the Section VI benchmark dimensions ($M = 6$, $N_{\mathrm{S}} = 16$, $N_{\mathrm{ID}} = 2$,
$N_{\mathrm{EH}} = 2$, $P = 10$ W), $\sqrt{P}\boldsymbol{v}_{\mathrm{EH},1}
\boldsymbol{v}_{\mathrm{EH},1}^H$ has trace $\sqrt{10} < 10$ and strictly smaller harvested energy
than $P\boldsymbol{v}_{\mathrm{EH},1}\boldsymbol{v}_{\mathrm{EH},1}^H$. -/
theorem ehMaxCovarianceLiteralSqrt_counterexample_M6_P10 :
    ∃ (H_EH : Matrix (Fin 2) (Fin 6) ℂ) (v_EH : Fin 6 → ℂ),
      star v_EH ⬝ᵥ v_EH = 1 ∧
      (((star v_EH ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ v_EH)) • (1 : Matrix (Fin 6) (Fin 6) ℂ) -
        H_EHᴴ * H_EH).PosSemidef) ∧
      (ehMaxCovariance 10 v_EH).PosSemidef ∧
      RCLike.re (ehMaxCovariance 10 v_EH).trace = 10 ∧
      RCLike.re (ehMaxCovarianceLiteralSqrt 10 v_EH).trace = Real.sqrt 10 ∧
      Real.sqrt 10 < 10 ∧
      harvestedEnergy H_EH (ehMaxCovarianceLiteralSqrt 10 v_EH) <
        harvestedEnergy H_EH (ehMaxCovariance 10 v_EH) := by
  let u_EH : Fin 2 → ℂ := fun k ↦ if k = 0 then 1 else 0
  let v_EH : Fin 6 → ℂ := fun k ↦ if k = 0 then 1 else 0
  let H_EH : Matrix (Fin 2) (Fin 6) ℂ := Matrix.vecMulVec u_EH (star v_EH)
  have hu : star u_EH ⬝ᵥ u_EH = 1 := by simp [u_EH, dotProduct]
  have hv : star v_EH ⬝ᵥ v_EH = 1 := by simp [v_EH, dotProduct]
  have hH_mul : H_EHᴴ * H_EH = Matrix.vecMulVec v_EH (star v_EH) := by
    dsimp [H_EH]
    rw [conjTranspose_vecMulVec_mul_vecMulVec, hu, star_star, one_smul]
  have hquad : star v_EH ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ v_EH) = 1 := by
    rw [hH_mul]; simp [v_EH, dotProduct, mulVec, vecMulVec_apply]
  have hdom : (((star v_EH ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ v_EH)) • (1 : Matrix (Fin 6) (Fin 6) ℂ) -
      H_EHᴴ * H_EH).PosSemidef) := by
    rw [hquad, one_smul, hH_mul]
    have hdiag : (1 : Matrix (Fin 6) (Fin 6) ℂ) - Matrix.vecMulVec v_EH (star v_EH) =
        Matrix.diagonal (fun k : Fin 6 ↦ if k = 0 then (0 : ℂ) else 1) := by
      ext i j
      by_cases hij : i = j <;> by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp_all [v_EH, vecMulVec_apply]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro i; by_cases hi : i = 0 <;> simp [hi]
  have hsqrt : Real.sqrt 10 < 10 := by
    have h10 : Real.sqrt 10 < Real.sqrt (10 ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)] at h10
  refine ⟨H_EH, v_EH, hv, hdom, posSemidef_ehMaxCovariance (by norm_num) v_EH,
    trace_ehMaxCovariance 10 hv, trace_ehMaxCovariance (Real.sqrt 10) hv, hsqrt, ?_⟩
  rw [ehMaxCovarianceLiteralSqrt_eq_ehMaxCovariance_sqrt, harvestedEnergy_ehMaxCovariance,
    harvestedEnergy_ehMaxCovariance, hquad]
  simp [hsqrt]

/-- Point-target C-min optimal transmit covariance matrix
$\boldsymbol{S}_{\mathrm{S},1} = \frac{P}{M}\boldsymbol{a}_t^\dag(\theta)
\boldsymbol{a}_t^T(\theta)$. -/
noncomputable def pointCMinCovariance (M : ℕ) (P : ℝ) (θ : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  ((P / (M : ℝ) : ℝ) : ℂ) • Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ)
theorem pointCMinCovariance_def (M : ℕ) (P : ℝ) (θ : ℝ) :
    pointCMinCovariance M P θ =
      ((P / (M : ℝ) : ℝ) : ℂ) •
        Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ) := rfl
@[simp, grind =]
theorem pointCMinCovariance_apply (M : ℕ) (P : ℝ) (θ : ℝ) (i j : Fin M) :
    pointCMinCovariance M P θ i j =
      ((P / (M : ℝ) : ℝ) : ℂ) * (star (ulaSteeringVec M θ i) * ulaSteeringVec M θ j) := rfl

/-- Minimum point-target CRB value $\mathrm{CRB}_{\mathrm{min},1} =
\frac{\sigma_{\mathrm{S}}^2}{2|\alpha|^2 L \|\boldsymbol{\dot{a}}_r(\theta)\|^2 P M}$. -/
noncomputable def pointCMinValue (M N_S : ℕ) (σ_S_sq : ℝ) (α : ℂ) (L : ℕ) (P θ : ℝ) : ℝ :=
  σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ) *
    (∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) * P * (M : ℝ))
theorem pointCMinValue_def (M N_S : ℕ) (σ_S_sq : ℝ) (α : ℂ) (L : ℕ) (P θ : ℝ) :
    pointCMinValue M N_S σ_S_sq α L P θ =
      σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ) *
        (∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) * P * (M : ℝ)) := rfl
@[simp, grind =]
theorem pointCMinValue_apply (M N_S : ℕ) (σ_S_sq : ℝ) (α : ℂ) (L : ℕ) (P θ : ℝ) :
    pointCMinValue M N_S σ_S_sq α L P θ =
      σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ) *
        (∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) * P * (M : ℝ)) := rfl

/-- `pointCMinCovariance M P θ` is positive semidefinite for $P \ge 0$. -/
theorem posSemidef_pointCMinCovariance (M : ℕ) {P : ℝ} (hP : 0 ≤ P) (θ : ℝ) :
    (pointCMinCovariance M P θ).PosSemidef := by
  change ((P / (M : ℝ)) •
    Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ)).PosSemidef
  exact (posSemidef_vecMulVec_star_self (ulaSteeringVec M θ)).smul
    (div_nonneg hP (Nat.cast_nonneg M))

/-- The trace of `pointCMinCovariance M P θ` equals $P$ when $M > 0$. -/
theorem trace_pointCMinCovariance {M : ℕ} (hM : 0 < M) (P : ℝ) (θ : ℝ) :
    RCLike.re (pointCMinCovariance M P θ).trace = P := by
  have htr : (Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ)).trace =
      (M : ℂ) := dotProduct_star_ulaSteeringVec_self M θ
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [pointCMinCovariance_def, Matrix.trace_smul, htr, smul_eq_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul]
  simp [div_mul_cancel₀ P hM_ne]

/-- Evaluating `pointTargetCRB` at `pointCMinCovariance M P θ` yields `pointCMinValue`. -/
theorem pointTargetCRB_pointCMinCovariance {M N_S : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (P θ : ℝ) (hM : 0 < M) (hNS : 0 < N_S) (hP : 0 < P) :
    pointTargetCRB σ_S_sq α L (pointTargetSteeringMatrix M N_S θ)
      (pointTargetDerivMatrix M N_S θ) (pointCMinCovariance M P θ) =
      pointCMinValue M N_S σ_S_sq α L P θ := by
  let s : Fin M → ℂ := fun k ↦ ((Real.sqrt (P / (M : ℝ)) : ℝ) : ℂ) * star (ulaSteeringVec M θ k)
  have hPM_pos : 0 < P / (M : ℝ) := div_pos hP (Nat.cast_pos.mpr hM)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hS_eq : pointCMinCovariance M P θ = Matrix.vecMulVec s (star s) := by
    ext i j
    have hstar_s : (star s) j = ((Real.sqrt (P / (M : ℝ)) : ℝ) : ℂ) * ulaSteeringVec M θ j := by
      simp [s]
    rw [pointCMinCovariance_apply, vecMulVec_apply, hstar_s]; dsimp [s]
    have hsq : ((Real.sqrt (P / (M : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (P / (M : ℝ)) : ℝ) : ℂ) =
        ((P / (M : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hPM_pos.le]
    rw [← hsq]; ring
  have hdot : ulaSteeringVec M θ ⬝ᵥ s = ((Real.sqrt (P / (M : ℝ)) : ℝ) : ℂ) * (M : ℂ) := by
    have : ulaSteeringVec M θ ⬝ᵥ s =
        ((Real.sqrt (P / (M : ℝ)) : ℝ) : ℂ) *
          (ulaSteeringVec M θ ⬝ᵥ star (ulaSteeringVec M θ)) := by
      simp [dotProduct, s, Finset.mul_sum, mul_left_comm]
    rw [this, dotProduct_ulaSteeringVec_star_self]
  have hs_ne : ulaSteeringVec M θ ⬝ᵥ s ≠ 0 := by
    rw [hdot]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hPM_pos))
      (Nat.cast_ne_zero.mpr hM.ne')
  have hnorm_sq : ‖ulaSteeringVec M θ ⬝ᵥ s‖ ^ 2 = P * (M : ℝ) := by
    rw [hdot, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_natCast, mul_pow, Real.sq_sqrt hPM_pos.le]
    calc
      P / (M : ℝ) * (M : ℝ) ^ 2 = (P / (M : ℝ) * (M : ℝ)) * (M : ℝ) := by ring
      _ = P * (M : ℝ) := by rw [div_mul_cancel₀ P hM_ne]
  rw [hS_eq, pointTargetCRB_vecMulVec σ_S_sq α L θ s hNS hs_ne, hnorm_sq, pointCMinValue_def,
    ← mul_assoc]

/-- The matrix $M\boldsymbol{I}_M - \boldsymbol{a}_t^\dag(\theta)\boldsymbol{a}_t^T(\theta)$ is
positive semidefinite. -/
theorem posSemidef_natCast_sub_vecMulVec_ulaSteeringVec (M : ℕ) (θ : ℝ) :
    ((M : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
      Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ)).PosSemidef := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [Subsingleton.elim
      (Matrix.vecMulVec (star (ulaSteeringVec 0 θ)) (ulaSteeringVec 0 θ)) 0, PosSemidef.zero]
  · let B := Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ)
    let Q := (M : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - B
    have hB_herm : Bᴴ = B := by ext i j; simp [B, vecMulVec_apply, mul_comm]
    have hBB : B * B = (M : ℂ) • B := by
      calc
        B * B = Bᴴ * B := by rw [hB_herm]
        _ = (M : ℂ) • B := by
          dsimp [B]
          rw [conjTranspose_vecMulVec_mul_vecMulVec, star_star,
            dotProduct_ulaSteeringVec_star_self]
    have hQ_herm : Qᴴ = Q := by
      dsimp [Q]
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hB_herm, Complex.star_def,
        Complex.conj_natCast]
    have hQ_sq : Qᴴ * Q = (M : ℂ) • Q := by
      rw [hQ_herm]
      calc
        Q * Q = ((M : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - B) * Q := rfl
        _ = (M : ℂ) • Q - B * ((M : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - B) := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = (M : ℂ) • Q := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hBB, sub_self, sub_zero]
    have hpsd1 : ((M : ℂ) • Q).PosSemidef := hQ_sq ▸ posSemidef_conjTranspose_mul_self Q
    have hpsd1' : ((M : ℝ) • Q).PosSemidef := by
      change (((M : ℝ) : ℂ) • Q).PosSemidef
      rwa [Complex.ofReal_natCast]
    have hpsd2 := hpsd1'.smul (inv_nonneg.mpr (Nat.cast_nonneg M) : 0 ≤ (M : ℝ)⁻¹)
    rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_smul] at hpsd2

/-- For any $\boldsymbol{S} \succeq \boldsymbol{0}$ with $\mathrm{tr}(\boldsymbol{S}) \le P$,
$\mathrm{Re}(\boldsymbol{a}_t^T(\theta)\boldsymbol{S}\boldsymbol{a}_t^\dag(\theta)) \le P M$. -/
theorem quadratic_le_of_posSemidef_trace_le {M : ℕ} {P : ℝ} (θ : ℝ)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef) (hTr : RCLike.re S.trace ≤ P) :
    RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S *ᵥ star (ulaSteeringVec M θ))) ≤ P * (M : ℝ) := by
  have hdiff := re_trace_mul_nonneg_of_posSemidef
    (posSemidef_natCast_sub_vecMulVec_ulaSteeringVec M θ) hS
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    trace_vecMulVec_star_mul, ← Complex.ofReal_natCast, smul_eq_mul, map_sub,
    RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex, sub_nonneg] at hdiff
  calc
    RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S *ᵥ star (ulaSteeringVec M θ)))
      ≤ (M : ℝ) * RCLike.re S.trace := hdiff
    _ ≤ (M : ℝ) * P := mul_le_mul_of_nonneg_left hTr (Nat.cast_nonneg M)
    _ = P * (M : ℝ) := mul_comm _ _

/-- `pointCMinCovariance M P θ` achieves the maximum beamforming gain $P M$. -/
theorem quadratic_pointCMinCovariance {M : ℕ} (hM : 0 < M) (P : ℝ) (θ : ℝ) :
    RCLike.re (ulaSteeringVec M θ ⬝ᵥ
      (pointCMinCovariance M P θ *ᵥ star (ulaSteeringVec M θ))) = P * (M : ℝ) := by
  rw [← trace_vecMulVec_star_mul, pointCMinCovariance_def, Matrix.mul_smul]
  have hB_sq :
      Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ) *
        Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ) =
        (M : ℂ) • Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ) := by
    have hB_herm :
        (Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ))ᴴ =
          Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ) := by
      ext i j; simp [vecMulVec_apply, mul_comm]
    calc
      Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ) *
          Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ)
        = (Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ))ᴴ *
            Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ) := by rw [hB_herm]
      _ = (M : ℂ) • Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ) := by
        rw [conjTranspose_vecMulVec_mul_vecMulVec, star_star,
          dotProduct_ulaSteeringVec_star_self]
  have htr : (Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ)).trace =
      (M : ℂ) := dotProduct_star_ulaSteeringVec_self M θ
  rw [hB_sq, Matrix.trace_smul, Matrix.trace_smul, htr, smul_eq_mul, smul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  simp [← mul_assoc, div_mul_cancel₀ P (Nat.cast_ne_zero.mpr hM.ne')]

/-- Extended-target C-min optimal transmit covariance matrix
$\boldsymbol{S}_{\mathrm{S},2} = \frac{P}{M}\boldsymbol{I}_M$. -/
noncomputable def extendedCMinCovariance (M : ℕ) (P : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  ((P / (M : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
theorem extendedCMinCovariance_def (M : ℕ) (P : ℝ) :
    extendedCMinCovariance M P =
      ((P / (M : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := rfl
@[simp, grind =]
theorem extendedCMinCovariance_apply (M : ℕ) (P : ℝ) (i j : Fin M) :
    extendedCMinCovariance M P i j =
      ((P / (M : ℝ) : ℝ) : ℂ) * (1 : Matrix (Fin M) (Fin M) ℂ) i j := rfl

/-- Minimum extended-target CRB value
$\mathrm{CRB}_{\mathrm{min},2} = \frac{\sigma_{\mathrm{S}}^2 N_{\mathrm{S}} M^2}{L P}$. -/
noncomputable def extendedCMinValue (M N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ) (P : ℝ) : ℝ :=
  σ_S_sq * (N_S : ℝ) * (M : ℝ) ^ 2 / ((L : ℝ) * P)
theorem extendedCMinValue_def (M N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ) (P : ℝ) :
    extendedCMinValue M N_S σ_S_sq L P =
      σ_S_sq * (N_S : ℝ) * (M : ℝ) ^ 2 / ((L : ℝ) * P) := rfl
@[simp, grind =]
theorem extendedCMinValue_apply (M N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ) (P : ℝ) :
    extendedCMinValue M N_S σ_S_sq L P =
      σ_S_sq * (N_S : ℝ) * (M : ℝ) ^ 2 / ((L : ℝ) * P) := rfl

/-- `extendedCMinCovariance M P` is positive definite when $M > 0$ and $P > 0$. -/
theorem posDef_extendedCMinCovariance {M : ℕ} {P : ℝ} (hM : 0 < M) (hP : 0 < P) :
    (extendedCMinCovariance M P).PosDef := by
  change ((P / (M : ℝ)) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef
  exact PosDef.one.smul (div_pos hP (Nat.cast_pos.mpr hM))

/-- The trace of `extendedCMinCovariance M P` equals $P$ when $M > 0$. -/
theorem trace_extendedCMinCovariance {M : ℕ} (hM : 0 < M) (P : ℝ) :
    RCLike.re (extendedCMinCovariance M P).trace = P := by
  rw [extendedCMinCovariance_def, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  simp [div_mul_cancel₀ P (Nat.cast_ne_zero.mpr hM.ne')]

/-- Evaluating `extendedTargetCRB` at `extendedCMinCovariance M P` yields `extendedCMinValue`. -/
theorem extendedTargetCRB_extendedCMinCovariance {M : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ) (P : ℝ)
    (hM : 0 < M) (hP : 0 < P) :
    extendedTargetCRB N_S σ_S_sq L (extendedCMinCovariance M P) =
      extendedCMinValue M N_S σ_S_sq L P := by
  have hc : (((P / (M : ℝ) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero hP.ne' (Nat.cast_ne_zero.mpr hM.ne'))
  rw [extendedTargetCRB_def, extendedCMinCovariance_def, matrix_inv_smul_of_ne_zero _ hc, inv_one,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    ← Complex.ofReal_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  simp only [RCLike.re_to_complex, Complex.ofReal_re, inv_div, extendedCMinValue_def]
  ring

/-- C-min optimality for positive diagonal transmit covariance matrices: for any diagonal
$\boldsymbol{S} = \mathrm{diag}(d_1, \dots, d_M)$ with $d_k > 0$ and $\sum_k d_k \le P$,
$\mathrm{CRB}_{\mathrm{min},2} \le \mathrm{CRB}_2(\boldsymbol{S})$. -/
theorem extendedCMinValue_le_of_diagonal {M N_S L : ℕ} {σ_S_sq P : ℝ} {d : Fin M → ℝ}
    (hM : 0 < M) (hσ : 0 ≤ σ_S_sq) (hd : ∀ k : Fin M, 0 < d k) (hsum : ∑ k : Fin M, d k ≤ P) :
    extendedCMinValue M N_S σ_S_sq L P ≤
      extendedTargetCRB N_S σ_S_sq L (Matrix.diagonal (fun k : Fin M ↦ (d k : ℂ))) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hsum_pos : 0 < ∑ k : Fin M, d k :=
    Finset.sum_pos (fun k _ ↦ hd k) Finset.univ_nonempty
  have hinv : (Matrix.diagonal (fun k : Fin M ↦ (d k : ℂ)))⁻¹ =
      Matrix.diagonal (fun k : Fin M ↦ (((d k)⁻¹ : ℝ) : ℂ)) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with k
    exact_mod_cast inv_mul_cancel₀ (hd k).ne'
  have htr : RCLike.re (Matrix.diagonal (fun k : Fin M ↦ (d k : ℂ)))⁻¹.trace =
      ∑ k : Fin M, (1 : ℝ) ^ 2 / d k := by
    rw [hinv, Matrix.trace_diagonal]
    simp only [← Complex.ofReal_sum, RCLike.re_to_complex, Complex.ofReal_re, one_pow, one_div]
  have htitu : (M : ℝ) ^ 2 / ∑ k : Fin M, d k ≤ ∑ k : Fin M, (1 : ℝ) ^ 2 / d k := by
    simpa using Finset.sq_sum_div_le_sum_sq_div (s := Finset.univ)
      (fun _ : Fin M ↦ (1 : ℝ)) (g := d) (fun k _ ↦ hd k)
  have hbound :
      (M : ℝ) ^ 2 / P ≤ RCLike.re (Matrix.diagonal (fun k : Fin M ↦ (d k : ℂ)))⁻¹.trace := by
    rw [htr]
    exact (div_le_div_of_nonneg_left (sq_nonneg (M : ℝ)) hsum_pos hsum).trans htitu
  rw [extendedCMinValue_def, extendedTargetCRB_def]
  calc
    σ_S_sq * (N_S : ℝ) * (M : ℝ) ^ 2 / ((L : ℝ) * P)
      = (σ_S_sq * (N_S : ℝ) / (L : ℝ)) * ((M : ℝ) ^ 2 / P) := by ring
    _ ≤ (σ_S_sq * (N_S : ℝ) / (L : ℝ)) *
          RCLike.re (Matrix.diagonal (fun k : Fin M ↦ (d k : ℂ)))⁻¹.trace :=
      mul_le_mul_of_nonneg_left hbound
        (div_nonneg (mul_nonneg hσ (Nat.cast_nonneg N_S)) (Nat.cast_nonneg L))

/-! ### Section III-B & III-C: Pareto Boundary Edges and Rate Maximization Problems (P1) and (P2) -/

/-- Feasibility predicate for the point-target CRB-and-energy-constrained rate maximization problem
$(\mathrm{P}1)$. -/
def IsFeasibleP1 {M N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  S.PosSemidef ∧ Γ_EH ≤ harvestedEnergy H_EH S ∧ 0 < crb1Denom A Adot S ∧
  pointTargetCRB σ_S_sq α L A Adot S ≤ Γ_S ∧ RCLike.re S.trace ≤ P
theorem isFeasibleP1_def {M N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S ↔
      S.PosSemidef ∧ Γ_EH ≤ harvestedEnergy H_EH S ∧ 0 < crb1Denom A Adot S ∧
      pointTargetCRB σ_S_sq α L A Adot S ≤ Γ_S ∧ RCLike.re S.trace ≤ P := Iff.rfl
@[simp, grind =]
theorem isFeasibleP1_iff {M N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S ↔
      S.PosSemidef ∧ Γ_EH ≤ harvestedEnergy H_EH S ∧ 0 < crb1Denom A Adot S ∧
      pointTargetCRB σ_S_sq α L A Adot S ≤ Γ_S ∧ RCLike.re S.trace ≤ P := Iff.rfl

/-- Feasibility predicate for the extended-target CRB-and-energy-constrained rate maximization
problem $(\mathrm{P}2)$. -/
def IsFeasibleP2 {M N_EH : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  S.PosDef ∧ Γ_EH ≤ harvestedEnergy H_EH S ∧
  extendedTargetCRB N_S σ_S_sq L S ≤ Γ_S ∧ RCLike.re S.trace ≤ P
theorem isFeasibleP2_def {M N_EH : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S ↔
      S.PosDef ∧ Γ_EH ≤ harvestedEnergy H_EH S ∧
      extendedTargetCRB N_S σ_S_sq L S ≤ Γ_S ∧ RCLike.re S.trace ≤ P := Iff.rfl
@[simp, grind =]
theorem isFeasibleP2_iff {M N_EH : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S ↔
      S.PosDef ∧ Γ_EH ≤ harvestedEnergy H_EH S ∧
      extendedTargetCRB N_S σ_S_sq L S ≤ Γ_S ∧ RCLike.re S.trace ≤ P := Iff.rfl

/-- Global optimality predicate for problem $(\mathrm{P}1)$: `S` is feasible and maximizes
`achievableRate σ_ID_sq H_ID` over all feasible transmit covariance matrices. -/
def IsOptimalP1 {M N_S N_ID N_EH : ℕ} (σ_S_sq σ_ID_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S ∧
  ∀ S' : Matrix (Fin M) (Fin M) ℂ,
    IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S' →
      achievableRate σ_ID_sq H_ID S' ≤ achievableRate σ_ID_sq H_ID S
theorem isOptimalP1_def {M N_S N_ID N_EH : ℕ} (σ_S_sq σ_ID_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsOptimalP1 σ_S_sq σ_ID_sq α L A Adot H_ID H_EH Γ_EH Γ_S P S ↔
      IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S ∧
      ∀ S' : Matrix (Fin M) (Fin M) ℂ,
        IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S' →
          achievableRate σ_ID_sq H_ID S' ≤ achievableRate σ_ID_sq H_ID S := Iff.rfl
@[simp, grind =]
theorem isOptimalP1_iff {M N_S N_ID N_EH : ℕ} (σ_S_sq σ_ID_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsOptimalP1 σ_S_sq σ_ID_sq α L A Adot H_ID H_EH Γ_EH Γ_S P S ↔
      IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S ∧
      ∀ S' : Matrix (Fin M) (Fin M) ℂ,
        IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S' →
          achievableRate σ_ID_sq H_ID S' ≤ achievableRate σ_ID_sq H_ID S := Iff.rfl

/-- Global optimality predicate for problem $(\mathrm{P}2)$: `S` is feasible and maximizes
`achievableRate σ_ID_sq H_ID` over all feasible transmit covariance matrices. -/
def IsOptimalP2 {M N_ID N_EH : ℕ} (N_S : ℕ) (σ_S_sq σ_ID_sq : ℝ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S ∧
  ∀ S' : Matrix (Fin M) (Fin M) ℂ,
    IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S' →
      achievableRate σ_ID_sq H_ID S' ≤ achievableRate σ_ID_sq H_ID S
theorem isOptimalP2_def {M N_ID N_EH : ℕ} (N_S : ℕ) (σ_S_sq σ_ID_sq : ℝ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsOptimalP2 N_S σ_S_sq σ_ID_sq L H_ID H_EH Γ_EH Γ_S P S ↔
      IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S ∧
      ∀ S' : Matrix (Fin M) (Fin M) ℂ,
        IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S' →
          achievableRate σ_ID_sq H_ID S' ≤ achievableRate σ_ID_sq H_ID S := Iff.rfl
@[simp, grind =]
theorem isOptimalP2_iff {M N_ID N_EH : ℕ} (N_S : ℕ) (σ_S_sq σ_ID_sq : ℝ) (L : ℕ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsOptimalP2 N_S σ_S_sq σ_ID_sq L H_ID H_EH Γ_EH Γ_S P S ↔
      IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S ∧
      ∀ S' : Matrix (Fin M) (Fin M) ℂ,
        IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S' →
          achievableRate σ_ID_sq H_ID S' ≤ achievableRate σ_ID_sq H_ID S := Iff.rfl

/-- Any optimal solution `S` of problem $(\mathrm{P}1)$ yields a Pareto boundary point
$(\Gamma_{\mathrm{S}}, R(\boldsymbol{S}), \Gamma_{\mathrm{EH}}) \in \mathcal{C}_1$, and no point in
$\mathcal{C}_1$ meeting thresholds $(\Gamma_{\mathrm{S}}, \Gamma_{\mathrm{EH}})$ can achieve a
strictly higher rate. -/
theorem IsOptimalP1.mem_creRegionPoint_and_rate_maximal {M N_S N_ID N_EH : ℕ}
    {σ_S_sq σ_ID_sq : ℝ} {α : ℂ} {L : ℕ}
    {A Adot : Matrix (Fin N_S) (Fin M) ℂ}
    {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {H_EH : Matrix (Fin N_EH) (Fin M) ℂ}
    {Γ_EH Γ_S P : ℝ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hOpt : IsOptimalP1 σ_S_sq σ_ID_sq α L A Adot H_ID H_EH Γ_EH Γ_S P S) :
    (Γ_S, achievableRate σ_ID_sq H_ID S, Γ_EH) ∈
      creRegionPoint σ_S_sq σ_ID_sq α L A Adot H_ID H_EH P ∧
    ∀ cre ∈ creRegionPoint σ_S_sq σ_ID_sq α L A Adot H_ID H_EH P,
      cre.1 ≤ Γ_S → Γ_EH ≤ cre.2.2 → cre.2.1 ≤ achievableRate σ_ID_sq H_ID S := by
  rcases hOpt with ⟨⟨hS, hEH, hDen, hCRB, hTr⟩, hMax⟩
  refine ⟨⟨S, hS, hTr, hDen, hCRB, le_rfl, hEH⟩, ?_⟩
  rintro ⟨crb_hat, r_hat, e_hat⟩ ⟨S', hS', hTr', hDen', hCRB', hR', hEH'⟩ hcrb he
  exact hR'.trans (hMax S' ⟨hS', he.trans hEH', hDen', hCRB'.trans hcrb, hTr'⟩)

/-- Any optimal solution `S` of problem $(\mathrm{P}2)$ yields a Pareto boundary point
$(\Gamma_{\mathrm{S}}, R(\boldsymbol{S}), \Gamma_{\mathrm{EH}}) \in \mathcal{C}_2$, and no point in
$\mathcal{C}_2$ meeting thresholds $(\Gamma_{\mathrm{S}}, \Gamma_{\mathrm{EH}})$ can achieve a
strictly higher rate. -/
theorem IsOptimalP2.mem_creRegionExtended_and_rate_maximal {M N_ID N_EH : ℕ}
    {N_S : ℕ} {σ_S_sq σ_ID_sq : ℝ} {L : ℕ}
    {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {H_EH : Matrix (Fin N_EH) (Fin M) ℂ}
    {Γ_EH Γ_S P : ℝ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hOpt : IsOptimalP2 N_S σ_S_sq σ_ID_sq L H_ID H_EH Γ_EH Γ_S P S) :
    (Γ_S, achievableRate σ_ID_sq H_ID S, Γ_EH) ∈
      creRegionExtended N_S σ_S_sq σ_ID_sq L H_ID H_EH P ∧
    ∀ cre ∈ creRegionExtended N_S σ_S_sq σ_ID_sq L H_ID H_EH P,
      cre.1 ≤ Γ_S → Γ_EH ≤ cre.2.2 → cre.2.1 ≤ achievableRate σ_ID_sq H_ID S := by
  rcases hOpt with ⟨⟨hS, hEH, hCRB, hTr⟩, hMax⟩
  refine ⟨⟨S, hS, hTr, hCRB, le_rfl, hEH⟩, ?_⟩
  rintro ⟨crb_hat, r_hat, e_hat⟩ ⟨S', hS', hTr', hCRB', hR', hEH'⟩ hcrb he
  exact hR'.trans (hMax S' ⟨hS', he.trans hEH', hCRB'.trans hcrb, hTr'⟩)

/-- Feasibility predicate for the point-target C-R tradeoff edge problem. -/
def IsFeasibleCREdge1 {M N_S : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  S.PosSemidef ∧ 0 < crb1Denom A Adot S ∧
  pointTargetCRB σ_S_sq α L A Adot S ≤ Γ_S ∧ RCLike.re S.trace ≤ P
theorem isFeasibleCREdge1_def {M N_S : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleCREdge1 σ_S_sq α L A Adot Γ_S P S ↔
      S.PosSemidef ∧ 0 < crb1Denom A Adot S ∧
      pointTargetCRB σ_S_sq α L A Adot S ≤ Γ_S ∧ RCLike.re S.trace ≤ P := Iff.rfl
@[simp, grind =]
theorem isFeasibleCREdge1_iff {M N_S : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleCREdge1 σ_S_sq α L A Adot Γ_S P S ↔
      S.PosSemidef ∧ 0 < crb1Denom A Adot S ∧
      pointTargetCRB σ_S_sq α L A Adot S ≤ Γ_S ∧ RCLike.re S.trace ≤ P := Iff.rfl

/-- Feasibility predicate for the extended-target C-R tradeoff edge problem. -/
def IsFeasibleCREdge2 {M : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  S.PosDef ∧ extendedTargetCRB N_S σ_S_sq L S ≤ Γ_S ∧ RCLike.re S.trace ≤ P
theorem isFeasibleCREdge2_def {M : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleCREdge2 N_S σ_S_sq L Γ_S P S ↔
      S.PosDef ∧ extendedTargetCRB N_S σ_S_sq L S ≤ Γ_S ∧ RCLike.re S.trace ≤ P := Iff.rfl
@[simp, grind =]
theorem isFeasibleCREdge2_iff {M : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleCREdge2 N_S σ_S_sq L Γ_S P S ↔
      S.PosDef ∧ extendedTargetCRB N_S σ_S_sq L S ≤ Γ_S ∧ RCLike.re S.trace ≤ P := Iff.rfl

/-- Feasibility predicate for the R-E tradeoff edge problem. -/
def IsFeasibleREEdge {M N_EH : ℕ} (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  S.PosSemidef ∧ Γ_EH ≤ harvestedEnergy H_EH S ∧ RCLike.re S.trace ≤ P
theorem isFeasibleREEdge_def {M N_EH : ℕ} (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleREEdge H_EH Γ_EH P S ↔
      S.PosSemidef ∧ Γ_EH ≤ harvestedEnergy H_EH S ∧ RCLike.re S.trace ≤ P := Iff.rfl
@[simp, grind =]
theorem isFeasibleREEdge_iff {M N_EH : ℕ} (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleREEdge H_EH Γ_EH P S ↔
      S.PosSemidef ∧ Γ_EH ≤ harvestedEnergy H_EH S ∧ RCLike.re S.trace ≤ P := Iff.rfl

/-- Feasibility predicate for the point-target C-E tradeoff edge problem. -/
def IsFeasibleCEEdge1 {M N_S : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  S.PosSemidef ∧ 0 < crb1Denom A Adot S ∧
  pointTargetCRB σ_S_sq α L A Adot S ≤ Γ_S ∧ RCLike.re S.trace ≤ P
theorem isFeasibleCEEdge1_def {M N_S : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleCEEdge1 σ_S_sq α L A Adot Γ_S P S ↔
      S.PosSemidef ∧ 0 < crb1Denom A Adot S ∧
      pointTargetCRB σ_S_sq α L A Adot S ≤ Γ_S ∧ RCLike.re S.trace ≤ P := Iff.rfl
@[simp, grind =]
theorem isFeasibleCEEdge1_iff {M N_S : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleCEEdge1 σ_S_sq α L A Adot Γ_S P S ↔
      S.PosSemidef ∧ 0 < crb1Denom A Adot S ∧
      pointTargetCRB σ_S_sq α L A Adot S ≤ Γ_S ∧ RCLike.re S.trace ≤ P := Iff.rfl

/-- Feasibility predicate for the extended-target C-E tradeoff edge problem. -/
def IsFeasibleCEEdge2 {M : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  S.PosDef ∧ extendedTargetCRB N_S σ_S_sq L S ≤ Γ_S ∧ RCLike.re S.trace ≤ P
theorem isFeasibleCEEdge2_def {M : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleCEEdge2 N_S σ_S_sq L Γ_S P S ↔
      S.PosDef ∧ extendedTargetCRB N_S σ_S_sq L S ≤ Γ_S ∧ RCLike.re S.trace ≤ P := Iff.rfl
@[simp, grind =]
theorem isFeasibleCEEdge2_iff {M : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleCEEdge2 N_S σ_S_sq L Γ_S P S ↔
      S.PosDef ∧ extendedTargetCRB N_S σ_S_sq L S ≤ Γ_S ∧ RCLike.re S.trace ≤ P := Iff.rfl

/-- The point-target C-R edge feasible set is the specialization of `IsFeasibleP1` when
$\Gamma_{\mathrm{EH}} = 0$. -/
theorem isFeasibleCREdge1_iff_isFeasibleP1_zero {M N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleCREdge1 σ_S_sq α L A Adot Γ_S P S ↔
      IsFeasibleP1 σ_S_sq α L A Adot H_EH 0 Γ_S P S := by
  refine ⟨fun ⟨hS, hDen, hCRB, hTr⟩ ↦ ⟨hS, harvestedEnergy_nonneg H_EH hS, hDen, hCRB, hTr⟩,
    fun ⟨hS, _, hDen, hCRB, hTr⟩ ↦ ⟨hS, hDen, hCRB, hTr⟩⟩

/-- The extended-target C-R edge feasible set is the specialization of `IsFeasibleP2` when
$\Gamma_{\mathrm{EH}} = 0$. -/
theorem isFeasibleCREdge2_iff_isFeasibleP2_zero {M N_EH : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleCREdge2 N_S σ_S_sq L Γ_S P S ↔
      IsFeasibleP2 N_S σ_S_sq L H_EH 0 Γ_S P S := by
  refine ⟨fun ⟨hS, hCRB, hTr⟩ ↦ ⟨hS, harvestedEnergy_nonneg H_EH hS.posSemidef, hCRB, hTr⟩,
    fun ⟨hS, _, hCRB, hTr⟩ ↦ ⟨hS, hCRB, hTr⟩⟩

/-- The point-target C-E edge feasible set coincides with `IsFeasibleP1` at
$\Gamma_{\mathrm{EH}} = 0$. -/
theorem isFeasibleCEEdge1_iff_isFeasibleP1_zero {M N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleCEEdge1 σ_S_sq α L A Adot Γ_S P S ↔
      IsFeasibleP1 σ_S_sq α L A Adot H_EH 0 Γ_S P S :=
  isFeasibleCREdge1_iff_isFeasibleP1_zero σ_S_sq α L A Adot H_EH Γ_S P S

/-- The extended-target C-E edge feasible set coincides with `IsFeasibleP2` at
$\Gamma_{\mathrm{EH}} = 0$. -/
theorem isFeasibleCEEdge2_iff_isFeasibleP2_zero {M N_EH : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleCEEdge2 N_S σ_S_sq L Γ_S P S ↔
      IsFeasibleP2 N_S σ_S_sq L H_EH 0 Γ_S P S :=
  isFeasibleCREdge2_iff_isFeasibleP2_zero N_S σ_S_sq L H_EH Γ_S P S

/-- When the point-target CRB constraint is inactive, `IsFeasibleP1` reduces to
`IsFeasibleREEdge`. -/
theorem isFeasibleP1_iff_isFeasibleREEdge_of_crb_inactive {M N_S N_EH : ℕ}
    (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ)
    (hDen : 0 < crb1Denom A Adot S) (hCRB : pointTargetCRB σ_S_sq α L A Adot S ≤ Γ_S) :
    IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S ↔
      IsFeasibleREEdge H_EH Γ_EH P S := by
  refine ⟨fun ⟨hS, hEH, _, _, hTr⟩ ↦ ⟨hS, hEH, hTr⟩,
    fun ⟨hS, hEH, hTr⟩ ↦ ⟨hS, hEH, hDen, hCRB, hTr⟩⟩

/-- When the extended-target CRB constraint is inactive on a positive definite transmit covariance
matrix, `IsFeasibleP2` reduces to `IsFeasibleREEdge`. -/
theorem isFeasibleP2_iff_isFeasibleREEdge_of_crb_inactive {M N_EH : ℕ}
    (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ)
    (hPD : S.PosDef) (hCRB : extendedTargetCRB N_S σ_S_sq L S ≤ Γ_S) :
    IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S ↔
      IsFeasibleREEdge H_EH Γ_EH P S := by
  refine ⟨fun ⟨hS, hEH, _, hTr⟩ ↦ ⟨hS.posSemidef, hEH, hTr⟩,
    fun ⟨_, hEH, hTr⟩ ↦ ⟨hPD, hEH, hCRB, hTr⟩⟩

end Papers.arxiv_2211_10605
