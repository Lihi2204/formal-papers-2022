module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Akerson, "Optimal Structures for
   Failure Resistance Under Impact", arXiv:2207.09678 (arXiv:2207.09678v1),
   https://arxiv.org/abs/2207.09678, DOI: https://doi.org/10.1016/j.jmps.2022.105172. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Papers.arxiv_2207_09678.AdjointSensitivity
public import Papers.arxiv_2207_09678.Constitutive
public import Papers.arxiv_2207_09678.Defs
public import Papers.arxiv_2207_09678.ForwardNumerics
public import Papers.arxiv_2207_09678.SecondDerivatives
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Adjoint Finite Element Discretization, Damage ADMM, and Direct Plastic Inversion

Backward central-difference adjoint displacement updates, discrete adjoint nodal force assembly,
4-step backward-Euler + ADMM adjoint damage solver (with repaired $\Delta t$ scaling in Step 1
and a concrete `table1Material` counterexample for Eq. (39)), and exact Sherman–Morrison /
Schur-complement direct inversion of the coupled pointwise adjoint plastic system for Andrew
Akerson, *Optimal Structures for Failure Resistance Under Impact* (`arXiv:2207.09678v1`),
formalized under standard Lean axioms.

## Main declarations

- **Backward displacement**: `backwardHalfVel`, `backwardDispPrev`,
  `backwardDispPrev_second_diff`, `backwardDispPrev_uniformTimeGrid_second_diff`,
  `adjointDispForce`, `adjointDispForce_eq_neg_adjointDispStress`,
  `dispMassMatrix_mulVec_eq_adjointDispForce_iff`.
- **Adjoint damage ADMM**: `discreteAdjointDa`, `adjointAdmmStep1Denom`,
  `adjointAdmmStep1DenomLiteral`, `adjointAdmmStep1Num`, `adjointAdmmStep1`,
  `adjointAdmmStep1Literal`, `adjointAdmmStep1Denom_pos_of_active`,
  `adjointAdmmStep1Denom_pos_of_inactive`, `adjointAdmmStep1_eq_iff_euler`,
  `eq39_missing_dt_counterexample_and_repair`, `adjointGlobalRhs`, `adjointProjectedB`,
  `isAdjointAdmmFixedPoint_iff_kkt`.
- **Adjoint plasticity**: `IsAdjointPlasticStep`, `adjointPlasticGammaBracketLiteral`,
  `inv_add_smul_flowNormalProjector`, `adjointPlasticGammaDenom`,
  `existsUnique_isAdjointPlasticStep`.

## Source correspondence

- `main.tex` (`arXiv:2207.09678v1`), Section 3.2.2
  (Eqs. (35)–(47), lines 369–450) and Appendix B (Eq. (83), lines 911–912).

## Formalization notes

- Eq. (39) (line 399): the denominator omits the time-step factor $\Delta t$ on
  $\dot{\alpha}_g^n (\partial^2 W^e/\partial\alpha^2 + \frac{G_c}{4\ell c_w} w^{a\prime\prime} +
  d^{\prime\prime}(W^p + \int_0^t g^*\,\mathrm{d}\tau) + r)$, causing dimensional mismatch and
  violating the discrete forward-Euler adjoint update of Eq. (34b)/Appendix B; repaired in
  `adjointAdmmStep1Denom` and refuted on `table1Material` in
  `eq39_missing_dt_counterexample_and_repair`.
- Eq. (47) (lines 442–443): repeats the Eq. (14b) typographical substitution of
  $\partial\bar{\psi}^*/\partial\dot{q}$ inside the $\gamma$ bracket instead of
  $\partial\bar{g}^*/\partial\dot{q}$; `IsAdjointPlasticStep` uses the consistent
  `adjointPlasticMomentum` from `AdjointSensitivity.lean`. -/

public section

namespace Papers.arxiv_2207_09678

open Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

local notation:max "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation:max "Mat(" d ")" => Matrix (Fin d) (Fin d) ℝ
local notation:max "H1V(" Ω ")" => SobolevH1Vec Ω
local notation:max "W12(" Ω ")" => W1p volume Ω 2

private lemma integrable_fin_sum_adj {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    ∀ {n : ℕ} {f : Fin n → α → ℝ}, (∀ i, Integrable (f i) μ) → Integrable (fun x ↦ ∑ i, f i x) μ
  | 0, _, _ => by simp
  | _ + 1, _, hf => ((hf 0).add (integrable_fin_sum_adj fun i ↦ hf i.succ)).congr
      (Eventually.of_forall fun _ ↦ by simp [Fin.sum_univ_succ])

private lemma integral_fin_sum_adj {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    ∀ {n : ℕ} {f : Fin n → α → ℝ}, (∀ i, Integrable (f i) μ) →
      ∫ x, (∑ i, f i x) ∂μ = ∑ i, ∫ x, f i x ∂μ
  | 0, _, _ => by simp
  | _ + 1, _, hf => by
    simp_rw [Fin.sum_univ_succ]
    rw [integral_add (hf 0) (integrable_fin_sum_adj fun i ↦ hf i.succ),
      integral_fin_sum_adj fun i ↦ hf i.succ]

private lemma integrable_rho_basis_pair_adj {d : ℕ} {Ω : Opens (Euc(d))} {rho : Euc(d) → ℝ}
    (hrho : MemLp rho ⊤ (volume.restrict ↑Ω)) (u v : H1V(Ω)) :
    Integrable (fun x ↦ rho x * ∑ k, W1p.value (u k) x * W1p.value (v k) x)
      (volume.restrict ↑Ω) :=
  hrho.integrable_mul (memLp_one_iff_integrable.mpr <| integrable_fin_sum_adj fun k ↦
    (Lp.memLp (W1p.value (u k))).integrable_mul (Lp.memLp (W1p.value (v k))))

private lemma femDispExpand_value_ae_adj {d nu : ℕ} {Ω : Opens (Euc(d))} (Nu : Fin nu → H1V(Ω))
    (v : Fin nu → ℝ) (k : Fin d) : ∀ᵐ x ∂volume.restrict ↑Ω,
      W1p.value (femDispExpand Nu v k) x = ∑ i, v i * W1p.value (Nu i k) x := by
  have hk {n : ℕ} (B : Fin n → H1V(Ω)) (c : Fin n → ℝ) :
      (∑ i, c i • B i) k = ∑ i, c i • B i k := by
    induction n with
    | zero => simp
    | succ _ ih => rw [Fin.sum_univ_succ, PiLp.add_apply, ih, Fin.sum_univ_succ]; rfl
  rw [femDispExpand_def, hk]
  filter_upwards [W1p.value_finsetSum_ae Finset.univ (fun i ↦ v i • Nu i k),
    eventually_all.mpr fun i : Fin nu ↦ W1p.value_smul_ae (v i) (Nu i k)] with x hs hsm
  rw [hs]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hsm i, Pi.smul_apply, smul_eq_mul]

/-! ### 1. Backward Central-Difference Adjoint Displacement Updates (Eqs. (35)–(38)) -/

section BackwardDisplacement

/-- Backward staggered half-step adjoint velocity update
`ξ̇^{n+1/2} = ξ̇^{n+3/2} - Δt^{n+1} * ξ̈^{n+1}`. -/
def backwardHalfVel {nu : ℕ} (xiDotNext xiDDot : Fin nu → ℝ) (dtNext : ℝ) : Fin nu → ℝ :=
  xiDotNext - dtNext • xiDDot

theorem backwardHalfVel_def {nu : ℕ} (xiDotNext xiDDot : Fin nu → ℝ) (dtNext : ℝ) :
    backwardHalfVel xiDotNext xiDDot dtNext = xiDotNext - dtNext • xiDDot := by rfl

@[simp, grind =]
theorem backwardHalfVel_apply {nu : ℕ} (xiDotNext xiDDot : Fin nu → ℝ) (dtNext : ℝ)
    (i : Fin nu) : backwardHalfVel xiDotNext xiDDot dtNext i = xiDotNext i - dtNext * xiDDot i :=
  by rfl

/-- Backward central-difference nodal adjoint displacement update
`ξ^n = ξ^{n+1} - Δt^{n+1/2} * ξ̇^{n+1/2}`. -/
def backwardDispPrev {nu : ℕ} (xiNext xiDotHalf : Fin nu → ℝ) (dtHalf : ℝ) : Fin nu → ℝ :=
  xiNext - dtHalf • xiDotHalf

theorem backwardDispPrev_def {nu : ℕ} (xiNext xiDotHalf : Fin nu → ℝ) (dtHalf : ℝ) :
    backwardDispPrev xiNext xiDotHalf dtHalf = xiNext - dtHalf • xiDotHalf := by rfl

@[simp, grind =]
theorem backwardDispPrev_apply {nu : ℕ} (xiNext xiDotHalf : Fin nu → ℝ) (dtHalf : ℝ)
    (i : Fin nu) : backwardDispPrev xiNext xiDotHalf dtHalf i = xiNext i - dtHalf * xiDotHalf i :=
  by rfl

/-- Backward central second-difference identity under constant time step `Δt`. -/
theorem backwardDispPrev_second_diff {nu : ℕ} (xiNextNext xiNext xiDotNextHalf acc : Fin nu → ℝ)
    (dt : ℝ) (hxi : xiNext = backwardDispPrev xiNextNext xiDotNextHalf dt) :
    xiNextNext - (2 : ℝ) • xiNext +
        backwardDispPrev xiNext (backwardHalfVel xiDotNextHalf acc dt) dt =
      (dt ^ 2) • acc := by
  subst hxi; ext i; simp; ring

/-- Backward central second-difference identity on `uniformTimeGrid N T` with step `T / N`. -/
theorem backwardDispPrev_uniformTimeGrid_second_diff {N nu : ℕ} (T : ℝ) (n m : Fin N)
    (xiNextNext xiNext xiDotNextHalf acc : Fin nu → ℝ)
    (hxi : xiNext = backwardDispPrev xiNextNext xiDotNextHalf ((uniformTimeGrid N T).dt m)) :
    xiNextNext - (2 : ℝ) • xiNext + backwardDispPrev xiNext
        (backwardHalfVel xiDotNextHalf acc ((uniformTimeGrid N T).avgDt n m))
        ((uniformTimeGrid N T).dt n) = ((T / (N : ℝ)) ^ 2) • acc := by
  simp only [TimeGrid.avgDt_def, uniformTimeGrid_dt] at hxi ⊢
  rw [show (T / (N : ℝ) + T / (N : ℝ)) / 2 = T / (N : ℝ) by ring]
  exact backwardDispPrev_second_diff xiNextNext xiNext xiDotNextHalf acc (T / (N : ℝ)) hxi

/-- Discrete adjoint displacement nodal force vector `H_j^n` (Eq. (38)). -/
noncomputable def adjointDispForce {d nu : ℕ} (Ω : Opens (Euc(d)))
    (mat : Euc(d) → ElastoplasticMaterial) (ε εp gradXi mu : Euc(d) → Mat(d))
    (qDot gamma a aDot b : Euc(d) → ℝ) (doDu : Euc(d) → Euc(d)) (Nu : Fin nu → H1V(Ω)) :
    Fin nu → ℝ := fun j ↦
  ∫ x in ↑Ω, (-(⟪gradXi x, elasticTangentCLM (mat x) (ε x) (εp x) (a x)
        (weakGradMatrixAt (Nu j) x)⟫_ℝ +
      (b x * aDot x) * ⟪cauchyStressDerivDamage (mat x) (ε x) (εp x) (a x),
        weakGradMatrixAt (Nu j) x⟫_ℝ +
      (gamma x * qDot x) * ⟪(2 * (mat x).shearModulus) • plasticFlowDir (mat x) (ε x) (εp x),
        weakGradMatrixAt (Nu j) x⟫_ℝ) +
    qDot x * ⟪mu x, plasticFlowDerivStrainCLM (mat x) (ε x) (εp x)
      (weakGradMatrixAt (Nu j) x)⟫_ℝ -
    ∑ k, doDu x k * W1p.value (Nu j k) x)

theorem adjointDispForce_def {d nu : ℕ} (Ω : Opens (Euc(d)))
    (mat : Euc(d) → ElastoplasticMaterial) (ε εp gradXi mu : Euc(d) → Mat(d))
    (qDot gamma a aDot b : Euc(d) → ℝ) (doDu : Euc(d) → Euc(d)) (Nu : Fin nu → H1V(Ω)) :
    adjointDispForce Ω mat ε εp gradXi mu qDot gamma a aDot b doDu Nu = fun j ↦
      ∫ x in ↑Ω, (-(⟪gradXi x, elasticTangentCLM (mat x) (ε x) (εp x) (a x)
            (weakGradMatrixAt (Nu j) x)⟫_ℝ +
          (b x * aDot x) * ⟪cauchyStressDerivDamage (mat x) (ε x) (εp x) (a x),
            weakGradMatrixAt (Nu j) x⟫_ℝ +
          (gamma x * qDot x) * ⟪(2 * (mat x).shearModulus) • plasticFlowDir (mat x) (ε x) (εp x),
            weakGradMatrixAt (Nu j) x⟫_ℝ) +
        qDot x * ⟪mu x, plasticFlowDerivStrainCLM (mat x) (ε x) (εp x)
          (weakGradMatrixAt (Nu j) x)⟫_ℝ -
        ∑ k, doDu x k * W1p.value (Nu j k) x) := by rfl

/-- Major symmetry of `elasticTangentCLM` and `plasticFlowDerivStrainCLM` ties `adjointDispForce`
directly to `-adjointDispStress` from Eq. (14a). -/
theorem adjointDispForce_eq_neg_adjointDispStress {d nu : ℕ} (Ω : Opens (Euc(d)))
    (mat : Euc(d) → ElastoplasticMaterial) (ε εp gradXi mu : Euc(d) → Mat(d))
    (qDot gamma a aDot b : Euc(d) → ℝ) (doDu : Euc(d) → Euc(d)) (Nu : Fin nu → H1V(Ω)) :
    adjointDispForce Ω mat ε εp gradXi mu qDot gamma a aDot b doDu Nu = fun j ↦
      ∫ x in ↑Ω, (-⟪adjointDispStress (mat x) (ε x) (εp x) (gradXi x) (mu x)
          (qDot x) (gamma x) (a x) (aDot x) (b x), weakGradMatrixAt (Nu j) x⟫_ℝ -
        ∑ k, doDu x k * W1p.value (Nu j k) x) := by
  ext j; rw [adjointDispForce_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← inner_elasticTangentCLM_eq, ← inner_plasticFlowDerivStrainCLM_eq, adjointDispStress_def]
  simp only [inner_sub_left, inner_add_left, Matrix.frobenius_inner_smul_left,
    RCLike.conj_to_real]
  ring

/-- Galerkin equivalence between `dispMassMatrix Ω rho Nu *ᵥ xiDDot = adjointDispForce ...` and
the weak discrete adjoint momentum residual tested against every basis function `Nu j`. -/
theorem dispMassMatrix_mulVec_eq_adjointDispForce_iff {d nu : ℕ} {Ω : Opens (Euc(d))}
    {rho : Euc(d) → ℝ} (hrho : MemLp rho ⊤ (volume.restrict ↑Ω))
    (mat : Euc(d) → ElastoplasticMaterial) (ε εp gradXi mu : Euc(d) → Mat(d))
    (qDot gamma a aDot b : Euc(d) → ℝ) (doDu : Euc(d) → Euc(d)) (Nu : Fin nu → H1V(Ω))
    (xiDDot : Fin nu → ℝ)
    (hS : ∀ j, Integrable (fun x ↦ ⟪adjointDispStress (mat x) (ε x) (εp x) (gradXi x) (mu x)
      (qDot x) (gamma x) (a x) (aDot x) (b x), weakGradMatrixAt (Nu j) x⟫_ℝ) (volume.restrict ↑Ω))
    (hdo : ∀ j, Integrable (fun x ↦ ∑ k, doDu x k * W1p.value (Nu j k) x) (volume.restrict ↑Ω)) :
    dispMassMatrix Ω rho Nu *ᵥ xiDDot =
        adjointDispForce Ω mat ε εp gradXi mu qDot gamma a aDot b doDu Nu ↔
      ∀ j, ∫ x in ↑Ω,
          (rho x * ∑ k, W1p.value (femDispExpand Nu xiDDot k) x * W1p.value (Nu j k) x +
        ∑ k, doDu x k * W1p.value (Nu j k) x +
        ⟪adjointDispStress (mat x) (ε x) (εp x) (gradXi x) (mu x) (qDot x) (gamma x)
          (a x) (aDot x) (b x), weakGradMatrixAt (Nu j) x⟫_ℝ) = 0 := by
  have hrow (j) : (dispMassMatrix Ω rho Nu *ᵥ xiDDot) j = ∫ x in ↑Ω,
      rho x * ∑ k, W1p.value (femDispExpand Nu xiDDot k) x * W1p.value (Nu j k) x := by
    change ∑ i, dispMassMatrix Ω rho Nu j i * xiDDot i = _
    rw [show ∑ i, dispMassMatrix Ω rho Nu j i * xiDDot i = ∫ x in ↑Ω, (∑ i, xiDDot i *
        (rho x * ∑ k, W1p.value (Nu j k) x * W1p.value (Nu i k) x)) by
      rw [integral_fin_sum_adj fun i ↦
        (integrable_rho_basis_pair_adj hrho (Nu j) (Nu i)).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [dispMassMatrix_apply, mul_comm _ (xiDDot i), ← integral_const_mul]]
    refine integral_congr_ae ((eventually_all.mpr (femDispExpand_value_ae_adj Nu xiDDot)).mono
      fun _ hx ↦ ?_)
    dsimp only; simp_rw [hx, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [adjointDispForce_eq_neg_adjointDispStress, funext_iff]
  refine forall_congr' fun j ↦ ?_; rw [hrow j]; dsimp only
  have hm := integrable_rho_basis_pair_adj hrho (femDispExpand Nu xiDDot) (Nu j)
  have hSn : Integrable (fun x ↦ -⟪adjointDispStress (mat x) (ε x) (εp x) (gradXi x) (mu x)
      (qDot x) (gamma x) (a x) (aDot x) (b x), weakGradMatrixAt (Nu j) x⟫_ℝ)
      (volume.restrict ↑Ω) := (hS j).neg
  rw [integral_sub hSn (hdo j), integral_neg, integral_add (hm.fun_add (hdo j)) (hS j),
    integral_add hm (hdo j)]
  constructor <;> intro h <;> linarith

end BackwardDisplacement

/-! ### 2. Four-Step Backward-Euler + ADMM Adjoint Damage Update (Eqs. (39)–(46)) -/

section AdjointDamageADMM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pointwise discrete residual `\tilde{D}_{a,g}^n` in Eq. (40). -/
noncomputable def discreteAdjointDa (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ)
    (q intG α psiDeriv r a lam : ℝ) : ℝ :=
  elasticEnergyDerivDamage p ε εp α +
    (p.toughness / (4 * p.cw * p.lengthScale)) * damageHardeningDeriv p.damageLinearWeight α +
    degradationDeriv p.residualStiffness α * (plasticPotential p q + intG) +
    psiDeriv - r * (a - α) - lam

theorem discreteAdjointDa_def (p : ElastoplasticMaterial) (ε εp : Matrix ι ι ℝ)
    (q intG α psiDeriv r a lam : ℝ) :
    discreteAdjointDa p ε εp q intG α psiDeriv r a lam =
      elasticEnergyDerivDamage p ε εp α +
        (p.toughness / (4 * p.cw * p.lengthScale)) * damageHardeningDeriv p.damageLinearWeight α +
        degradationDeriv p.residualStiffness α * (plasticPotential p q + intG) +
        psiDeriv - r * (a - α) - lam := by rfl

/-- Repaired denominator of Eq. (39) including the missing time-step factor `Δt` on the
`ȧ_g^n (...)` local curvature and penalty terms. -/
noncomputable def adjointAdmmStep1Denom (p : ElastoplasticMaterial) (dt r : ℝ)
    (ε εp : Matrix ι ι ℝ) (q intG α aDot da psiDeriv2 : ℝ) : ℝ :=
  aDot * psiDeriv2 + da + dt * (aDot * (elasticEnergyDeriv2Damage p ε εp α +
    (p.toughness / (4 * p.cw * p.lengthScale)) * damageHardeningDeriv2 p.damageLinearWeight +
    degradationDeriv2 p.residualStiffness * (plasticPotential p q + intG) + r))

theorem adjointAdmmStep1Denom_def (p : ElastoplasticMaterial) (dt r : ℝ)
    (ε εp : Matrix ι ι ℝ) (q intG α aDot da psiDeriv2 : ℝ) :
    adjointAdmmStep1Denom p dt r ε εp q intG α aDot da psiDeriv2 =
      aDot * psiDeriv2 + da + dt * (aDot * (elasticEnergyDeriv2Damage p ε εp α +
        (p.toughness / (4 * p.cw * p.lengthScale)) * damageHardeningDeriv2 p.damageLinearWeight +
        degradationDeriv2 p.residualStiffness * (plasticPotential p q + intG) + r)) := by rfl

/-- Literal printed denominator of Eq. (39) omitting the time-step factor `Δt`. -/
noncomputable def adjointAdmmStep1DenomLiteral (p : ElastoplasticMaterial) (r : ℝ)
    (ε εp : Matrix ι ι ℝ) (q intG α aDot da psiDeriv2 : ℝ) : ℝ :=
  aDot * psiDeriv2 + da + aDot * (elasticEnergyDeriv2Damage p ε εp α +
    (p.toughness / (4 * p.cw * p.lengthScale)) * damageHardeningDeriv2 p.damageLinearWeight +
    degradationDeriv2 p.residualStiffness * (plasticPotential p q + intG) + r)

theorem adjointAdmmStep1DenomLiteral_def (p : ElastoplasticMaterial) (r : ℝ)
    (ε εp : Matrix ι ι ℝ) (q intG α aDot da psiDeriv2 : ℝ) :
    adjointAdmmStep1DenomLiteral p r ε εp q intG α aDot da psiDeriv2 =
      aDot * psiDeriv2 + da + aDot * (elasticEnergyDeriv2Damage p ε εp α +
        (p.toughness / (4 * p.cw * p.lengthScale)) * damageHardeningDeriv2 p.damageLinearWeight +
        degradationDeriv2 p.residualStiffness * (plasticPotential p q + intG) + r) := by rfl

/-- Numerator of the local linear ADMM adjoint damage update Eq. (39). -/
noncomputable def adjointAdmmStep1Num (p : ElastoplasticMaterial) (dt r : ℝ)
    (ε εp gradXi : Matrix ι ι ℝ) (α aDotNext bNext psiDeriv2Next daNext zCurr chiCurr doDa : ℝ) :
    ℝ :=
  aDotNext * bNext * psiDeriv2Next + bNext * daNext +
    dt * (r * zCurr + chiCurr - doDa - ⟪cauchyStressDerivDamage p ε εp α, gradXi⟫_ℝ)

theorem adjointAdmmStep1Num_def (p : ElastoplasticMaterial) (dt r : ℝ)
    (ε εp gradXi : Matrix ι ι ℝ) (α aDotNext bNext psiDeriv2Next daNext zCurr chiCurr doDa : ℝ) :
    adjointAdmmStep1Num p dt r ε εp gradXi α aDotNext bNext psiDeriv2Next daNext zCurr
        chiCurr doDa =
      aDotNext * bNext * psiDeriv2Next + bNext * daNext +
        dt * (r * zCurr + chiCurr - doDa - ⟪cauchyStressDerivDamage p ε εp α, gradXi⟫_ℝ) := by
  rfl

/-- Repaired Step 1 local adjoint damage update `\tilde{b}_g^{i+1}` (Eq. (39) with `Δt`). -/
noncomputable def adjointAdmmStep1 (p : ElastoplasticMaterial) (dt r : ℝ)
    (ε εp gradXi : Matrix ι ι ℝ) (q intG α aDot da psiDeriv2 : ℝ)
    (aDotNext bNext psiDeriv2Next daNext zCurr chiCurr doDa : ℝ) : ℝ :=
  adjointAdmmStep1Num p dt r ε εp gradXi α aDotNext bNext psiDeriv2Next daNext zCurr
      chiCurr doDa /
    adjointAdmmStep1Denom p dt r ε εp q intG α aDot da psiDeriv2

theorem adjointAdmmStep1_def (p : ElastoplasticMaterial) (dt r : ℝ)
    (ε εp gradXi : Matrix ι ι ℝ) (q intG α aDot da psiDeriv2 : ℝ)
    (aDotNext bNext psiDeriv2Next daNext zCurr chiCurr doDa : ℝ) :
    adjointAdmmStep1 p dt r ε εp gradXi q intG α aDot da psiDeriv2 aDotNext bNext psiDeriv2Next
        daNext zCurr chiCurr doDa =
      adjointAdmmStep1Num p dt r ε εp gradXi α aDotNext bNext psiDeriv2Next daNext zCurr chiCurr
          doDa /
        adjointAdmmStep1Denom p dt r ε εp q intG α aDot da psiDeriv2 := by rfl

/-- Literal printed Step 1 local adjoint damage update from Eq. (39) missing `Δt`. -/
noncomputable def adjointAdmmStep1Literal (p : ElastoplasticMaterial) (dt r : ℝ)
    (ε εp gradXi : Matrix ι ι ℝ) (q intG α aDot da psiDeriv2 : ℝ)
    (aDotNext bNext psiDeriv2Next daNext zCurr chiCurr doDa : ℝ) : ℝ :=
  adjointAdmmStep1Num p dt r ε εp gradXi α aDotNext bNext psiDeriv2Next daNext zCurr
      chiCurr doDa /
    adjointAdmmStep1DenomLiteral p r ε εp q intG α aDot da psiDeriv2

theorem adjointAdmmStep1Literal_def (p : ElastoplasticMaterial) (dt r : ℝ)
    (ε εp gradXi : Matrix ι ι ℝ) (q intG α aDot da psiDeriv2 : ℝ)
    (aDotNext bNext psiDeriv2Next daNext zCurr chiCurr doDa : ℝ) :
    adjointAdmmStep1Literal p dt r ε εp gradXi q intG α aDot da psiDeriv2 aDotNext bNext
        psiDeriv2Next daNext zCurr chiCurr doDa =
      adjointAdmmStep1Num p dt r ε εp gradXi α aDotNext bNext psiDeriv2Next daNext zCurr chiCurr
          doDa /
        adjointAdmmStep1DenomLiteral p r ε εp q intG α aDot da psiDeriv2 := by rfl

/-- Strict positivity of `adjointAdmmStep1Denom` in the active regime `0 < ȧ`, `0 ≤ D_a`. -/
theorem adjointAdmmStep1Denom_pos_of_active {p : ElastoplasticMaterial} (hp : p.IsPhysical)
    {dt r : ℝ} (hdt : 0 < dt) (hr : 0 < r) (ε εp : Matrix ι ι ℝ) {q intG α aDot da psiDeriv2 : ℝ}
    (hq : 0 ≤ q) (hint : 0 ≤ intG) (hpsi : 0 ≤ psiDeriv2) (haDot : 0 < aDot) (hda : 0 ≤ da) :
    0 < adjointAdmmStep1Denom p dt r ε εp q intG α aDot da psiDeriv2 := by
  rcases p.isPhysical_iff.mp hp with
    ⟨_, hK, hμ, hy, hep0, hn, _, _, hgc, hell, hcw, hd1, _, _, hw11⟩
  have hwe := elasticEnergyDeriv2Damage_nonneg hK.le hμ.le hd1.le ε εp α
  have hw2 : 0 ≤ damageHardeningDeriv2 p.damageLinearWeight := by
    rw [damageHardeningDeriv2_def]; linarith
  have hd2 : 0 ≤ degradationDeriv2 p.residualStiffness := by
    rw [degradationDeriv2_def]; linarith
  have hwp : 0 ≤ plasticPotential p q := by
    rw [plasticPotential_def]
    have hrpow := Real.rpow_nonneg (div_nonneg hq hep0.le)
      ((p.hardeningPower + 1) / p.hardeningPower)
    have hmul := mul_nonneg (div_nonneg (mul_nonneg hn.le hep0.le)
      (by linarith : 0 ≤ p.hardeningPower + 1)) hrpow
    exact mul_nonneg hy.le (add_nonneg hq hmul)
  have hterm : 0 ≤ elasticEnergyDeriv2Damage p ε εp α +
      (p.toughness / (4 * p.cw * p.lengthScale)) * damageHardeningDeriv2 p.damageLinearWeight +
      degradationDeriv2 p.residualStiffness * (plasticPotential p q + intG) := by positivity
  rw [adjointAdmmStep1Denom_def]
  have hdt_r : 0 < dt * (aDot * r) := by positivity
  nlinarith [mul_nonneg haDot.le hpsi, mul_nonneg hdt.le (mul_nonneg haDot.le hterm)]

/-- Strict positivity of `adjointAdmmStep1Denom` in the inactive regime `ȧ = 0`, `0 < D_a`. -/
theorem adjointAdmmStep1Denom_pos_of_inactive (p : ElastoplasticMaterial) (dt r : ℝ)
    (ε εp : Matrix ι ι ℝ) (q intG α : ℝ) {aDot da psiDeriv2 : ℝ}
    (haDot : aDot = 0) (hda : 0 < da) :
    0 < adjointAdmmStep1Denom p dt r ε εp q intG α aDot da psiDeriv2 := by
  simpa [adjointAdmmStep1Denom_def, haDot] using hda

/-- Equivalence between the closed-form `adjointAdmmStep1` update and the backward-in-time
forward-Euler discretization of the augmented adjoint damage evolution (Eq. (34b)/Appendix B). -/
theorem adjointAdmmStep1_eq_iff_euler {p : ElastoplasticMaterial} {dt r : ℝ} (hdt : dt ≠ 0)
    (ε εp gradXi : Matrix ι ι ℝ) (q intG α aDot da psiDeriv2 aDotNext bNext psiDeriv2Next daNext
      zCurr chiCurr doDa b1 : ℝ)
    (hden : adjointAdmmStep1Denom p dt r ε εp q intG α aDot da psiDeriv2 ≠ 0) :
    b1 = adjointAdmmStep1 p dt r ε εp gradXi q intG α aDot da psiDeriv2 aDotNext bNext
        psiDeriv2Next daNext zCurr chiCurr doDa ↔
      (adjointDamageMomentum daNext bNext aDotNext psiDeriv2Next -
        adjointDamageMomentum da b1 aDot psiDeriv2) / dt =
        adjointDamageRHS p doDa ε εp gradXi q α aDot b1 intG
          (r * (zCurr - aDot * b1) + chiCurr) := by
  rw [adjointAdmmStep1_def, eq_div_iff hden, adjointAdmmStep1Denom_def, adjointAdmmStep1Num_def,
    div_eq_iff hdt, adjointDamageMomentum_def, adjointDamageMomentum_def, adjointDamageRHS_def]
  constructor <;> intro h <;> linarith

/-- Concrete `table1Material` counterexample showing that Eq. (39) missing `Δt` violates the
forward-Euler relation of Eq. (34b)/Appendix B and strictly differs from `adjointAdmmStep1`. -/
theorem eq39_missing_dt_counterexample_and_repair :
    let p := table1Material
    let dt : ℝ := 1 / 10
    let aDot : ℝ := 1
    let da : ℝ := 0
    let r : ℝ := 1
    let zCurr : ℝ := 1
    let bRep := adjointAdmmStep1 p dt r (0 : Mat(3)) 0 0 0 0 0 aDot da 0 0 0 0 0 zCurr 0 0
    let bLit := adjointAdmmStep1Literal p dt r (0 : Mat(3)) 0 0 0 0 0 aDot da 0 0 0 0 0 zCurr 0 0
    0 < adjointAdmmStep1Denom p dt r (0 : Mat(3)) 0 0 0 0 aDot da 0 ∧
      bRep = 8000 / 8003 ∧ bLit = 800 / 8003 ∧ bLit ≠ bRep ∧
      (adjointDamageMomentum 0 0 0 0 - adjointDamageMomentum da bRep aDot 0) / dt =
        adjointDamageRHS p 0 (0 : Mat(3)) 0 0 0 0 aDot bRep 0 (r * (zCurr - aDot * bRep) + 0) ∧
      (adjointDamageMomentum 0 0 0 0 - adjointDamageMomentum da bLit aDot 0) / dt ≠
        adjointDamageRHS p 0 (0 : Mat(3)) 0 0 0 0 aDot bLit 0
          (r * (zCurr - aDot * bLit) + 0) := by
  intro p dt aDot da r zCurr bRep bLit
  have hden_pos : 0 < adjointAdmmStep1Denom p dt r (0 : Mat(3)) 0 0 0 0 aDot da 0 :=
    adjointAdmmStep1Denom_pos_of_active table1Material_isPhysical (by norm_num) (by norm_num)
      0 0 le_rfl le_rfl le_rfl (by norm_num) le_rfl
  have hvals :
      adjointAdmmStep1Denom p dt r (0 : Mat(3)) 0 0 0 0 aDot da 0 = 8003 / 80000 ∧
      adjointAdmmStep1DenomLiteral p r (0 : Mat(3)) 0 0 0 0 aDot da 0 = 8003 / 8000 ∧
      adjointAdmmStep1Num p dt r (0 : Mat(3)) 0 0 0 0 0 0 0 zCurr 0 0 = 1 / 10 := by
    simp only [adjointAdmmStep1Denom_def, adjointAdmmStep1DenomLiteral_def,
      adjointAdmmStep1Num_def, elasticEnergyDeriv2Damage_def, damageHardeningDeriv2_def,
      degradationDeriv2_def, plasticPotential_zero table1Material (by simp),
      cauchyStressDerivDamage_def, p, dt, aDot, da, r, zCurr]
    simp only [sub_self, tracePos_zero, Elasticity.deviatoric_zero, norm_zero,
      table1Material_toughness, table1Material_cw, table1Material_lengthScale,
      table1Material_damageLinearWeight, table1Material_residualStiffness]
    norm_num
  have hbRep : bRep = 8000 / 8003 := by
    dsimp only [bRep]; rw [adjointAdmmStep1_def, hvals.1, hvals.2.2]; norm_num
  have hbLit : bLit = 800 / 8003 := by
    dsimp only [bLit]; rw [adjointAdmmStep1Literal_def, hvals.2.1, hvals.2.2]; norm_num
  have heulRep := (adjointAdmmStep1_eq_iff_euler (by norm_num : dt ≠ 0) (0 : Mat(3)) 0 0 0 0 0
    aDot da 0 0 0 0 0 zCurr 0 0 bRep hden_pos.ne').mp rfl
  have heulLit : (adjointDamageMomentum 0 0 0 0 - adjointDamageMomentum da bLit aDot 0) / dt ≠
      adjointDamageRHS p 0 (0 : Mat(3)) 0 0 0 0 aDot bLit 0 (r * (zCurr - aDot * bLit) + 0) := by
    intro heq
    have hcontra := (adjointAdmmStep1_eq_iff_euler (by norm_num : dt ≠ 0) (0 : Mat(3)) 0 0 0 0 0
      aDot da 0 0 0 0 0 zCurr 0 0 bLit hden_pos.ne').mpr heq
    change bLit = bRep at hcontra
    rw [hbLit, hbRep] at hcontra; norm_num at hcontra
  exact ⟨hden_pos, hbRep, hbLit, by rw [hbLit, hbRep]; norm_num, heulRep, heulLit⟩

/-- Global adjoint ADMM right-hand side `U_p(b, χ) = ∫_Ω (r α̇ b - χ) N^a_p dΩ` (Eq. (42)). -/
noncomputable def adjointGlobalRhs {d na : ℕ} {Ω : Opens (Euc(d))} (r : ℝ)
    (aDot b chi : Euc(d) → ℝ) (Na : Fin na → W12(Ω)) : Fin na → ℝ :=
  damageGlobalRhs r (fun x ↦ aDot x * b x) chi Na

theorem adjointGlobalRhs_def {d na : ℕ} {Ω : Opens (Euc(d))} (r : ℝ) (aDot b chi : Euc(d) → ℝ)
    (Na : Fin na → W12(Ω)) :
    adjointGlobalRhs r aDot b chi Na = damageGlobalRhs r (fun x ↦ aDot x * b x) chi Na := by rfl

/-- Explicit integral form of `adjointGlobalRhs`. -/
theorem adjointGlobalRhs_apply {d na : ℕ} {Ω : Opens (Euc(d))} (r : ℝ) (aDot b chi : Euc(d) → ℝ)
    (Na : Fin na → W12(Ω)) (p : Fin na) :
    adjointGlobalRhs r aDot b chi Na p =
      ∫ x in ↑Ω, (r * (aDot x * b x) - chi x) * W1p.value (Na p) x := by
  rw [adjointGlobalRhs_def, damageGlobalRhs_def]

/-- Projected adjoint damage vector `\hat{z}_k = ∫_Ω α̇ b N^a_k dΩ` (Eq. (44)). -/
noncomputable def adjointProjectedB {d na : ℕ} {Ω : Opens (Euc(d))} (aDot b : Euc(d) → ℝ)
    (Na : Fin na → W12(Ω)) : Fin na → ℝ :=
  damageProjectedAlpha (fun x ↦ aDot x * b x) Na

theorem adjointProjectedB_def {d na : ℕ} {Ω : Opens (Euc(d))} (aDot b : Euc(d) → ℝ)
    (Na : Fin na → W12(Ω)) :
    adjointProjectedB aDot b Na = damageProjectedAlpha (fun x ↦ aDot x * b x) Na := by rfl

/-- Explicit integral form of `adjointProjectedB`. -/
theorem adjointProjectedB_apply {d na : ℕ} {Ω : Opens (Euc(d))} (aDot b : Euc(d) → ℝ)
    (Na : Fin na → W12(Ω)) (k : Fin na) :
    adjointProjectedB aDot b Na k = ∫ x in ↑Ω, (aDot x * b x) * W1p.value (Na k) x := by
  rw [adjointProjectedB_def, damageProjectedAlpha_def]

/-- Stationary ADMM fixed-point equivalence tying Steps 1–4 (`adjointAdmmStep1`,
`forwardAdmmStep2`, `forwardAdmmStep3`) to the discrete forward-Euler adjoint damage equation and
discrete KKT / zero-residual conditions. -/
theorem isAdjointAdmmFixedPoint_iff_kkt {κ : Type*} {d na : ℕ} {K S : Mat(na)}
    (hK : IsUnit K) (hS : IsUnit S) {dt r : ℝ} (hdt : 0 < dt) (hr : 0 < r)
    (p : κ → ElastoplasticMaterial) (ε εp gradXi : κ → Mat(d))
    (q intG α aDot da psiDeriv2 aDotNext bNext psiDeriv2Next daNext zFn chiFn doDa : κ → ℝ)
    (hp : ∀ g, (p g).IsPhysical) (hq : ∀ g, 0 ≤ q g) (hint : ∀ g, 0 ≤ intG g)
    (hpsi : ∀ g, 0 ≤ psiDeriv2 g) (haDot : ∀ g, 0 ≤ aDot g) (hda : ∀ g, 0 ≤ da g)
    (hact : ∀ g, 0 < aDot g ∨ 0 < da g) (b : κ → ℝ) (U zHat z chi : Fin na → ℝ) :
    ((∀ g, b g = adjointAdmmStep1 (p g) dt r (ε g) (εp g) (gradXi g) (q g) (intG g) (α g)
        (aDot g) (da g) (psiDeriv2 g) (aDotNext g) (bNext g) (psiDeriv2Next g) (daNext g)
        (zFn g) (chiFn g) (doDa g)) ∧
      z = forwardAdmmStep2 K U ∧ chi = forwardAdmmStep3 S r chi z zHat) ↔
    ((∀ g, (adjointDamageMomentum (daNext g) (bNext g) (aDotNext g) (psiDeriv2Next g) -
        adjointDamageMomentum (da g) (b g) (aDot g) (psiDeriv2 g)) / dt =
        adjointDamageRHS (p g) (doDa g) (ε g) (εp g) (gradXi g) (q g) (α g) (aDot g) (b g)
          (intG g) (r * (zFn g - aDot g * b g) + chiFn g)) ∧
      K *ᵥ z = U ∧ S *ᵥ z = zHat ∧ admmPrimalResidual S z zHat = 0 ∧
      admmDualResidual S r z z = 0) := by
  have hden (g) : adjointAdmmStep1Denom (p g) dt r (ε g) (εp g) (q g) (intG g) (α g) (aDot g)
      (da g) (psiDeriv2 g) ≠ 0 := by
    rcases hact g with ha | hd
    · exact (adjointAdmmStep1Denom_pos_of_active (hp g) hdt hr (ε g) (εp g) (hq g) (hint g)
        (hpsi g) ha (hda g)).ne'
    · have ha0 : 0 = aDot g ∨ 0 < aDot g := eq_or_lt_of_le (haDot g)
      rcases ha0 with h0 | ha
      · exact (adjointAdmmStep1Denom_pos_of_inactive (p g) dt r (ε g) (εp g) (q g) (intG g) (α g)
          h0.symm hd).ne'
      · exact (adjointAdmmStep1Denom_pos_of_active (hp g) hdt hr (ε g) (εp g) (hq g) (hint g)
          (hpsi g) ha (hda g)).ne'
  have h1 : (∀ g, b g = adjointAdmmStep1 (p g) dt r (ε g) (εp g) (gradXi g) (q g) (intG g) (α g)
      (aDot g) (da g) (psiDeriv2 g) (aDotNext g) (bNext g) (psiDeriv2Next g) (daNext g)
      (zFn g) (chiFn g) (doDa g)) ↔
      ∀ g, (adjointDamageMomentum (daNext g) (bNext g) (aDotNext g) (psiDeriv2Next g) -
        adjointDamageMomentum (da g) (b g) (aDot g) (psiDeriv2 g)) / dt =
        adjointDamageRHS (p g) (doDa g) (ε g) (εp g) (gradXi g) (q g) (α g) (aDot g) (b g)
          (intG g) (r * (zFn g - aDot g * b g) + chiFn g) :=
    forall_congr' fun g ↦ adjointAdmmStep1_eq_iff_euler hdt.ne' (ε g) (εp g) (gradXi g) (q g)
      (intG g) (α g) (aDot g) (da g) (psiDeriv2 g) (aDotNext g) (bNext g) (psiDeriv2Next g)
      (daNext g) (zFn g) (chiFn g) (doDa g) (b g) (hden g)
  have hSdet : IsUnit S.det := by rwa [← Matrix.isUnit_iff_isUnit_det]
  rw [h1, ← mulVec_eq_iff_eq_forwardAdmmStep2 hK z U]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h3 ↦ ?_, fun ⟨hSz, _, _⟩ ↦ ?_⟩
  · have hsmul : r • (z - S⁻¹ *ᵥ zHat) = 0 := by
      ext j; have hj := congrFun h3 j; rw [forwardAdmmStep3_def] at hj
      change (r • (z - S⁻¹ *ᵥ zHat)) j = 0; change chi j = chi j + (r • (z - S⁻¹ *ᵥ zHat)) j at hj
      linarith
    have hz : z = S⁻¹ *ᵥ zHat := sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hr.ne')
    have hSz : S *ᵥ z = zHat := by
      rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hSdet, Matrix.one_mulVec]
    exact ⟨hSz, by rw [admmPrimalResidual_def, admmWeightedVec_def, hSz, sub_self, norm_zero],
      by rw [admmDualResidual_def, sub_self, norm_zero, mul_zero]⟩
  · have hz : z = S⁻¹ *ᵥ zHat := by
      rw [← hSz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hSdet, Matrix.one_mulVec]
    rw [forwardAdmmStep3_def, ← hz, sub_self, smul_zero, add_zero]

end AdjointDamageADMM

/-! ### 3. Coupled Adjoint Plastic `(γ, μ)` System and Exact Direct Inversion (Eq. (47)) -/

section AdjointPlasticity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma flowNormalProjector_add (M A B : Matrix ι ι ℝ) :
    flowNormalProjector M (A + B) = flowNormalProjector M A + flowNormalProjector M B := by
  simp only [flowNormalProjector_def, Elasticity.deviatoric_add, inner_add_right, mul_add,
    add_smul]; abel

private lemma flowNormalProjector_sub (M A B : Matrix ι ι ℝ) :
    flowNormalProjector M (A - B) = flowNormalProjector M A - flowNormalProjector M B := by
  simp only [flowNormalProjector_def, Elasticity.deviatoric_sub, inner_sub_right, mul_sub,
    sub_smul]; abel

private lemma flowNormalProjector_smul (M : Matrix ι ι ℝ) (r : ℝ) (A : Matrix ι ι ℝ) :
    flowNormalProjector M (r • A) = r • flowNormalProjector M A := by
  rw [flowNormalProjector_def, flowNormalProjector_def, Elasticity.deviatoric_smul]
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    mul_left_comm, ← Finset.mul_sum]
  rw [smul_sub, smul_smul]

/-- Coupled pointwise backward-Euler adjoint plasticity system at a quadrature point (Eq. (47)),
using the consistent `-∂ḡ*/∂q̇` term inside `adjointPlasticMomentum`. -/
def IsAdjointPlasticStep (p : ElastoplasticMaterial) (dt : ℝ)
    (εNext εpNext muNext : Matrix ι ι ℝ) (qNext qDotNext gammaNext tailIntNext : ℝ)
    (ε εp gradXi : Matrix ι ι ℝ) (q qDot a aDot b tailInt doDq : ℝ) (doDεp : Matrix ι ι ℝ)
    (gamma : ℝ) (mu : Matrix ι ι ℝ) : Prop :=
  adjointPlasticMomentum p εNext εpNext muNext qNext qDotNext gammaNext tailIntNext -
      adjointPlasticMomentum p ε εp mu q qDot gamma tailInt =
    dt * adjointPlasticRHS p doDq q qDot gamma a aDot b ∧
  muNext - mu = dt • adjointPlasticStrainRHS p doDεp ε εp gradXi mu qDot gamma a aDot b

theorem isAdjointPlasticStep_iff (p : ElastoplasticMaterial) (dt : ℝ)
    (εNext εpNext muNext : Matrix ι ι ℝ) (qNext qDotNext gammaNext tailIntNext : ℝ)
    (ε εp gradXi : Matrix ι ι ℝ) (q qDot a aDot b tailInt doDq : ℝ) (doDεp : Matrix ι ι ℝ)
    (gamma : ℝ) (mu : Matrix ι ι ℝ) :
    IsAdjointPlasticStep p dt εNext εpNext muNext qNext qDotNext gammaNext tailIntNext ε εp gradXi
        q qDot a aDot b tailInt doDq doDεp gamma mu ↔
      adjointPlasticMomentum p εNext εpNext muNext qNext qDotNext gammaNext tailIntNext -
          adjointPlasticMomentum p ε εp mu q qDot gamma tailInt =
        dt * adjointPlasticRHS p doDq q qDot gamma a aDot b ∧
      muNext - mu = dt • adjointPlasticStrainRHS p doDεp ε εp gradXi mu qDot gamma a aDot b := by
  rfl

/-- Literal printed `γ` bracket `σ̄_M - σ₀(q) - ∂ψ̄*/∂q̇` in Eq. (47) (lines 442–443), copying the
Eq. (14b) typographical substitution of `ψ̄*` for `ḡ*`. -/
noncomputable def adjointPlasticGammaBracketLiteral (p : ElastoplasticMaterial)
    (ε εp : Matrix ι ι ℝ) (q psiDerivQDot : ℝ) : ℝ :=
  normalizedMisesStress p ε εp - hardeningStress p q - psiDerivQDot

theorem adjointPlasticGammaBracketLiteral_def (p : ElastoplasticMaterial)
    (ε εp : Matrix ι ι ℝ) (q psiDerivQDot : ℝ) :
    adjointPlasticGammaBracketLiteral p ε εp q psiDerivQDot =
      normalizedMisesStress p ε εp - hardeningStress p q - psiDerivQDot := by rfl

/-- At an active plastic step (`0 < q̇`), the repaired bracket vanishes while the literal Eq. (47)
bracket with `∂ψ̄*/∂q̇ = 0` equals `plasticRateDeriv p q̇ > 0`. -/
theorem adjointPlasticGammaBracketLiteral_ne_repaired {p : ElastoplasticMaterial}
    (hp : p.IsPhysical) {ε εp : Matrix ι ι ℝ} {q qDot : ℝ} (hqDot : 0 < qDot)
    (hyield : normalizedMisesStress p ε εp - hardeningStress p q ∈
      subdifferential (LinearMap.mul ℝ ℝ) (plasticRatePot p) qDot) :
    normalizedMisesStress p ε εp - hardeningStress p q - plasticRateDeriv p qDot = 0 ∧
      adjointPlasticGammaBracketLiteral p ε εp q 0 = plasticRateDeriv p qDot ∧
      adjointPlasticGammaBracketLiteral p ε εp q 0 ≠
        normalizedMisesStress p ε εp - hardeningStress p q - plasticRateDeriv p qDot := by
  rcases p.isPhysical_iff.mp hp with ⟨_, _, _, hy, _, _, hr, hm, _⟩
  rcases (mem_subdifferential_plasticRatePot_iff hy hr hm).mp hyield with ⟨rfl, _⟩ | ⟨_, hys⟩
  · exact absurd hqDot (lt_irrefl 0)
  · have hrate := plasticRateDeriv_pos hy hr hqDot
    refine ⟨sub_eq_zero.mpr hys, ?_, ?_⟩
    · rw [adjointPlasticGammaBracketLiteral_def, sub_zero, hys]
    · rw [adjointPlasticGammaBracketLiteral_def, sub_zero, hys, sub_self]; exact hrate.ne'

/-- Exact Sherman–Morrison inversion of `(I + c P_M)` where `P_M = flowNormalProjector M`. -/
theorem inv_add_smul_flowNormalProjector {p : ElastoplasticMaterial} (hμ : 0 < p.shearModulus)
    {ε εp : Matrix ι ι ℝ} (hdev : Elasticity.deviatoric (ε - εp) ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (Δ rhs : Matrix ι ι ℝ) :
    Δ + c • flowNormalProjector (plasticFlowDir p ε εp) Δ = rhs ↔
      Δ = rhs - (c / (1 + c)) • flowNormalProjector (plasticFlowDir p ε εp) rhs := by
  set M := plasticFlowDir p ε εp
  have hc1 : 1 + c ≠ 0 := by linarith
  have hidem : ∀ X, flowNormalProjector M (flowNormalProjector M X) = flowNormalProjector M X :=
    flowNormalProjector_idempotent hμ hdev
  constructor
  · intro h
    have hP : flowNormalProjector M Δ + c • flowNormalProjector M Δ =
        flowNormalProjector M rhs := by
      have h0 := congrArg (flowNormalProjector M) h
      rwa [flowNormalProjector_add, flowNormalProjector_smul, hidem] at h0
    have hP' : (1 + c) • flowNormalProjector M Δ = flowNormalProjector M rhs := by
      rwa [add_smul, one_smul]
    have hPΔ : flowNormalProjector M Δ = (1 + c)⁻¹ • flowNormalProjector M rhs := by
      calc flowNormalProjector M Δ = (1 + c)⁻¹ • ((1 + c) • flowNormalProjector M Δ) := by
            rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
        _ = (1 + c)⁻¹ • flowNormalProjector M rhs := by rw [hP']
    calc Δ = rhs - c • flowNormalProjector M Δ := eq_sub_of_add_eq h
      _ = rhs - (c / (1 + c)) • flowNormalProjector M rhs := by
            rw [hPΔ, smul_smul, div_eq_mul_inv]
  · intro h
    rw [h, flowNormalProjector_sub, flowNormalProjector_smul, hidem]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hc1]; ring

/-- Schur-complement scalar denominator
`q̇ * ḡ*''(q̇) + Δt * q̇ * (σ₀'(q) + 3μ)` for direct inversion of `γ_g^n` in Eq. (47). -/
noncomputable def adjointPlasticGammaDenom (p : ElastoplasticMaterial) (dt q qDot : ℝ) : ℝ :=
  qDot * plasticRateDeriv2 p qDot + dt * qDot * (hardeningStressDeriv p q + 3 * p.shearModulus)

theorem adjointPlasticGammaDenom_def (p : ElastoplasticMaterial) (dt q qDot : ℝ) :
    adjointPlasticGammaDenom p dt q qDot =
      qDot * plasticRateDeriv2 p qDot +
        dt * qDot * (hardeningStressDeriv p q + 3 * p.shearModulus) := by rfl

/-- Strict positivity of `adjointPlasticGammaDenom` in an active plastic step (`0 < q̇`, `0 ≤ Δt`,
`0 ≤ q`). -/
theorem adjointPlasticGammaDenom_pos {p : ElastoplasticMaterial} (hp : p.IsPhysical) {dt : ℝ}
    (hdt : 0 ≤ dt) {q qDot : ℝ} (hq : 0 ≤ q) (hqDot : 0 < qDot) :
    0 < adjointPlasticGammaDenom p dt q qDot := by
  rcases p.isPhysical_iff.mp hp with ⟨_, _, hμ, hy, hep0, hn, hr, hm, _⟩
  have hr2 := plasticRateDeriv2_pos hy hr hm hqDot
  have hhs := hardeningStressDeriv_nonneg hy.le hep0 hn hq
  rw [adjointPlasticGammaDenom_def]
  have h1 : 0 < qDot * plasticRateDeriv2 p qDot := mul_pos hqDot hr2
  have h2 : 0 ≤ dt * qDot * (hardeningStressDeriv p q + 3 * p.shearModulus) := by positivity
  linarith

/-- Unique solvability and automatic minor symmetry of the coupled pointwise adjoint plastic
`(γ_g^n, μ_g^n)` system (Eq. (47)) via Sherman–Morrison and Schur-complement direct inversion. -/
theorem existsUnique_isAdjointPlasticStep {p : ElastoplasticMaterial} (hp : p.IsPhysical)
    {dt : ℝ} (hdt : 0 ≤ dt) (εNext εpNext muNext : Matrix ι ι ℝ)
    (qNext qDotNext gammaNext tailIntNext : ℝ) (ε εp gradXi : Matrix ι ι ℝ)
    {q qDot : ℝ} (hq : 0 ≤ q) (hqDot : 0 < qDot)
    (hyield : normalizedMisesStress p ε εp - hardeningStress p q ∈
      subdifferential (LinearMap.mul ℝ ℝ) (plasticRatePot p) qDot)
    (a aDot b tailInt doDq : ℝ) (doDεp : Matrix ι ι ℝ) :
    (∃! sol : ℝ × Matrix ι ι ℝ, IsAdjointPlasticStep p dt εNext εpNext muNext qNext qDotNext
      gammaNext tailIntNext ε εp gradXi q qDot a aDot b tailInt doDq doDεp sol.1 sol.2) ∧
    (∀ {gamma : ℝ} {mu : Matrix ι ι ℝ},
      IsAdjointPlasticStep p dt εNext εpNext muNext qNext qDotNext gammaNext tailIntNext ε εp
        gradXi q qDot a aDot b tailInt doDq doDεp gamma mu →
      ε.IsSymm → εp.IsSymm → gradXi.IsSymm → muNext.IsSymm → doDεp.IsSymm → mu.IsSymm) := by
  rcases p.isPhysical_iff.mp hp with ⟨_, _, hμ, hy, hep0, hn, hr, hm, _⟩
  have hyield_eq :
      normalizedMisesStress p ε εp - hardeningStress p q = plasticRateDeriv p qDot := by
    rcases (mem_subdifferential_plasticRatePot_iff hy hr hm).mp hyield with ⟨rfl, _⟩ | ⟨_, heq⟩
    · exact absurd hqDot (lt_irrefl 0)
    · exact heq
  have hσ_pos : 0 < normalizedMisesStress p ε εp := by
    have hhs_pos : 0 < hardeningStress p q := by
      rw [hardeningStress_def]
      have hrp := Real.rpow_nonneg (div_nonneg hq hep0.le) (1 / p.hardeningPower)
      exact mul_pos hy (by linarith)
    linarith [plasticRateDeriv_pos hy hr hqDot]
  have hdev : Elasticity.deviatoric (ε - εp) ≠ 0 := fun h0 ↦ by
    have hzero : normalizedMisesStress p ε εp = 0 := by
      simp [normalizedMisesStress_def, normalizedDevStress_def, h0]
    linarith
  let M := plasticFlowDir p ε εp
  let c := dt * qDot * (3 * p.shearModulus / normalizedMisesStress p ε εp)
  have hc : 0 ≤ c := by positivity
  let knownRhs := muNext - dt • (doDεp - elasticTangentCLM p ε εp a gradXi -
    (b * aDot) • cauchyStressDerivDamage p ε εp a)
  let gammaDenom := adjointPlasticGammaDenom p dt q qDot
  have hden_pos : 0 < gammaDenom := adjointPlasticGammaDenom_pos hp hdt hq hqDot
  let pNext := adjointPlasticMomentum p εNext εpNext muNext qNext qDotNext gammaNext tailIntNext
  let gammaNum := dt * (doDq + b * aDot * degradationDeriv p.residualStiffness a *
    hardeningStress p q) + plasticRateDeriv p qDot * tailInt - pNext - ⟪knownRhs, M⟫_ℝ
  let gamma0 := gammaNum / gammaDenom
  let muFrom : ℝ → Matrix ι ι ℝ := fun γ ↦
    knownRhs - (c / (1 + c)) • flowNormalProjector M knownRhs +
      (dt * γ * qDot * (2 * p.shearModulus)) • M
  have hmu_eq_iff (γ : ℝ) (μ : Matrix ι ι ℝ) :
      muNext - μ = dt • adjointPlasticStrainRHS p doDεp ε εp gradXi μ qDot γ a aDot b ↔
        μ = muFrom γ := by
    have hadd_eq :
        (muNext - μ = dt • adjointPlasticStrainRHS p doDεp ε εp gradXi μ qDot γ a aDot b) ↔
        μ + c • flowNormalProjector M μ =
          knownRhs + (dt * γ * qDot * (2 * p.shearModulus)) • M := by
      rw [adjointPlasticStrainRHS_def, plasticFlowDerivStrainCLM_apply,
        plasticFlowDerivStrain_def]
      constructor <;> intro h <;>
        · ext i j
          have hij := congrFun (congrFun h i) j
          dsimp only [knownRhs, c, M] at hij ⊢
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
          linarith
    rw [hadd_eq, inv_add_smul_flowNormalProjector hμ hdev hc μ
        (knownRhs + (dt * γ * qDot * (2 * p.shearModulus)) • M),
      flowNormalProjector_add, flowNormalProjector_smul,
      flowNormalProjector_plasticFlowDir_self hμ hdev, smul_zero, add_zero]
    dsimp only [muFrom]
    rw [show knownRhs + (dt * γ * qDot * (2 * p.shearModulus)) • M -
          (c / (1 + c)) • flowNormalProjector (plasticFlowDir p ε εp) knownRhs =
        knownRhs - (c / (1 + c)) • flowNormalProjector M knownRhs +
          (dt * γ * qDot * (2 * p.shearModulus)) • M by abel]
  have hinner_muFrom (γ : ℝ) :
      ⟪muFrom γ, M⟫_ℝ = ⟪knownRhs, M⟫_ℝ + γ * (dt * qDot * (3 * p.shearModulus)) := by
    dsimp only [muFrom]
    have hMM : ⟪M, M⟫_ℝ = 3 / 2 := by
      rw [real_inner_self_eq_norm_sq, frobenius_norm_sq_plasticFlowDir hμ hdev]
    rw [inner_add_left, inner_sub_left, Matrix.frobenius_inner_smul_left,
      Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      inner_flowNormalProjector_plasticFlowDir_eq_zero hμ hdev knownRhs, mul_zero, sub_zero, hMM]
    ring
  have hgap : normalizedMisesStress p ε εp - hardeningStress p q - plasticRateDeriv p qDot = 0 :=
    sub_eq_zero.mpr hyield_eq
  have hstep_iff (γ : ℝ) (μ : Matrix ι ι ℝ) :
      IsAdjointPlasticStep p dt εNext εpNext muNext qNext qDotNext gammaNext tailIntNext ε εp
          gradXi q qDot a aDot b tailInt doDq doDεp γ μ ↔
        γ = gamma0 ∧ μ = muFrom gamma0 := by
    rw [isAdjointPlasticStep_iff, hmu_eq_iff]
    constructor
    · rintro ⟨h1, rfl⟩
      change pNext - adjointPlasticMomentum p ε εp (muFrom γ) q qDot γ tailInt =
        dt * adjointPlasticRHS p doDq q qDot γ a aDot b at h1
      rw [adjointPlasticMomentum_def, adjointPlasticRHS_def, hgap, mul_zero, zero_sub,
        hinner_muFrom γ] at h1
      have hmul : γ * gammaDenom = gammaNum := by
        dsimp only [gammaDenom, adjointPlasticGammaDenom, gammaNum]; linarith
      have hγ : γ = gamma0 := (eq_div_iff hden_pos.ne').mpr hmul
      exact ⟨hγ, by rw [hγ]⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, rfl⟩
      change pNext - adjointPlasticMomentum p ε εp (muFrom gamma0) q qDot gamma0 tailInt =
        dt * adjointPlasticRHS p doDq q qDot gamma0 a aDot b
      rw [adjointPlasticMomentum_def, adjointPlasticRHS_def, hgap, mul_zero, zero_sub,
        hinner_muFrom gamma0]
      have hmul : gamma0 * gammaDenom = gammaNum := div_mul_cancel₀ gammaNum hden_pos.ne'
      dsimp only [gammaDenom, adjointPlasticGammaDenom, gammaNum] at hmul; linarith
  refine ⟨⟨(gamma0, muFrom gamma0), (hstep_iff gamma0 (muFrom gamma0)).mpr ⟨rfl, rfl⟩,
    fun ⟨γ, μ⟩ h ↦ ?_⟩, fun {γ μ} h hε hεp hxi hmuN hdo ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := (hstep_iff γ μ).mp h; rfl
  · obtain ⟨_, rfl⟩ := (hstep_iff γ μ).mp h
    have hKsym : knownRhs.IsSymm := hmuN.sub ((((hdo.sub
      (isSymm_elasticTangentCLM p ε εp a hxi)).sub
      ((isSymm_cauchyStressDerivDamage p hε hεp a).smul _))).smul _)
    have hMsym : M.IsSymm := isSymm_plasticFlowDir p hε hεp
    have hPsym : (flowNormalProjector M knownRhs).IsSymm := by
      rw [flowNormalProjector_def]; exact (Elasticity.isSymm_deviatoric hKsym).sub (hMsym.smul _)
    exact (hKsym.sub (hPsym.smul _)).add (hMsym.smul _)

end AdjointPlasticity

end Papers.arxiv_2207_09678
