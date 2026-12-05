module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Venus Pasandi, Hamid Sadeghian, Mehdi Keshmiri, and Daniele Pucci, "An Integrated Programmable
CPG with Bounded Output", arXiv:2204.07766 (v1), https://arxiv.org/abs/2204.07766 (DOI:
10.1109/TAC.2022.3166715). Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2204_07766.BoundedOutputOscillatorPsi

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bounded Output Oscillator Chain Rule & Vector Fields (`arXiv:2204.07766v1`, Section 6)

This module formalizes the desired acceleration $\boldsymbol{g}_a(\varphi)$, partial derivatives
$\boldsymbol{\psi}_\varphi$ and corrected $\boldsymbol{\psi}_t$ (vs printed
$\boldsymbol{\psi}_{t,\mathrm{printed}}$), the exact chain rule for
$\boldsymbol{\psi}(\boldsymbol{s}_1(t), \varphi(t))$, target consistency
$\boldsymbol{\psi}_\varphi + \boldsymbol{\psi}_t = \boldsymbol{g}_a$, output derivative
$\dot{\boldsymbol{y}} = \breve{\delta}_{\dot{\boldsymbol{y}}} \tanh(\boldsymbol{s}_2)$, and the
$(2n+1)$-dimensional vector fields `bmdvoVectorField` and `bmdvoPrintedVectorField`.

## Main declarations

* `bmdvoGa`, `bmdvoPsiPhi`, `bmdvoPsiT`, `bmdvoPrintedPsiT`: desired acceleration and partial
  derivatives of $\boldsymbol{\psi}$.
* `hasDerivAt_bmdvoDesiredPos`, `hasDerivAt_bmdvoDesiredVel`, `hasDerivAt_bmdvoPsi`,
  `bmdvoPsiPhi_add_bmdvoPsiT_on_target`: chain-rule and target identities.
* `bmdvoErr1`, `bmdvoErr2`, `bmdvoPhaseFeedback`, `bmdvoVectorField`, `bmdvoPrintedVectorField`:
  error coordinates, phase feedback $W(\boldsymbol{x}, \varphi)$, and ODE vector fields.
* `hasDerivWithinAt_vecTanh`, `hasDerivWithinAt_bmdvoOutput`: output time-derivative identity
  $\dot{\boldsymbol{y}} = \breve{\delta}_{\dot{\boldsymbol{y}}}\tanh(\boldsymbol{s}_2)$.

## Source correspondence

* Section 6, Eqs. (14)–(15), Eq. (18), Eq. (20).

## Formalization Notes

See `README.md#formalization-notes` (Erratum 3).
-/

@[expose] public section

namespace Papers.arxiv_2204_07766

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal RealInnerProductSpace

private lemma one_sub_tanh_sq_pos'' (x : ℝ) : 0 < 1 - Real.tanh x ^ 2 := by
  have h1 := Real.neg_one_lt_tanh x
  have h2 := Real.tanh_lt_one x
  nlinarith

private lemma hasDerivAt_piLp_of_coord' {m : ℕ} {g : ℝ → Fin m → ℝ} {g' : Fin m → ℝ} {t : ℝ}
    (hg : ∀ i : Fin m, HasDerivAt (fun u ↦ g u i) (g' i) t) :
    HasDerivAt (fun u ↦ WithLp.toLp 2 (g u)) (WithLp.toLp 2 g') t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm
  have hpi : HasDerivAt g g' t := by
    rw [hasDerivAt_iff_tendsto_slope]
    exact tendsto_pi_nhds.mpr fun i ↦ (hasDerivAt_iff_tendsto_slope.mp (hg i)).congr fun _ ↦ rfl
  exact e.hasFDerivAt.comp_hasDerivAt t hpi

section ChainRuleAndDynamicsDefs

private lemma diagVec_mul_diagVec {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    diagVec a * diagVec b = diagVec (WithLp.toLp 2 fun i ↦ a i * b i) := by
  rw [diagVec_def, diagVec_def, diagVec_def, Matrix.diagonal_mul_diagonal]

private lemma smul_diagVec {n : ℕ} (c : ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    c • diagVec a = diagVec (c • a) := by
  ext i j
  by_cases hij : i = j <;> simp [hij, smul_eq_mul]

/-- Desired shape acceleration $\boldsymbol{g}_a(\varphi) = J_{\boldsymbol{g}_v}^{-1}(\varphi)
\boldsymbol{f}^{\prime\prime}(\varphi)$. -/
noncomputable def bmdvoGa {n : ℕ} (dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  matMulVec (bmdvoJacInvDiag dyMax (bmdvoDesiredVel dyMax f φ)) (deriv (deriv f) φ)

lemma bmdvoGa_def {n : ℕ} (dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    bmdvoGa dyMax f φ =
      matMulVec (bmdvoJacInvDiag dyMax (bmdvoDesiredVel dyMax f φ)) (deriv (deriv f) φ) := rfl

@[simp]
lemma bmdvoGa_apply {n : ℕ} (dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ) (i : Fin n) :
    bmdvoGa dyMax f φ i =
      (dyMax i * (1 - Real.tanh (bmdvoDesiredVel dyMax f φ i) ^ 2))⁻¹ *
        deriv (deriv f) φ i := by
  rw [bmdvoGa_def, bmdvoJacInvDiag_def, matMulVec_apply, diagVec_mulVec]

/-- Partial derivative $\boldsymbol{\psi}_\varphi(\boldsymbol{s}_1, \varphi)$ of
$\boldsymbol{\psi}$ with respect to $\varphi$ (Eq. (18), first line). -/
noncomputable def bmdvoPsiPhi {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
  let gp := bmdvoDesiredPos yMin yMax f φ
  let gv := bmdvoDesiredVel dyMax f φ
  let jPsiInv := bmdvoJacInvDiag dyMax ψ
  let jS1 := bmdvoJacDiag (bmdvoDeltaY yMin yMax) s₁
  let jGpInv := bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) gp
  let jGv := bmdvoJacDiag dyMax gv
  let tanhGvSq : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ Real.tanh (gv i) ^ 2
  let term1 := matMulVec
    ((2 : ℝ) • (diagVec dyMax * diagVec dyMax * jGpInv * diagVec tanhGvSq)) (vecTanh gp)
  let term2 := matMulVec jGv (bmdvoGa dyMax f φ)
  matMulVec (jPsiInv * jS1 * jGpInv) (term1 + term2)

lemma bmdvoPsiPhi_def {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    bmdvoPsiPhi yMin yMax dyMax f s₁ φ =
      let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
      let gp := bmdvoDesiredPos yMin yMax f φ
      let gv := bmdvoDesiredVel dyMax f φ
      let jPsiInv := bmdvoJacInvDiag dyMax ψ
      let jS1 := bmdvoJacDiag (bmdvoDeltaY yMin yMax) s₁
      let jGpInv := bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) gp
      let jGv := bmdvoJacDiag dyMax gv
      let tanhGvSq : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ Real.tanh (gv i) ^ 2
      let term1 := matMulVec
        ((2 : ℝ) • (diagVec dyMax * diagVec dyMax * jGpInv * diagVec tanhGvSq)) (vecTanh gp)
      let term2 := matMulVec jGv (bmdvoGa dyMax f φ)
      matMulVec (jPsiInv * jS1 * jGpInv) (term1 + term2) := rfl

@[simp]
lemma bmdvoPsiPhi_apply {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) (i : Fin n) :
    bmdvoPsiPhi yMin yMax dyMax f s₁ φ i =
      let ψi := Real.tanh (bmdvoPsi yMin yMax dyMax f s₁ φ i)
      let gpi := Real.tanh (bmdvoDesiredPos yMin yMax f φ i)
      let gvi := Real.tanh (bmdvoDesiredVel dyMax f φ i)
      let jPsiInv := (dyMax i * (1 - ψi ^ 2))⁻¹
      let jS1 := bmdvoDeltaY yMin yMax i * (1 - Real.tanh (s₁ i) ^ 2)
      let jGpInv := (bmdvoDeltaY yMin yMax i * (1 - gpi ^ 2))⁻¹
      let jGv := dyMax i * (1 - gvi ^ 2)
      jPsiInv * jS1 * jGpInv *
        (2 * dyMax i ^ 2 * jGpInv * gvi ^ 2 * gpi + jGv * bmdvoGa dyMax f φ i) := by
  rw [bmdvoPsiPhi_def]
  dsimp only
  simp only [bmdvoJacInvDiag_def, bmdvoJacDiag_def, diagVec_mul_diagVec, smul_diagVec,
    matMulVec_apply, diagVec_mulVec, PiLp.smul_apply, PiLp.add_apply, vecTanh_apply, smul_eq_mul]
  ring

/-- Corrected state-induced time derivative term $\boldsymbol{\psi}_t =
-2 J_{\boldsymbol{\psi}}^{-1} \breve{\delta}_{\dot{\boldsymbol{y}}}^2 J_{\boldsymbol{g}_p}^{-1}
\tanh(\breve{\boldsymbol{g}}_v)\tanh(\breve{\boldsymbol{s}}_1)\tanh(\boldsymbol{s}_2)$
(repairing Eq. (18), second line). -/
noncomputable def bmdvoPsiT {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ s₂ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
  let gp := bmdvoDesiredPos yMin yMax f φ
  let gv := bmdvoDesiredVel dyMax f φ
  let jPsiInv := bmdvoJacInvDiag dyMax ψ
  let jGpInv := bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) gp
  matMulVec
    ((-2 : ℝ) • (jPsiInv * diagVec dyMax * diagVec dyMax * jGpInv *
      diagVec (vecTanh gv) * diagVec (vecTanh s₁)))
    (vecTanh s₂)

lemma bmdvoPsiT_def {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ s₂ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    bmdvoPsiT yMin yMax dyMax f s₁ s₂ φ =
      let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
      let gp := bmdvoDesiredPos yMin yMax f φ
      let gv := bmdvoDesiredVel dyMax f φ
      let jPsiInv := bmdvoJacInvDiag dyMax ψ
      let jGpInv := bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) gp
      matMulVec
        ((-2 : ℝ) • (jPsiInv * diagVec dyMax * diagVec dyMax * jGpInv *
          diagVec (vecTanh gv) * diagVec (vecTanh s₁)))
        (vecTanh s₂) := rfl

@[simp]
lemma bmdvoPsiT_apply {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ s₂ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) (i : Fin n) :
    bmdvoPsiT yMin yMax dyMax f s₁ s₂ φ i =
      let ψi := Real.tanh (bmdvoPsi yMin yMax dyMax f s₁ φ i)
      let gpi := Real.tanh (bmdvoDesiredPos yMin yMax f φ i)
      let gvi := Real.tanh (bmdvoDesiredVel dyMax f φ i)
      let jPsiInv := (dyMax i * (1 - ψi ^ 2))⁻¹
      let jGpInv := (bmdvoDeltaY yMin yMax i * (1 - gpi ^ 2))⁻¹
      (-2) * jPsiInv * dyMax i ^ 2 * jGpInv * gvi * Real.tanh (s₁ i) * Real.tanh (s₂ i) := by
  rw [bmdvoPsiT_def]
  dsimp only
  simp only [bmdvoJacInvDiag_def, diagVec_mul_diagVec, smul_diagVec, matMulVec_apply,
    diagVec_mulVec, PiLp.smul_apply, vecTanh_apply, smul_eq_mul]
  ring

/-- Printed Eq. (18) second line $\boldsymbol{\psi}_{t,\mathrm{printed}} =
-2 J_{\boldsymbol{\psi}}^{-1} \breve{\delta}_{\dot{\boldsymbol{y}}}^2
\tanh(\breve{\boldsymbol{s}}_1)\tanh(\boldsymbol{s}_2)$ (omitting
$J_{\boldsymbol{g}_p}^{-1}\tanh(\breve{\boldsymbol{g}}_v)$). -/
noncomputable def bmdvoPrintedPsiT {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ s₂ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
  let jPsiInv := bmdvoJacInvDiag dyMax ψ
  matMulVec
    ((-2 : ℝ) • (jPsiInv * diagVec dyMax * diagVec dyMax * diagVec (vecTanh s₁)))
    (vecTanh s₂)

lemma bmdvoPrintedPsiT_def {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ s₂ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    bmdvoPrintedPsiT yMin yMax dyMax f s₁ s₂ φ =
      let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
      let jPsiInv := bmdvoJacInvDiag dyMax ψ
      matMulVec
        ((-2 : ℝ) • (jPsiInv * diagVec dyMax * diagVec dyMax * diagVec (vecTanh s₁)))
        (vecTanh s₂) := rfl

@[simp]
lemma bmdvoPrintedPsiT_apply {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ s₂ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) (i : Fin n) :
    bmdvoPrintedPsiT yMin yMax dyMax f s₁ s₂ φ i =
      let ψi := Real.tanh (bmdvoPsi yMin yMax dyMax f s₁ φ i)
      let jPsiInv := (dyMax i * (1 - ψi ^ 2))⁻¹
      (-2) * jPsiInv * dyMax i ^ 2 * Real.tanh (s₁ i) * Real.tanh (s₂ i) := by
  rw [bmdvoPrintedPsiT_def]
  dsimp only
  simp only [bmdvoJacInvDiag_def, diagVec_mul_diagVec, smul_diagVec, matMulVec_apply,
    diagVec_mulVec, PiLp.smul_apply, vecTanh_apply, smul_eq_mul]
  ring

/-- Chain rule for $\boldsymbol{g}_p(\varphi(t))$ along a differentiable phase curve $\varphi$. -/
theorem hasDerivAt_bmdvoDesiredPos {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    (hfQ : IsCurveInQ yMin yMax dyMax f)
    {φ φ' : ℝ → ℝ} {t : ℝ} (hφ : HasDerivAt φ (φ' t) t) :
    HasDerivAt (fun u ↦ bmdvoDesiredPos yMin yMax f (φ u))
      (φ' t • matMulVec
        (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f (φ t)))
        (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f (φ t))))) t := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
  simp_rw [bmdvoDesiredPos_def, vecArtanh_def]
  refine (hasDerivAt_piLp_of_coord'
    (g' := fun i ↦ (1 - ((f (φ t) i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2)⁻¹ *
      ((φ' t * deriv f (φ t) i) / bmdvoDeltaY yMin yMax i))
    fun i ↦ ?_).congr_deriv ?_
  · have hfi : HasDerivAt (fun r ↦ f r i) (deriv f (φ t) i) (φ t) :=
      (coordCLM i).hasFDerivAt.comp_hasDerivAt (φ t) (hf_diff (φ t)).hasDerivAt
    have hcomp : HasDerivAt (fun u ↦ (f (φ u) i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i)
        ((φ' t * deriv f (φ t) i) / bmdvoDeltaY yMin yMax i) t :=
      (((hfi.scomp t hφ).sub_const _).div_const _).congr_deriv (by simp [smul_eq_mul])
    exact hcomp.artanh (abs_lt.mp (abs_desiredPosArg_lt_one hy hfQ (φ t) i))
  · ext i
    have hδ := (bmdvoDeltaY_pos hy i).ne'
    have hdy_ne := (hdy i).ne'
    have hp : Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) =
        (f (φ t) i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i :=
      tanh_bmdvoDesiredPos hy hfQ (φ t) i
    have hv : Real.tanh (bmdvoDesiredVel dyMax f (φ t) i) = deriv f (φ t) i / dyMax i :=
      tanh_bmdvoDesiredVel hdy hfQ (φ t) i
    simp only [PiLp.smul_apply, bmdvoJacInvDiag_def, matMulVec_apply, diagVec_mulVec,
      vecTanh_apply, smul_eq_mul]
    erw [hp, hv]
    field_simp [hδ, hdy_ne]

/-- Chain rule for $\boldsymbol{g}_v(\varphi(t))$ along a differentiable phase curve $\varphi$. -/
theorem hasDerivAt_bmdvoDesiredVel {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    (hfQ : IsCurveInQ yMin yMax dyMax f)
    {φ φ' : ℝ → ℝ} {t : ℝ} (hφ : HasDerivAt φ (φ' t) t) :
    HasDerivAt (fun u ↦ bmdvoDesiredVel dyMax f (φ u))
      (φ' t • bmdvoGa dyMax f (φ t)) t := by
  have hd_diff : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by decide)
  simp_rw [bmdvoDesiredVel_def, vecArtanh_def]
  refine (hasDerivAt_piLp_of_coord'
    (g' := fun i ↦ (1 - (deriv f (φ t) i / dyMax i) ^ 2)⁻¹ *
      ((φ' t * deriv (deriv f) (φ t) i) / dyMax i))
    fun i ↦ ?_).congr_deriv ?_
  · have hdi : HasDerivAt (fun r ↦ deriv f r i) (deriv (deriv f) (φ t) i) (φ t) :=
      (coordCLM i).hasFDerivAt.comp_hasDerivAt (φ t) (hd_diff (φ t)).hasDerivAt
    have hcomp : HasDerivAt (fun u ↦ deriv f (φ u) i / dyMax i)
        ((φ' t * deriv (deriv f) (φ t) i) / dyMax i) t :=
      ((hdi.scomp t hφ).div_const _).congr_deriv (by simp [smul_eq_mul])
    exact hcomp.artanh (abs_lt.mp (abs_desiredVelArg_lt_one hdy hfQ (φ t) i))
  · ext i
    have hdy_ne := (hdy i).ne'
    simp only [PiLp.smul_apply, bmdvoGa_apply, smul_eq_mul]
    rw [tanh_bmdvoDesiredVel hdy hfQ (φ t) i]
    field_simp [hdy_ne]

private noncomputable def bmdvoPsiCoordDeriv {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ s₂ : EuclideanSpace ℝ (Fin n)) (φ φ' : ℝ)
    (i : Fin n) : ℝ :=
  (1 - bmdvoPsiArg yMin yMax dyMax f s₁ φ i ^ 2)⁻¹ *
    (((-(2 * Real.tanh (s₁ i) * ((1 - Real.tanh (s₁ i) ^ 2) *
        ((bmdvoDeltaY yMin yMax i * (1 - Real.tanh (s₁ i) ^ 2))⁻¹ *
          (dyMax i * Real.tanh (s₂ i))))) *
        Real.tanh (bmdvoDesiredVel dyMax f φ i) +
      (1 - Real.tanh (s₁ i) ^ 2) *
        ((1 - Real.tanh (bmdvoDesiredVel dyMax f φ i) ^ 2) *
          (φ' * bmdvoGa dyMax f φ i))) *
      (1 - Real.tanh (bmdvoDesiredPos yMin yMax f φ i) ^ 2) -
      (1 - Real.tanh (s₁ i) ^ 2) * Real.tanh (bmdvoDesiredVel dyMax f φ i) *
      (-(2 * Real.tanh (bmdvoDesiredPos yMin yMax f φ i) *
        ((1 - Real.tanh (bmdvoDesiredPos yMin yMax f φ i) ^ 2) *
          (φ' * ((bmdvoDeltaY yMin yMax i *
            (1 - Real.tanh (bmdvoDesiredPos yMin yMax f φ i) ^ 2))⁻¹ *
            (dyMax i * Real.tanh (bmdvoDesiredVel dyMax f φ i)))))))) /
    (1 - Real.tanh (bmdvoDesiredPos yMin yMax f φ i) ^ 2) ^ 2)

/-- Exact time derivative $\frac{d}{dt}\boldsymbol{\psi}(\boldsymbol{s}_1(t), \varphi(t)) =
\boldsymbol{\psi}_\varphi(\boldsymbol{s}_1(t), \varphi(t))\dot{\varphi}(t) +
\boldsymbol{\psi}_t(\boldsymbol{s}_1(t), \boldsymbol{s}_2(t), \varphi(t))$ along
$J_{\boldsymbol{s}_1}\dot{\boldsymbol{s}}_1 = \breve{\delta}_{\dot{\boldsymbol{y}}}
\tanh(\boldsymbol{s}_2)$. -/
theorem hasDerivAt_bmdvoPsi {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    {s₁ s₂ : ℝ → EuclideanSpace ℝ (Fin n)} {φ φ' : ℝ → ℝ} {t : ℝ}
    (hs₁ : HasDerivAt s₁
      (matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (s₁ t))
        (matMulVec (diagVec dyMax) (vecTanh (s₂ t)))) t)
    (hφ : HasDerivAt φ (φ' t) t) :
    HasDerivAt (fun u ↦ bmdvoPsi yMin yMax dyMax f (s₁ u) (φ u))
      (φ' t • bmdvoPsiPhi yMin yMax dyMax f (s₁ t) (φ t) +
        bmdvoPsiT yMin yMax dyMax f (s₁ t) (s₂ t) (φ t)) t := by
  obtain ⟨hfQ, θ, _, hθ_lt, hpsi_bd, h_tanh_psi, _⟩ :=
    psiDefinable_strict hy hdy hf hT hf_per hf_pos_bd hstrict
  have hth_s₁ := hasDerivAt_vecTanh
    (q' := fun _ ↦ matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (s₁ t))
      (matMulVec (diagVec dyMax) (vecTanh (s₂ t)))) hs₁
  have hth_gp := hasDerivAt_vecTanh
    (q' := fun _ ↦ φ' t • matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax)
      (bmdvoDesiredPos yMin yMax f (φ t)))
      (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f (φ t)))))
    (hasDerivAt_bmdvoDesiredPos hy hdy hf hfQ hφ)
  have hth_gv := hasDerivAt_vecTanh
    (q' := fun _ ↦ φ' t • bmdvoGa dyMax f (φ t))
    (hasDerivAt_bmdvoDesiredVel hdy hf hfQ hφ)
  let g' : Fin n → ℝ := bmdvoPsiCoordDeriv yMin yMax dyMax f (s₁ t) (s₂ t) (φ t) (φ' t)
  simp_rw [bmdvoPsi_def, vecArtanh_def]
  refine (hasDerivAt_piLp_of_coord' (g' := g') fun i ↦ ?_).congr_deriv ?_
  · have hs1_i : HasDerivAt (fun u ↦ Real.tanh (s₁ u i))
        ((1 - Real.tanh (s₁ t i) ^ 2) *
          ((bmdvoDeltaY yMin yMax i * (1 - Real.tanh (s₁ t i) ^ 2))⁻¹ *
            (dyMax i * Real.tanh (s₂ t i)))) t := by
      refine ((coordCLM i).hasFDerivAt.comp_hasDerivAt t hth_s₁).congr_deriv ?_
      simp [bmdvoJacInvDiag_def]
    have hgp_i : HasDerivAt (fun u ↦ Real.tanh (bmdvoDesiredPos yMin yMax f (φ u) i))
        ((1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) ^ 2) *
          (φ' t * ((bmdvoDeltaY yMin yMax i *
            (1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) ^ 2))⁻¹ *
            (dyMax i * Real.tanh (bmdvoDesiredVel dyMax f (φ t) i))))) t := by
      refine ((coordCLM i).hasFDerivAt.comp_hasDerivAt t hth_gp).congr_deriv ?_
      simp [bmdvoJacInvDiag_def, smul_eq_mul]
    have hgv_i : HasDerivAt (fun u ↦ Real.tanh (bmdvoDesiredVel dyMax f (φ u) i))
        ((1 - Real.tanh (bmdvoDesiredVel dyMax f (φ t) i) ^ 2) *
          (φ' t * bmdvoGa dyMax f (φ t) i)) t := by
      simpa [Function.comp_def, coordCLM_apply] using
        (coordCLM i).hasFDerivAt.comp_hasDerivAt t hth_gv
    let num := fun u ↦ (1 - Real.tanh (s₁ u i) ^ 2) *
      Real.tanh (bmdvoDesiredVel dyMax f (φ u) i)
    let den := fun u ↦ 1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ u) i) ^ 2
    have hden_ne : den t ≠ 0 := (one_sub_tanh_sq_pos'' _).ne'
    let num' : ℝ :=
      -(2 * Real.tanh (s₁ t i) * ((1 - Real.tanh (s₁ t i) ^ 2) *
          ((bmdvoDeltaY yMin yMax i * (1 - Real.tanh (s₁ t i) ^ 2))⁻¹ *
            (dyMax i * Real.tanh (s₂ t i))))) *
        Real.tanh (bmdvoDesiredVel dyMax f (φ t) i) +
      (1 - Real.tanh (s₁ t i) ^ 2) *
        ((1 - Real.tanh (bmdvoDesiredVel dyMax f (φ t) i) ^ 2) *
          (φ' t * bmdvoGa dyMax f (φ t) i))
    let den' : ℝ :=
      -(2 * Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) *
          ((1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) ^ 2) *
            (φ' t * ((bmdvoDeltaY yMin yMax i *
              (1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) ^ 2))⁻¹ *
              (dyMax i * Real.tanh (bmdvoDesiredVel dyMax f (φ t) i))))))
    have hnum_d : HasDerivAt num num' t := by
      refine (((hs1_i.pow 2).const_sub 1).mul hgv_i).congr_deriv ?_
      dsimp [num']
      ring
    have hden_d : HasDerivAt den den' t := by
      refine ((hgp_i.pow 2).const_sub 1).congr_deriv ?_
      dsimp [den']
      ring
    have hp_u : ∀ u, Real.tanh (bmdvoDesiredPos yMin yMax f (φ u) i) =
        (f (φ u) i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i :=
      fun u ↦ tanh_bmdvoDesiredPos hy hfQ (φ u) i
    have hv_u : ∀ u, Real.tanh (bmdvoDesiredVel dyMax f (φ u) i) = deriv f (φ u) i / dyMax i :=
      fun u ↦ tanh_bmdvoDesiredVel hdy hfQ (φ u) i
    have hquot : HasDerivAt (fun u ↦ bmdvoPsiArg yMin yMax dyMax f (s₁ u) (φ u) i)
        ((num' * den t - num t * den') / den t ^ 2) t := by
      refine (hnum_d.div hden_d hden_ne).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
      change bmdvoPsiArg yMin yMax dyMax f (s₁ u) (φ u) i =
        (1 - Real.tanh (s₁ u i) ^ 2) * Real.tanh (bmdvoDesiredVel dyMax f (φ u) i) /
          (1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ u) i) ^ 2)
      rw [bmdvoPsiArg_apply, hp_u u, hv_u u]
      ring
    exact (hquot.artanh (abs_lt.mp ((hpsi_bd (s₁ t) (φ t) i).trans_lt hθ_lt))).congr_deriv
      (by dsimp [g', bmdvoPsiCoordDeriv, num, den, num', den'])
  · ext i
    have hδ : bmdvoDeltaY yMin yMax i ≠ 0 := (bmdvoDeltaY_pos hy i).ne'
    have hdy_ne : dyMax i ≠ 0 := (hdy i).ne'
    have hs1_ne : 1 - Real.tanh (s₁ t i) ^ 2 ≠ 0 := (one_sub_tanh_sq_pos'' _).ne'
    have hgp_ne : 1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) ^ 2 ≠ 0 :=
      (one_sub_tanh_sq_pos'' _).ne'
    have harg_eq' : bmdvoPsiArg yMin yMax dyMax f (s₁ t) (φ t) i =
        ((1 - Real.tanh (s₁ t i) ^ 2) /
          (1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) ^ 2)) *
          Real.tanh (bmdvoDesiredVel dyMax f (φ t) i) := by
      rw [bmdvoPsiArg_apply, tanh_bmdvoDesiredPos hy hfQ (φ t) i,
        tanh_bmdvoDesiredVel hdy hfQ (φ t) i]
    have hpsi_eq : Real.tanh (bmdvoPsi yMin yMax dyMax f (s₁ t) (φ t) i) =
        ((1 - Real.tanh (s₁ t i) ^ 2) /
          (1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) ^ 2)) *
          Real.tanh (bmdvoDesiredVel dyMax f (φ t) i) :=
      (congr_arg (fun u ↦ u i) (h_tanh_psi (s₁ t) (φ t))).trans harg_eq'
    have hpsi_ne : 1 - (((1 - Real.tanh (s₁ t i) ^ 2) /
        (1 - Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) ^ 2)) *
        Real.tanh (bmdvoDesiredVel dyMax f (φ t) i)) ^ 2 ≠ 0 := by
      rw [← hpsi_eq]
      exact (one_sub_tanh_sq_pos'' _).ne'
    change bmdvoPsiCoordDeriv yMin yMax dyMax f (s₁ t) (s₂ t) (φ t) (φ' t) i =
      φ' t * bmdvoPsiPhi yMin yMax dyMax f (s₁ t) (φ t) i +
        bmdvoPsiT yMin yMax dyMax f (s₁ t) (s₂ t) (φ t) i
    rw [bmdvoPsiCoordDeriv, bmdvoPsiPhi_apply, bmdvoPsiT_apply, harg_eq', hpsi_eq]
    generalize bmdvoDeltaY yMin yMax i = δ at hδ ⊢
    generalize dyMax i = dy at hdy_ne ⊢
    generalize Real.tanh (s₁ t i) = t1 at hs1_ne hpsi_ne ⊢
    generalize Real.tanh (s₂ t i) = t2
    generalize Real.tanh (bmdvoDesiredPos yMin yMax f (φ t) i) = gp at hgp_ne hpsi_ne ⊢
    generalize Real.tanh (bmdvoDesiredVel dyMax f (φ t) i) = gv at hpsi_ne ⊢
    dsimp only
    field_simp [hδ, hdy_ne, hs1_ne, hgp_ne, hpsi_ne]
    ring

/-- On the target curve $\boldsymbol{s}_1 = \boldsymbol{g}_p(\varphi), \boldsymbol{s}_2 =
\boldsymbol{g}_v(\varphi)$, $\boldsymbol{\psi}_\varphi + \boldsymbol{\psi}_t =
\boldsymbol{g}_a(\varphi)$. -/
theorem bmdvoPsiPhi_add_bmdvoPsiT_on_target {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (φ : ℝ) :
    bmdvoPsiPhi yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f φ) φ +
      bmdvoPsiT yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f φ) (bmdvoDesiredVel dyMax f φ) φ =
      bmdvoGa dyMax f φ := by
  obtain ⟨_, _, _, _, _, _, h_target, _⟩ :=
    psiDefinable_strict hy hdy hf hT hf_per hf_pos_bd hstrict
  ext i
  have hδ := (bmdvoDeltaY_pos hy i).ne'
  have hdy_ne := (hdy i).ne'
  have hgp_ne : 1 - Real.tanh (bmdvoDesiredPos yMin yMax f φ i) ^ 2 ≠ 0 :=
    (one_sub_tanh_sq_pos'' _).ne'
  have hgv_ne : 1 - Real.tanh (bmdvoDesiredVel dyMax f φ i) ^ 2 ≠ 0 :=
    (one_sub_tanh_sq_pos'' _).ne'
  simp only [PiLp.add_apply, bmdvoPsiPhi_apply, bmdvoPsiT_apply]
  rw [h_target φ]
  field_simp [hδ, hdy_ne, hgp_ne, hgv_ne]
  ring

/-- Error vector $\boldsymbol{e}_1 = \boldsymbol{s}_1 - \boldsymbol{g}_p(\varphi)$. -/
noncomputable def bmdvoErr1 {n : ℕ} (yMin yMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  shapeFst (stateShape z) - bmdvoDesiredPos yMin yMax f (statePhase z)

lemma bmdvoErr1_def {n : ℕ} (yMin yMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    bmdvoErr1 yMin yMax f z =
      shapeFst (stateShape z) - bmdvoDesiredPos yMin yMax f (statePhase z) := rfl

@[simp]
lemma bmdvoErr1_mkState {n : ℕ} (yMin yMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin (2 * n))) (φ : ℝ) :
    bmdvoErr1 yMin yMax f (mkState x φ) = shapeFst x - bmdvoDesiredPos yMin yMax f φ := by
  simp [bmdvoErr1_def]

/-- Error vector $\boldsymbol{e}_2 = \boldsymbol{s}_2 -
\boldsymbol{\psi}(\boldsymbol{s}_1, \varphi)$. -/
noncomputable def bmdvoErr2 {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  shapeSnd (stateShape z) - bmdvoPsi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z)

lemma bmdvoErr2_def {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    bmdvoErr2 yMin yMax dyMax f z =
      shapeSnd (stateShape z) -
        bmdvoPsi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z) := rfl

@[simp]
lemma bmdvoErr2_mkState {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin (2 * n))) (φ : ℝ) :
    bmdvoErr2 yMin yMax dyMax f (mkState x φ) =
      shapeSnd x - bmdvoPsi yMin yMax dyMax f (shapeFst x) φ := by
  simp [bmdvoErr2_def]

/-- Phase feedback scalar $W(\boldsymbol{x}, \varphi) =
(\boldsymbol{e}_1^\top D + \boldsymbol{e}_2^\top B) J_{\boldsymbol{g}_p}^{-1}
\breve{\delta}_{\dot{\boldsymbol{y}}}\tanh(\boldsymbol{g}_v) +
(\boldsymbol{e}_1^\top B + \boldsymbol{e}_2^\top K)\boldsymbol{\psi}_\varphi$. -/
noncomputable def bmdvoPhaseFeedback {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  let s₁ := shapeFst (stateShape z)
  let φ := statePhase z
  let e₁ := bmdvoErr1 yMin yMax f z
  let e₂ := bmdvoErr2 yMin yMax dyMax f z
  let gp := bmdvoDesiredPos yMin yMax f φ
  let gv := bmdvoDesiredVel dyMax f φ
  let gp' := matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) gp)
    (matMulVec (diagVec dyMax) (vecTanh gv))
  ⟪matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂, gp'⟫ +
    ⟪matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂, bmdvoPsiPhi yMin yMax dyMax f s₁ φ⟫

lemma bmdvoPhaseFeedback_def {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    bmdvoPhaseFeedback B K D yMin yMax dyMax f z =
      let s₁ := shapeFst (stateShape z)
      let φ := statePhase z
      let e₁ := bmdvoErr1 yMin yMax f z
      let e₂ := bmdvoErr2 yMin yMax dyMax f z
      let gp := bmdvoDesiredPos yMin yMax f φ
      let gv := bmdvoDesiredVel dyMax f φ
      let gp' := matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) gp)
        (matMulVec (diagVec dyMax) (vecTanh gv))
      ⟪matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂, gp'⟫ +
        ⟪matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂, bmdvoPsiPhi yMin yMax dyMax f s₁ φ⟫ := rfl

/-- Autonomous $(2n+1)$-dimensional bounded output programmable oscillator vector field
(Eq. (15) with corrected $\boldsymbol{\psi}_t$). -/
noncomputable def bmdvoVectorField {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  let s₁ := shapeFst (stateShape z)
  let s₂ := shapeSnd (stateShape z)
  let φ := statePhase z
  let e₁ := bmdvoErr1 yMin yMax f z
  let e₂ := bmdvoErr2 yMin yMax dyMax f z
  let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
  let jS1Inv := bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) s₁
  let ds₁ := matMulVec jS1Inv (matMulVec (diagVec dyMax) (vecTanh s₂))
  let ds₂ := bmdvoPsiPhi yMin yMax dyMax f s₁ φ + bmdvoPsiT yMin yMax dyMax f s₁ s₂ φ -
    matMulVec B e₁ - matMulVec K e₂ -
    matMulVec (B⁻¹ * D * jS1Inv * diagVec dyMax) (vecTanh s₂ - vecTanh ψ)
  let dφ := 1 + γ * bmdvoPhaseFeedback B K D yMin yMax dyMax f z
  mkState (mkShape ds₁ ds₂) dφ

lemma bmdvoVectorField_def {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    bmdvoVectorField B K D γ yMin yMax dyMax f z =
      let s₁ := shapeFst (stateShape z)
      let s₂ := shapeSnd (stateShape z)
      let φ := statePhase z
      let e₁ := bmdvoErr1 yMin yMax f z
      let e₂ := bmdvoErr2 yMin yMax dyMax f z
      let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
      let jS1Inv := bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) s₁
      let ds₁ := matMulVec jS1Inv (matMulVec (diagVec dyMax) (vecTanh s₂))
      let ds₂ := bmdvoPsiPhi yMin yMax dyMax f s₁ φ + bmdvoPsiT yMin yMax dyMax f s₁ s₂ φ -
        matMulVec B e₁ - matMulVec K e₂ -
        matMulVec (B⁻¹ * D * jS1Inv * diagVec dyMax) (vecTanh s₂ - vecTanh ψ)
      let dφ := 1 + γ * bmdvoPhaseFeedback B K D yMin yMax dyMax f z
      mkState (mkShape ds₁ ds₂) dφ := rfl

@[simp]
lemma stateShape_bmdvoVectorField {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    stateShape (bmdvoVectorField B K D γ yMin yMax dyMax f z) =
      mkShape
        (matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape z)))
          (matMulVec (diagVec dyMax) (vecTanh (shapeSnd (stateShape z)))))
        (bmdvoPsiPhi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z) +
          bmdvoPsiT yMin yMax dyMax f (shapeFst (stateShape z))
            (shapeSnd (stateShape z)) (statePhase z) -
          matMulVec B (bmdvoErr1 yMin yMax f z) -
          matMulVec K (bmdvoErr2 yMin yMax dyMax f z) -
          matMulVec (B⁻¹ * D *
            bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape z)) *
            diagVec dyMax)
            (vecTanh (shapeSnd (stateShape z)) -
              vecTanh (bmdvoPsi yMin yMax dyMax f
                (shapeFst (stateShape z)) (statePhase z)))) := by
  rw [bmdvoVectorField_def, stateShape_mkState]

@[simp]
lemma statePhase_bmdvoVectorField {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    statePhase (bmdvoVectorField B K D γ yMin yMax dyMax f z) =
      1 + γ * bmdvoPhaseFeedback B K D yMin yMax dyMax f z := by
  rw [bmdvoVectorField_def, statePhase_mkState]

/-- Chain rule for `vecTanh` along a curve differentiable within `s` at `t`. -/
theorem hasDerivWithinAt_vecTanh {n : ℕ} {q : ℝ → EuclideanSpace ℝ (Fin n)}
    {q' : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hq : HasDerivWithinAt q q' s t) :
    HasDerivWithinAt (fun u ↦ vecTanh (q u))
      (WithLp.toLp 2 fun i ↦ (1 - Real.tanh (q t i) ^ 2) * q' i) s t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  have hcoord : ∀ i : Fin n, HasDerivWithinAt (fun u ↦ Real.tanh (q u i))
      ((1 - Real.tanh (q t i) ^ 2) * q' i) s t := fun i ↦ by
    have hi : HasDerivWithinAt (fun u ↦ q u i) (q' i) s t :=
      (coordCLM i).hasFDerivAt.comp_hasDerivWithinAt t hq
    refine ((Real.hasDerivAt_tanh (q t i)).comp_hasDerivWithinAt t hi).congr_deriv ?_
    rw [← Real.one_sub_tanh_sq, mul_comm]
  have hpi : HasDerivWithinAt (fun u (i : Fin n) ↦ Real.tanh (q u i))
      (fun i ↦ (1 - Real.tanh (q t i) ^ 2) * q' i) s t := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    exact tendsto_pi_nhds.mpr fun i ↦
      (hasDerivWithinAt_iff_tendsto_slope.mp (hcoord i)).congr fun _ ↦ rfl
  exact e.hasFDerivAt.comp_hasDerivWithinAt t hpi

/-- Output time-derivative identity $\dot{\boldsymbol{y}} =
J_{\boldsymbol{s}_1}\dot{\boldsymbol{s}}_1 =
\breve{\delta}_{\dot{\boldsymbol{y}}} \tanh(\boldsymbol{s}_2)$ (Eq. (14)) along any
differentiable trajectory satisfying $J_{\boldsymbol{s}_1}\dot{\boldsymbol{s}}_1 =
\breve{\delta}_{\dot{\boldsymbol{y}}}\tanh(\boldsymbol{s}_2)$. -/
theorem hasDerivWithinAt_bmdvoOutput {n : ℕ} {yMin yMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (dyMax : EuclideanSpace ℝ (Fin n))
    {s₁ s₂ : ℝ → EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hs₁ : HasDerivWithinAt s₁
      (matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (s₁ t))
        (matMulVec (diagVec dyMax) (vecTanh (s₂ t)))) s t) :
    HasDerivWithinAt (fun u ↦ bmdvoOutput yMin yMax (s₁ u))
      (bmdvoOutputRate dyMax (s₂ t)) s t := by
  have hth := hasDerivWithinAt_vecTanh hs₁
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
    (1 - Real.tanh (s₁ t i) ^ 2) *
      (matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (s₁ t))
        (matMulVec (diagVec dyMax) (vecTanh (s₂ t)))) i
  have hcomp : HasDerivWithinAt
      (fun u ↦ bmdvoYAvg yMin yMax + matMulVec (diagVec (bmdvoDeltaY yMin yMax)) (vecTanh (s₁ u)))
      (matMulVec (diagVec (bmdvoDeltaY yMin yMax)) w) s t :=
    ((matMulVecCLM (diagVec (bmdvoDeltaY yMin yMax))).hasFDerivAt.comp_hasDerivWithinAt t
      hth).const_add _
  refine hcomp.congr_deriv ?_
  ext i
  have hδ := (bmdvoDeltaY_pos hy i).ne'
  have hs1_ne : 1 - Real.tanh (s₁ t i) ^ 2 ≠ 0 := (one_sub_tanh_sq_pos'' _).ne'
  dsimp [w]
  simp only [matMulVec_apply, diagVec_def, Matrix.mulVec_diagonal, bmdvoOutputRate_apply,
    bmdvoJacInvDiag_def, vecTanh_apply]
  field_simp [hδ, hs1_ne]

/-- Printed Eq. (15) vector field using $\boldsymbol{\psi}_{t,\mathrm{printed}}$ without the
$J_{\boldsymbol{g}_p}^{-1}\tanh(\breve{\boldsymbol{g}}_v)$ factor. -/
noncomputable def bmdvoPrintedVectorField {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  let s₁ := shapeFst (stateShape z)
  let s₂ := shapeSnd (stateShape z)
  let φ := statePhase z
  let e₁ := bmdvoErr1 yMin yMax f z
  let e₂ := bmdvoErr2 yMin yMax dyMax f z
  let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
  let jS1Inv := bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) s₁
  let ds₁ := matMulVec jS1Inv (matMulVec (diagVec dyMax) (vecTanh s₂))
  let ds₂ := bmdvoPsiPhi yMin yMax dyMax f s₁ φ +
    bmdvoPrintedPsiT yMin yMax dyMax f s₁ s₂ φ -
    matMulVec B e₁ - matMulVec K e₂ -
    matMulVec (B⁻¹ * D * jS1Inv * diagVec dyMax) (vecTanh s₂ - vecTanh ψ)
  let dφ := 1 + γ * bmdvoPhaseFeedback B K D yMin yMax dyMax f z
  mkState (mkShape ds₁ ds₂) dφ

lemma bmdvoPrintedVectorField_def {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    bmdvoPrintedVectorField B K D γ yMin yMax dyMax f z =
      let s₁ := shapeFst (stateShape z)
      let s₂ := shapeSnd (stateShape z)
      let φ := statePhase z
      let e₁ := bmdvoErr1 yMin yMax f z
      let e₂ := bmdvoErr2 yMin yMax dyMax f z
      let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
      let jS1Inv := bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) s₁
      let ds₁ := matMulVec jS1Inv (matMulVec (diagVec dyMax) (vecTanh s₂))
      let ds₂ := bmdvoPsiPhi yMin yMax dyMax f s₁ φ +
        bmdvoPrintedPsiT yMin yMax dyMax f s₁ s₂ φ -
        matMulVec B e₁ - matMulVec K e₂ -
        matMulVec (B⁻¹ * D * jS1Inv * diagVec dyMax) (vecTanh s₂ - vecTanh ψ)
      let dφ := 1 + γ * bmdvoPhaseFeedback B K D yMin yMax dyMax f z
      mkState (mkShape ds₁ ds₂) dφ := rfl

end ChainRuleAndDynamicsDefs

end Papers.arxiv_2204_07766

end
