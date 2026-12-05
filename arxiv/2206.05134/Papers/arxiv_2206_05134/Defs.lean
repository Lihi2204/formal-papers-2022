module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Costa, Garud N. Iyengar,
   "Distributionally Robust End-to-End Portfolio Construction", arXiv:2206.05134 (v1),
   https://arxiv.org/abs/2206.05134. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Stochastic.PhiDivergenceDRO.Reformulations
public import Mathlib.Data.Matrix.Basic

/-!
# Shared Definitions for `arxiv-2206.05134`

Core definitions for Giorgio Costa and Garud N. Iyengar, *Distributionally Robust End-to-End
Portfolio Construction* (`arXiv:2206.05134v1`):

- Admissible portfolio simplex `Papers.«arxiv-2206.05134».portfolioSimplex` (`\mathcal{Z}`) and
  probability simplex `Papers.«arxiv-2206.05134».probSimplex` (`\mathcal{Q}`), aligned with
  `ProbabilityTheory.IsProbDist`.
- Uniform nominal distribution `Papers.«arxiv-2206.05134».uniformDist`.
- Weighted deviation objective `Papers.«arxiv-2206.05134».weightedDeviationObj`
  (`h_{\bm{\epsilon}}(c, \bm{z}, \bm{p})`, eq. (A.1)) and deviation risk measure
  `Papers.«arxiv-2206.05134».deviationRisk` (`f_{\bm{\epsilon}}(\bm{z}, \bm{p})`, eq. (1)) in
  both extended-real (`EReal`) and real-valued (`ℝ`) forms.
- Expected error vector `Papers.«arxiv-2206.05134».errorMean` (`\bm{\mu}_{\bm{\epsilon}}(\bm{p})`,
  eq. (B.1)) and error covariance matrix `Papers.«arxiv-2206.05134».errorCovariance`
  (`\bm{\Sigma}_{\bm{\epsilon}}(\bm{p})`, eq. (B.2)).
- Ambiguity ball `Papers.«arxiv-2206.05134».ambiguitySet` (`\mathcal{P}(\delta)`), nominal and
  minimax DR decision-layer objectives (`nominalObj`, `drMinimaxObj`), and dualized DR objective
  `drDualObj` (`f_{\bm{\epsilon}}^\delta(\bm{z}, c, \lambda, \xi)`, eq. (5) / (C.1)).
- Prediction layer (`linearPrediction`, `predictionErrors`), task losses (`mseLoss`,
  `sharpeRatioLoss`, `combinedTaskLoss`), and Algorithm 1 training step (`epochTaskLoss`,
  `SystemParams`, `gradDescentUpdate`).
-/

@[expose] public section

noncomputable section

open Finset Matrix ProbabilityTheory Set Optimization

namespace Papers.arxiv_2206_05134

/-! ### Simplices and uniform nominal distribution -/

/-- Admissible long-only portfolio simplex `\mathcal{Z} = {z ∈ ℝ^n : z ≥ 0, 1ᵀ z = 1}`
(Section 2.2, `MyBib.tex:513-515`), using canonical `ProbabilityTheory.IsProbDist`. -/
abbrev portfolioSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {z | ProbabilityTheory.IsProbDist z}

/-- Probability mass function simplex `\mathcal{Q} = {p ∈ ℝ^T : p ≥ 0, 1ᵀ p = 1}`
(Proposition 2.1, `MyBib.tex:547-550`), using canonical `ProbabilityTheory.IsProbDist`. -/
abbrev probSimplex (τ : Type*) [Fintype τ] : Set (τ → ℝ) :=
  {p | ProbabilityTheory.IsProbDist p}

/-- Uniform nominal distribution `q_j = 1 / T` on a finite scenario index set `τ`
(Section 2.2.1, `MyBib.tex:620-621`). -/
def uniformDist (τ : Type*) [Fintype τ] : τ → ℝ :=
  fun _ ↦ ((Fintype.card τ : ℝ)⁻¹)

/-- Definitional unfolding of `uniformDist`. -/
theorem uniformDist_def (τ : Type*) [Fintype τ] :
    uniformDist τ = fun _ ↦ ((Fintype.card τ : ℝ)⁻¹) :=
  rfl

/-- Evaluation of `uniformDist`. -/
@[simp, grind =]
theorem uniformDist_apply (τ : Type*) [Fintype τ] (j : τ) :
    uniformDist τ j = ((Fintype.card τ : ℝ)⁻¹) :=
  rfl

/-! ### Deviation risk measure (Proposition 2.1, Appendix A) -/

/-- Weighted deviation objective `h_ε(c, z, p) = ∑ j, p j * R (ε j ⬝ᵥ z - c)` in `EReal`
for an extended-real loss `R : ℝ →
  EReal` (Appendix A, eq. `\eqref{eq:h_ep}`, `MyBib.tex:1660-1663`). -/
def weightedDeviationObjEReal {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → EReal) (ε : τ → ι → ℝ) (c : ℝ) (z : ι → ℝ) (p : τ → ℝ) : EReal :=
  ∑ j, (p j : EReal) * R (dotProduct (ε j) z - c)

/-- Definitional unfolding of `weightedDeviationObjEReal`. -/
theorem weightedDeviationObjEReal_def {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → EReal) (ε : τ → ι → ℝ) (c : ℝ) (z : ι → ℝ) (p : τ → ℝ) :
    weightedDeviationObjEReal R ε c z p = ∑ j, (p j : EReal) * R (dotProduct (ε j) z - c) :=
  rfl

/-- Evaluation formula for `weightedDeviationObjEReal`. -/
@[simp, grind =]
theorem weightedDeviationObjEReal_apply {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → EReal) (ε : τ → ι → ℝ) (c : ℝ) (z : ι → ℝ) (p : τ → ℝ) :
    weightedDeviationObjEReal R ε c z p = ∑ j, (p j : EReal) * R (dotProduct (ε j) z - c) :=
  rfl

/-- Extended-real deviation risk measure `f_ε(z, p) = ⨅ c : ℝ, h_ε(c, z, p)` in `EReal`
(Proposition 2.1, eq. `\eqref{eq:dev_risk}`, `MyBib.tex:558-562`). -/
def deviationRiskEReal {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → EReal) (ε : τ → ι → ℝ) (z : ι → ℝ) (p : τ → ℝ) : EReal :=
  ⨅ c : ℝ, weightedDeviationObjEReal R ε c z p

/-- Definitional unfolding of `deviationRiskEReal`. -/
theorem deviationRiskEReal_def {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → EReal) (ε : τ → ι → ℝ) (z : ι → ℝ) (p : τ → ℝ) :
    deviationRiskEReal R ε z p = ⨅ c : ℝ, weightedDeviationObjEReal R ε c z p :=
  rfl

/-- Real-valued weighted deviation objective `h_ε(c, z, p) = ∑ j, p j * R (ε j ⬝ᵥ z - c)` for
finite-valued `R : ℝ → ℝ` (Appendix A, eq. `\eqref{eq:h_ep}`, `MyBib.tex:1660-1663`). -/
def weightedDeviationObj {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (c : ℝ) (z : ι → ℝ) (p : τ → ℝ) : ℝ :=
  ∑ j, p j * R (dotProduct (ε j) z - c)

/-- Definitional unfolding of `weightedDeviationObj`. -/
theorem weightedDeviationObj_def {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (c : ℝ) (z : ι → ℝ) (p : τ → ℝ) :
    weightedDeviationObj R ε c z p = ∑ j, p j * R (dotProduct (ε j) z - c) :=
  rfl

/-- Evaluation formula for `weightedDeviationObj`. -/
@[simp, grind =]
theorem weightedDeviationObj_apply {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (c : ℝ) (z : ι → ℝ) (p : τ → ℝ) :
    weightedDeviationObj R ε c z p = ∑ j, p j * R (dotProduct (ε j) z - c) :=
  rfl

/-- Real-valued deviation risk measure `f_ε(z, p) = ⨅ c : ℝ, ∑ j, p j * R (ε j ⬝ᵥ z - c)`
for finite-valued `R : ℝ → ℝ` (Proposition 2.1, eq. `\eqref{eq:dev_risk}`, `MyBib.tex:558-562`). -/
def deviationRisk {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (z : ι → ℝ) (p : τ → ℝ) : ℝ :=
  ⨅ c : ℝ, weightedDeviationObj R ε c z p

/-- Definitional unfolding of `deviationRisk`. -/
theorem deviationRisk_def {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (z : ι → ℝ) (p : τ → ℝ) :
    deviationRisk R ε z p = ⨅ c : ℝ, weightedDeviationObj R ε c z p :=
  rfl

/-! ### Error mean and covariance (Appendix B) -/

/-- Weighted expected prediction error `μ_ε(p) = ∑ j, p j • ε j`
(Appendix B, eq. `\eqref{eq:mu}`, `MyBib.tex:1734-1735`). -/
def errorMean {τ ι : Type*} [Fintype τ] (ε : τ → ι → ℝ) (p : τ → ℝ) : ι → ℝ :=
  fun i ↦ ∑ j, p j * ε j i

/-- Definitional unfolding of `errorMean`. -/
theorem errorMean_def {τ ι : Type*} [Fintype τ] (ε : τ → ι → ℝ) (p : τ → ℝ) :
    errorMean ε p = fun i ↦ ∑ j, p j * ε j i :=
  rfl

/-- Coordinatewise evaluation of `errorMean`. -/
@[simp, grind =]
theorem errorMean_apply {τ ι : Type*} [Fintype τ] (ε : τ → ι → ℝ) (p : τ → ℝ) (i : ι) :
    errorMean ε p i = ∑ j, p j * ε j i :=
  rfl

/-- Weighted prediction error covariance matrix
`Σ_ε(p) = ∑ j, p j • (ε j - μ_ε(p)) (ε j - μ_ε(p))ᵀ`
(Appendix B, eq. `\eqref{eq:Sigma}`, `MyBib.tex:1736-1739`). -/
def errorCovariance {τ ι : Type*} [Fintype τ] (ε : τ → ι → ℝ) (p : τ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i k ↦ ∑ j, p j * ((ε j i - errorMean ε p i) * (ε j k - errorMean ε p k))

/-- Definitional unfolding of `errorCovariance`. -/
theorem errorCovariance_def {τ ι : Type*} [Fintype τ] (ε : τ → ι → ℝ) (p : τ → ℝ) :
    errorCovariance ε p =
      Matrix.of fun i k ↦ ∑ j, p j * ((ε j i - errorMean ε p i) * (ε j k - errorMean ε p k)) :=
  rfl

/-- Entrywise evaluation of `errorCovariance`. -/
@[simp, grind =]
theorem errorCovariance_apply {τ ι : Type*} [Fintype τ] (ε : τ → ι → ℝ) (p : τ → ℝ) (i k : ι) :
    errorCovariance ε p i k =
      ∑ j, p j * ((ε j i - errorMean ε p i) * (ε j k - errorMean ε p k)) :=
  rfl

/-! ### Nominal and DR decision layers (Section 2.2.1–2.2.2, Appendix C) -/

/-- Ambiguity ball `\mathcal{P}(δ)` centered at the uniform distribution `uniformDist τ`
(Section 2.2.2, `MyBib.tex:671-675`), delegating directly to `Optimization.phiDivAmbiguityBall`. -/
abbrev ambiguitySet {τ : Type*} [Fintype τ] (φ : ℝ → EReal) (δ : ℝ) : Set (τ → ℝ) :=
  Optimization.phiDivAmbiguityBall φ (uniformDist τ) δ

/-- Nominal decision-layer objective `f_ε(z, q) - γ · ŷᵀ z`
(Section 2.2.1, eq. `\eqref{eq:nom_opt}`, `MyBib.tex:624-629`). -/
def nominalObj {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (γ : ℝ) (yhat : ι → ℝ) (z : ι → ℝ) : ℝ :=
  deviationRisk R ε z (uniformDist τ) - γ * dotProduct yhat z

/-- Definitional unfolding of `nominalObj`. -/
theorem nominalObj_def {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (γ : ℝ) (yhat : ι → ℝ) (z : ι → ℝ) :
    nominalObj R ε γ yhat z = deviationRisk R ε z (uniformDist τ) - γ * dotProduct yhat z :=
  rfl

/-- Evaluation formula for `nominalObj`. -/
@[simp, grind =]
theorem nominalObj_apply {τ ι : Type*} [Fintype τ] [Fintype ι]
    (R : ℝ → ℝ) (ε : τ → ι → ℝ) (γ : ℝ) (yhat : ι → ℝ) (z : ι → ℝ) :
    nominalObj R ε γ yhat z = deviationRisk R ε z (uniformDist τ) - γ * dotProduct yhat z :=
  rfl

/-- Distributionally robust worst-case deviation risk `sup_{p ∈ P(δ)} f_ε(z, p)` in `EReal`
(Section 2.2.2, eq. `\eqref{eq:dr_minimax}`, `MyBib.tex:683-686`). -/
def drWorstCaseRisk {τ ι : Type*} [Fintype τ] [Fintype ι]
    (φ : ℝ → EReal) (R : ℝ → ℝ) (ε : τ → ι → ℝ) (δ : ℝ) (z : ι → ℝ) : EReal :=
  ⨆ p ∈ ambiguitySet φ δ, (deviationRisk R ε z p : EReal)

/-- Definitional unfolding of `drWorstCaseRisk`. -/
theorem drWorstCaseRisk_def {τ ι : Type*} [Fintype τ] [Fintype ι]
    (φ : ℝ → EReal) (R : ℝ → ℝ) (ε : τ → ι → ℝ) (δ : ℝ) (z : ι → ℝ) :
    drWorstCaseRisk φ R ε δ z = ⨆ p ∈ ambiguitySet φ δ, (deviationRisk R ε z p : EReal) :=
  rfl

/-- Dualized distributionally robust risk objective `f_ε^δ(z, c, λ, ξ)` in `EReal`
(Section 2.2.2, eq. `\eqref{eq:dr_obj}`, `MyBib.tex:707-713`; Appendix C, eq. `\eqref{eq:dual}`,
`MyBib.tex:1873-1887`), defined via `Optimization.phiDivDualObj`. -/
def drDualRisk {τ ι : Type*} [Fintype τ] [Fintype ι]
    (φ : ℝ → EReal) (R : ℝ → ℝ) (ε : τ → ι → ℝ) (δ : ℝ)
    (z : ι → ℝ) (c lam xi : ℝ) : EReal :=
  Optimization.phiDivDualObj φ (uniformDist τ) δ (fun j ↦ R (dotProduct (ε j) z - c)) lam xi

/-- Definitional unfolding of `drDualRisk`. -/
theorem drDualRisk_def {τ ι : Type*} [Fintype τ] [Fintype ι]
    (φ : ℝ → EReal) (R : ℝ → ℝ) (ε : τ → ι → ℝ) (δ : ℝ)
    (z : ι → ℝ) (c lam xi : ℝ) :
    drDualRisk φ R ε δ z c lam xi =
      Optimization.phiDivDualObj φ (uniformDist τ) δ
        (fun j ↦ R (dotProduct (ε j) z - c)) lam xi :=
  rfl

/-- Evaluation formula for `drDualRisk`. -/
@[simp, grind =]
theorem drDualRisk_apply {τ ι : Type*} [Fintype τ] [Fintype ι]
    (φ : ℝ → EReal) (R : ℝ → ℝ) (ε : τ → ι → ℝ) (δ : ℝ)
    (z : ι → ℝ) (c lam xi : ℝ) :
    drDualRisk φ R ε δ z c lam xi =
      ((xi + δ * lam : ℝ) : EReal) +
        ∑ j, ((uniformDist τ j : ℝ) : EReal) *
          Optimization.posPerspConjugate φ lam (R (dotProduct (ε j) z - c) - xi) :=
  rfl

/-- Distributionally robust minimax objective `sup_{p ∈ P(δ)} f_ε(z, p) - γ · ŷᵀ z` in `EReal`
(Section 2.2.2, eq. `\eqref{eq:dr_minimax}`, `MyBib.tex:683-686`). -/
def drMinimaxObj {τ ι : Type*} [Fintype τ] [Fintype ι]
    (φ : ℝ → EReal) (R : ℝ → ℝ) (ε : τ → ι → ℝ) (δ γ : ℝ) (yhat z : ι → ℝ) : EReal :=
  drWorstCaseRisk φ R ε δ z - ((γ * dotProduct yhat z : ℝ) : EReal)

/-- Definitional unfolding of `drMinimaxObj`. -/
theorem drMinimaxObj_def {τ ι : Type*} [Fintype τ] [Fintype ι]
    (φ : ℝ → EReal) (R : ℝ → ℝ) (ε : τ → ι → ℝ) (δ γ : ℝ) (yhat z : ι → ℝ) :
    drMinimaxObj φ R ε δ γ yhat z =
      drWorstCaseRisk φ R ε δ z - ((γ * dotProduct yhat z : ℝ) : EReal) :=
  rfl

/-- Dualized DR decision-layer objective `f_ε^δ(z, c, λ, ξ) - γ · ŷᵀ z` in `EReal`
(Section 2.2.2, eq. `\eqref{eq:dr_opt}`, `MyBib.tex:698-703`). -/
def drDualObj {τ ι : Type*} [Fintype τ] [Fintype ι]
    (φ : ℝ → EReal) (R : ℝ → ℝ) (ε : τ → ι → ℝ) (δ γ : ℝ) (yhat z : ι → ℝ)
    (c lam xi : ℝ) : EReal :=
  drDualRisk φ R ε δ z c lam xi - ((γ * dotProduct yhat z : ℝ) : EReal)

/-- Definitional unfolding of `drDualObj`. -/
theorem drDualObj_def {τ ι : Type*} [Fintype τ] [Fintype ι]
    (φ : ℝ → EReal) (R : ℝ → ℝ) (ε : τ → ι → ℝ) (δ γ : ℝ) (yhat z : ι → ℝ)
    (c lam xi : ℝ) :
    drDualObj φ R ε δ γ yhat z c lam xi =
      drDualRisk φ R ε δ z c lam xi - ((γ * dotProduct yhat z : ℝ) : EReal) :=
  rfl

end Papers.arxiv_2206_05134

end
