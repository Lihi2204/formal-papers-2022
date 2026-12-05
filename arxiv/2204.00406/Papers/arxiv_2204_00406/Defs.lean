module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Milzarek, Fabian Schaipp, Michael
   Ulbrich, "A Semismooth Newton Stochastic Proximal Point Algorithm with Variance Reduction",
   arXiv:2204.00406, https://arxiv.org/abs/2204.00406, DOI: https://doi.org/10.1137/22m1488181.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.OrderSemismooth
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2204_00406.NaturalResidualAndConjugate

import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
import Mathlib.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong

/-!
# Problem Setup, Standing Assumptions, Admissible Sampling, and SNSPP Algorithm

This module defines the shared composite optimization setup, assumptions, conjugate positivity
consequences, admissible batch sampling, Lipschitz/weak-convexity constants, and the `SNSPP`
algorithm (`Alg. 3.1`) for `arXiv:2204.00406` (`v1`):

* `prob:deterministic` (`spp_article.tex:62-68`): `CompositeProblem`, `fFull`, `gradFFull`,
  `hatFI`, `psiObj`, `psiObjReal`.
* `asum:main`, `asum:semismooth_tilde`, `asum:conjugate` (`spp_article.tex:195-227`):
  `MainAssumptions`, `ConjugateAssumptions`, `OrderConjugateAssumptions`, and the conjugate
  strong convexity & uniform second-order positive definiteness bound `eqn:unif_pos_def`
  (`spp_article.tex:212-218`).
* `def:admissible_sampling` (`spp_article.tex:310-321`): `IsAdmissibleSampling`, `sampledF`,
  `sampledGradF`, `sampledM`, `batchForwardCLM`, `batchAdjointCLM`, and unbiasedness of
  `sampledF` / `sampledGradF`.
* `eqn:definition_of_constants` (`spp_article.tex:539-546`): `aBar`, `lBar`, `mBar`, `fullM`,
  Lipschitz smoothness of `fFull` and `sampledF`, and operator-norm bounds.
* `alg:snspp` (`spp_article.tex:325-352`): `SNSPPOption`, `SNSPPParams`, `vrShift`, `hatVShift`,
  `snsppUpdate`, `snsppOuterOptionI`, `snsppOuterOptionII`.

## Main declarations

* `Papers.arxiv_2204_00406.CompositeProblem`
* `Papers.arxiv_2204_00406.MainAssumptions`,
  `Papers.arxiv_2204_00406.ConjugateAssumptions`,
  `Papers.arxiv_2204_00406.OrderConjugateAssumptions`
* `Papers.arxiv_2204_00406.unifPosDef_of_main`
* `Papers.arxiv_2204_00406.IsAdmissibleSampling`,
  `Papers.arxiv_2204_00406.admissible_sampledF_expectation`,
  `Papers.arxiv_2204_00406.admissible_sampledGradF_expectation`
* `Papers.arxiv_2204_00406.aBar`, `Papers.arxiv_2204_00406.lBar`,
  `Papers.arxiv_2204_00406.mBar`, `Papers.arxiv_2204_00406.fullM`
* `Papers.arxiv_2204_00406.SNSPPParams`, `Papers.arxiv_2204_00406.snsppUpdate`

## Source correspondence

Read against `spp_article.tex` (`arXiv:2204.00406`v1):

*  (lines 62--68): `CompositeProblem`, `fFull`, `gradFFull`, `hatFI`,
  `psiObj`, `psiObjReal`.
* , ,
  (lines 195--227): `MainAssumptions`, `ConjugateAssumptions`, `OrderConjugateAssumptions`,
  `effDomConj`, `intDomConj`, `muStar`, `hatFI_fenchelConjugate_stronglyConvex`,
  `unifPosDef_of_main`.
*  (lines 310--321): `IsAdmissibleSampling`, `sampledF`,
  `sampledGradF`, `sampledM`, `batchForwardCLM`, `batchAdjointCLM`,
  `admissible_sampledF_expectation`, `admissible_sampledGradF_expectation`.
*  (lines 539--546): `aBar`, `lBar`, `mBar`, `fullM`,
  `hasLipschitzGrad_fFull`, `hasLipschitzGrad_sampledF`, `sampledM_posSemidef_and_norm_le`.
*  (lines 325--352): `SNSPPOption`, `SNSPPParams`, `vrShift`, `hatVShift`,
  `snsppUpdate`, `snsppOuterOptionI`, `snsppOuterOptionII`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator InnerProductSpace
  RealInnerProductSpace Gradient

namespace Papers.arxiv_2204_00406

/-! ### Composite Finite-Sum Problem (`prob:deterministic`) -/

/-- The finite-sum composite optimization problem (`prob:deterministic`, `spp_article.tex:62-68`):
`min_{x ∈ ℝ^n} (1/N) ∑_{i=1}^N f_i(A_i x) + φ(x)`, with `0 < N`, `A_i ∈ ℝ^{m_i × n}`, `C¹` losses
`f_i : ℝ^{m_i} → ℝ` with gradients `gradF i`, and proper closed convex `φ : ℝ^n → (-∞, ∞]`. -/
structure CompositeProblem (N n : ℕ) (m : Fin N → ℕ) where
  /-- Positive number of component losses. -/
  N_pos : 0 < N
  /-- Data matrices `A_i : ℝ^{m_i × n}`. -/
  A : ∀ i : Fin N, Matrix (Fin (m i)) (Fin n) ℝ
  /-- Component loss functions `f_i : ℝ^{m_i} → ℝ`. -/
  f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (m i)) → ℝ
  /-- Exact Fréchet gradients `∇ f_i : ℝ^{m_i} → ℝ^{m_i}`. -/
  gradF : ∀ i : Fin N, EuclideanSpace ℝ (Fin (m i)) → EuclideanSpace ℝ (Fin (m i))
  /-- Differentiability of `f_i` with Fréchet derivative matching `gradF i`. -/
  f_hasFDerivAt : ∀ (i : Fin N) (z : EuclideanSpace ℝ (Fin (m i))),
    HasFDerivAt (f i) (innerSL ℝ (gradF i z)) z
  /-- Continuity of `∇ f_i` (`f_i ∈ C¹`). -/
  gradF_continuous : ∀ i : Fin N, Continuous (gradF i)
  /-- Regularizer `φ : ℝ^n → (-∞, ∞]`. -/
  phi : EuclideanSpace ℝ (Fin n) → EReal
  /-- Properness of `φ`. -/
  phi_proper : TauCeti.IsProper phi
  /-- Convexity of the epigraph of `φ`. -/
  phi_convex : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | phi p.1 ≤ p.2}
  /-- Lower semicontinuity of `φ`. -/
  phi_lsc : LowerSemicontinuous phi

/-- Finite-sum smooth part `f(x) = (1/N) ∑_i f_i(A_i x)` (`prob:deterministic`). -/
def fFull {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, P.f i ((P.A i).toEuclideanLin x)

/-- Unfolded definition of `fFull`. -/
theorem fFull_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    fFull P x = (N : ℝ)⁻¹ * ∑ i : Fin N, P.f i ((P.A i).toEuclideanLin x) := by rfl

@[simp, grind =]
theorem fFull_apply {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    fFull P x = (N : ℝ)⁻¹ * ∑ i : Fin N, P.f i ((P.A i).toEuclideanLin x) := by rfl

/-- Gradient `∇ f(x) = (1/N) ∑_i A_i^⊤ ∇ f_i(A_i x)` of `fFull`. -/
def gradFFull {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((N : ℝ)⁻¹ : ℝ) • ∑ i : Fin N, (P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin x))

/-- Unfolded definition of `gradFFull`. -/
theorem gradFFull_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradFFull P x =
      ((N : ℝ)⁻¹ : ℝ) •
        ∑ i : Fin N, (P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin x)) := by
  rfl

@[simp, grind =]
theorem gradFFull_apply {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradFFull P x =
      ((N : ℝ)⁻¹ : ℝ) •
        ∑ i : Fin N, (P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin x)) := by
  rfl

/-- Exact Fréchet differentiability of `x ↦ f_i(A_i x)` with gradient `A_i^⊤ ∇ f_i(A_i x)`. -/
theorem hasFDerivAt_comp_lin {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ P.f i ((P.A i).toEuclideanLin y))
      (innerSL ℝ ((P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin x)))) x := by
  have hlin := (P.A i).toEuclideanLin.toContinuousLinearMap.hasFDerivAt (x := x)
  have hcomp := (P.f_hasFDerivAt i ((P.A i).toEuclideanLin x)).comp x hlin
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    innerSL_apply_apply]
  exact Matrix.inner_toEuclideanLin_eq_inner_transpose (P.A i) _ v

/-- `gradFFull P x` is the exact Fréchet gradient of `fFull P` at `x`. -/
theorem hasFDerivAt_fFull {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fFull P) (innerSL ℝ (gradFFull P x)) x := by
  have hsum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin N, P.f i ((P.A i).toEuclideanLin y))
      (∑ i : Fin N, innerSL ℝ ((P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin x)))) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_comp_lin P i x
  have hmul := hsum.const_mul (N : ℝ)⁻¹
  refine hmul.congr_fderiv ?_
  ext v
  simp only [gradFFull_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
  rw [sum_inner]

/-- Composite objective `ψ(x) = f(x) + φ(x)` valued in `EReal` (`prob:deterministic`). -/
def psiObj {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (fFull P x : EReal) + P.phi x

/-- Unfolded definition of `psiObj`. -/
theorem psiObj_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    psiObj P x = (fFull P x : EReal) + P.phi x := by rfl

@[simp, grind =]
theorem psiObj_apply {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    psiObj P x = (fFull P x : EReal) + P.phi x := by rfl

/-- Real-valued composite objective `ψ(x) = f(x) + (φ x).toReal` (`TauCeti.compositeObj`). -/
def psiObjReal {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.compositeObj (fFull P) P.phi x

/-- Unfolded definition of `psiObjReal`. -/
theorem psiObjReal_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    psiObjReal P x = TauCeti.compositeObj (fFull P) P.phi x := by rfl

@[simp, grind =]
theorem psiObjReal_apply {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    psiObjReal P x = fFull P x + (P.phi x).toReal := by
  rw [psiObjReal_def, TauCeti.compositeObj_def]

/-- `psiObj P` is proper. -/
theorem psiObj_proper {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) :
    TauCeti.IsProper (psiObj P) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [psiObj_apply]
    exact TauCeti.erealCompositeObj_ne_bot P.phi_proper.ne_bot x
  · obtain ⟨x₀, hx₀⟩ := P.phi_proper.exists_ne_top
    exact ⟨x₀, by rw [psiObj_apply]; exact EReal.add_ne_top (EReal.coe_ne_top _) hx₀⟩

/-- Quadratic-shifted component function `f̂_i(z) = f_i(z) + (γ_i / 2) * ‖z‖^2`
(`spp_article.tex:203`). -/
def hatFI {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (i : Fin N) (z : EuclideanSpace ℝ (Fin (m i))) : ℝ :=
  P.f i z + (γ i / 2) * ‖z‖ ^ 2

/-- Unfolded definition of `hatFI`. -/
theorem hatFI_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (i : Fin N) (z : EuclideanSpace ℝ (Fin (m i))) :
    hatFI P γ i z = P.f i z + (γ i / 2) * ‖z‖ ^ 2 := by rfl

@[simp, grind =]
theorem hatFI_apply {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (i : Fin N) (z : EuclideanSpace ℝ (Fin (m i))) :
    hatFI P γ i z = P.f i z + (γ i / 2) * ‖z‖ ^ 2 := by rfl

/-! ### Standing Assumptions (`asum:main`, `asum:semismooth_tilde`, `asum:conjugate`) -/

/-- Effective domain `dom(f̂_i*)` (`{z | f̂_i*(z) ≠ ⊤}`). -/
def effDomConj {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (i : Fin N) : Set (EuclideanSpace ℝ (Fin (m i))) :=
  {z | TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
    (fun w ↦ (hatFI P γ i w : EReal)) z ≠ ⊤}

/-- Unfolded definition of `effDomConj`. -/
theorem effDomConj_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (i : Fin N) :
    effDomConj P γ i =
      {z | TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
        (fun w ↦ (hatFI P γ i w : EReal)) z ≠ ⊤} := by rfl

@[simp, grind =]
theorem mem_effDomConj_iff {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (i : Fin N) (z : EuclideanSpace ℝ (Fin (m i))) :
    z ∈ effDomConj P γ i ↔
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
        (fun w ↦ (hatFI P γ i w : EReal)) z ≠ ⊤ := Iff.rfl

/-- Interior domain `𝒟_i = int(dom(f̂_i*))` (`spp_article.tex:207`). -/
def intDomConj {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (i : Fin N) : Set (EuclideanSpace ℝ (Fin (m i))) :=
  interior (effDomConj P γ i)

/-- Unfolded definition of `intDomConj`. -/
theorem intDomConj_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (i : Fin N) :
    intDomConj P γ i = interior (effDomConj P γ i) := by rfl

@[simp, grind =]
theorem mem_intDomConj_iff {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (i : Fin N) (z : EuclideanSpace ℝ (Fin (m i))) :
    z ∈ intDomConj P γ i ↔ z ∈ interior (effDomConj P γ i) := Iff.rfl

/-- Standing Assumption 3.1 (`asum:main`, `spp_article.tex:195-201`, `213`):
(A1) each `f_i` is `L_i`-smooth (`L_i ≥ 0`), `γ_i`-weakly convex (`0 ≤ γ_i`), with
`0 < L_i + γ_i` (`eqn:unif_pos_def`, ensuring `0 < μ_*`);
(A2) `ψ` is bounded below by `ψ*`;
(A3) `x ↦ prox_{α φ}(x)` is semismooth wrt its Clarke Jacobian for all `α > 0` and all `x`. -/
structure MainAssumptions {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) where
  /-- Component smoothness constants `L_i`. -/
  L : Fin N → ℝ≥0
  /-- Component weak-convexity constants `γ_i`. -/
  gamma : Fin N → ℝ
  /-- Positivity of `L_i + γ_i` (ensuring `0 < μ_*` in `eqn:unif_pos_def`). -/
  L_add_gamma_pos : ∀ i : Fin N, 0 < (L i : ℝ) + gamma i
  /-- Nonnegativity of weak-convexity moduli `γ_i`. -/
  gamma_nonneg : ∀ i : Fin N, 0 ≤ gamma i
  /-- (A1a) Each `f_i` is `L_i`-Lipschitz smooth. -/
  f_smooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad (L i : ℝ) (P.f i) (P.gradF i)
  /-- (A1b) Each `f_i` is `γ_i`-weakly convex. -/
  f_weakConvex : ∀ i : Fin N, NonsmoothOptimization.IsWeaklyConvex (gamma i) (P.f i)
  /-- Lower bound `ψ*` on `ψ`. -/
  psiStar : ℝ
  /-- (A2) Lower boundedness `ψ* ≤ ψ(x)` on `dom(φ)`. -/
  psi_lower : ∀ x : EuclideanSpace ℝ (Fin n), P.phi x ≠ ⊤ → psiStar ≤ psiObjReal P x
  /-- (A3) Semismoothness of `prox_{α φ}` everywhere for all `α > 0`. -/
  prox_semismooth : ∀ (α : ℝ≥0), 0 < α → ∀ x : EuclideanSpace ℝ (Fin n),
    Optimization.IsSemismoothWrtAt (TauCeti.proximalMap P.phi α)
      (VariationalAnalysis.clarkeJacobian (TauCeti.proximalMap P.phi α)) x

/-- Standing Assumptions 3.2 (`asum:semismooth_tilde`, `spp_article.tex:205-210`):
(A4) each `f̂_i*` is essentially differentiable (in the Rockafellar sense) with non-empty interior
domain `𝒟_i` and locally Lipschitz gradient `∇ f̂_i*` on `𝒟_i`;
(A5) `∇ f̂_i*` is semismooth on `𝒟_i` wrt its Clarke Jacobian. -/
structure ConjugateAssumptions {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) where
  /-- (A4a) Essential differentiability (smoothness) of `f̂_i*`. -/
  conj_essSmooth : ∀ i : Fin N,
    VariationalAnalysis.IsRockafellarEssentiallySmooth
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
        (fun w ↦ (hatFI P MA.gamma i w : EReal)))
  /-- (A4b) Non-emptiness of `𝒟_i = int(dom(f̂_i*))`. -/
  intDom_nonempty : ∀ i : Fin N, (intDomConj P MA.gamma i).Nonempty
  /-- (A4c) Local Lipschitzness of `∇ f̂_i*` on `𝒟_i`. -/
  gradConj_locLip : ∀ i : Fin N, LocallyLipschitzOn (intDomConj P MA.gamma i)
    (gradient fun z ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
      (fun w ↦ (hatFI P MA.gamma i w : EReal)) z).toReal)
  /-- (A5) Semismoothness of `∇ f̂_i*` on `𝒟_i`. -/
  gradConj_semismooth : ∀ i : Fin N, ∀ z ∈ intDomConj P MA.gamma i,
    Optimization.IsSemismoothWrtAt
      (gradient fun y ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
        (fun w ↦ (hatFI P MA.gamma i w : EReal)) y).toReal)
      (VariationalAnalysis.clarkeJacobian
        (gradient fun y ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
          (fun w ↦ (hatFI P MA.gamma i w : EReal)) y).toReal)) z

/-- Stronger Assumption 3.3 (`asum:conjugate`, `spp_article.tex:221-227`):
(Ã3) `prox_{α φ}` is `ν`-order semismooth everywhere for `0 < ν ≤ 1`;
(Ã5) `∇ f̂_i*` is `ν`-order semismooth on `𝒟_i` for `0 < ν ≤ 1`. -/
structure OrderConjugateAssumptions {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) extends ConjugateAssumptions P MA where
  /-- Semismoothness order `ν ∈ (0, 1]`. -/
  nu : ℝ
  /-- `0 < ν`. -/
  nu_pos : 0 < nu
  /-- `ν ≤ 1`. -/
  nu_le_one : nu ≤ 1
  /-- (Ã3) Order-`ν` semismoothness of `prox_{α φ}` for all `α > 0`. -/
  prox_orderSemismooth : ∀ (α : ℝ≥0), 0 < α → ∀ x : EuclideanSpace ℝ (Fin n),
    Optimization.IsOrderSemismoothWrtAt nu (TauCeti.proximalMap P.phi α)
      (VariationalAnalysis.clarkeJacobian (TauCeti.proximalMap P.phi α)) x
  /-- (Ã5) Order-`ν` semismoothness of `∇ f̂_i*` on `𝒟_i`. -/
  gradConj_orderSemismooth : ∀ i : Fin N, ∀ z ∈ intDomConj P MA.gamma i,
    Optimization.IsOrderSemismoothWrtAt nu
      (gradient fun y ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
        (fun w ↦ (hatFI P MA.gamma i w : EReal)) y).toReal)
      (VariationalAnalysis.clarkeJacobian
        (gradient fun y ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
          (fun w ↦ (hatFI P MA.gamma i w : EReal)) y).toReal)) z

/-! ### Conjugate Strong Convexity and Uniform Positive Definiteness (`eqn:unif_pos_def`) -/

/-- `hatFI P MA.gamma i` has `(L i + gamma i)`-Lipschitz gradient `z ↦ gradF i z + gamma i • z`. -/
theorem hasLipschitzGrad_hatFI {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (i : Fin N) :
    TauCeti.HasLipschitzGrad ((MA.L i : ℝ) + MA.gamma i)
      (hatFI P MA.gamma i) (fun z ↦ P.gradF i z + MA.gamma i • z) := by
  have hγ : 0 ≤ MA.gamma i := MA.gamma_nonneg i
  have hL : 0 ≤ (MA.L i : ℝ) := (MA.L i).coe_nonneg
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨add_nonneg hL hγ, fun z ↦ ?_, fun x y ↦ ?_⟩
  · have hf := (MA.f_smooth i).hasFDerivAt z
    have hq := (TauCeti.hasGradientAt_mul_norm_sq_add (MA.gamma i) 0 z).hasFDerivAt
    have hsum := hf.add hq
    refine (hsum.congr_of_eventuallyEq (.of_forall fun w ↦ ?_)).congr_fderiv ?_
    · simp only [Pi.add_apply, hatFI_apply, add_zero]
    · ext v
      simp only [add_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
        inner_add_left]
  · calc ‖(P.gradF i x + MA.gamma i • x) - (P.gradF i y + MA.gamma i • y)‖
        = ‖(P.gradF i x - P.gradF i y) + MA.gamma i • (x - y)‖ := by congr 1; module
      _ ≤ ‖P.gradF i x - P.gradF i y‖ + ‖MA.gamma i • (x - y)‖ := norm_add_le _ _
      _ ≤ (MA.L i : ℝ) * ‖x - y‖ + MA.gamma i * ‖x - y‖ := by
          gcongr
          · exact (MA.f_smooth i).lipschitz x y
          · rw [norm_smul, Real.norm_of_nonneg hγ]
      _ = ((MA.L i : ℝ) + MA.gamma i) * ‖x - y‖ := by ring

/-- `hatFI P MA.gamma i` is convex on `ℝ^{m_i}` by (A1). -/
theorem convexOn_hatFI {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (i : Fin N) :
    ConvexOn ℝ Set.univ (hatFI P MA.gamma i) := by
  have hwc := (NonsmoothOptimization.isWeaklyConvex_iff.mp (MA.f_weakConvex i))
  refine hwc.congr fun z _ ↦ ?_
  simp only [hatFI_apply]

/-- Strong convexity constant `μ_* := min_{i ∈ Fin N} 1 / (L_i + γ_i) > 0`
(`spp_article.tex:213`). -/
def muStar {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) : ℝ :=
  Finset.univ.inf' ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩
    fun i : Fin N ↦ ((MA.L i : ℝ) + MA.gamma i)⁻¹

/-- Unfolded definition of `muStar`. -/
theorem muStar_def {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) :
    muStar MA =
      Finset.univ.inf' ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩
        (fun i : Fin N ↦ ((MA.L i : ℝ) + MA.gamma i)⁻¹) := by rfl

/-- Strict positivity `0 < muStar MA`. -/
theorem muStar_pos {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) : 0 < muStar MA := by
  rw [muStar_def]
  refine (Finset.lt_inf'_iff (s := Finset.univ)
    (H := ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩)).2 fun i _ ↦ ?_
  exact inv_pos.mpr (MA.L_add_gamma_pos i)

/-- `muStar MA ≤ (L_i + γ_i)⁻¹` for every `i : Fin N`. -/
theorem muStar_le_inv {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (i : Fin N) :
    muStar MA ≤ ((MA.L i : ℝ) + MA.gamma i)⁻¹ :=
  Finset.inf'_le (f := fun j : Fin N ↦ ((MA.L j : ℝ) + MA.gamma j)⁻¹) (Finset.mem_univ i)

/-- By (A1) (`L_i + γ_i`-Lipschitz gradient + convexity of `f̂_i`), `f̂_i*` is `(L_i + γ_i)⁻¹`-
strongly convex on `dom(f̂_i*)` and hence `muStar MA`-strongly convex on `dom(f̂_i*)`
(`spp_article.tex:212`). -/
theorem hatFI_fenchelConjugate_stronglyConvex {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) (i : Fin N) :
    StrongConvexOn (effDomConj P MA.gamma i) (((MA.L i : ℝ) + MA.gamma i)⁻¹)
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
        (fun w ↦ (hatFI P MA.gamma i w : EReal)) z).toReal) ∧
    StrongConvexOn (effDomConj P MA.gamma i) (muStar MA)
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
        (fun w ↦ (hatFI P MA.gamma i w : EReal)) z).toReal) := by
  have hLpos : 0 < (MA.L i : ℝ) + MA.gamma i := MA.L_add_gamma_pos i
  have hsc := TauCeti.strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad hLpos
    (convexOn_hatFI MA i) (hasLipschitzGrad_hatFI MA i)
  rw [one_div] at hsc
  have hsc' : StrongConvexOn (effDomConj P MA.gamma i) (((MA.L i : ℝ) + MA.gamma i)⁻¹)
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
        (fun w ↦ (hatFI P MA.gamma i w : EReal)) z).toReal) := hsc
  exact ⟨hsc', hsc'.mono (muStar_le_inv MA i)⟩

/-- Uniform positive definiteness (`eqn:unif_pos_def`, `spp_article.tex:213-218`):
for every `i : Fin N`, `z ∈ 𝒟_i`, `M_i ∈ ∂ (∇ f̂_i*)(z)`, and `h : ℝ^{m_i}`,
`muStar MA * ‖h‖^2 ≤ ⟪M_i h, h⟫_ℝ`. -/
theorem unifPosDef_of_main {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) (i : Fin N)
    {z : EuclideanSpace ℝ (Fin (m i))} (hz : z ∈ intDomConj P MA.gamma i)
    {M : EuclideanSpace ℝ (Fin (m i)) →L[ℝ] EuclideanSpace ℝ (Fin (m i))}
    (hM : M ∈ VariationalAnalysis.clarkeJacobian
      (gradient fun y ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
        (fun w ↦ (hatFI P MA.gamma i w : EReal)) y).toReal) z)
    (h : EuclideanSpace ℝ (Fin (m i))) :
    muStar MA * ‖h‖ ^ 2 ≤ ⟪M h, h⟫_ℝ := by
  set g : EuclideanSpace ℝ (Fin (m i)) → ℝ := fun y ↦
    (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m i))))
      (fun w ↦ (hatFI P MA.gamma i w : EReal)) y).toReal
  have hsc : StrongConvexOn (effDomConj P MA.gamma i) (muStar MA) g :=
    (hatFI_fenchelConjugate_stronglyConvex MA i).2
  have hsc_int : StrongConvexOn (intDomConj P MA.gamma i) (muStar MA) g :=
    ⟨hsc.1.interior, fun x hx y hy a b ha hb hab ↦
      hsc.2 (interior_subset hx) (interior_subset hy) ha hb hab⟩
  have hopen : IsOpen (intDomConj P MA.gamma i) := isOpen_interior
  have hdiff_open : ∀ y ∈ intDomConj P MA.gamma i, DifferentiableAt ℝ g y :=
    fun y hy ↦ (CA.conj_essSmooth i).differentiableAt_toReal hy
  have hmon_grad (u v : EuclideanSpace ℝ (Fin (m i)))
      (hu : u ∈ intDomConj P MA.gamma i) (hv : v ∈ intDomConj P MA.gamma i) :
      muStar MA * ‖u - v‖ ^ 2 ≤ ⟪gradient g u - gradient g v, u - v⟫_ℝ := by
    have h1 := hsc_int.add_add_le_of_hasFDerivWithinAt hu hv
      (hdiff_open u hu).hasFDerivAt.hasFDerivWithinAt
    have h2 := hsc_int.add_add_le_of_hasFDerivWithinAt hv hu
      (hdiff_open v hv).hasFDerivAt.hasFDerivWithinAt
    rw [← toDual_gradient (f := g) (x := u)] at h1
    rw [← toDual_gradient (f := g) (x := v)] at h2
    rw [InnerProductSpace.toDual_apply_apply, norm_sub_rev v u] at h1
    rw [InnerProductSpace.toDual_apply_apply] at h2
    have hid : ⟪gradient g u, v - u⟫_ℝ + ⟪gradient g v, u - v⟫_ℝ =
        -⟪gradient g u - gradient g v, u - v⟫_ℝ := by
      rw [show v - u = -(u - v) by abel, inner_neg_right, inner_sub_left]; ring
    linarith
  have hcoerc_fderiv {y : EuclideanSpace ℝ (Fin (m i))} (hy : y ∈ intDomConj P MA.gamma i)
      (hd : DifferentiableAt ℝ (gradient g) y) (v : EuclideanSpace ℝ (Fin (m i))) :
      muStar MA * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient g) y v, v⟫_ℝ := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hline : HasDerivAt (fun t : ℝ ↦ gradient g (y + t • v))
          (fderiv ℝ (gradient g) y v) 0 := by
        have hid : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
        have hy0 : HasFDerivAt (gradient g) (fderiv ℝ (gradient g) y) (y + (0 : ℝ) • v) := by
          simpa only [zero_smul, add_zero] using hd.hasFDerivAt
        exact hy0.comp_hasDerivAt 0 hid
      have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (gradient g (y + t • v) - gradient g y))
          (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ (gradient g) y v)) := by
        have hslope :=
          (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hline.hasDerivWithinAt
        have heq_slope : slope (fun t : ℝ ↦ gradient g (y + t • v)) 0 =
            fun t : ℝ ↦ t⁻¹ • (gradient g (y + t • v) - gradient g y) := by
          funext t; simp [slope, vsub_eq_sub, zero_smul, add_zero, sub_zero]
        rwa [heq_slope] at hslope
      have hinner_tend : Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (gradient g (y + t • v) - gradient g y), v⟫_ℝ)
          (𝓝[>] (0 : ℝ)) (𝓝 ⟪fderiv ℝ (gradient g) y v, v⟫_ℝ) := by
        have ht : Tendsto (fun t : ℝ ↦ ⟪v, t⁻¹ • (gradient g (y + t • v) - gradient g y)⟫_ℝ)
            (𝓝[>] (0 : ℝ)) (𝓝 ⟪v, fderiv ℝ (gradient g) y v⟫_ℝ) :=
          ((innerSL ℝ v).continuous.tendsto _).comp htend
        simpa only [real_inner_comm] using ht
      have hy_nhds : ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • v ∈ intDomConj P MA.gamma i := by
        have hcont_t : ContinuousAt (fun t : ℝ ↦ y + t • v) 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        have hnhds : (fun t : ℝ ↦ y + t • v) ⁻¹' intDomConj P MA.gamma i ∈ 𝓝 (0 : ℝ) :=
          hcont_t.preimage_mem_nhds (by simpa using hopen.mem_nhds hy)
        exact nhdsWithin_le_nhds hnhds
      have hbd : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          muStar MA * ‖v‖ ^ 2 ≤ ⟪t⁻¹ • (gradient g (y + t • v) - gradient g y), v⟫_ℝ := by
        filter_upwards [self_mem_nhdsWithin, hy_nhds] with t (ht : 0 < t) hyt
        have hmon := hmon_grad (y + t • v) y hyt hy
        have hsub : y + t • v - y = t • v := add_sub_cancel_left y (t • v)
        rw [hsub, norm_smul, Real.norm_of_nonneg ht.le, mul_pow, real_inner_smul_right] at hmon
        have hinv := mul_le_mul_of_nonneg_left hmon (inv_nonneg.mpr ht.le)
        rw [real_inner_smul_left]
        nlinarith [show t⁻¹ * (muStar MA * (t ^ 2 * ‖v‖ ^ 2)) =
            t * (muStar MA * ‖v‖ ^ 2) by field_simp [ht.ne'],
          show t⁻¹ * (t * ⟪gradient g (y + t • v) - gradient g y, v⟫_ℝ) =
            ⟪gradient g (y + t • v) - gradient g y, v⟫_ℝ by field_simp [ht.ne'],
          show t⁻¹ * (muStar MA * ‖v‖ ^ 2) * t = muStar MA * ‖v‖ ^ 2 by field_simp [ht.ne']]
      exact ge_of_tendsto hinner_tend hbd
  let S : Set (EuclideanSpace ℝ (Fin (m i)) →L[ℝ] EuclideanSpace ℝ (Fin (m i))) :=
    {T | ∀ v, muStar MA * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ}
  have hS_conv : Convex ℝ S := by
    intro T₁ hT₁ T₂ hT₂ a b ha hb hab
    change ∀ v, muStar MA * ‖v‖ ^ 2 ≤ ⟪(a • T₁ + b • T₂) v, v⟫_ℝ
    intro v
    have h1 := hT₁ v
    have h2 := hT₂ v
    have hid : ⟪(a • T₁ + b • T₂) v, v⟫_ℝ = a * ⟪T₁ v, v⟫_ℝ + b * ⟪T₂ v, v⟫_ℝ := by
      simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left]
    rw [hid]
    calc muStar MA * ‖v‖ ^ 2 = (a + b) * (muStar MA * ‖v‖ ^ 2) := by rw [hab, one_mul]
      _ = a * (muStar MA * ‖v‖ ^ 2) + b * (muStar MA * ‖v‖ ^ 2) := by ring
      _ ≤ a * ⟪T₁ v, v⟫_ℝ + b * ⟪T₂ v, v⟫_ℝ :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hS_closed : IsClosed S := by
    change IsClosed {T : EuclideanSpace ℝ (Fin (m i)) →L[ℝ] EuclideanSpace ℝ (Fin (m i)) |
      ∀ v, muStar MA * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ}
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun v ↦ isClosed_le continuous_const ?_
    have hcont : Continuous (fun T : EuclideanSpace ℝ (Fin (m i)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m i)) ↦ ⟪v, T v⟫_ℝ) :=
      (innerSL ℝ v).continuous.comp
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m i))) v).continuous)
    exact hcont.congr fun T ↦ real_inner_comm (T v) v
  have hB_sub : VariationalAnalysis.bouligandJacobian (gradient g) z ⊆ S := by
    rintro T ⟨u, hu, hud, huf⟩
    have hu_in : ∀ᶠ k in atTop, u k ∈ intDomConj P MA.gamma i := hu.eventually (hopen.mem_nhds hz)
    have hmem : ∀ᶠ k in atTop, fderiv ℝ (gradient g) (u k) ∈ S :=
      hu_in.mono fun k hk ↦ hcoerc_fderiv hk (hud k)
    exact hS_closed.mem_of_tendsto huf hmem
  exact convexHull_min hB_sub hS_conv hM h

/-! ### Admissible Sampling and Batch Estimators (`def:admissible_sampling`) -/

/-- A probability measure `μ` on index tuples `κ : Fin b → Fin N` (`1 ≤ b ≤ N`) is an
**admissible sampling procedure** (`def:admissible_sampling`, `spp_article.tex:310-319`) if it
is a probability measure and for every `z : Fin N → ℝ^ℓ` (equivalently for `z : Fin N → ℝ` and
vector values), `∫ κ, (1/b) ∑ j, z (κ j) ∂μ = (1/N) ∑ i, z i` (which holds iff each coordinate
average puts uniform total weight `1/N` on each `i : Fin N`). -/
def IsAdmissibleSampling {b N : ℕ} (μ : MeasureTheory.Measure (Fin b → Fin N)) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
    ∀ {ℓ : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin ℓ)),
      ∫ κ, ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b, z (κ j) ∂μ =
        ((N : ℝ)⁻¹ : ℝ) • ∑ i : Fin N, z i

/-- Unfolded definition of `IsAdmissibleSampling`. -/
theorem isAdmissibleSampling_def {b N : ℕ} (μ : MeasureTheory.Measure (Fin b → Fin N)) :
    IsAdmissibleSampling μ =
      (MeasureTheory.IsProbabilityMeasure μ ∧
        ∀ {ℓ : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin ℓ)),
          ∫ κ, ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b, z (κ j) ∂μ =
            ((N : ℝ)⁻¹ : ℝ) • ∑ i : Fin N, z i) := by rfl

@[simp, grind =]
theorem isAdmissibleSampling_iff {b N : ℕ} {μ : MeasureTheory.Measure (Fin b → Fin N)} :
    IsAdmissibleSampling μ ↔
      MeasureTheory.IsProbabilityMeasure μ ∧
        ∀ {ℓ : ℕ} (z : Fin N → EuclideanSpace ℝ (Fin ℓ)),
          ∫ κ, ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b, z (κ j) ∂μ =
            ((N : ℝ)⁻¹ : ℝ) • ∑ i : Fin N, z i := Iff.rfl

/-- Sampled smooth objective `f_S(x) = (1/b) ∑_{j=1}^b f_{κ j}(A_{κ j} x)`
(`spp_article.tex:253`). -/
def sampledF {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (κ : Fin b → Fin N) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (b : ℝ)⁻¹ * ∑ j : Fin b, P.f (κ j) ((P.A (κ j)).toEuclideanLin x)

/-- Unfolded definition of `sampledF`. -/
theorem sampledF_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (κ : Fin b → Fin N) (x : EuclideanSpace ℝ (Fin n)) :
    sampledF P κ x = (b : ℝ)⁻¹ * ∑ j : Fin b, P.f (κ j) ((P.A (κ j)).toEuclideanLin x) := by rfl

@[simp, grind =]
theorem sampledF_apply {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (κ : Fin b → Fin N) (x : EuclideanSpace ℝ (Fin n)) :
    sampledF P κ x = (b : ℝ)⁻¹ * ∑ j : Fin b, P.f (κ j) ((P.A (κ j)).toEuclideanLin x) := by rfl

/-- Sampled gradient `∇ f_S(x) = (1/b) ∑_{j=1}^b A_{κ j}^⊤ ∇ f_{κ j}(A_{κ j} x)`
(`spp_article.tex:253`). -/
def sampledGradF {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (κ : Fin b → Fin N) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
    (P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin x))

/-- Unfolded definition of `sampledGradF`. -/
theorem sampledGradF_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (κ : Fin b → Fin N) (x : EuclideanSpace ℝ (Fin n)) :
    sampledGradF P κ x =
      ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
        (P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin x)) := by rfl

@[simp, grind =]
theorem sampledGradF_apply {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (κ : Fin b → Fin N) (x : EuclideanSpace ℝ (Fin n)) :
    sampledGradF P κ x =
      ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
        (P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin x)) := by rfl

/-- Exact Fréchet gradient of `sampledF P κ` is `sampledGradF P κ`. -/
theorem hasFDerivAt_sampledF {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (κ : Fin b → Fin N) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (sampledF P κ) (innerSL ℝ (sampledGradF P κ x)) x := by
  have hsum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin b, P.f (κ j) ((P.A (κ j)).toEuclideanLin y))
      (∑ j : Fin b, innerSL ℝ ((P.A (κ j))ᵀ.toEuclideanLin
        (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin x)))) x :=
    HasFDerivAt.fun_sum fun j _ ↦ hasFDerivAt_comp_lin P (κ j) x
  have hmul := hsum.const_mul (b : ℝ)⁻¹
  refine hmul.congr_fderiv ?_
  ext v
  simp only [sampledGradF_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
  rw [sum_inner]

/-- Sampled metric matrix `M_S = (1/b) ∑_{j=1}^b γ_{κ j} A_{κ j}^⊤ A_{κ j}`
(`spp_article.tex:255`). -/
def sampledM {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (κ : Fin b → Fin N) : Matrix (Fin n) (Fin n) ℝ :=
  (b : ℝ)⁻¹ • ∑ j : Fin b, γ (κ j) • ((P.A (κ j))ᵀ * P.A (κ j))

/-- Unfolded definition of `sampledM`. -/
theorem sampledM_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (κ : Fin b → Fin N) :
    sampledM P γ κ = (b : ℝ)⁻¹ • ∑ j : Fin b, γ (κ j) • ((P.A (κ j))ᵀ * P.A (κ j)) := by rfl

@[simp, grind =]
theorem sampledM_apply {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (κ : Fin b → Fin N) :
    sampledM P γ κ = (b : ℝ)⁻¹ • ∑ j : Fin b, γ (κ j) • ((P.A (κ j))ᵀ * P.A (κ j)) := by rfl

/-- Full-batch metric matrix `M_N = (1/N) ∑_{i=1}^N γ_i A_i^⊤ A_i` (`spp_article.tex:240`). -/
def fullM {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  sampledM P γ id

/-- Unfolded definition of `fullM`. -/
theorem fullM_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ) :
    fullM P γ = sampledM P γ id := by rfl

@[simp, grind =]
theorem fullM_apply {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ) :
    fullM P γ = (N : ℝ)⁻¹ • ∑ i : Fin N, γ i • ((P.A i)ᵀ * P.A i) := by
  rfl

/-- Forward batch linear operator `𝒜_S : ℝ^n → PiLp 2 (fun j : Fin b ↦ ℝ^{m_{κ j}})` defined by
`(𝒜_S x)_j = (1 / b) • A_{κ j} x`, corresponding to `𝒜_S^⊤` in `spp_article.tex:371`
(`𝒜_S^⊤ ξ = (1 / b) ∑_j A_{κ j}^⊤ ξ_j`). -/
def batchForwardCLM {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (κ : Fin b → Fin N) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun j : Fin b ↦ (b : ℝ)⁻¹ • (P.A (κ j)).toEuclideanLin x)
      map_add' := fun x y ↦ by ext j i; simp [smul_add]
      map_smul' := fun c x ↦ by
        ext j i
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, map_smul]
        ring }
    ((b : ℝ)⁻¹ * ∑ j : Fin b, ‖P.A (κ j)‖)
    (fun x ↦ by
      have hb : (0 : ℝ) ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg b)
      refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hb
        (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)) (norm_nonneg x))
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm (j : Fin b) : ‖(b : ℝ)⁻¹ • (P.A (κ j)).toEuclideanLin x‖ ≤
          (b : ℝ)⁻¹ * ‖P.A (κ j)‖ * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hb, mul_assoc]
        exact mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le (P.A (κ j)) x) hb
      calc ∑ j : Fin b, ‖(b : ℝ)⁻¹ • (P.A (κ j)).toEuclideanLin x‖ ^ 2
          ≤ (∑ j : Fin b, ‖(b : ℝ)⁻¹ • (P.A (κ j)).toEuclideanLin x‖) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ ↦ norm_nonneg _)
        _ ≤ (∑ j : Fin b, (b : ℝ)⁻¹ * ‖P.A (κ j)‖ * ‖x‖) ^ 2 := by
            refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (Finset.sum_le_sum fun j _ ↦ hterm j) 2
        _ = ((b : ℝ)⁻¹ * ∑ j : Fin b, ‖P.A (κ j)‖ * ‖x‖) ^ 2 := by
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
        _ = ((b : ℝ)⁻¹ * (∑ j : Fin b, ‖P.A (κ j)‖) * ‖x‖) ^ 2 := by
            rw [← Finset.sum_mul, mul_assoc])

@[simp, grind =]
theorem batchForwardCLM_apply {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (κ : Fin b → Fin N) (x : EuclideanSpace ℝ (Fin n)) (j : Fin b) :
    batchForwardCLM P κ x j = (b : ℝ)⁻¹ • (P.A (κ j)).toEuclideanLin x := by rfl

/-- Transpose batch operator `𝒜_S^⊤ : PiLp 2 (fun j ↦ ℝ^{m_{κ j}}) → ℝ^n`, sending
`ξ ↦ (1 / b) • ∑_j A_{κ j}^⊤ (ξ j)` (`spp_article.tex:301, 371`). -/
def batchAdjointCLM {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (κ : Fin b → Fin N) :
    PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (batchForwardCLM P κ).adjoint

/-- Formula `(batchAdjointCLM P κ ξ) = (b : ℝ)⁻¹ • ∑ j, (P.A (κ j))ᵀ.toEuclideanLin (ξ j)`. -/
@[simp, grind =]
theorem batchAdjointCLM_apply {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (κ : Fin b → Fin N)
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    batchAdjointCLM P κ ξ =
      ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b, (P.A (κ j))ᵀ.toEuclideanLin (ξ j) := by
  apply ext_inner_right ℝ
  intro x
  rw [batchAdjointCLM, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply,
    real_inner_smul_left, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ⟪ξ j, batchForwardCLM P κ x j⟫_ℝ =
    (b : ℝ)⁻¹ * ⟪(P.A (κ j))ᵀ.toEuclideanLin (ξ j), x⟫_ℝ
  rw [batchForwardCLM_apply, real_inner_smul_right, Matrix.inner_toEuclideanLin_eq_inner_transpose,
    real_inner_comm]

/-- Adjoint identity `⟪batchAdjointCLM P κ ξ, x⟫ = ⟪ξ, batchForwardCLM P κ x⟫`. -/
theorem inner_batchAdjointCLM {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (κ : Fin b → Fin N)
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))))
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪batchAdjointCLM P κ ξ, x⟫_ℝ = ⟪ξ, batchForwardCLM P κ x⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

/-- Unbiasedness of `sampledF`: `E[f_S(x)] = f(x)` for any admissible sampling
(`spp_article.tex:321`). -/
theorem admissible_sampledF_expectation {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    {μ : MeasureTheory.Measure (Fin b → Fin N)} (hμ : IsAdmissibleSampling μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ κ, sampledF P κ x ∂μ = fFull P x := by
  have : MeasureTheory.IsProbabilityMeasure μ := hμ.1
  have h1 := hμ.2 (ℓ := 1)
    (fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ P.f i ((P.A i).toEuclideanLin x)))
  have hcoord := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp) h1) 0
  have hint_fn : MeasureTheory.Integrable
      (fun κ : Fin b → Fin N ↦
        ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
          WithLp.toLp 2 (fun _ : Fin 1 ↦ P.f (κ j) ((P.A (κ j)).toEuclideanLin x))) μ :=
    MeasureTheory.Integrable.of_finite
  let pr : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    { toFun := fun v ↦ v 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0 }
  have h_eval := (pr.integral_comp_comm hint_fn).symm
  have hpr_l : pr (∫ κ, ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
      WithLp.toLp 2 (fun _ : Fin 1 ↦ P.f (κ j) ((P.A (κ j)).toEuclideanLin x)) ∂μ) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, P.f i ((P.A i).toEuclideanLin x) := by
    change (∫ κ, ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
      WithLp.toLp 2 (fun _ : Fin 1 ↦ P.f (κ j) ((P.A (κ j)).toEuclideanLin x)) ∂μ).ofLp 0 = _
    rw [hcoord]
    simp [smul_eq_mul]
  have hpr_r : ∫ κ, pr (((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
      WithLp.toLp 2 (fun _ : Fin 1 ↦ P.f (κ j) ((P.A (κ j)).toEuclideanLin x))) ∂μ =
      ∫ κ, sampledF P κ x ∂μ := by
    refine MeasureTheory.integral_congr_ae (.of_forall fun κ ↦ ?_)
    change (((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
      WithLp.toLp 2 (fun _ : Fin 1 ↦ P.f (κ j) ((P.A (κ j)).toEuclideanLin x))).ofLp 0 =
      sampledF P κ x
    simp [sampledF_apply, smul_eq_mul]
  rw [← hpr_r, ← h_eval, hpr_l, fFull_apply]

/-- Unbiasedness of `sampledGradF`: `E[∇ f_S(x)] = ∇ f(x)` for any admissible sampling
(`spp_article.tex:321`). -/
theorem admissible_sampledGradF_expectation {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    {μ : MeasureTheory.Measure (Fin b → Fin N)} (hμ : IsAdmissibleSampling μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ κ, sampledGradF P κ x ∂μ = gradFFull P x := by
  simpa [sampledGradF_apply, gradFFull_apply] using
    hμ.2 (fun i : Fin N ↦ (P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin x)))

/-! ### Constants and Lipschitz/Metric Bounds (`eqn:definition_of_constants`) -/

/-- `aBar := max_{i} ‖A_i‖^2` (`prop:inexactness_bound`, `spp_article.tex:517`). -/
def aBar {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩ fun i : Fin N ↦ ‖P.A i‖ ^ 2

theorem aBar_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) :
    aBar P =
      Finset.univ.sup' ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩ (fun i : Fin N ↦ ‖P.A i‖ ^ 2) := by
  rfl

theorem norm_A_sq_le_aBar {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (i : Fin N) :
    ‖P.A i‖ ^ 2 ≤ aBar P :=
  Finset.le_sup' (f := fun j : Fin N ↦ ‖P.A j‖ ^ 2) (Finset.mem_univ i)

theorem aBar_nonneg {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) : 0 ≤ aBar P :=
  (sq_nonneg ‖P.A ⟨0, P.N_pos⟩‖).trans (norm_A_sq_le_aBar P ⟨0, P.N_pos⟩)

theorem norm_A_le_sqrt_aBar {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (i : Fin N) :
    ‖P.A i‖ ≤ Real.sqrt (aBar P) := by
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (norm_A_sq_le_aBar P i)

/-- `lBar := max_{i} L_i * ‖A_i‖^2` (`spp_article.tex:539`). -/
def lBar {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (MA : MainAssumptions P) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩ fun i : Fin N ↦ (MA.L i : ℝ) * ‖P.A i‖ ^ 2

theorem lBar_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (MA : MainAssumptions P) :
    lBar P MA = Finset.univ.sup' ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩
      (fun i : Fin N ↦ (MA.L i : ℝ) * ‖P.A i‖ ^ 2) := by rfl

theorem mul_norm_A_sq_le_lBar {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (i : Fin N) :
    (MA.L i : ℝ) * ‖P.A i‖ ^ 2 ≤ lBar P MA :=
  Finset.le_sup' (f := fun j : Fin N ↦ (MA.L j : ℝ) * ‖P.A j‖ ^ 2) (Finset.mem_univ i)

theorem lBar_nonneg {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) : 0 ≤ lBar P MA :=
  (mul_nonneg (MA.L ⟨0, P.N_pos⟩).coe_nonneg (sq_nonneg _)).trans
    (mul_norm_A_sq_le_lBar MA ⟨0, P.N_pos⟩)

/-- `mBar := (max_i γ_i) * aBar` (`eqn:definition_of_constants`, `spp_article.tex:545`). -/
def mBar {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (MA : MainAssumptions P) : ℝ :=
  (Finset.univ.sup' ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩ fun i : Fin N ↦ MA.gamma i) * aBar P

theorem mBar_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (MA : MainAssumptions P) :
    mBar P MA =
      (Finset.univ.sup' ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩ fun i : Fin N ↦ MA.gamma i) *
        aBar P := by rfl

theorem gamma_mul_aBar_le_mBar {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (i : Fin N) :
    MA.gamma i * aBar P ≤ mBar P MA :=
  mul_le_mul_of_nonneg_right
    (Finset.le_sup' (f := fun j : Fin N ↦ MA.gamma j) (Finset.mem_univ i))
    (aBar_nonneg P)

theorem mBar_nonneg {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) : 0 ≤ mBar P MA :=
  (mul_nonneg (MA.gamma_nonneg ⟨0, P.N_pos⟩) (aBar_nonneg P)).trans
    (gamma_mul_aBar_le_mBar MA ⟨0, P.N_pos⟩)

/-- Component gradient `x ↦ A_i^⊤ ∇ f_i(A_i x)` is `L_i ‖A_i‖^2`-Lipschitz
(`eqn:definition_of_constants`). -/
theorem norm_comp_grad_sub_le {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (i : Fin N) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖(P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin x)) -
        (P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin y))‖ ≤
      (MA.L i : ℝ) * ‖P.A i‖ ^ 2 * ‖x - y‖ := by
  have h1 : (P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin x)) -
      (P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin y)) =
      (P.A i)ᵀ.toEuclideanLin
        (P.gradF i ((P.A i).toEuclideanLin x) - P.gradF i ((P.A i).toEuclideanLin y)) := by
    rw [map_sub]
  rw [h1]
  have hnormT : ‖(P.A i)ᵀ‖ = ‖P.A i‖ := Matrix.l2_opNorm_transpose (P.A i)
  calc ‖(P.A i)ᵀ.toEuclideanLin
          (P.gradF i ((P.A i).toEuclideanLin x) - P.gradF i ((P.A i).toEuclideanLin y))‖
      ≤ ‖(P.A i)ᵀ‖ * ‖P.gradF i ((P.A i).toEuclideanLin x) -
          P.gradF i ((P.A i).toEuclideanLin y)‖ := Matrix.norm_toEuclideanLin_le _ _
    _ = ‖P.A i‖ * ‖P.gradF i ((P.A i).toEuclideanLin x) -
          P.gradF i ((P.A i).toEuclideanLin y)‖ := by rw [hnormT]
    _ ≤ ‖P.A i‖ * ((MA.L i : ℝ) * ‖(P.A i).toEuclideanLin x - (P.A i).toEuclideanLin y‖) := by
        gcongr; exact (MA.f_smooth i).lipschitz _ _
    _ ≤ ‖P.A i‖ * ((MA.L i : ℝ) * (‖P.A i‖ * ‖x - y‖)) := by
        gcongr
        rw [← map_sub]
        exact Matrix.norm_toEuclideanLin_le _ _
    _ = (MA.L i : ℝ) * ‖P.A i‖ ^ 2 * ‖x - y‖ := by ring

/-- `fFull P` has `((1 / N) ∑_i L_i ‖A_i‖^2)`-Lipschitz gradient and `lBar P MA`-Lipschitz gradient
(`eqn:definition_of_constants`, `spp_article.tex:543`). -/
theorem hasLipschitzGrad_fFull {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) :
    TauCeti.HasLipschitzGrad ((N : ℝ)⁻¹ * ∑ i : Fin N, (MA.L i : ℝ) * ‖P.A i‖ ^ 2)
      (fFull P) (gradFFull P) ∧
    TauCeti.HasLipschitzGrad (lBar P MA) (fFull P) (gradFFull P) := by
  have havg_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (MA.L i : ℝ) * ‖P.A i‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (MA.L i).coe_nonneg (sq_nonneg _))
  have havg_le : (N : ℝ)⁻¹ * ∑ i : Fin N, (MA.L i : ℝ) * ‖P.A i‖ ^ 2 ≤ lBar P MA := by
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr P.N_pos
    have hsum : ∑ i : Fin N, (MA.L i : ℝ) * ‖P.A i‖ ^ 2 ≤ ∑ _i : Fin N, lBar P MA :=
      Finset.sum_le_sum fun i _ ↦ mul_norm_A_sq_le_lBar MA i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, (MA.L i : ℝ) * ‖P.A i‖ ^ 2
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * lBar P MA) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)
      _ = lBar P MA := by field_simp [hN.ne']
  have h1 : TauCeti.HasLipschitzGrad ((N : ℝ)⁻¹ * ∑ i : Fin N, (MA.L i : ℝ) * ‖P.A i‖ ^ 2)
      (fFull P) (gradFFull P) := by
    refine ⟨havg_nn, hasFDerivAt_fFull P, fun x y ↦ ?_⟩
    have hdiff : gradFFull P x - gradFFull P y =
        ((N : ℝ)⁻¹ : ℝ) • ∑ i : Fin N,
          ((P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin x)) -
           (P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin y))) := by
      simp only [gradFFull_apply, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N,
            ((P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin x)) -
             (P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin y)))‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖(P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin x)) -
             (P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin y))‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (MA.L i : ℝ) * ‖P.A i‖ ^ 2 * ‖x - y‖ := by
          gcongr with i; exact norm_comp_grad_sub_le MA i x y
      _ = ((N : ℝ)⁻¹ * ∑ i : Fin N, (MA.L i : ℝ) * ‖P.A i‖ ^ 2) * ‖x - y‖ := by
          rw [← Finset.sum_mul, mul_assoc]
  exact ⟨h1, h1.mono havg_le⟩

/-- `sampledF P κ` has `lBar P MA`-Lipschitz gradient `sampledGradF P κ` for any `κ : Fin b → Fin N`
(`eqn:definition_of_constants`, `spp_article.tex:544`). -/
theorem hasLipschitzGrad_sampledF {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (hb : 0 < b) (κ : Fin b → Fin N) :
    TauCeti.HasLipschitzGrad (lBar P MA) (sampledF P κ) (sampledGradF P κ) := by
  refine ⟨lBar_nonneg MA, hasFDerivAt_sampledF P κ, fun x y ↦ ?_⟩
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hdiff : sampledGradF P κ x - sampledGradF P κ y =
      ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
        ((P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin x)) -
         (P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin y))) := by
    simp only [sampledGradF_apply, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb'.le)]
  have hsum : ∑ j : Fin b, (MA.L (κ j) : ℝ) * ‖P.A (κ j)‖ ^ 2 * ‖x - y‖ ≤
      (b : ℝ) * (lBar P MA * ‖x - y‖) := by
    calc ∑ j : Fin b, (MA.L (κ j) : ℝ) * ‖P.A (κ j)‖ ^ 2 * ‖x - y‖
        ≤ ∑ _j : Fin b, lBar P MA * ‖x - y‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (mul_norm_A_sq_le_lBar MA (κ j)) (norm_nonneg _)
      _ = (b : ℝ) * (lBar P MA * ‖x - y‖) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (b : ℝ)⁻¹ * ‖∑ j : Fin b,
          ((P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin x)) -
           (P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin y)))‖
      ≤ (b : ℝ)⁻¹ * ∑ j : Fin b,
          ‖(P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin x)) -
           (P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin y))‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (b : ℝ)⁻¹ * ∑ j : Fin b, (MA.L (κ j) : ℝ) * ‖P.A (κ j)‖ ^ 2 * ‖x - y‖ := by
        gcongr with j; exact norm_comp_grad_sub_le MA (κ j) x y
    _ ≤ (b : ℝ)⁻¹ * ((b : ℝ) * (lBar P MA * ‖x - y‖)) := by gcongr
    _ = lBar P MA * ‖x - y‖ := by field_simp [hb'.ne']

/-- Each `sampledM P MA.gamma κ` (for `0 < b`) is symmetric, positive semidefinite, has operator
norm bounded by `mBar P MA`, and makes `z ↦ sampledF P κ z + (1 / 2) * ‖z‖_{M_S}^2` convex. -/
theorem sampledM_posSemidef_and_norm_le {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (hb : 0 < b) (κ : Fin b → Fin N) :
    (sampledM P MA.gamma κ).PosSemidef ∧
      ‖sampledM P MA.gamma κ‖ ≤ mBar P MA ∧
      (∀ v, ‖(sampledM P MA.gamma κ).toEuclideanLin v‖ ≤ mBar P MA * ‖v‖) ∧
      ConvexOn ℝ Set.univ (fun z ↦ sampledF P κ z +
        (1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) z ^ 2) := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hpsd_term (j : Fin b) :
      (MA.gamma (κ j) • ((P.A (κ j))ᵀ * P.A (κ j))).PosSemidef := by
    have hmul : ((P.A (κ j))ᵀ * P.A (κ j)).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (P.A (κ j))
    exact hmul.smul (MA.gamma_nonneg (κ j))
  have hpsd_sum : (∑ j : Fin b, MA.gamma (κ j) • ((P.A (κ j))ᵀ * P.A (κ j))).PosSemidef := by
    induction (Finset.univ : Finset (Fin b)) using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact (hpsd_term j).add ih
  have hpsd : (sampledM P MA.gamma κ).PosSemidef := by
    rw [sampledM_apply]
    exact hpsd_sum.smul (inv_nonneg.mpr hb'.le)
  have hlin_eq (z : EuclideanSpace ℝ (Fin n)) :
      (sampledM P MA.gamma κ).toEuclideanLin z =
        ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b, MA.gamma (κ j) •
          ((P.A (κ j))ᵀ.toEuclideanLin ((P.A (κ j)).toEuclideanLin z)) := by
    rw [sampledM_apply, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, Matrix.mul_toEuclideanLin_apply]
  have hnorm : ‖sampledM P MA.gamma κ‖ ≤ mBar P MA := by
    refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (mBar_nonneg MA) fun v ↦ ?_
    rw [hlin_eq v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb'.le)]
    have hterm (j : Fin b) :
        ‖MA.gamma (κ j) • ((P.A (κ j))ᵀ.toEuclideanLin ((P.A (κ j)).toEuclideanLin v))‖ ≤
          mBar P MA * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (MA.gamma_nonneg (κ j))]
      have h1 : ‖(P.A (κ j))ᵀ.toEuclideanLin ((P.A (κ j)).toEuclideanLin v)‖ ≤
          ‖P.A (κ j)‖ ^ 2 * ‖v‖ := by
        calc ‖(P.A (κ j))ᵀ.toEuclideanLin ((P.A (κ j)).toEuclideanLin v)‖
            ≤ ‖(P.A (κ j))ᵀ‖ * ‖(P.A (κ j)).toEuclideanLin v‖ :=
              Matrix.norm_toEuclideanLin_le _ _
          _ ≤ ‖P.A (κ j)‖ * (‖P.A (κ j)‖ * ‖v‖) := by
              rw [Matrix.l2_opNorm_transpose]
              exact mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le _ _) (norm_nonneg _)
          _ = ‖P.A (κ j)‖ ^ 2 * ‖v‖ := by ring
      calc MA.gamma (κ j) *
              ‖(P.A (κ j))ᵀ.toEuclideanLin ((P.A (κ j)).toEuclideanLin v)‖
          ≤ MA.gamma (κ j) * (‖P.A (κ j)‖ ^ 2 * ‖v‖) :=
            mul_le_mul_of_nonneg_left h1 (MA.gamma_nonneg (κ j))
        _ ≤ MA.gamma (κ j) * (aBar P * ‖v‖) := by
            gcongr
            · exact MA.gamma_nonneg (κ j)
            · exact norm_A_sq_le_aBar P (κ j)
        _ = (MA.gamma (κ j) * aBar P) * ‖v‖ := by ring
        _ ≤ mBar P MA * ‖v‖ := mul_le_mul_of_nonneg_right (gamma_mul_aBar_le_mBar MA (κ j))
            (norm_nonneg v)
    calc (b : ℝ)⁻¹ * ‖∑ j : Fin b, MA.gamma (κ j) •
            ((P.A (κ j))ᵀ.toEuclideanLin ((P.A (κ j)).toEuclideanLin v))‖
        ≤ (b : ℝ)⁻¹ * ∑ j : Fin b, ‖MA.gamma (κ j) •
            ((P.A (κ j))ᵀ.toEuclideanLin ((P.A (κ j)).toEuclideanLin v))‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (b : ℝ)⁻¹ * ∑ _j : Fin b, mBar P MA * ‖v‖ := by
          gcongr with j; exact hterm j
      _ = mBar P MA * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hb'.ne']
  have hv_le : ∀ v, ‖(sampledM P MA.gamma κ).toEuclideanLin v‖ ≤ mBar P MA * ‖v‖ := fun v ↦
    (Matrix.norm_toEuclideanLin_le _ v).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v))
  have hconv_term (j : Fin b) : ConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        P.f (κ j) ((P.A (κ j)).toEuclideanLin z) +
          (MA.gamma (κ j) / 2) * ‖(P.A (κ j)).toEuclideanLin z‖ ^ 2) := by
    have hwc := (NonsmoothOptimization.isWeaklyConvex_iff.mp (MA.f_weakConvex (κ j)))
    exact hwc.comp_linearMap (P.A (κ j)).toEuclideanLin
  have hsum_conv : ConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        (b : ℝ)⁻¹ * ∑ j : Fin b,
          (P.f (κ j) ((P.A (κ j)).toEuclideanLin z) +
            (MA.gamma (κ j) / 2) * ‖(P.A (κ j)).toEuclideanLin z‖ ^ 2)) := by
    have h0 : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin b, (P.f (κ j) ((P.A (κ j)).toEuclideanLin z) +
          (MA.gamma (κ j) / 2) * ‖(P.A (κ j)).toEuclideanLin z‖ ^ 2)) := by
      have aux : ∀ s : Finset (Fin b), ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦
          ∑ j ∈ s, (P.f (κ j) ((P.A (κ j)).toEuclideanLin z) +
            (MA.gamma (κ j) / 2) * ‖(P.A (κ j)).toEuclideanLin z‖ ^ 2)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using convexOn_const (0 : ℝ) convex_univ
        | insert j s hj ih =>
          have hadd := (hconv_term j).add ih
          refine hadd.congr fun z _ ↦ ?_
          rw [Finset.sum_insert hj]
          rfl
      exact aux Finset.univ
    exact h0.smul (inv_nonneg.mpr hb'.le)
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦
      sampledF P κ z + (1 / 2 : ℝ) * Matrix.weightedNorm (sampledM P MA.gamma κ) z ^ 2) =
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        (b : ℝ)⁻¹ * ∑ j : Fin b,
          (P.f (κ j) ((P.A (κ j)).toEuclideanLin z) +
            (MA.gamma (κ j) / 2) * ‖(P.A (κ j)).toEuclideanLin z‖ ^ 2)) := by
    ext z
    rw [Matrix.weightedNorm_sq_of_posSemidef hpsd, sampledF_apply, hlin_eq z]
    have hinner :
        ⟪z, ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b, MA.gamma (κ j) •
            ((P.A (κ j))ᵀ.toEuclideanLin ((P.A (κ j)).toEuclideanLin z))⟫_ℝ =
          (b : ℝ)⁻¹ * ∑ j : Fin b, MA.gamma (κ j) * ‖(P.A (κ j)).toEuclideanLin z‖ ^ 2 := by
      rw [real_inner_smul_right, inner_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right]
      congr 1
      rw [real_inner_comm,
        ← Matrix.inner_toEuclideanLin_eq_inner_transpose (P.A (κ j))
          ((P.A (κ j)).toEuclideanLin z) z,
        real_inner_self_eq_norm_sq]
    rw [hinner, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  exact ⟨hpsd, hnorm, hv_le, hsum_conv⟩

/-- Full-batch metric `fullM P MA.gamma` satisfies `PosSemidef`, `‖M_N‖ ≤ mBar`, and makes
`z ↦ fFull P z + (1 / 2) * ‖z‖_{M_N}^2` convex (`spp_article.tex:240, 545`). -/
theorem fullM_posSemidef_and_norm_le {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) :
    (fullM P MA.gamma).PosSemidef ∧
      ‖fullM P MA.gamma‖ ≤ mBar P MA ∧
      (∀ v, ‖(fullM P MA.gamma).toEuclideanLin v‖ ≤ mBar P MA * ‖v‖) ∧
      ConvexOn ℝ Set.univ (fun z ↦ fFull P z +
        (1 / 2 : ℝ) * Matrix.weightedNorm (fullM P MA.gamma) z ^ 2) := by
  simpa [fullM_def, fFull_def, sampledF_def] using
    sampledM_posSemidef_and_norm_le MA P.N_pos id

/-! ### SNSPP Algorithm (`alg:snspp`) -/

/-- Outer-loop reference update option in `alg:snspp` (`spp_article.tex:343-344`). -/
inductive SNSPPOption
  | optionI
  | optionII
  deriving DecidableEq, Repr

/-- Hyperparameters of an epoch-based `SNSPP` schedule (`alg:snspp`, `spp_article.tex:329-332`):
outer loop length `m ≥ 1`, step sizes `α_k^s > 0`, batch sizes `b_k^s ≥ 1`, and subproblem
gradient tolerances `ε_k^s ≥ 0`. -/
structure SNSPPParams where
  /-- Inner loop length `m`. -/
  innerLen : ℕ
  /-- Positivity `0 < m`. -/
  innerLen_pos : 0 < innerLen
  /-- Step sizes `α_k^s`. -/
  stepSize : ℕ → ℕ → ℝ≥0
  /-- Strict positivity `0 < α_k^s`. -/
  stepSize_pos : ∀ s k, 0 < stepSize s k
  /-- Batch sizes `b_k^s`. -/
  batchSize : ℕ → ℕ → ℕ
  /-- Positivity `0 < b_k^s`. -/
  batchSize_pos : ∀ s k, 0 < batchSize s k
  /-- Subproblem stopping tolerances `ε_k^s`. -/
  tol : ℕ → ℕ → ℝ
  /-- Nonnegativity `0 ≤ ε_k^s`. -/
  tol_nonneg : ∀ s k, 0 ≤ tol s k
  /-- Outer update rule (Option I vs Option II). -/
  option : SNSPPOption

/-- Variance-reduced shift vector `v^k = ∇ f(x̃) - ∇ f_{S_k}(x̃)` (`eqn:defn_d_Sk`,
`spp_article.tex:272`). -/
def vrShift {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (κ : Fin b → Fin N)
    (xTilde : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradFFull P xTilde - sampledGradF P κ xTilde

/-- Unfolded definition of `vrShift`. -/
theorem vrShift_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (κ : Fin b → Fin N)
    (xTilde : EuclideanSpace ℝ (Fin n)) :
    vrShift P κ xTilde = gradFFull P xTilde - sampledGradF P κ xTilde := by rfl

@[simp, grind =]
theorem vrShift_apply {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (κ : Fin b → Fin N)
    (xTilde : EuclideanSpace ℝ (Fin n)) :
    vrShift P κ xTilde = gradFFull P xTilde - sampledGradF P κ xTilde := by rfl

/-- Adjusted shift vector `v̂^k = α (v^k - M_{S_k} x^k)` (`alg:snspp`, `spp_article.tex:338`). -/
def hatVShift {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (α : ℝ≥0) (κ : Fin b → Fin N) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (α : ℝ) • (vrShift P κ xTilde - (sampledM P γ κ).toEuclideanLin x)

/-- Unfolded definition of `hatVShift`. -/
theorem hatVShift_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (α : ℝ≥0) (κ : Fin b → Fin N) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    hatVShift P γ α κ x xTilde =
      (α : ℝ) • (vrShift P κ xTilde - (sampledM P γ κ).toEuclideanLin x) := by rfl

@[simp, grind =]
theorem hatVShift_apply {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (α : ℝ≥0) (κ : Fin b → Fin N) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    hatVShift P γ α κ x xTilde =
      (α : ℝ) • (vrShift P κ xTilde - (sampledM P γ κ).toEuclideanLin x) := by rfl

/-- One inner update of `SNSPP` (`alg:snspp`, line 340): given dual variable
`ξ : PiLp 2 (fun j ↦ ℝ^{m_{κ j}})`,
`x⁺ = prox_{α φ}(x - α 𝒜_S^⊤ ξ - v̂)`. -/
def snsppUpdate {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (α : ℝ≥0) (κ : Fin b → Fin N) (x xTilde : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    EuclideanSpace ℝ (Fin n) :=
  TauCeti.proximalMap P.phi α
    (x - (α : ℝ) • batchAdjointCLM P κ ξ - hatVShift P γ α κ x xTilde)

/-- Unfolded definition of `snsppUpdate`. -/
theorem snsppUpdate_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (α : ℝ≥0) (κ : Fin b → Fin N) (x xTilde : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    snsppUpdate P γ α κ x xTilde ξ =
      TauCeti.proximalMap P.phi α
        (x - (α : ℝ) • batchAdjointCLM P κ ξ - hatVShift P γ α κ x xTilde) := by rfl

@[simp, grind =]
theorem snsppUpdate_apply {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (α : ℝ≥0) (κ : Fin b → Fin N) (x xTilde : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    snsppUpdate P γ α κ x xTilde ξ =
      TauCeti.proximalMap P.phi α
        (x - (α : ℝ) • batchAdjointCLM P κ ξ - hatVShift P γ α κ x xTilde) := by rfl

/-- Outer reference Option I (`alg:snspp`, `spp_article.tex:343`): `x̃^{s+1} = x^{s,m}`. -/
def snsppOuterOptionI {n : ℕ} (m : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x m

@[simp, grind =]
theorem snsppOuterOptionI_apply {n : ℕ} (m : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    snsppOuterOptionI m x = x m := by rfl

/-- Outer reference Option II (`alg:snspp`, `spp_article.tex:344`):
`x̃^{s+1} = (1 / m) ∑_{k=1}^m x^{s,k}`. -/
def snsppOuterOptionII {n : ℕ} (m : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ((m : ℝ)⁻¹ : ℝ) • ∑ k ∈ Finset.range m, x (k + 1)

@[simp, grind =]
theorem snsppOuterOptionII_apply {n : ℕ} (m : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    snsppOuterOptionII m x = ((m : ℝ)⁻¹ : ℝ) • ∑ k ∈ Finset.range m, x (k + 1) := by rfl

/-- A single inexact `SNSPP` step witness linking `(x, xTilde, κ, ξ)` to `xNext = snsppUpdate ... ξ`
with gradient-norm stopping tolerance `‖∇ 𝒰(ξ)‖ ≤ ε` (`alg:semismooth_newton`,
`eqn:inexactness_xi`), or directly bounding the dual-residual norm `‖ξ_j - ∇ f̂_{κ j}(A_{κ j} x⁺)‖`
via `prop:inexactness_bound`. Here we record the exact dual optimality residual `∇ 𝒰(ξ)` norm
bound alongside `‖ξ - xiExact‖ ≤ ε / μ_*` (from `eqn:inexactness_xi`) and `xNext = snsppUpdate`
so downstream convergence proofs match `alg:snspp` + `alg:semismooth_newton` (`ε_sub`) verbatim. -/
def IsInexactSNSSPStep {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) (γ : Fin N → ℝ)
    (α : ℝ≥0) (ε μStar : ℝ) (κ : Fin b → Fin N) (x xTilde xNext : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) : Prop :=
  xNext = snsppUpdate P γ α κ x xTilde ξ ∧
    ∃ xiExact : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))),
      (∀ j : Fin b, xiExact j = P.gradF (κ j) ((P.A (κ j)).toEuclideanLin
          (snsppUpdate P γ α κ x xTilde xiExact)) +
          γ (κ j) • (P.A (κ j)).toEuclideanLin (snsppUpdate P γ α κ x xTilde xiExact)) ∧
      ‖ξ - xiExact‖ ≤ ε / μStar

/-- Unfolded characterization of `IsInexactSNSSPStep`. -/
theorem isInexactSNSSPStep_iff {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (γ : Fin N → ℝ) (α : ℝ≥0) (ε μStar : ℝ) (κ : Fin b → Fin N)
    (x xTilde xNext : EuclideanSpace ℝ (Fin n))
    (ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))) :
    IsInexactSNSSPStep P γ α ε μStar κ x xTilde xNext ξ ↔
      xNext = snsppUpdate P γ α κ x xTilde ξ ∧
        ∃ xiExact : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))),
          (∀ j : Fin b, xiExact j = P.gradF (κ j) ((P.A (κ j)).toEuclideanLin
              (snsppUpdate P γ α κ x xTilde xiExact)) +
              γ (κ j) • (P.A (κ j)).toEuclideanLin (snsppUpdate P γ α κ x xTilde xiExact)) ∧
          ‖ξ - xiExact‖ ≤ ε / μStar := Iff.rfl

end Papers.arxiv_2204_00406
