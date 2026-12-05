module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.C. Alvarez, J. Bruining, D. Marchesin,
   "Nonlinear wave interactions in geochemical modeling", arXiv:2207.05625 (arXiv:2207.05625v1),
   https://arxiv.org/abs/2207.05625, DOI: https://doi.org/10.1016/j.jde.2022.12.034. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2207_05625.CompositionalFlow
public import Papers.arxiv_2207_05625.EigenpairLifting

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Inflection Loci, Implicit-Function Smoothness, and Chemical Speed Gradient

Formalization of the Buckley–Leverett saturation inflection locus, implicit-function $C^n$
smoothness of the codimension-1 inflection hypersurface, constant-saturation hyperplane reduction,
exact chemical characteristic speed gradient, lifted chemical inflection weight, and fixed-point
barrier theorem from Section 4.2 (`\subsection{Inflection loci}`, `Surfacecomplexx1.tex`,
lines 629–676) of A. C. Alvarez, J. Bruining, and D. Marchesin, *Nonlinear wave interactions in
geochemical modeling* (`arXiv:2207.05625v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_05625.saturationInflectionLocus`, `hasDerivAt_saturationSpeed`,
  `deriv_saturationSpeed`, `stateVec_one_zero_zero`, `fderiv_saturationSpeed_stateTangent`,
  `saturationInflectionLocus_inter_Ioo_eq_graph`,
  `saturationInflectionLocus_inter_Ioo_eq_range_sStar_graph`,
  `saturationInflectionLocus_inter_Ioo_eq_hyperplane_of_y_indep`: saturation inflection locus
  $\mathcal{I}_s$, directional derivative $(u / \varphi) \partial_s^2 f$ along $\vec{r}_s$,
  interior graph $s = s^*(y)$, and hyperplane reduction when $f$ is independent of $y$.
- `Papers.arxiv_2207_05625.contDiffAt_sStar_of_deriv3_ne_zero`,
  `contDiffAt_sStar_graph_of_deriv3_ne_zero`, `contDiff_sStar_of_deriv3_ne_zero`,
  `contDiff_sStar_graph_of_deriv3_ne_zero`: implicit-function $C^n$ smoothness of $s^*(y)$ and of
  the codimension-1 graph embedding $y \mapsto (s^*(y), y)$ whenever $\partial_s^3 f \neq 0$.
- `Papers.arxiv_2207_05625.stateVecCLM`, `chemicalSpeedGrad`, `hasFDerivAt_chemicalSpeed`,
  `fderiv_chemicalSpeed_apply`, `chemInflectionWeight`, `fderiv_chemicalSpeed_rightLiftMatrix`,
  `fderiv_chemicalSpeed_eq_zero_on_cs`: covector functional on `StateSpace m`, exact Fréchet
  gradient $\nabla \lambda_\Lambda$, lifted directional weight
  $P(\lambda_\Lambda)^T \nabla \lambda_\Lambda$, and fixed-point annihilation on
  $\mathcal{C}_s = \{f(s, y) = s\}$ under stationary rock adsorption.

## Source correspondence

- `\eqref{is}`, IFT smoothness, and hyperplane reduction (`Surfacecomplexx1.tex`, lines 634–643):
  `saturationInflectionLocus`, `hasDerivAt_saturationSpeed`, `deriv_saturationSpeed`,
  `stateVec_one_zero_zero`, `fderiv_saturationSpeed_stateTangent`,
  `saturationInflectionLocus_inter_Ioo_eq_graph`,
  `saturationInflectionLocus_inter_Ioo_eq_range_sStar_graph`,
  `saturationInflectionLocus_inter_Ioo_eq_hyperplane_of_y_indep`,
  `contDiffAt_sStar_of_deriv3_ne_zero`, `contDiffAt_sStar_graph_of_deriv3_ne_zero`,
  `contDiff_sStar_of_deriv3_ne_zero`, `contDiff_sStar_graph_of_deriv3_ne_zero`.
- Proposition , `\eqref{fint}`, `\eqref{wee}`, and $\mathcal{C}_s$
  (`Surfacecomplexx1.tex`, lines 645–676): `stateVecCLM`, `chemicalSpeedGrad`,
  `chemicalSpeedGrad_last_eq_div`, `hasFDerivAt_chemicalSpeed`, `fderiv_chemicalSpeed_apply`,
  `chemInflectionWeight`, `fderiv_chemicalSpeed_rightLiftMatrix`,
  `fderiv_chemicalSpeed_eq_zero_on_cs`.

## Formalization Notes

- `Surfacecomplexx1.tex`, line 634 writes $\nabla \lambda_s \cdot \vec{r}_s =
  (1 / \varphi) \partial_s^2 f$, omitting the Darcy velocity factor $u$; `deriv_saturationSpeed`
  and `fderiv_saturationSpeed_stateTangent` restore $(u / \varphi) \partial_s^2 f$.
- Proposition  (`\eqref{fint}`, `\eqref{wee}`, lines 645–675) claims
  $(\lambda_s - \lambda_{\Lambda_i})$ factors unconditionally out of
  $\nabla \lambda_{\Lambda_i} \cdot \vec{r}_{\Lambda_i}$, omits $u$ in $\varpi_j$ and `\eqref{wee}`,
  duplicates $1 / \varphi$, and swaps $a_j$ and $b_j$ (counterexample on $\Gamma_\Lambda$ when
  $\partial_y f \neq 0$ in `BifurcationWitnesses.lean`). Here `chemicalSpeedGrad`,
  `chemInflectionWeight`, and `fderiv_chemicalSpeed_rightLiftMatrix` provide the exact gradient and
  lifted directional derivative, while `fderiv_chemicalSpeed_eq_zero_on_cs` proves annihilation on
  $\mathcal{C}_s = \{f(s, y) = s\}$ under stationary rock adsorption.
-/

public noncomputable section

namespace Papers.arxiv_2207_05625

open Filter Matrix Set Topology
open scoped ContDiff

/-! ### Saturation Inflection Locus and Implicit-Function Smoothness -/

private def stateSyProj (m : ℕ) : StateSpace m →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ)))

private def stateUProj (m : ℕ) : StateSpace m →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ))

section SaturationInflection

variable {m : ℕ}

/-- Saturation inflection locus $\mathcal{I}_s = \{(s, y) : \partial_s^2 f(s, y) = 0\}$ of the
Buckley–Leverett characteristic field $(\lambda_s, \vec{r}_s)$. -/
def saturationInflectionLocus (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
  {p | deriv (deriv (fun t ↦ f t p.2)) p.1 = 0}

/-- Definitional unfolding of `saturationInflectionLocus`. -/
theorem saturationInflectionLocus_def (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) :
    saturationInflectionLocus f = {p | deriv (deriv (fun t ↦ f t p.2)) p.1 = 0} := by rfl

/-- Membership criterion for `saturationInflectionLocus`. -/
@[simp, grind =] theorem mem_saturationInflectionLocus_iff
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {p : ℝ × EuclideanSpace ℝ (Fin m)} :
    p ∈ saturationInflectionLocus f ↔ deriv (deriv (fun t ↦ f t p.2)) p.1 = 0 := by rfl

/-- Repaired saturation derivative of `saturationSpeed`:
$\partial_s \lambda_s(s, y, u) = (u / \varphi) \partial_s^2 f(s, y)$, restoring the Darcy velocity
factor $u$. -/
theorem hasDerivAt_saturationSpeed (φ : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin m)} (u : ℝ)
    (hd : DifferentiableAt ℝ (deriv (fun t ↦ f t y)) s) :
    HasDerivAt (fun t ↦ saturationSpeed φ f t y u)
      ((u / φ) * deriv (deriv (fun t ↦ f t y)) s) s := by
  have heq : (fun t ↦ saturationSpeed φ f t y u) = fun t ↦ (u / φ) * deriv (fun x ↦ f x y) t :=
    funext fun t ↦ saturationSpeed_def φ f t y u
  rw [heq]; exact hd.hasDerivAt.const_mul (u / φ)

/-- Saturation derivative identity $\partial_s \lambda_s(s, y, u) =
(u / \varphi) \partial_s^2 f(s, y)$. -/
theorem deriv_saturationSpeed (φ : ℝ) (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u : ℝ) :
    deriv (fun t ↦ saturationSpeed φ f t y u) s =
      (u / φ) * deriv (deriv (fun t ↦ f t y)) s := by
  have heq : (fun t ↦ saturationSpeed φ f t y u) = fun t ↦ (u / φ) * deriv (fun x ↦ f x y) t :=
    funext fun t ↦ saturationSpeed_def φ f t y u
  rw [heq, deriv_const_mul_field]

/-- Coordinate bridge identifying `stateVec` of `stateTangent 1 0 0` with
`saturationEigenvector m`. -/
@[simp, grind =] theorem stateVec_one_zero_zero :
    stateVec (1 : ℝ) (0 : Fin m → ℝ) 0 = saturationEigenvector m := by
  ext j; refine Fin.cases (by simp) (fun i ↦ ?_) j
  rw [saturationEigenvector_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
  exact Fin.lastCases (by rw [Fin.succ_last, stateVec_last])
    (fun k ↦ by rw [stateVec_castSucc_succ, Pi.zero_apply]) i

/-- Directional Fréchet derivative of `saturationSpeed` on `StateSpace m` along the saturation
eigenvector `stateTangent 1 0 0`: when $(s, y) \mapsto \partial_s f(s, y)$ is jointly
differentiable at $(s, y)$, $D \lambda_s(s, y, u)(1, 0, 0) = (u / \varphi) \partial_s^2 f(s, y)$. -/
theorem fderiv_saturationSpeed_stateTangent (φ : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin m)} (u : ℝ)
    (hg : DifferentiableAt ℝ
      (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ deriv (fun x ↦ f x q.2) q.1) (s, y)) :
    fderiv ℝ (fun p : StateSpace m ↦ saturationSpeed φ f p.1 p.2.1 p.2.2) (s, y, u)
        (stateTangent 1 0 0) =
      (u / φ) * deriv (deriv (fun t ↦ f t y)) s := by
  have hu_div : HasFDerivAt (fun p : StateSpace m ↦ p.2.2 / φ) (φ⁻¹ • stateUProj m) (s, y, u) := by
    simpa [stateUProj, div_eq_inv_mul] using
      ((stateUProj m).hasFDerivAt (x := (s, y, u))).const_mul φ⁻¹
  have hg_comp : HasFDerivAt
      ((fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ deriv (fun x ↦ f x q.2) q.1) ∘ stateSyProj m)
      ((fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ deriv (fun x ↦ f x q.2) q.1)
        (s, y)).comp (stateSyProj m)) (s, y, u) :=
    hg.hasFDerivAt.comp (s, y, u) (stateSyProj m).hasFDerivAt
  have heq : (fun p : StateSpace m ↦ saturationSpeed φ f p.1 p.2.1 p.2.2) =
      fun p : StateSpace m ↦ (p.2.2 / φ) *
        (((fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ deriv (fun x ↦ f x q.2) q.1) ∘
          stateSyProj m) p) := funext fun p ↦ saturationSpeed_def φ f p.1 p.2.1 p.2.2
  rw [heq, (hu_div.fun_mul hg_comp).fderiv]
  have hproj : stateSyProj m (stateTangent 1 0 0) = (1, 0) := by ext <;> simp [stateSyProj]
  simp only [stateUProj, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', stateTangent_snd_snd, smul_eq_mul, mul_zero, add_zero, hproj,
    TauCeti.fderiv_apply_mk_one_zero hg]

/-- For a compositional S-shaped fractional flow, the open-interval portion of
`saturationInflectionLocus` is the exact graph $s = s^*(y)$. -/
theorem saturationInflectionLocus_inter_Ioo_eq_graph
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {sStar : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsParamSShapedFlow f sStar) :
    {p : ℝ × EuclideanSpace ℝ (Fin m) | p.1 ∈ Ioo 0 1} ∩ saturationInflectionLocus f =
      {p | p.1 = sStar p.2} := by
  ext ⟨s, y⟩; simp only [mem_inter_iff, mem_ofPred_eq, mem_saturationInflectionLocus_iff]
  refine ⟨fun ⟨hs, hd⟩ ↦ (hf.deriv2_eq_zero_iff y hs).1 hd, ?_⟩
  rintro rfl; exact ⟨hf.sStar_mem_Ioo y, hf.deriv2_inflection_eq_zero y⟩

/-- Parametrized codimension-1 graph form of the interior saturation inflection locus:
$\{(s, y) \in (0, 1) \times \mathbb{R}^m : \partial_s^2 f(s, y) = 0\} =
\mathrm{range}(y \mapsto (s^*(y), y))$. -/
theorem saturationInflectionLocus_inter_Ioo_eq_range_sStar_graph
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {sStar : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsParamSShapedFlow f sStar) :
    {p : ℝ × EuclideanSpace ℝ (Fin m) | p.1 ∈ Ioo 0 1} ∩ saturationInflectionLocus f =
      range (fun y ↦ (sStar y, y)) := by
  rw [saturationInflectionLocus_inter_Ioo_eq_graph hf]
  ext ⟨s, y⟩; simp only [mem_ofPred_eq, mem_range, Prod.mk.injEq]
  exact ⟨fun hs ↦ ⟨y, hs.symm, rfl⟩, fun ⟨y', hs, hy⟩ ↦ hy ▸ hs.symm⟩

/-- When a compositional S-shaped fractional flow $f$ does not depend on composition $y$, the
interior saturation inflection locus reduces to the constant-saturation hyperplane
$s = s^*(0)$. -/
theorem saturationInflectionLocus_inter_Ioo_eq_hyperplane_of_y_indep
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {sStar : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsParamSShapedFlow f sStar) (hindep : ∀ s y₁ y₂, f s y₁ = f s y₂) :
    {p : ℝ × EuclideanSpace ℝ (Fin m) | p.1 ∈ Ioo 0 1} ∩ saturationInflectionLocus f =
      {p | p.1 = sStar 0} := by
  rw [saturationInflectionLocus_inter_Ioo_eq_graph hf]; ext ⟨s, y⟩; simp only [mem_ofPred_eq]
  have hf_eq : (fun t ↦ f t y) = fun t ↦ f t 0 := funext fun t ↦ hindep t y 0
  rw [(hf.apply y).inflection_unique (hf_eq ▸ hf.apply 0)]

private lemma isInvertible_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_ <;> (ext; simp [inv_mul_cancel₀ hL])

/-- Implicit-function $C^n$ smoothness of the saturation inflection locus $s^*(y)$ at $y_0$: for a
compositional S-shaped fractional flow, if $(y, s) \mapsto \partial_s^2 f(s, y)$ is $C^n$ ($n \neq
0$) at $(y_0, s^*(y_0))$ and $\partial_s^3 f(s^*(y_0), y_0) \neq 0$, then $s^*$ is $C^n$ at
$y_0$. -/
theorem contDiffAt_sStar_of_deriv3_ne_zero
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {sStar : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsParamSShapedFlow f sStar) {n : ℕ∞ω} (hn : n ≠ 0) {y₀ : EuclideanSpace ℝ (Fin m)}
    (hF₂ : ContDiffAt ℝ n
      (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ deriv (deriv (fun t ↦ f t q.1)) q.2)
      (y₀, sStar y₀))
    (hd3 : deriv (deriv (deriv (fun t ↦ f t y₀))) (sStar y₀) ≠ 0) :
    ContDiffAt ℝ n sStar y₀ := by
  let F₂ : EuclideanSpace ℝ (Fin m) × ℝ → ℝ := fun q ↦ deriv (deriv (fun t ↦ f t q.1)) q.2
  have hF₂' : ContDiffAt ℝ n F₂ (y₀, sStar y₀) := hF₂
  have hL1 : (fderiv ℝ F₂ (y₀, sStar y₀) ∘L
      ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) ℝ) 1 ≠ 0 := by
    rw [← TauCeti.fderiv_slice_right (hF₂'.hasStrictFDerivAt_fderiv hn).differentiableAt]
    exact hd3
  have hinv := isInvertible_of_apply_one_ne_zero hL1
  let ψ := hF₂'.implicitFunction hn hinv
  have hψ_cd : ContDiffAt ℝ n ψ y₀ := hF₂'.contDiffAt_implicitFunction hn hinv
  have hψ_self : ψ y₀ = sStar y₀ := hF₂'.implicitFunction_apply_self hn hinv
  have hψ_mem : ∀ᶠ y in 𝓝 y₀, ψ y ∈ Ioo 0 1 :=
    hψ_cd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (hψ_self.symm ▸ hf.sStar_mem_Ioo y₀))
  have heq : sStar =ᶠ[𝓝 y₀] ψ := by
    filter_upwards [hψ_mem, hF₂'.eventually_apply_implicitFunction hn hinv] with y hy_mem hy_eq
    dsimp only [F₂] at hy_eq; rw [hf.deriv2_inflection_eq_zero y₀] at hy_eq
    exact ((hf.deriv2_eq_zero_iff y hy_mem).mp hy_eq).symm
  exact hψ_cd.congr_of_eventuallyEq heq

/-- Local $C^n$ smoothness of the codimension-1 saturation inflection graph embedding
$y \mapsto (s^*(y), y)$ at $y_0$ when $\partial_s^3 f(s^*(y_0), y_0) \neq 0$. -/
theorem contDiffAt_sStar_graph_of_deriv3_ne_zero
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {sStar : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsParamSShapedFlow f sStar) {n : ℕ∞ω} (hn : n ≠ 0) {y₀ : EuclideanSpace ℝ (Fin m)}
    (hF₂ : ContDiffAt ℝ n
      (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ deriv (deriv (fun t ↦ f t q.1)) q.2)
      (y₀, sStar y₀))
    (hd3 : deriv (deriv (deriv (fun t ↦ f t y₀))) (sStar y₀) ≠ 0) :
    ContDiffAt ℝ n (fun y ↦ (sStar y, y)) y₀ :=
  (contDiffAt_sStar_of_deriv3_ne_zero hf hn hF₂ hd3).prodMk contDiffAt_id

/-- Global $C^n$ smoothness of $s^* : \mathbb{R}^m \to \mathbb{R}$ when $(y, s) \mapsto
\partial_s^2 f(s, y)$ is $C^n$ ($n \neq 0$) along the inflection graph and $\partial_s^3 f$ never
vanishes on $\mathcal{I}_s$. -/
theorem contDiff_sStar_of_deriv3_ne_zero
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {sStar : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsParamSShapedFlow f sStar) {n : ℕ∞ω} (hn : n ≠ 0)
    (hF₂ : ∀ y₀, ContDiffAt ℝ n
      (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ deriv (deriv (fun t ↦ f t q.1)) q.2)
      (y₀, sStar y₀))
    (hd3 : ∀ y₀, deriv (deriv (deriv (fun t ↦ f t y₀))) (sStar y₀) ≠ 0) :
    ContDiff ℝ n sStar :=
  contDiff_iff_contDiffAt.mpr fun y₀ ↦ contDiffAt_sStar_of_deriv3_ne_zero hf hn (hF₂ y₀) (hd3 y₀)

/-- Global $C^n$ smoothness of the codimension-1 saturation inflection graph parametrization
$y \mapsto (s^*(y), y)$ when $\partial_s^3 f(s^*(y), y) \neq 0$ for every $y \in \mathbb{R}^m$. -/
theorem contDiff_sStar_graph_of_deriv3_ne_zero
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {sStar : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsParamSShapedFlow f sStar) {n : ℕ∞ω} (hn : n ≠ 0)
    (hF₂ : ∀ y₀, ContDiffAt ℝ n
      (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ deriv (deriv (fun t ↦ f t q.1)) q.2)
      (y₀, sStar y₀))
    (hd3 : ∀ y₀, deriv (deriv (deriv (fun t ↦ f t y₀))) (sStar y₀) ≠ 0) :
    ContDiff ℝ n (fun y ↦ (sStar y, y)) :=
  contDiff_iff_contDiffAt.mpr fun y₀ ↦
    contDiffAt_sStar_graph_of_deriv3_ne_zero hf hn (hF₂ y₀) (hd3 y₀)

end SaturationInflection

/-! ### Chemical Eigenvalue Gradient, Repaired Inflection Weight, and $\mathcal{C}_s$ Barrier -/

section ChemicalInflection

variable {m : ℕ}

private lemma sum_fin_add_two_local (g : Fin (m + 2) → ℝ) :
    ∑ j : Fin (m + 2), g j = g 0 + (∑ k : Fin m, g k.succ.castSucc) + g (Fin.last (m + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp_rw [Fin.succ_castSucc, Fin.succ_last, add_assoc]

private lemma euclideanSpace_eq_sum_single_local (w : EuclideanSpace ℝ (Fin m)) :
    w = ∑ k : Fin m, w k • EuclideanSpace.single k (1 : ℝ) := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

private lemma clm_apply_euclideanSpace_local (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    L w = ∑ k : Fin m, L (EuclideanSpace.single k 1) * w.ofLp k := by
  conv_lhs => rw [euclideanSpace_eq_sum_single_local w]
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [L.map_smul, smul_eq_mul, mul_comm]

private lemma fderiv_real_apply_local (g : ℝ → ℝ) (t r₁ : ℝ) :
    fderiv ℝ g t r₁ = r₁ * deriv g t := by
  conv_lhs => rw [← mul_one r₁, ← smul_eq_mul]
  rw [map_smul, smul_eq_mul, deriv]

/-- Continuous linear functional on `StateSpace m` contracting a tangent vector with a block
covector `w : Fin (m + 2) → ℝ`. -/
def stateVecCLM (w : Fin (m + 2) → ℝ) : StateSpace m →L[ℝ] ℝ :=
  w 0 • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ) +
    (∑ k : Fin m, w k.succ.castSucc •
      (EuclideanSpace.proj k).comp
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ)))) +
    w (Fin.last (m + 1)) •
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ)))

/-- Definitional unfolding of `stateVecCLM`. -/
theorem stateVecCLM_def (w : Fin (m + 2) → ℝ) :
    stateVecCLM w =
      w 0 • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ) +
        (∑ k : Fin m, w k.succ.castSucc •
          (EuclideanSpace.proj k).comp
            ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ)))) +
        w (Fin.last (m + 1)) •
          ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m) × ℝ))) := by rfl

/-- Evaluation of `stateVecCLM w` on a tangent state `r` as the block dot product with
`stateVec r.1 r.2.1 r.2.2`. -/
@[simp, grind =] theorem stateVecCLM_apply (w : Fin (m + 2) → ℝ) (r : StateSpace m) :
    stateVecCLM w r = w ⬝ᵥ stateVec r.1 r.2.1 r.2.2 := by
  rw [stateVecCLM_def, dotProduct, sum_fin_add_two_local]; simp [smul_eq_mul]

/-- Exact state-space gradient $\nabla \lambda_\Lambda(s, y, u)$ in block coordinates
`Fin (m + 2) → ℝ` for the chemical characteristic wave speed
$\lambda_\Lambda(s, y, u) = (u / \varphi) (f(s, y) - \Lambda(s, y)) / (s - \Lambda(s, y))$. -/
def chemicalSpeedGrad (φ : ℝ) (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u : ℝ) : Fin (m + 2) → ℝ :=
  stateVec
    ((saturationSpeed φ f s y u - chemicalSpeed φ f s y u (Λ s y)) / (s - Λ s y) -
      (u / φ) * ((s - f s y) / (s - Λ s y) ^ 2) * deriv (fun t ↦ Λ t y) s)
    (fun k ↦ (u / φ) * (fderiv ℝ (f s) y (EuclideanSpace.single k 1) / (s - Λ s y) -
      ((s - f s y) / (s - Λ s y) ^ 2) * fderiv ℝ (Λ s) y (EuclideanSpace.single k 1)))
    ((f s y - Λ s y) / (φ * (s - Λ s y)))

/-- Definitional unfolding of `chemicalSpeedGrad`. -/
theorem chemicalSpeedGrad_def (φ : ℝ) (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u : ℝ) :
    chemicalSpeedGrad φ f Λ s y u =
      stateVec
        ((saturationSpeed φ f s y u - chemicalSpeed φ f s y u (Λ s y)) / (s - Λ s y) -
          (u / φ) * ((s - f s y) / (s - Λ s y) ^ 2) * deriv (fun t ↦ Λ t y) s)
        (fun k ↦ (u / φ) * (fderiv ℝ (f s) y (EuclideanSpace.single k 1) / (s - Λ s y) -
          ((s - f s y) / (s - Λ s y) ^ 2) * fderiv ℝ (Λ s) y (EuclideanSpace.single k 1)))
        ((f s y - Λ s y) / (φ * (s - Λ s y))) := by rfl

/-- Saturation component of `chemicalSpeedGrad` at index `0`. -/
@[simp, grind =] theorem chemicalSpeedGrad_zero (φ : ℝ) (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u : ℝ) :
    chemicalSpeedGrad φ f Λ s y u 0 =
      (saturationSpeed φ f s y u - chemicalSpeed φ f s y u (Λ s y)) / (s - Λ s y) -
        (u / φ) * ((s - f s y) / (s - Λ s y) ^ 2) * deriv (fun t ↦ Λ t y) s := by
  simp [chemicalSpeedGrad_def]

/-- Composition component of `chemicalSpeedGrad` at `k.castSucc.succ`. -/
@[simp, grind =] theorem chemicalSpeedGrad_castSucc_succ (φ : ℝ)
    (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u : ℝ)
    (k : Fin m) :
    chemicalSpeedGrad φ f Λ s y u k.castSucc.succ =
      (u / φ) * (fderiv ℝ (f s) y (EuclideanSpace.single k 1) / (s - Λ s y) -
        ((s - f s y) / (s - Λ s y) ^ 2) * fderiv ℝ (Λ s) y (EuclideanSpace.single k 1)) := by
  simp [chemicalSpeedGrad_def]

/-- Composition component of `chemicalSpeedGrad` at `k.succ.castSucc`. -/
theorem chemicalSpeedGrad_middle (φ : ℝ) (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u : ℝ) (k : Fin m) :
    chemicalSpeedGrad φ f Λ s y u k.succ.castSucc =
      (u / φ) * (fderiv ℝ (f s) y (EuclideanSpace.single k 1) / (s - Λ s y) -
        ((s - f s y) / (s - Λ s y) ^ 2) * fderiv ℝ (Λ s) y (EuclideanSpace.single k 1)) := by simp

/-- Darcy-velocity component of `chemicalSpeedGrad` at `Fin.last (m + 1)`. -/
@[simp, grind =] theorem chemicalSpeedGrad_last (φ : ℝ) (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u : ℝ) :
    chemicalSpeedGrad φ f Λ s y u (Fin.last (m + 1)) = (f s y - Λ s y) / (φ * (s - Λ s y)) := by
  simp [chemicalSpeedGrad_def]

/-- For nonzero Darcy velocity $u \neq 0$, the velocity component of `chemicalSpeedGrad` equals
$\lambda_\Lambda / u$. -/
theorem chemicalSpeedGrad_last_eq_div (φ : ℝ) (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) {u : ℝ} (hu : u ≠ 0) :
    chemicalSpeedGrad φ f Λ s y u (Fin.last (m + 1)) = chemicalSpeed φ f s y u (Λ s y) / u := by
  rw [chemicalSpeedGrad_last, chemicalSpeed_def]; field_simp

private lemma hasFDerivAt_state_uncurry {g : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin m)} {u : ℝ}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (s, y)) :
    HasFDerivAt (fun p : StateSpace m ↦ g p.1 p.2.1)
      ((fderiv ℝ (Function.uncurry g) (s, y)).comp (stateSyProj m)) (s, y, u) :=
  show HasFDerivAt (Function.uncurry g ∘ stateSyProj m) _ (s, y, u) from
    hg.hasFDerivAt.comp (s, y, u) (stateSyProj m).hasFDerivAt

private lemma fderiv_state_uncurry_apply {g : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin m)}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (s, y)) (r : StateSpace m) :
    ((fderiv ℝ (Function.uncurry g) (s, y)).comp (stateSyProj m)) r =
      r.1 * deriv (fun t ↦ g t y) s +
        ∑ k : Fin m, fderiv ℝ (g s) y (EuclideanSpace.single k 1) * r.2.1.ofLp k := by
  have hsplit := TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hg (r.1, r.2.1)
  simp only [Function.uncurry_apply_pair] at hsplit
  simp only [stateSyProj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hsplit,
    fderiv_real_apply_local (fun x ↦ g x y) s r.1,
    clm_apply_euclideanSpace_local (fderiv ℝ (g s) y) r.2.1]

/-- Exact Fréchet derivative of the chemical characteristic speed
$p \mapsto \lambda_\Lambda(p_s, p_y, p_u)$ at $(s, y, u)$ represented by `chemicalSpeedGrad`. -/
theorem hasFDerivAt_chemicalSpeed (φ : ℝ) {f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin m)} (u : ℝ) (hsΛ : s ≠ Λ s y)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (s, y))
    (hΛ : DifferentiableAt ℝ (Function.uncurry Λ) (s, y)) :
    HasFDerivAt (fun p : StateSpace m ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 (Λ p.1 p.2.1))
      (stateVecCLM (chemicalSpeedGrad φ f Λ s y u)) (s, y, u) := by
  have hsub : s - Λ s y ≠ 0 := sub_ne_zero.2 hsΛ
  have hu_div : HasFDerivAt (fun p : StateSpace m ↦ p.2.2 / φ) (φ⁻¹ • stateUProj m) (s, y, u) := by
    simpa [stateUProj, div_eq_inv_mul] using
      ((stateUProj m).hasFDerivAt (x := (s, y, u))).const_mul φ⁻¹
  have hf_st := hasFDerivAt_state_uncurry (u := u) hf
  have hΛ_st := hasFDerivAt_state_uncurry (u := u) hΛ
  have hnum := hf_st.sub hΛ_st
  have hden := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ)
      (F := EuclideanSpace ℝ (Fin m) × ℝ) (p := (s, y, u))).sub hΛ_st
  have hquot : HasFDerivAt
      (fun p : StateSpace m ↦ (f p.1 p.2.1 - Λ p.1 p.2.1) * (p.1 - Λ p.1 p.2.1)⁻¹) _ (s, y, u) :=
    hnum.mul ((hasFDerivAt_inv hsub).comp (s, y, u) hden)
  have heq : (fun p : StateSpace m ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 (Λ p.1 p.2.1)) =
      fun p : StateSpace m ↦
        (p.2.2 / φ) * ((f p.1 p.2.1 - Λ p.1 p.2.1) * (p.1 - Λ p.1 p.2.1)⁻¹) :=
    funext fun p ↦ by rw [chemicalSpeed_def, div_eq_mul_inv (f p.1 p.2.1 - Λ p.1 p.2.1)]
  rw [heq]; refine (hu_div.mul hquot).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨r₁, w, rᵤ⟩
  rw [stateVecCLM_apply, dotProduct, sum_fin_add_two_local]
  simp only [stateUProj, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Pi.sub_apply, smul_eq_mul,
    fderiv_state_uncurry_apply hf (r₁, w, rᵤ), fderiv_state_uncurry_apply hΛ (r₁, w, rᵤ),
    chemicalSpeedGrad_zero, chemicalSpeedGrad_middle, chemicalSpeedGrad_last,
    stateVec_zero, stateVec_middle, stateVec_last, saturationSpeed_def, chemicalSpeed_def]
  set S_f := ∑ k : Fin m, (fderiv ℝ (f s) y) (EuclideanSpace.single k 1) * w.ofLp k
  set S_Λ := ∑ k : Fin m, (fderiv ℝ (Λ s) y) (EuclideanSpace.single k 1) * w.ofLp k
  have hsum : ∑ k : Fin m,
      (u / φ) * ((fderiv ℝ (f s) y) (EuclideanSpace.single k 1) / (s - Λ s y) -
        ((s - f s y) / (s - Λ s y) ^ 2) *
          (fderiv ℝ (Λ s) y) (EuclideanSpace.single k 1)) * w.ofLp k =
      (u / φ) * (S_f / (s - Λ s y) - ((s - f s y) / (s - Λ s y) ^ 2) * S_Λ) := by
    dsimp only [S_f, S_Λ]
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  by_cases hφ0 : φ = 0
  · subst hφ0; simp
  · field_simp [hsub, hφ0]; ring

/-- Directional Fréchet derivative of `chemicalSpeed` at `(s, y, u)` applied to
`(r₁, WithLp.toLp 2 v, rᵤ)` equals the block dot product with `chemicalSpeedGrad`. -/
theorem fderiv_chemicalSpeed_apply (φ : ℝ) {f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin m)} (u : ℝ) (hsΛ : s ≠ Λ s y)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (s, y))
    (hΛ : DifferentiableAt ℝ (Function.uncurry Λ) (s, y)) (r₁ : ℝ) (v : Fin m → ℝ) (rᵤ : ℝ) :
    fderiv ℝ (fun p : StateSpace m ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 (Λ p.1 p.2.1))
        (s, y, u) (r₁, WithLp.toLp 2 v, rᵤ) =
      chemicalSpeedGrad φ f Λ s y u ⬝ᵥ stateVec r₁ v rᵤ := by
  rw [(hasFDerivAt_chemicalSpeed φ u hsΛ hf hΛ).fderiv, stateVecCLM_apply]

/-- Repaired chemical inflection weight covector
$w(s, y, u) = P(\lambda_\Lambda)^T \nabla \lambda_\Lambda(s, y, u) \in \mathbb{R}^m$ governing the
directional derivative of $\lambda_\Lambda$ along a lifted right eigenvector
$P(\lambda_\Lambda) v$. -/
def chemInflectionWeight (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u : ℝ) : Fin m → ℝ :=
  (rightLiftMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u (Λ s y)))ᵀ *ᵥ
    chemicalSpeedGrad φ f Λ s y u

/-- Definitional unfolding of `chemInflectionWeight`. -/
theorem chemInflectionWeight_def (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u : ℝ) :
    chemInflectionWeight φ rw ro rr f Λ s y u =
      (rightLiftMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u (Λ s y)))ᵀ *ᵥ
        chemicalSpeedGrad φ f Λ s y u := by rfl

/-- Componentwise expansion of `chemInflectionWeight` in terms of `rightLiftCoeffB`,
`rightLiftCoeffA`, and `chemicalSpeedGrad`. -/
@[simp, grind =] theorem chemInflectionWeight_apply (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u : ℝ)
    (k : Fin m) :
    chemInflectionWeight φ rw ro rr f Λ s y u k =
      rightLiftCoeffB φ rw ro rr f s y u (chemicalSpeed φ f s y u (Λ s y)) k *
        chemicalSpeedGrad φ f Λ s y u 0 +
      chemicalSpeedGrad φ f Λ s y u k.castSucc.succ +
      rightLiftCoeffA φ rw ro rr f s y u (chemicalSpeed φ f s y u (Λ s y)) k *
        chemicalSpeedGrad φ f Λ s y u (Fin.last (m + 1)) := by
  rw [chemInflectionWeight_def, mulVec, dotProduct, sum_fin_add_two_local]
  simp only [transpose_apply, rightLiftMatrix_zero, rightLiftMatrix_middle, rightLiftMatrix_last,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.succ_castSucc]

/-- Repaired directional derivative formula along a lifted chemical right eigenvector
$r = P(\lambda_\Lambda) v$: $D \lambda_\Lambda(s, y, u)(r) = w(s, y, u) \cdot v$. -/
theorem fderiv_chemicalSpeed_rightLiftMatrix (φ : ℝ)
    (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    {f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {s : ℝ} {y : EuclideanSpace ℝ (Fin m)} (u : ℝ)
    (hsΛ : s ≠ Λ s y) (hf : DifferentiableAt ℝ (Function.uncurry f) (s, y))
    (hΛ : DifferentiableAt ℝ (Function.uncurry Λ) (s, y)) (v : Fin m → ℝ) :
    let rVec := rightLiftMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u (Λ s y)) *ᵥ v
    fderiv ℝ (fun p : StateSpace m ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 (Λ p.1 p.2.1))
        (s, y, u) (rVec 0, WithLp.toLp 2 v, rVec (Fin.last (m + 1))) =
      chemInflectionWeight φ rw ro rr f Λ s y u ⬝ᵥ v := by
  intro rVec; rw [fderiv_chemicalSpeed_apply φ u hsΛ hf hΛ]
  have hrVec : stateVec (rVec 0) v (rVec (Fin.last (m + 1))) = rVec := by
    conv_rhs => rw [eq_stateVec rVec]
    congr 1; ext k; dsimp only [rVec]; rw [rightLiftMatrix_mulVec, stateVec_middle]
  rw [hrVec, chemInflectionWeight_def]; dsimp only [rVec]; rw [dotProduct_mulVec, mulVec_transpose]

/-- Repaired $\mathcal{C}_s$ barrier theorem: at any fixed-point state $f(s, y) = s$ with
$\varphi \neq 0$, $u \neq 0$, $s \neq \Lambda(s, y)$, stationary rock adsorption
$\forall j,\, D_y \rho_{rj}(y) = 0$, and nondegenerate flux elimination pivot
$\nu_{\mathrm{last}}(y) \neq 0$, every right eigenvector $r$ of `pencilMatrix` at
$\lambda_{\Lambda(s, y)}$ annihilates the Fréchet derivative of $\lambda_\Lambda$. -/
theorem fderiv_chemicalSpeed_eq_zero_on_cs {φ u s : ℝ}
    {rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ}
    {f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {y : EuclideanSpace ℝ (Fin m)} {r : StateSpace m}
    (hφ : φ ≠ 0) (hu : u ≠ 0) (hsΛ : s ≠ Λ s y) (hfs : f s y = s)
    (hrr : ∀ j, fderiv ℝ (fun z ↦ rr z j) y = 0) (hν : elimNu rw ro y (Fin.last (m + 1)) ≠ 0)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (s, y))
    (hΛ : DifferentiableAt ℝ (Function.uncurry Λ) (s, y))
    (hr : pencilMatrix φ rw ro rr f s y u (chemicalSpeed φ f s y u (Λ s y)) *ᵥ
      stateVec r.1 r.2.1 r.2.2 = 0) :
    fderiv ℝ (fun p : StateSpace m ↦ chemicalSpeed φ f p.1 p.2.1 p.2.2 (Λ p.1 p.2.1))
        (s, y, u) r = 0 := by
  set lam := chemicalSpeed φ f s y u (Λ s y)
  have hsub : s - Λ s y ≠ 0 := sub_ne_zero.2 hsΛ
  have hlam : lam = u / φ := by
    dsimp only [lam]; rw [chemicalSpeed_def, hfs, div_self hsub, mul_one]
  have hξ₂ : xi2 φ f s y u lam = 0 := by
    dsimp only [lam]; rw [xi2_chemicalSpeed f y u hφ hsΛ, hfs, sub_self, mul_zero, zero_div]
  have hξ₃ : xi3 φ f s y u lam = 0 := by
    dsimp only [lam]; rw [xi3_chemicalSpeed f y u hφ hsΛ, hfs, sub_self, mul_zero, zero_div]
  have hlast_zero :
      ((step2Matrix rw ro y * step1Matrix rw ro y * pencilMatrix φ rw ro rr f s y u lam) *ᵥ
        stateVec r.1 r.2.1 r.2.2) (Fin.last (m + 1)) = 0 := by
    rw [← mulVec_mulVec, hr, mulVec_zero, Pi.zero_apply]
  rw [mulVec, dotProduct, sum_fin_add_two_local, step2_step1_pencilMatrix_last_zero,
    step2_step1_pencilMatrix_last_last] at hlast_zero
  have hmid_zero : ∑ k : Fin m,
      (step2Matrix rw ro y * step1Matrix rw ro y * pencilMatrix φ rw ro rr f s y u lam)
        (Fin.last (m + 1)) k.succ.castSucc * stateVec r.1 r.2.1 r.2.2 k.succ.castSucc = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [step2_step1_pencilMatrix_last_middle, hξ₂, hξ₃,
      elimPi_eq_zero_of_fderiv_eq_zero φ rw ro hrr]; ring
  rw [hmid_zero, stateVec_last] at hlast_zero
  simp only [zero_mul, add_zero, zero_add] at hlast_zero
  have hru : r.2.2 = 0 := (mul_eq_zero.1 hlast_zero).resolve_left hν
  have hex_jump : ∃ i : Fin (m + 2), rhoJump rw ro y i ≠ 0 := by
    by_contra hno; push Not at hno
    have h0 : rw y 0 = ro y 0 := sub_eq_zero.1 (by rw [← rhoJump_def]; exact hno 0)
    have hl : rw y (Fin.last (m + 1)) = ro y (Fin.last (m + 1)) :=
      sub_eq_zero.1 (by rw [← rhoJump_def]; exact hno (Fin.last (m + 1)))
    apply hν; rw [elimNu_def, h0, hl]; ring
  obtain ⟨i, hρi⟩ := hex_jump
  have hri := congrFun hr i
  rw [mulVec, dotProduct, sum_fin_add_two_local] at hri
  simp only [pencilMatrix_zero, pencilMatrix_middle, pencilMatrix_last,
    stateVec_zero, stateVec_middle, stateVec_last, hξ₂, hξ₃, hrr i, hru,
    zero_apply, mul_zero, zero_mul, add_zero, zero_add, sub_zero, Pi.zero_apply] at hri
  have hsum_fy :
      ∑ k : Fin m, u * rhoJump rw ro y i *
          (fderiv ℝ (f s) y) (EuclideanSpace.single k 1) * r.2.1.ofLp k =
        u * rhoJump rw ro y i * fderiv ℝ (f s) y r.2.1 := by
    rw [clm_apply_euclideanSpace_local (fderiv ℝ (f s) y) r.2.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_fy, xi1_def, hlam, mul_div_cancel₀ u hφ] at hri
  have hfac_i : (u * rhoJump rw ro y i) *
      ((deriv (fun t ↦ f t y) s - 1) * r.1 + fderiv ℝ (f s) y r.2.1) = 0 := by linarith [hri]
  have htan : (deriv (fun t ↦ f t y) s - 1) * r.1 + fderiv ℝ (f s) y r.2.1 = 0 :=
    (mul_eq_zero.1 hfac_i).resolve_left (mul_ne_zero hu hρi)
  rw [(hasFDerivAt_chemicalSpeed φ u hsΛ hf hΛ).fderiv, stateVecCLM_apply, dotProduct,
    sum_fin_add_two_local]
  simp only [chemicalSpeedGrad_zero, chemicalSpeedGrad_middle, chemicalSpeedGrad_last,
    stateVec_zero, stateVec_middle, stateVec_last, hfs, sub_self, zero_div, mul_zero, zero_mul,
    sub_zero, hru, add_zero, saturationSpeed_def, chemicalSpeed_def, div_self hsub, mul_one]
  have hsum_grad :
      ∑ k : Fin m, (u / φ) *
          ((fderiv ℝ (f s) y) (EuclideanSpace.single k 1) / (s - Λ s y)) * r.2.1.ofLp k =
        (u / φ) / (s - Λ s y) * fderiv ℝ (f s) y r.2.1 := by
    rw [clm_apply_euclideanSpace_local (fderiv ℝ (f s) y) r.2.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_grad]
  have hgoal_eq :
      ((u / φ) * deriv (fun t ↦ f t y) s - u / φ) / (s - Λ s y) * r.1 +
          (u / φ) / (s - Λ s y) * fderiv ℝ (f s) y r.2.1 =
        ((u / φ) / (s - Λ s y)) *
          ((deriv (fun t ↦ f t y) s - 1) * r.1 + fderiv ℝ (f s) y r.2.1) := by ring
  rw [hgoal_eq, htan, mul_zero]

end ChemicalInflection

end Papers.arxiv_2207_05625
