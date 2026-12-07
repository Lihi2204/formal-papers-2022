module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.C. Alvarez, J. Bruining, D. Marchesin,
   "Nonlinear wave interactions in geochemical modeling", arXiv:2207.05625 (arXiv:2207.05625v2),
   https://arxiv.org/abs/2207.05625, DOI: https://doi.org/10.1016/j.jde.2022.12.034. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Separation.SeparatedNhds
public import Papers.arxiv_2207_05625.CompositionalFlow
public import Papers.arxiv_2207_05625.EigenpairLifting

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.OrderClosed
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Resonance Coincidence Loci, Disconnected Surfaces, and Smooth Branch Parametrization

Formalization of the resonance subsection ("Resonance", Section 4.1) of
A. C. Alvarez, J. Bruining, and D. Marchesin, *Nonlinear wave interactions in geochemical
modeling* (`arXiv:2207.05625v2`), covering the saturation–chemical coincidence residual
$\mathcal{G}_\Lambda$, the coincidence locus $\Gamma_\Lambda$, the global two-branch decomposition
$\Gamma_\Lambda = \Gamma_{1, \Lambda} \cup \Gamma_{2, \Lambda}$ across the saturation inflection
surface $s = s^*(y)$ for external chemical eigenvalues $\Lambda(y) \notin [0, 1]$, neighborhood
separation (`SeparatedNhds`) and topological disconnection (`¬ IsPreconnected`) of the two
coincidence surfaces, $C^n$ smoothness of the branch maps $y \mapsto s_\Lambda^1(y)$ and
$y \mapsto s_\Lambda^2(y)$ via the Banach-space implicit function theorem, and the comparison
criterion for coinciding chemical characteristic speeds, proved under standard Lean axioms.

Stationary rock adsorption decoupling (Corollary 3) is formalized upstream in
`Papers.arxiv_2207_05625.EigenpairLifting` (`chemPencil_eq_of_fderiv_eq_zero`,
`chemPencil_const_rr`).

## Main declarations

- `coincidenceResidual`, `coincidenceLocus`, `saturationSpeed_eq_chemicalSpeed_iff`,
  `mem_coincidenceLocus_iff_saturationSpeed_eq_chemicalSpeed`: resonance residual
  $\mathcal{G}_\Lambda(s, y)$, coincidence locus $\Gamma_\Lambda$, and speed-equality equivalence.
- `coincidenceLeftBranch`, `coincidenceRightBranch`, `coincidenceLeftLocus`,
  `coincidenceRightLocus`, `coincidenceLocus_slice_eq_pair`, `coincidenceLocus_inter_eq_union`,
  `disjoint_coincidenceLeftLocus_coincidenceRightLocus`, `hasDerivAt_coincidenceResidual`,
  `deriv_coincidenceResidual_ne_zero_of_isParamSShapedFlow`: two-branch decomposition across
  $s^*(y)$, repaired saturation derivative, transversal nonvanishing, and interior emptiness.
- `separatedNhds_coincidenceLeftLocus_coincidenceRightLocus`,
  `separatedNhds_coincidenceLeftLocus_coincidenceRightLocus_of_continuousOn_deriv2`,
  `not_isPreconnected_coincidenceLocus_inter`: neighborhood separation and topological disconnection
  of the lower and upper coincidence surfaces.
- `coincidenceLeftMap`, `coincidenceRightMap`, `contDiffAt_coincidenceLeftMap`,
  `contDiffAt_coincidenceRightMap`, `contDiffAt_coincidenceLeftMap_of_continuousAt_sStar`,
  `contDiffAt_coincidenceRightMap_of_continuousAt_sStar`: totalized branch maps and their $C^n$
  regularity via the implicit function theorem.
- `chemicalSpeed_eq_iff`, `eq_or_eq_of_chemicalSpeed_eq`: comparison of chemical wave speeds.

## Source correspondence

- Source file: `Surfacecomplexx1.tex`, Section 4.1
  ("Resonance", lines 586–628).
- Coincidence residual and locus (Eq. (50), lines 590–594):
  `coincidenceResidual`, `coincidenceLocus`, `saturationSpeed_sub_chemicalSpeed`,
  `saturationSpeed_eq_chemicalSpeed_iff`,
  `mem_coincidenceLocus_iff_saturationSpeed_eq_chemicalSpeed`.
- Stationary rock adsorption (Corollary 3, lines 596–601): formalized in
  `Papers.arxiv_2207_05625.EigenpairLifting` (`chemPencil_eq_of_fderiv_eq_zero`,
  `chemPencil_const_rr`).
- Disconnected two-branch surface decomposition and IFT regularity (Lemma 4,
  Eqs. (51)–(52), lines 604–620):
  `coincidenceLeftBranch`, `coincidenceRightBranch`, `coincidenceLeftLocus`,
  `coincidenceRightLocus`, `coincidenceLocus_slice_eq_pair`, `coincidenceLocus_inter_eq_union`,
  `disjoint_coincidenceLeftLocus_coincidenceRightLocus`, `hasDerivAt_coincidenceResidual`,
  `deriv_coincidenceResidual_eq_add_speed_diff`,
  `deriv_coincidenceResidual_ne_zero_of_isParamSShapedFlow`,
  `coincidenceLocus_cubicBuckleyLeverett_half_eq_empty`,
  `separatedNhds_coincidenceLeftLocus_coincidenceRightLocus`,
  `separatedNhds_coincidenceLeftLocus_coincidenceRightLocus_of_continuousOn_deriv2`,
  `not_isPreconnected_coincidenceLocus_inter`, `coincidenceLeftMap`, `coincidenceRightMap`,
  `contDiffAt_coincidenceLeftMap`, `contDiffAt_coincidenceRightMap`.
- Coincidence between distinct chemical eigenvalues (Lemma 5, lines 623–627):
  `chemicalSpeed_eq_iff`, `eq_or_eq_of_chemicalSpeed_eq`.

## Formalization Notes

- In the proof of Lemma 4 (`Surfacecomplexx1.tex`, line 618), the identity
  $\partial_s \mathcal{G}_{\Lambda_i}(s, y) = \partial_s^2 f(s, y) +
  (\lambda_{\Lambda_i} - \lambda_s) / (s - \Lambda_i)$ omits the rescaling factor $\varphi / u$
  multiplying $\lambda_{\Lambda_i} - \lambda_s$; `hasDerivAt_coincidenceResidual` and
  `deriv_coincidenceResidual_eq_add_speed_diff` establish the exact formula
  $\partial_s \mathcal{G}_\Lambda = \partial_s^2 f - \mathcal{G}_\Lambda / (s - \Lambda) =
  \partial_s^2 f + (\varphi / u) (\lambda_\Lambda - \lambda_s) / (s - \Lambda)$ (which still
  equals $\partial_s^2 f(s, y) \neq 0$ along $\mathcal{G}_\Lambda(s, y) = 0$).
-/

public noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2207_05625

/-! ### 1. Coincidence Residual and Resonance Locus -/

section CoincidenceLocus

variable {m : ℕ}

/-- Resonance coincidence residual
$\mathcal{G}_\Lambda(s, y) = \partial_s f(s, y) - \frac{f(s, y) - \Lambda(s, y)}{s - \Lambda(s, y)}$
measuring the scaled difference between the Buckley–Leverett saturation wave speed and the chemical
characteristic speed associated with $\Lambda(s, y)$. -/
def coincidenceResidual (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  deriv (fun t ↦ f t y) s - (f s y - Λ s y) / (s - Λ s y)

theorem coincidenceResidual_def (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    coincidenceResidual f Λ s y =
      deriv (fun t ↦ f t y) s - (f s y - Λ s y) / (s - Λ s y) := by rfl

/-- For a constant eigenvalue field $\Lambda \equiv c$ away from the singularity $s = c$,
`coincidenceResidual` reduces to $\partial_s f(s, y)$ whenever $f(s, y) = c$. -/
theorem coincidenceResidual_const_self (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    {c s : ℝ} {y : EuclideanSpace ℝ (Fin m)} (hs : s ≠ c) (hf : f s y = c) :
    coincidenceResidual f (fun _ _ ↦ c) s y = deriv (fun t ↦ f t y) s := by
  have _ := hs
  rw [coincidenceResidual_def, hf, sub_self, zero_div, sub_zero]

theorem coincidenceResidual_eq_zero_iff (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    coincidenceResidual f Λ s y = 0 ↔
      deriv (fun t ↦ f t y) s = (f s y - Λ s y) / (s - Λ s y) := by
  rw [coincidenceResidual_def]; exact sub_eq_zero

/-- Away from $s = \Lambda(s, y)$, multiplying `coincidenceResidual` by $s - \Lambda(s, y)$ recovers
the one-dimensional chord-tangency residual `ConservationLaw.chordResidual`. -/
theorem mul_coincidenceResidual_eq_chordResidual (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    {s : ℝ} {y : EuclideanSpace ℝ (Fin m)} (hs : s ≠ Λ s y) :
    (s - Λ s y) * coincidenceResidual f Λ s y =
      ConservationLaw.chordResidual (fun t ↦ f t y) (Λ s y) s := by
  have hsub : s - Λ s y ≠ 0 := sub_ne_zero.2 hs
  rw [coincidenceResidual_def, ConservationLaw.chordResidual_def]; field_simp

/-- Away from $s = \Lambda(s, y)$, `coincidenceResidual` vanishes if and only if
`ConservationLaw.chordResidual` vanishes at $\Lambda(s, y)$. -/
theorem coincidenceResidual_eq_zero_iff_chordResidual_eq_zero
    (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) {s : ℝ} {y : EuclideanSpace ℝ (Fin m)}
    (hs : s ≠ Λ s y) :
    coincidenceResidual f Λ s y = 0 ↔
      ConservationLaw.chordResidual (fun t ↦ f t y) (Λ s y) s = 0 := by
  rw [← mul_coincidenceResidual_eq_chordResidual f Λ hs, mul_eq_zero]
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (sub_ne_zero.2 hs)⟩

/-- Coincidence locus $\Gamma_\Lambda = \{(s, y) : s \in (0, 1) \land s \neq \Lambda(s, y) \land
\mathcal{G}_\Lambda(s, y) = 0\}$ where the saturation and chemical characteristic speeds coincide on
the open saturation interval $(0, 1)$. -/
def coincidenceLocus (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
  {p | p.1 ∈ Ioo 0 1 ∧ p.1 ≠ Λ p.1 p.2 ∧ coincidenceResidual f Λ p.1 p.2 = 0}

theorem coincidenceLocus_def (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) :
    coincidenceLocus f Λ =
      {p | p.1 ∈ Ioo 0 1 ∧ p.1 ≠ Λ p.1 p.2 ∧ coincidenceResidual f Λ p.1 p.2 = 0} := by rfl

@[simp, grind =]
theorem mem_coincidenceLocus_iff {f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin m)} :
    p ∈ coincidenceLocus f Λ ↔
      p.1 ∈ Ioo 0 1 ∧ p.1 ≠ Λ p.1 p.2 ∧ coincidenceResidual f Λ p.1 p.2 = 0 := by rfl

/-- Exact scaling relation $\lambda_s - \lambda_\Lambda = (u / \varphi) \mathcal{G}_\Lambda(s, y)$
between the characteristic speed difference and `coincidenceResidual`. -/
theorem saturationSpeed_sub_chemicalSpeed (φ : ℝ) (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (u : ℝ) :
    saturationSpeed φ f s y u - chemicalSpeed φ f s y u (Λ s y) =
      (u / φ) * coincidenceResidual f Λ s y := by
  rw [saturationSpeed_def, chemicalSpeed_def, coincidenceResidual_def, mul_sub]

/-- For nonzero porosity $\varphi \neq 0$ and Darcy velocity $u \neq 0$, the Buckley–Leverett
saturation speed equals the chemical characteristic speed at $\Lambda(s, y)$ if and only if
`coincidenceResidual` vanishes. -/
theorem saturationSpeed_eq_chemicalSpeed_iff {φ u : ℝ} (hφ : φ ≠ 0) (hu : u ≠ 0)
    (f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    saturationSpeed φ f s y u = chemicalSpeed φ f s y u (Λ s y) ↔
      coincidenceResidual f Λ s y = 0 := by
  rw [← sub_eq_zero, saturationSpeed_sub_chemicalSpeed, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (div_ne_zero hu hφ), fun h ↦ Or.inr h⟩

/-- Characterization of `coincidenceLocus` via equality of characteristic wave speeds
$\lambda_s = \lambda_\Lambda$ when $\varphi \neq 0$ and $u \neq 0$. -/
theorem mem_coincidenceLocus_iff_saturationSpeed_eq_chemicalSpeed {φ u : ℝ}
    (hφ : φ ≠ 0) (hu : u ≠ 0) {f Λ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin m)} :
    p ∈ coincidenceLocus f Λ ↔
      p.1 ∈ Ioo 0 1 ∧ p.1 ≠ Λ p.1 p.2 ∧
        saturationSpeed φ f p.1 p.2 u = chemicalSpeed φ f p.1 p.2 u (Λ p.1 p.2) := by
  rw [mem_coincidenceLocus_iff, saturationSpeed_eq_chemicalSpeed_iff hφ hu]

end CoincidenceLocus

/-! ### 2. Two-Branch Structure of External Coincidence Loci -/

section CoincidenceTwoBranch

variable {m : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
  {sStar : EuclideanSpace ℝ (Fin m) → ℝ}

/-- Lower coincidence saturation branch $s_\Lambda^1(y) \in (0, s^*(y))$ where
$\lambda_s = \lambda_\Lambda$ for a compositional S-shaped fractional flow and an external
eigenvalue $\Lambda \notin [0, 1]$. -/
def coincidenceLeftBranch (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m))
    {Λ : ℝ} (hΛ : Λ < 0 ∨ 1 < Λ) : ℝ :=
  ConservationLaw.chordTangentLeft (hf.apply y) hΛ

theorem coincidenceLeftBranch_def (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {Λ : ℝ} (hΛ : Λ < 0 ∨ 1 < Λ) :
    coincidenceLeftBranch hf y hΛ = ConservationLaw.chordTangentLeft (hf.apply y) hΛ := by rfl

theorem coincidenceLeftBranch_mem (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {Λ : ℝ} (hΛ : Λ < 0 ∨ 1 < Λ) :
    coincidenceLeftBranch hf y hΛ ∈ Ioo 0 (sStar y) := by
  rw [coincidenceLeftBranch_def]; exact ConservationLaw.chordTangentLeft_mem (hf.apply y) hΛ

theorem coincidenceLeftBranch_mem_Ioo (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {Λ : ℝ} (hΛ : Λ < 0 ∨ 1 < Λ) :
    coincidenceLeftBranch hf y hΛ ∈ Ioo 0 1 := by
  rw [coincidenceLeftBranch_def]; exact ConservationLaw.chordTangentLeft_mem_Ioo (hf.apply y) hΛ

/-- Strict inequality $s_\Lambda^1(y) < s^*(y)$ placing the lower coincidence branch strictly below
the saturation inflection point. -/
theorem coincidenceLeftBranch_lt_sStar (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {Λ : ℝ} (hΛ : Λ < 0 ∨ 1 < Λ) :
    coincidenceLeftBranch hf y hΛ < sStar y := by
  rw [coincidenceLeftBranch_def]
  exact ConservationLaw.chordTangentLeft_lt_inflection (hf.apply y) hΛ

theorem coincidenceLeftBranch_ne_lambda (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {Λ : ℝ} (hΛ : Λ < 0 ∨ 1 < Λ) :
    coincidenceLeftBranch hf y hΛ ≠ Λ := by
  rw [coincidenceLeftBranch_def]; exact ConservationLaw.chordTangentLeft_ne_lambda (hf.apply y) hΛ

@[simp, grind =]
theorem coincidenceResidual_coincidenceLeftBranch (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} (y : EuclideanSpace ℝ (Fin m))
    (hΛ : Λ y < 0 ∨ 1 < Λ y) :
    coincidenceResidual f (fun _ y' ↦ Λ y') (coincidenceLeftBranch hf y hΛ) y = 0 := by
  rw [coincidenceResidual_eq_zero_iff, coincidenceLeftBranch_def]
  exact ConservationLaw.chordTangentLeft_div_eq (hf.apply y) hΛ

/-- Upper coincidence saturation branch $s_\Lambda^2(y) \in (s^*(y), 1)$ where
$\lambda_s = \lambda_\Lambda$ for a compositional S-shaped fractional flow and an external
eigenvalue $\Lambda \notin [0, 1]$. -/
def coincidenceRightBranch (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m))
    {Λ : ℝ} (hΛ : Λ < 0 ∨ 1 < Λ) : ℝ :=
  ConservationLaw.chordTangentRight (hf.apply y) hΛ

theorem coincidenceRightBranch_def (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {Λ : ℝ} (hΛ : Λ < 0 ∨ 1 < Λ) :
    coincidenceRightBranch hf y hΛ = ConservationLaw.chordTangentRight (hf.apply y) hΛ := by rfl

theorem coincidenceRightBranch_mem (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {Λ : ℝ} (hΛ : Λ < 0 ∨ 1 < Λ) :
    coincidenceRightBranch hf y hΛ ∈ Ioo (sStar y) 1 := by
  rw [coincidenceRightBranch_def]; exact ConservationLaw.chordTangentRight_mem (hf.apply y) hΛ

theorem coincidenceRightBranch_mem_Ioo (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {Λ : ℝ} (hΛ : Λ < 0 ∨ 1 < Λ) :
    coincidenceRightBranch hf y hΛ ∈ Ioo 0 1 := by
  rw [coincidenceRightBranch_def]; exact ConservationLaw.chordTangentRight_mem_Ioo (hf.apply y) hΛ

/-- Strict inequality $s^*(y) < s_\Lambda^2(y)$ placing the upper coincidence branch strictly above
the saturation inflection point. -/
theorem sStar_lt_coincidenceRightBranch (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {Λ : ℝ} (hΛ : Λ < 0 ∨ 1 < Λ) :
    sStar y < coincidenceRightBranch hf y hΛ := by
  rw [coincidenceRightBranch_def]
  exact ConservationLaw.inflection_lt_chordTangentRight (hf.apply y) hΛ

theorem coincidenceRightBranch_ne_lambda (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {Λ : ℝ} (hΛ : Λ < 0 ∨ 1 < Λ) :
    coincidenceRightBranch hf y hΛ ≠ Λ := by
  rw [coincidenceRightBranch_def]; exact ConservationLaw.chordTangentRight_ne_lambda (hf.apply y) hΛ

@[simp, grind =]
theorem coincidenceResidual_coincidenceRightBranch (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} (y : EuclideanSpace ℝ (Fin m))
    (hΛ : Λ y < 0 ∨ 1 < Λ y) :
    coincidenceResidual f (fun _ y' ↦ Λ y') (coincidenceRightBranch hf y hΛ) y = 0 := by
  rw [coincidenceResidual_eq_zero_iff, coincidenceRightBranch_def]
  exact ConservationLaw.chordTangentRight_div_eq (hf.apply y) hΛ

/-- Strict separation $s_\Lambda^1(y) < s_\Lambda^2(y)$ between the lower and upper coincidence
branches across the inflection point $s^*(y)$. -/
theorem coincidenceLeftBranch_lt_coincidenceRightBranch (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {Λ : ℝ} (hΛ : Λ < 0 ∨ 1 < Λ) :
    coincidenceLeftBranch hf y hΛ < coincidenceRightBranch hf y hΛ :=
  (coincidenceLeftBranch_lt_sStar hf y hΛ).trans (sStar_lt_coincidenceRightBranch hf y hΛ)

theorem coincidenceLeftBranch_ne_coincidenceRightBranch (hf : IsParamSShapedFlow f sStar)
    (y : EuclideanSpace ℝ (Fin m)) {Λ : ℝ} (hΛ : Λ < 0 ∨ 1 < Λ) :
    coincidenceLeftBranch hf y hΛ ≠ coincidenceRightBranch hf y hΛ :=
  (coincidenceLeftBranch_lt_coincidenceRightBranch hf y hΛ).ne

/-- Exact pointwise slice characterization of `coincidenceLocus`: for a composition-only external
eigenvalue $\Lambda(y) \notin [0, 1]$, the zeros of `coincidenceResidual` in $(0, 1)$ are precisely
the two distinct branches $\{s_\Lambda^1(y), s_\Lambda^2(y)\}$. -/
theorem coincidenceLocus_slice_eq_pair (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {y : EuclideanSpace ℝ (Fin m)}
    (hΛ : Λ y < 0 ∨ 1 < Λ y) :
    {s ∈ Ioo 0 1 | coincidenceResidual f (fun _ y' ↦ Λ y') s y = 0} =
      {coincidenceLeftBranch hf y hΛ, coincidenceRightBranch hf y hΛ} := by
  simp_rw [coincidenceResidual_eq_zero_iff, coincidenceLeftBranch_def, coincidenceRightBranch_def]
  exact ConservationLaw.setOf_deriv_eq_div_eq_pair (hf.apply y) hΛ

/-- Lower coincidence surface $\Gamma_{1, \Lambda} = \{(s_\Lambda^1(y), y) : y \in U\}$ over a
composition domain $U$ where $\Lambda(y) \notin [0, 1]$. -/
def coincidenceLeftLocus (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hΛ : ∀ y ∈ U, Λ y < 0 ∨ 1 < Λ y) : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
  {p | ∃ hy : p.2 ∈ U, p.1 = coincidenceLeftBranch hf p.2 (hΛ p.2 hy)}

theorem coincidenceLeftLocus_def (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hΛ : ∀ y ∈ U, Λ y < 0 ∨ 1 < Λ y) :
    coincidenceLeftLocus hf hΛ =
      {p | ∃ hy : p.2 ∈ U, p.1 = coincidenceLeftBranch hf p.2 (hΛ p.2 hy)} := by rfl

@[simp, grind =]
theorem mem_coincidenceLeftLocus_iff (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hΛ : ∀ y ∈ U, Λ y < 0 ∨ 1 < Λ y) {p : ℝ × EuclideanSpace ℝ (Fin m)} :
    p ∈ coincidenceLeftLocus hf hΛ ↔
      ∃ hy : p.2 ∈ U, p.1 = coincidenceLeftBranch hf p.2 (hΛ p.2 hy) := by rfl

/-- Upper coincidence surface $\Gamma_{2, \Lambda} = \{(s_\Lambda^2(y), y) : y \in U\}$ over a
composition domain $U$ where $\Lambda(y) \notin [0, 1]$. -/
def coincidenceRightLocus (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hΛ : ∀ y ∈ U, Λ y < 0 ∨ 1 < Λ y) : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
  {p | ∃ hy : p.2 ∈ U, p.1 = coincidenceRightBranch hf p.2 (hΛ p.2 hy)}

theorem coincidenceRightLocus_def (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hΛ : ∀ y ∈ U, Λ y < 0 ∨ 1 < Λ y) :
    coincidenceRightLocus hf hΛ =
      {p | ∃ hy : p.2 ∈ U, p.1 = coincidenceRightBranch hf p.2 (hΛ p.2 hy)} := by rfl

@[simp, grind =]
theorem mem_coincidenceRightLocus_iff (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hΛ : ∀ y ∈ U, Λ y < 0 ∨ 1 < Λ y) {p : ℝ × EuclideanSpace ℝ (Fin m)} :
    p ∈ coincidenceRightLocus hf hΛ ↔
      ∃ hy : p.2 ∈ U, p.1 = coincidenceRightBranch hf p.2 (hΛ p.2 hy) := by rfl

/-- Characterization of `coincidenceLeftLocus` as the sub-inflection subset
$\{(s, y) \in \Gamma_\Lambda : y \in U \land s < s^*(y)\}$. -/
theorem coincidenceLeftLocus_eq_inter_lt_sStar (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hΛ : ∀ y ∈ U, Λ y < 0 ∨ 1 < Λ y) :
    coincidenceLeftLocus hf hΛ =
      {p ∈ coincidenceLocus f (fun _ y ↦ Λ y) | p.2 ∈ U ∧ p.1 < sStar p.2} := by
  ext ⟨s, y⟩
  simp only [mem_coincidenceLeftLocus_iff, Set.mem_ofPred_eq, mem_coincidenceLocus_iff]
  constructor
  · rintro ⟨hy, hs⟩
    rw [hs]
    exact ⟨⟨coincidenceLeftBranch_mem_Ioo hf y (hΛ y hy),
        coincidenceLeftBranch_ne_lambda hf y (hΛ y hy),
        coincidenceResidual_coincidenceLeftBranch hf y (hΛ y hy)⟩,
      hy, coincidenceLeftBranch_lt_sStar hf y (hΛ y hy)⟩
  · rintro ⟨⟨hs, _, hres⟩, hy, hlt⟩
    refine ⟨hy, ?_⟩
    have hmem : s ∈ {t ∈ Ioo 0 1 | coincidenceResidual f (fun _ y' ↦ Λ y') t y = 0} := ⟨hs, hres⟩
    rw [coincidenceLocus_slice_eq_pair hf (hΛ y hy), mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · rfl
    · exact False.elim (lt_asymm hlt (sStar_lt_coincidenceRightBranch hf y (hΛ y hy)))

/-- Characterization of `coincidenceRightLocus` as the super-inflection subset
$\{(s, y) \in \Gamma_\Lambda : y \in U \land s^*(y) < s\}$. -/
theorem coincidenceRightLocus_eq_inter_sStar_lt (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hΛ : ∀ y ∈ U, Λ y < 0 ∨ 1 < Λ y) :
    coincidenceRightLocus hf hΛ =
      {p ∈ coincidenceLocus f (fun _ y ↦ Λ y) | p.2 ∈ U ∧ sStar p.2 < p.1} := by
  ext ⟨s, y⟩
  simp only [mem_coincidenceRightLocus_iff, Set.mem_ofPred_eq, mem_coincidenceLocus_iff]
  constructor
  · rintro ⟨hy, hs⟩
    rw [hs]
    exact ⟨⟨coincidenceRightBranch_mem_Ioo hf y (hΛ y hy),
        coincidenceRightBranch_ne_lambda hf y (hΛ y hy),
        coincidenceResidual_coincidenceRightBranch hf y (hΛ y hy)⟩,
      hy, sStar_lt_coincidenceRightBranch hf y (hΛ y hy)⟩
  · rintro ⟨⟨hs, _, hres⟩, hy, hgt⟩
    refine ⟨hy, ?_⟩
    have hmem : s ∈ {t ∈ Ioo 0 1 | coincidenceResidual f (fun _ y' ↦ Λ y') t y = 0} := ⟨hs, hres⟩
    rw [coincidenceLocus_slice_eq_pair hf (hΛ y hy), mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact False.elim (lt_asymm hgt (coincidenceLeftBranch_lt_sStar hf y (hΛ y hy)))
    · rfl

/-- Two-branch decomposition $\Gamma_\Lambda \cap (\mathbb{R} \times U) =
\Gamma_{1, \Lambda} \cup \Gamma_{2, \Lambda}$ for a composition-only external eigenvalue
$\Lambda(y) \notin [0, 1]$ on $U$. -/
theorem coincidenceLocus_inter_eq_union (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hΛ : ∀ y ∈ U, Λ y < 0 ∨ 1 < Λ y) :
    coincidenceLocus f (fun _ y ↦ Λ y) ∩ (univ ×ˢ U) =
      coincidenceLeftLocus hf hΛ ∪ coincidenceRightLocus hf hΛ := by
  ext ⟨s, y⟩
  simp only [mem_inter_iff, mem_coincidenceLocus_iff, mem_prod, mem_univ, true_and, mem_union,
    mem_coincidenceLeftLocus_iff, mem_coincidenceRightLocus_iff]
  constructor
  · rintro ⟨⟨hs, _, hres⟩, hy⟩
    have hmem : s ∈ {t ∈ Ioo 0 1 | coincidenceResidual f (fun _ y' ↦ Λ y') t y = 0} := ⟨hs, hres⟩
    rw [coincidenceLocus_slice_eq_pair hf (hΛ y hy), mem_insert_iff, mem_singleton_iff] at hmem
    exact hmem.imp (fun h ↦ ⟨hy, h⟩) (fun h ↦ ⟨hy, h⟩)
  · rintro (⟨hy, hs⟩ | ⟨hy, hs⟩) <;> rw [hs]
    · exact ⟨⟨coincidenceLeftBranch_mem_Ioo hf y (hΛ y hy),
        coincidenceLeftBranch_ne_lambda hf y (hΛ y hy),
        coincidenceResidual_coincidenceLeftBranch hf y (hΛ y hy)⟩, hy⟩
    · exact ⟨⟨coincidenceRightBranch_mem_Ioo hf y (hΛ y hy),
        coincidenceRightBranch_ne_lambda hf y (hΛ y hy),
        coincidenceResidual_coincidenceRightBranch hf y (hΛ y hy)⟩, hy⟩

/-- Strict setwise disjointness of the lower and upper coincidence surfaces across the inflection
surface $s = s^*(y)$. -/
theorem disjoint_coincidenceLeftLocus_coincidenceRightLocus (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hΛ : ∀ y ∈ U, Λ y < 0 ∨ 1 < Λ y) :
    Disjoint (coincidenceLeftLocus hf hΛ) (coincidenceRightLocus hf hΛ) := by
  rw [Set.disjoint_left]
  rintro ⟨s, y⟩ h₁ h₂
  rcases (mem_coincidenceLeftLocus_iff hf hΛ).1 h₁ with ⟨hy, hs₁⟩
  rcases (mem_coincidenceRightLocus_iff hf hΛ).1 h₂ with ⟨_, hs₂⟩
  exact coincidenceLeftBranch_ne_coincidenceRightBranch hf y (hΛ y hy) (hs₁.symm.trans hs₂)

/-- Repaired saturation derivative of `coincidenceResidual` for a saturation-independent $\Lambda$:
$\partial_s \mathcal{G}_\Lambda(s, y) = \partial_s^2 f(s, y) - \mathcal{G}_\Lambda(s, y) /
(s - \Lambda)$. -/
theorem hasDerivAt_coincidenceResidual {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {s Λ : ℝ} {y : EuclideanSpace ℝ (Fin m)}
    (hf : DifferentiableAt ℝ (fun t ↦ f t y) s)
    (hf' : DifferentiableAt ℝ (deriv (fun t ↦ f t y)) s) (hs : s ≠ Λ) :
    HasDerivAt (fun t ↦ coincidenceResidual f (fun _ _ ↦ Λ) t y)
      (deriv (deriv (fun t ↦ f t y)) s -
        coincidenceResidual f (fun _ _ ↦ Λ) s y / (s - Λ)) s := by
  have hsub : s - Λ ≠ 0 := sub_ne_zero.2 hs
  have hquot : HasDerivAt (fun t ↦ (f t y - Λ) / (t - Λ))
      ((deriv (fun t ↦ f t y) s * (s - Λ) - (f s y - Λ) * 1) / (s - Λ) ^ 2) s :=
    (hf.hasDerivAt.sub_const Λ).fun_div ((hasDerivAt_id' s).sub_const Λ) hsub
  have heq : (fun t ↦ coincidenceResidual f (fun _ _ ↦ Λ) t y) =
      fun t ↦ deriv (fun x ↦ f x y) t - (f t y - Λ) / (t - Λ) :=
    funext fun t ↦ coincidenceResidual_def f (fun _ _ ↦ Λ) t y
  rw [heq]
  refine (hf'.hasDerivAt.fun_sub hquot).congr_deriv ?_
  rw [coincidenceResidual_def]
  field_simp

/-- Repaired characteristic-speed form of $\partial_s \mathcal{G}_\Lambda(s, y)$ including the
porosity-velocity factor $\varphi / u$. -/
theorem deriv_coincidenceResidual_eq_add_speed_diff {φ u s Λ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {y : EuclideanSpace ℝ (Fin m)}
    (hφ : φ ≠ 0) (hu : u ≠ 0) (hf : DifferentiableAt ℝ (fun t ↦ f t y) s)
    (hf' : DifferentiableAt ℝ (deriv (fun t ↦ f t y)) s) (hs : s ≠ Λ) :
    deriv (fun t ↦ coincidenceResidual f (fun _ _ ↦ Λ) t y) s =
      deriv (deriv (fun t ↦ f t y)) s +
        (φ / u) * ((chemicalSpeed φ f s y u Λ - saturationSpeed φ f s y u) / (s - Λ)) := by
  rw [(hasDerivAt_coincidenceResidual hf hf' hs).deriv]
  have hdiff := saturationSpeed_sub_chemicalSpeed φ f (fun _ _ ↦ Λ) s y u
  have hres : coincidenceResidual f (fun _ _ ↦ Λ) s y =
      -(φ / u) * (chemicalSpeed φ f s y u Λ - saturationSpeed φ f s y u) := by
    have hne : u / φ ≠ 0 := div_ne_zero hu hφ
    field_simp at hdiff ⊢; linarith
  rw [hres]; ring

/-- Transversality of `coincidenceResidual` along the external coincidence locus: at any interior
coincidence state $s \in (0, 1)$ with $\Lambda \notin [0, 1]$ and
$\mathcal{G}_\Lambda(s, y) = 0$, the saturation derivative $\partial_s \mathcal{G}_\Lambda(s, y)$
is nonzero. -/
theorem deriv_coincidenceResidual_ne_zero_of_isParamSShapedFlow
    (hf : IsParamSShapedFlow f sStar) {s Λ : ℝ} {y : EuclideanSpace ℝ (Fin m)}
    (hs : s ∈ Ioo 0 1) (hΛ : Λ < 0 ∨ 1 < Λ)
    (hres : coincidenceResidual f (fun _ _ ↦ Λ) s y = 0) :
    deriv (fun t ↦ coincidenceResidual f (fun _ _ ↦ Λ) t y) s ≠ 0 := by
  have hsΛ : s ≠ Λ := by rcases hΛ with h | h <;> linarith [hs.1, hs.2]
  rw [(hasDerivAt_coincidenceResidual (hf.differentiableAt y hs)
      (hf.differentiableAt_deriv y hs) hsΛ).deriv, hres, zero_div, sub_zero]
  intro hd2
  have hs_eq : s = sStar y := (hf.deriv2_eq_zero_iff y hs).1 hd2
  have hmem : s ∈ {t ∈ Ioo 0 1 |
      coincidenceResidual f (fun _ (_ : EuclideanSpace ℝ (Fin m)) ↦ Λ) t y = 0} := ⟨hs, hres⟩
  rw [coincidenceLocus_slice_eq_pair hf (Λ := fun _ ↦ Λ) hΛ,
    mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl
  · exact (coincidenceLeftBranch_lt_sStar hf y hΛ).ne hs_eq
  · exact (sStar_lt_coincidenceRightBranch hf y hΛ).ne' hs_eq

/-- Sharpness witness for the external eigenvalue hypothesis $\Lambda \notin [0, 1]$: for the
symmetric cubic Buckley–Leverett flow at the interior eigenvalue $\Lambda = 1 / 2 \in [0, 1]$, the
coincidence locus is empty. -/
theorem coincidenceLocus_cubicBuckleyLeverett_half_eq_empty :
    coincidenceLocus
      (fun s (_ : EuclideanSpace ℝ (Fin m)) ↦ ConservationLaw.cubicBuckleyLeverett s)
      (fun _ _ ↦ (1 / 2 : ℝ)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨s, y⟩ hp
  rw [mem_coincidenceLocus_iff] at hp
  rcases hp with ⟨hs, hs_ne, hres⟩
  have hchord : (s - 1 / 2) * deriv ConservationLaw.cubicBuckleyLeverett s =
      ConservationLaw.cubicBuckleyLeverett s - 1 / 2 := by
    rw [← ConservationLaw.chordResidual_eq_zero_iff]
    exact (coincidenceResidual_eq_zero_iff_chordResidual_eq_zero _ _ hs_ne).1 hres
  rcases lt_or_gt_of_ne hs_ne with hlt | hgt
  · exact ConservationLaw.not_exists_chordTangent_cubicBuckleyLeverett_half_left
      ⟨s, ⟨hs.1, hlt⟩, hchord⟩
  · exact ConservationLaw.not_exists_chordTangent_cubicBuckleyLeverett_half_right
      ⟨s, ⟨hgt, hs.2⟩, hchord⟩

end CoincidenceTwoBranch

/-! ### 3. Topological Disconnection of the Two Coincidence Surfaces -/

section DisconnectedSurfaces

variable {m : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
  {sStar : EuclideanSpace ℝ (Fin m) → ℝ}

/-- Over an open composition domain $U$ on which $s^*$ is continuous, the lower and upper
coincidence surfaces $\Gamma_{1, \Lambda}$ and $\Gamma_{2, \Lambda}$ are separated by the disjoint
open sub-inflection and super-inflection regions $\{s < s^*(y)\}$ and $\{s^*(y) < s\}$. -/
theorem separatedNhds_coincidenceLeftLocus_coincidenceRightLocus
    (hf : IsParamSShapedFlow f sStar) {Λ : EuclideanSpace ℝ (Fin m) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hΛ : ∀ y ∈ U, Λ y < 0 ∨ 1 < Λ y)
    (hU : IsOpen U) (hsStar : ContinuousOn sStar U) :
    SeparatedNhds (coincidenceLeftLocus hf hΛ) (coincidenceRightLocus hf hΛ) := by
  let W : Set (ℝ × EuclideanSpace ℝ (Fin m)) := univ ×ˢ U
  have hW : IsOpen W := isOpen_univ.prod hU
  let g : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × ℝ := fun p ↦ (p.1, sStar p.2)
  have hg : ContinuousOn g W :=
    continuous_fst.continuousOn.prodMk (hsStar.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
  refine ⟨W ∩ g ⁻¹' {q : ℝ × ℝ | q.1 < q.2}, W ∩ g ⁻¹' {q : ℝ × ℝ | q.2 < q.1},
    hg.isOpen_inter_preimage hW (isOpen_lt continuous_fst continuous_snd),
    hg.isOpen_inter_preimage hW (isOpen_lt continuous_snd continuous_fst), ?_, ?_, ?_⟩
  · rintro p hp; rcases (mem_coincidenceLeftLocus_iff hf hΛ).1 hp with ⟨hy, hs⟩
    refine ⟨⟨mem_univ _, hy⟩, mem_preimage.2 ?_⟩
    dsimp only [g, Set.mem_ofPred_eq]; rw [hs]
    exact coincidenceLeftBranch_lt_sStar hf p.2 (hΛ _ hy)
  · rintro p hp; rcases (mem_coincidenceRightLocus_iff hf hΛ).1 hp with ⟨hy, hs⟩
    refine ⟨⟨mem_univ _, hy⟩, mem_preimage.2 ?_⟩
    dsimp only [g, Set.mem_ofPred_eq]; rw [hs]
    exact sStar_lt_coincidenceRightBranch hf p.2 (hΛ _ hy)
  · rw [Set.disjoint_left]; rintro p ⟨_, hlt⟩ ⟨_, hgt⟩
    simp only [mem_preimage, Set.mem_ofPred_eq] at hlt hgt; exact lt_asymm hlt hgt

/-- Over an open composition domain $U$ on which $(s, y) \mapsto \partial_s^2 f(s, y)$ is
continuous on $(0, 1) \times U$, the lower and upper coincidence surfaces are separated by the
disjoint open strict-convexity and strict-concavity regions $\{\partial_s^2 f > 0\}$ and
$\{\partial_s^2 f < 0\}$, without any continuity hypothesis on $s^*$. -/
theorem separatedNhds_coincidenceLeftLocus_coincidenceRightLocus_of_continuousOn_deriv2
    (hf : IsParamSShapedFlow f sStar) {Λ : EuclideanSpace ℝ (Fin m) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hΛ : ∀ y ∈ U, Λ y < 0 ∨ 1 < Λ y) (hU : IsOpen U)
    (hd2 : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ deriv (deriv (fun t ↦ f t p.2)) p.1)
      (Ioo 0 1 ×ˢ U)) :
    SeparatedNhds (coincidenceLeftLocus hf hΛ) (coincidenceRightLocus hf hΛ) := by
  let W : Set (ℝ × EuclideanSpace ℝ (Fin m)) := Ioo 0 1 ×ˢ U
  have hW : IsOpen W := isOpen_Ioo.prod hU
  let d2 : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦ deriv (deriv (fun t ↦ f t p.2)) p.1
  refine ⟨W ∩ d2 ⁻¹' Ioi 0, W ∩ d2 ⁻¹' Iio 0, hd2.isOpen_inter_preimage hW isOpen_Ioi,
    hd2.isOpen_inter_preimage hW isOpen_Iio, ?_, ?_, ?_⟩
  · rintro p hp; rcases (mem_coincidenceLeftLocus_iff hf hΛ).1 hp with ⟨hy, hs⟩
    refine ⟨⟨hs.symm ▸ coincidenceLeftBranch_mem_Ioo hf p.2 (hΛ p.2 hy), hy⟩, mem_preimage.2 ?_⟩
    dsimp only [d2, mem_Ioi]; rw [hs]; exact hf.deriv2_pos p.2 (coincidenceLeftBranch_mem hf _ _)
  · rintro p hp; rcases (mem_coincidenceRightLocus_iff hf hΛ).1 hp with ⟨hy, hs⟩
    refine ⟨⟨hs.symm ▸ coincidenceRightBranch_mem_Ioo hf p.2 (hΛ p.2 hy), hy⟩, mem_preimage.2 ?_⟩
    dsimp only [d2, mem_Iio]; rw [hs]; exact hf.deriv2_neg p.2 (coincidenceRightBranch_mem hf _ _)
  · rw [Set.disjoint_left]; rintro p ⟨_, hpos⟩ ⟨_, hneg⟩; exact lt_asymm hpos hneg

/-- Whenever $U$ is nonempty and the lower and upper coincidence surfaces are separated by
neighborhoods, the coincidence locus $\Gamma_\Lambda \cap (\mathbb{R} \times U)$ is topologically
disconnected (`¬ IsPreconnected`). -/
theorem not_isPreconnected_coincidenceLocus_inter (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hΛ : ∀ y ∈ U, Λ y < 0 ∨ 1 < Λ y) (hne : U.Nonempty)
    (hsep : SeparatedNhds (coincidenceLeftLocus hf hΛ) (coincidenceRightLocus hf hΛ)) :
    ¬ IsPreconnected (coincidenceLocus f (fun _ y ↦ Λ y) ∩ (univ ×ˢ U)) := by
  rw [coincidenceLocus_inter_eq_union hf hΛ]
  obtain ⟨V₁, V₂, hV₁, hV₂, hsub₁, hsub₂, hdisj⟩ := hsep
  obtain ⟨y₀, hy₀⟩ := hne
  intro hconn
  have hp₁ : (coincidenceLeftBranch hf y₀ (hΛ y₀ hy₀), y₀) ∈ coincidenceLeftLocus hf hΛ :=
    (mem_coincidenceLeftLocus_iff hf hΛ).2 ⟨hy₀, rfl⟩
  have hp₂ : (coincidenceRightBranch hf y₀ (hΛ y₀ hy₀), y₀) ∈ coincidenceRightLocus hf hΛ :=
    (mem_coincidenceRightLocus_iff hf hΛ).2 ⟨hy₀, rfl⟩
  have hempty : (coincidenceLeftLocus hf hΛ ∪ coincidenceRightLocus hf hΛ) ∩ (V₁ ∩ V₂) = ∅ := by
    rw [hdisj.inter_eq, inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint.1 hconn V₁ V₂ hV₁ hV₂
      (union_subset_union hsub₁ hsub₂) hempty with h₁ | h₂
  · exact Set.disjoint_left.1 hdisj (h₁ (Or.inr hp₂)) (hsub₂ hp₂)
  · exact Set.disjoint_left.1 hdisj (hsub₁ hp₁) (h₂ (Or.inl hp₁))

end DisconnectedSurfaces

/-! ### 4. Smooth Parametrization of Coincidence Branches via the Implicit Function Theorem -/

section ImplicitFunctionSmoothness

variable {m : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
  {sStar : EuclideanSpace ℝ (Fin m) → ℝ}

/-- Totalized lower coincidence branch map $y \mapsto s_\Lambda^1(y)$ on $\mathbb{R}^m$, equal to
`coincidenceLeftBranch` where $\Lambda(y) \notin [0, 1]$ and $0$ otherwise. -/
def coincidenceLeftMap (hf : IsParamSShapedFlow f sStar)
    (Λ : EuclideanSpace ℝ (Fin m) → ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  @dite ℝ (Λ y < 0 ∨ 1 < Λ y) (Classical.propDecidable _)
    (fun h ↦ coincidenceLeftBranch hf y h) (fun _ ↦ 0)

theorem coincidenceLeftMap_def (hf : IsParamSShapedFlow f sStar)
    (Λ : EuclideanSpace ℝ (Fin m) → ℝ) :
    coincidenceLeftMap hf Λ = fun y ↦ @dite ℝ (Λ y < 0 ∨ 1 < Λ y) (Classical.propDecidable _)
      (fun h ↦ coincidenceLeftBranch hf y h) (fun _ ↦ 0) := by rfl

theorem coincidenceLeftMap_apply (hf : IsParamSShapedFlow f sStar)
    (Λ : EuclideanSpace ℝ (Fin m) → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    coincidenceLeftMap hf Λ y = @dite ℝ (Λ y < 0 ∨ 1 < Λ y) (Classical.propDecidable _)
      (fun h ↦ coincidenceLeftBranch hf y h) (fun _ ↦ 0) := by rfl

@[simp, grind =]
theorem coincidenceLeftMap_of_external (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {y : EuclideanSpace ℝ (Fin m)}
    (h : Λ y < 0 ∨ 1 < Λ y) :
    coincidenceLeftMap hf Λ y = coincidenceLeftBranch hf y h := by
  rw [coincidenceLeftMap_apply]; split_ifs; rfl

@[simp, grind =]
theorem coincidenceLeftMap_of_not_external (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {y : EuclideanSpace ℝ (Fin m)}
    (h : ¬ (Λ y < 0 ∨ 1 < Λ y)) :
    coincidenceLeftMap hf Λ y = 0 := by
  rw [coincidenceLeftMap_apply]; split_ifs; rfl

/-- Graph representation $\Gamma_{1, \Lambda} = \{(s_\Lambda^1(y), y) : y \in U\}$ via
`coincidenceLeftMap`. -/
theorem coincidenceLeftLocus_eq_image_coincidenceLeftMap (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hΛ : ∀ y ∈ U, Λ y < 0 ∨ 1 < Λ y) :
    coincidenceLeftLocus hf hΛ = (fun y ↦ (coincidenceLeftMap hf Λ y, y)) '' U := by
  ext ⟨s, y⟩
  simp only [mem_coincidenceLeftLocus_iff, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨hy, hs⟩
    exact ⟨y, hy, (coincidenceLeftMap_of_external hf (hΛ y hy)).trans hs.symm, rfl⟩
  · rintro ⟨y', hy', hs, rfl⟩
    exact ⟨hy', hs.symm.trans (coincidenceLeftMap_of_external hf (hΛ y' hy'))⟩

/-- Totalized upper coincidence branch map $y \mapsto s_\Lambda^2(y)$ on $\mathbb{R}^m$, equal to
`coincidenceRightBranch` where $\Lambda(y) \notin [0, 1]$ and $0$ otherwise. -/
def coincidenceRightMap (hf : IsParamSShapedFlow f sStar)
    (Λ : EuclideanSpace ℝ (Fin m) → ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  @dite ℝ (Λ y < 0 ∨ 1 < Λ y) (Classical.propDecidable _)
    (fun h ↦ coincidenceRightBranch hf y h) (fun _ ↦ 0)

theorem coincidenceRightMap_def (hf : IsParamSShapedFlow f sStar)
    (Λ : EuclideanSpace ℝ (Fin m) → ℝ) :
    coincidenceRightMap hf Λ = fun y ↦ @dite ℝ (Λ y < 0 ∨ 1 < Λ y) (Classical.propDecidable _)
      (fun h ↦ coincidenceRightBranch hf y h) (fun _ ↦ 0) := by rfl

theorem coincidenceRightMap_apply (hf : IsParamSShapedFlow f sStar)
    (Λ : EuclideanSpace ℝ (Fin m) → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    coincidenceRightMap hf Λ y = @dite ℝ (Λ y < 0 ∨ 1 < Λ y) (Classical.propDecidable _)
      (fun h ↦ coincidenceRightBranch hf y h) (fun _ ↦ 0) := by rfl

@[simp, grind =]
theorem coincidenceRightMap_of_external (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {y : EuclideanSpace ℝ (Fin m)}
    (h : Λ y < 0 ∨ 1 < Λ y) :
    coincidenceRightMap hf Λ y = coincidenceRightBranch hf y h := by
  rw [coincidenceRightMap_apply]; split_ifs; rfl

@[simp, grind =]
theorem coincidenceRightMap_of_not_external (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {y : EuclideanSpace ℝ (Fin m)}
    (h : ¬ (Λ y < 0 ∨ 1 < Λ y)) :
    coincidenceRightMap hf Λ y = 0 := by
  rw [coincidenceRightMap_apply]; split_ifs; rfl

/-- Graph representation $\Gamma_{2, \Lambda} = \{(s_\Lambda^2(y), y) : y \in U\}$ via
`coincidenceRightMap`. -/
theorem coincidenceRightLocus_eq_image_coincidenceRightMap (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hΛ : ∀ y ∈ U, Λ y < 0 ∨ 1 < Λ y) :
    coincidenceRightLocus hf hΛ = (fun y ↦ (coincidenceRightMap hf Λ y, y)) '' U := by
  ext ⟨s, y⟩
  simp only [mem_coincidenceRightLocus_iff, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨hy, hs⟩
    exact ⟨y, hy, (coincidenceRightMap_of_external hf (hΛ y hy)).trans hs.symm, rfl⟩
  · rintro ⟨y', hy', hs, rfl⟩
    exact ⟨hy', hs.symm.trans (coincidenceRightMap_of_external hf (hΛ y' hy'))⟩

private lemma isInvertible_clm_real {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) : L.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · ext; simp [smul_apply, smul_eq_mul, inv_mul_cancel₀ hL]
  · ext; simp [smul_apply, smul_eq_mul, inv_mul_cancel₀ hL]

private lemma exists_local_coincidence_implicitFunction (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hΛ₀ : Λ y₀ < 0 ∨ 1 < Λ y₀) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 1)
    (hres₀ : coincidenceResidual f (fun _ y' ↦ Λ y') s₀ y₀ = 0)
    {n : ℕ∞ω} (hn : n ≠ 0)
    (hF : ContDiffAt ℝ n
      (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ coincidenceResidual f (fun _ y' ↦ Λ y') q.2 q.1)
      (y₀, s₀))
    (hΛ_cont : ContinuousAt Λ y₀) :
    ∃ ψ : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiffAt ℝ n ψ y₀ ∧ ψ y₀ = s₀ ∧
      ∀ᶠ y in 𝓝 y₀, ψ y ∈ Ioo 0 1 ∧ ∃ hΛy : Λ y < 0 ∨ 1 < Λ y,
        ψ y = coincidenceLeftBranch hf y hΛy ∨ ψ y = coincidenceRightBranch hf y hΛy := by
  let F : EuclideanSpace ℝ (Fin m) × ℝ → ℝ :=
    fun q ↦ coincidenceResidual f (fun _ y' ↦ Λ y') q.2 q.1
  have hF_diff : DifferentiableAt ℝ F (y₀, s₀) :=
    (hF.hasStrictFDerivAt_fderiv hn).hasFDerivAt.differentiableAt
  have hslice : (fun t ↦ F (y₀, t)) = fun t ↦ coincidenceResidual f (fun _ _ ↦ Λ y₀) t y₀ := by
    ext t; simp only [F, coincidenceResidual_def]
  have hres₀' : coincidenceResidual f (fun _ _ ↦ Λ y₀) s₀ y₀ = 0 := by
    simpa only [coincidenceResidual_def] using hres₀
  have hderiv_eq : (fderiv ℝ F (y₀, s₀) ∘L .inr ℝ (EuclideanSpace ℝ (Fin m)) ℝ) 1 =
      deriv (fun t ↦ coincidenceResidual f (fun _ _ ↦ Λ y₀) t y₀) s₀ := by
    rw [← hslice, (TauCeti.hasDerivAt_slice_right hF_diff).deriv]
    simp
  have hinv : (fderiv ℝ F (y₀, s₀) ∘L .inr ℝ (EuclideanSpace ℝ (Fin m)) ℝ).IsInvertible :=
    isInvertible_clm_real <| hderiv_eq ▸
      deriv_coincidenceResidual_ne_zero_of_isParamSShapedFlow hf hs₀ hΛ₀ hres₀'
  let ψ := hF.implicitFunction hn hinv
  have hψ_smooth : ContDiffAt ℝ n ψ y₀ := hF.contDiffAt_implicitFunction hn hinv
  have hψ_self : ψ y₀ = s₀ := hF.implicitFunction_apply_self hn hinv
  have hψ_zero : ∀ᶠ y in 𝓝 y₀, F (y, ψ y) = 0 := by
    filter_upwards [hF.eventually_apply_implicitFunction hn hinv] with y hy
    exact hy.trans hres₀
  have hψ_mem : ∀ᶠ y in 𝓝 y₀, ψ y ∈ Ioo 0 1 :=
    hψ_smooth.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (hψ_self ▸ hs₀))
  have hΛ_ext : ∀ᶠ y in 𝓝 y₀, Λ y < 0 ∨ 1 < Λ y :=
    hΛ_cont.eventually_mem ((isOpen_Iio.union isOpen_Ioi).mem_nhds hΛ₀)
  refine ⟨ψ, hψ_smooth, hψ_self, ?_⟩
  filter_upwards [hψ_mem, hΛ_ext, hψ_zero] with y hy_mem hΛy hy_zero
  have hpair : ψ y ∈ {t ∈ Ioo 0 1 | coincidenceResidual f (fun _ y' ↦ Λ y') t y = 0} :=
    ⟨hy_mem, hy_zero⟩
  rw [coincidenceLocus_slice_eq_pair hf hΛy, mem_insert_iff, mem_singleton_iff] at hpair
  exact ⟨hy_mem, hΛy, hpair⟩

private lemma continuousAt_deriv2_along {y₀ : EuclideanSpace ℝ (Fin m)} {s₀ : ℝ}
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : ContinuousAt ψ y₀) (hψ₀ : ψ y₀ = s₀)
    (hd2 : ContinuousAt
      (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ deriv (deriv (fun t ↦ f t q.1)) q.2) (y₀, s₀)) :
    ContinuousAt (fun y ↦ deriv (deriv (fun t ↦ f t y)) (ψ y)) y₀ := by
  have hd2' : ContinuousAt
      (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ deriv (deriv (fun t ↦ f t q.1)) q.2)
      (y₀, ψ y₀) := hψ₀.symm ▸ hd2
  exact ContinuousAt.comp (f := fun y ↦ (y, ψ y)) hd2' (continuousAt_id.prodMk hψ)

/-- Implicit-function-theorem $C^n$ regularity ($n \neq 0$) of the lower coincidence branch map
`coincidenceLeftMap` at $y_0$ assuming joint continuity of $(y, s) \mapsto \partial_s^2 f(s, y)$
at $(y_0, s_\Lambda^1(y_0))$ (with no continuity assumption on $s^*$). -/
theorem contDiffAt_coincidenceLeftMap (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hΛ₀ : Λ y₀ < 0 ∨ 1 < Λ y₀) {n : ℕ∞ω} (hn : n ≠ 0)
    (hF : ContDiffAt ℝ n
      (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ coincidenceResidual f (fun _ y' ↦ Λ y') q.2 q.1)
      (y₀, coincidenceLeftBranch hf y₀ hΛ₀))
    (hΛ_cont : ContinuousAt Λ y₀)
    (hd2_cont : ContinuousAt
      (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ deriv (deriv (fun t ↦ f t q.1)) q.2)
      (y₀, coincidenceLeftBranch hf y₀ hΛ₀)) :
    ContDiffAt ℝ n (coincidenceLeftMap hf Λ) y₀ := by
  obtain ⟨ψ, hψ_smooth, hψ_self, hψ_ev⟩ := exists_local_coincidence_implicitFunction hf hΛ₀
    (coincidenceLeftBranch_mem_Ioo hf y₀ hΛ₀) (coincidenceResidual_coincidenceLeftBranch hf y₀ hΛ₀)
    hn hF hΛ_cont
  have hd2_pos₀ : 0 < deriv (deriv (fun t ↦ f t y₀)) (ψ y₀) :=
    hψ_self.symm ▸ hf.deriv2_pos y₀ (coincidenceLeftBranch_mem hf y₀ hΛ₀)
  have hd2_ev := (continuousAt_deriv2_along hψ_smooth.continuousAt hψ_self hd2_cont).eventually_mem
    (isOpen_Ioi.mem_nhds hd2_pos₀)
  refine hψ_smooth.congr_of_eventuallyEq ?_
  filter_upwards [hψ_ev, hd2_ev] with y ⟨_, hΛy, hbranch⟩ hd2_pos
  rw [coincidenceLeftMap_of_external hf hΛy]
  exact hbranch.elim Eq.symm fun hr ↦ False.elim <|
    lt_asymm hd2_pos (hr ▸ hf.deriv2_neg y (coincidenceRightBranch_mem hf y hΛy))

/-- Implicit-function-theorem $C^n$ regularity ($n \neq 0$) of the upper coincidence branch map
`coincidenceRightMap` at $y_0$ assuming joint continuity of $(y, s) \mapsto \partial_s^2 f(s, y)$
at $(y_0, s_\Lambda^2(y_0))$ (with no continuity assumption on $s^*$). -/
theorem contDiffAt_coincidenceRightMap (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hΛ₀ : Λ y₀ < 0 ∨ 1 < Λ y₀) {n : ℕ∞ω} (hn : n ≠ 0)
    (hF : ContDiffAt ℝ n
      (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ coincidenceResidual f (fun _ y' ↦ Λ y') q.2 q.1)
      (y₀, coincidenceRightBranch hf y₀ hΛ₀))
    (hΛ_cont : ContinuousAt Λ y₀)
    (hd2_cont : ContinuousAt
      (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ deriv (deriv (fun t ↦ f t q.1)) q.2)
      (y₀, coincidenceRightBranch hf y₀ hΛ₀)) :
    ContDiffAt ℝ n (coincidenceRightMap hf Λ) y₀ := by
  obtain ⟨ψ, hψ_smooth, hψ_self, hψ_ev⟩ := exists_local_coincidence_implicitFunction hf hΛ₀
    (coincidenceRightBranch_mem_Ioo hf y₀ hΛ₀)
    (coincidenceResidual_coincidenceRightBranch hf y₀ hΛ₀) hn hF hΛ_cont
  have hd2_neg₀ : deriv (deriv (fun t ↦ f t y₀)) (ψ y₀) < 0 :=
    hψ_self.symm ▸ hf.deriv2_neg y₀ (coincidenceRightBranch_mem hf y₀ hΛ₀)
  have hd2_ev := (continuousAt_deriv2_along hψ_smooth.continuousAt hψ_self hd2_cont).eventually_mem
    (isOpen_Iio.mem_nhds hd2_neg₀)
  refine hψ_smooth.congr_of_eventuallyEq ?_
  filter_upwards [hψ_ev, hd2_ev] with y ⟨_, hΛy, hbranch⟩ hd2_neg
  rw [coincidenceRightMap_of_external hf hΛy]
  exact hbranch.elim (fun hl ↦ False.elim <|
    lt_asymm (hl ▸ hf.deriv2_pos y (coincidenceLeftBranch_mem hf y hΛy)) hd2_neg) Eq.symm

/-- Implicit-function-theorem $C^n$ regularity ($n \neq 0$) of `coincidenceLeftMap` at $y_0$
assuming continuity of the inflection locus $s^*$ at $y_0$. -/
theorem contDiffAt_coincidenceLeftMap_of_continuousAt_sStar (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hΛ₀ : Λ y₀ < 0 ∨ 1 < Λ y₀) {n : ℕ∞ω} (hn : n ≠ 0)
    (hF : ContDiffAt ℝ n
      (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ coincidenceResidual f (fun _ y' ↦ Λ y') q.2 q.1)
      (y₀, coincidenceLeftBranch hf y₀ hΛ₀))
    (hΛ_cont : ContinuousAt Λ y₀) (hsStar : ContinuousAt sStar y₀) :
    ContDiffAt ℝ n (coincidenceLeftMap hf Λ) y₀ := by
  obtain ⟨ψ, hψ_smooth, hψ_self, hψ_ev⟩ := exists_local_coincidence_implicitFunction hf hΛ₀
    (coincidenceLeftBranch_mem_Ioo hf y₀ hΛ₀)
    (coincidenceResidual_coincidenceLeftBranch hf y₀ hΛ₀) hn hF hΛ_cont
  have hlt₀ : (ψ y₀, sStar y₀) ∈ {q : ℝ × ℝ | q.1 < q.2} :=
    hψ_self.symm ▸ coincidenceLeftBranch_lt_sStar hf y₀ hΛ₀
  have hlt_ev := (hψ_smooth.continuousAt.prodMk hsStar).eventually_mem
    ((isOpen_lt continuous_fst continuous_snd).mem_nhds hlt₀)
  refine hψ_smooth.congr_of_eventuallyEq ?_
  filter_upwards [hψ_ev, hlt_ev] with y ⟨_, hΛy, hbranch⟩ hlt
  rw [coincidenceLeftMap_of_external hf hΛy]
  exact hbranch.elim Eq.symm fun hr ↦ False.elim <|
    lt_asymm hlt (hr ▸ sStar_lt_coincidenceRightBranch hf y hΛy)

/-- Implicit-function-theorem $C^n$ regularity ($n \neq 0$) of `coincidenceRightMap` at $y_0$
assuming continuity of the inflection locus $s^*$ at $y_0$. -/
theorem contDiffAt_coincidenceRightMap_of_continuousAt_sStar (hf : IsParamSShapedFlow f sStar)
    {Λ : EuclideanSpace ℝ (Fin m) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    (hΛ₀ : Λ y₀ < 0 ∨ 1 < Λ y₀) {n : ℕ∞ω} (hn : n ≠ 0)
    (hF : ContDiffAt ℝ n
      (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ coincidenceResidual f (fun _ y' ↦ Λ y') q.2 q.1)
      (y₀, coincidenceRightBranch hf y₀ hΛ₀))
    (hΛ_cont : ContinuousAt Λ y₀) (hsStar : ContinuousAt sStar y₀) :
    ContDiffAt ℝ n (coincidenceRightMap hf Λ) y₀ := by
  obtain ⟨ψ, hψ_smooth, hψ_self, hψ_ev⟩ := exists_local_coincidence_implicitFunction hf hΛ₀
    (coincidenceRightBranch_mem_Ioo hf y₀ hΛ₀)
    (coincidenceResidual_coincidenceRightBranch hf y₀ hΛ₀) hn hF hΛ_cont
  have hgt₀ : (sStar y₀, ψ y₀) ∈ {q : ℝ × ℝ | q.1 < q.2} :=
    hψ_self.symm ▸ sStar_lt_coincidenceRightBranch hf y₀ hΛ₀
  have hgt_ev := (hsStar.prodMk hψ_smooth.continuousAt).eventually_mem
    ((isOpen_lt continuous_fst continuous_snd).mem_nhds hgt₀)
  refine hψ_smooth.congr_of_eventuallyEq ?_
  filter_upwards [hψ_ev, hgt_ev] with y ⟨_, hΛy, hbranch⟩ hgt
  rw [coincidenceRightMap_of_external hf hΛy]
  exact hbranch.elim (fun hl ↦ False.elim <|
    lt_asymm hgt (hl ▸ coincidenceLeftBranch_lt_sStar hf y hΛy)) Eq.symm

end ImplicitFunctionSmoothness

/-! ### 5. Comparison of Chemical Characteristic Eigenvalues -/

section ChemicalComparison

variable {m : ℕ}

/-- Exact coincidence criterion between two chemical characteristic speeds: when $\varphi \neq 0$,
$u \neq 0$, $s \neq \Lambda_1$, and $s \neq \Lambda_2$, the wave speeds $\lambda_{\Lambda_1}$ and
$\lambda_{\Lambda_2}$ coincide if and only if $f(s, y) = s$ or $\Lambda_1 = \Lambda_2$. -/
theorem chemicalSpeed_eq_iff {φ u s Λ₁ Λ₂ : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hφ : φ ≠ 0) (hu : u ≠ 0)
    (hs₁ : s ≠ Λ₁) (hs₂ : s ≠ Λ₂) :
    chemicalSpeed φ f s y u Λ₁ = chemicalSpeed φ f s y u Λ₂ ↔
      f s y = s ∨ Λ₁ = Λ₂ := by
  rw [chemicalSpeed_def, chemicalSpeed_def, mul_eq_mul_left_iff,
    or_iff_left (div_ne_zero hu hφ), div_eq_div_iff (sub_ne_zero.2 hs₁) (sub_ne_zero.2 hs₂),
    ← sub_eq_zero]
  have hfac : (f s y - Λ₁) * (s - Λ₂) - (f s y - Λ₂) * (s - Λ₁) =
      (f s y - s) * (Λ₁ - Λ₂) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- At any state where two well-defined chemical characteristic speeds coincide with $\varphi \neq
0$ and $u \neq 0$, either $f(s, y) = s$ or $\Lambda_1 = \Lambda_2$. -/
theorem eq_or_eq_of_chemicalSpeed_eq {φ u s Λ₁ Λ₂ : ℝ} {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hφ : φ ≠ 0) (hu : u ≠ 0)
    (hs₁ : s ≠ Λ₁) (hs₂ : s ≠ Λ₂)
    (heq : chemicalSpeed φ f s y u Λ₁ = chemicalSpeed φ f s y u Λ₂) :
    f s y = s ∨ Λ₁ = Λ₂ :=
  (chemicalSpeed_eq_iff hφ hu hs₁ hs₂).1 heq

end ChemicalComparison

end Papers.arxiv_2207_05625
