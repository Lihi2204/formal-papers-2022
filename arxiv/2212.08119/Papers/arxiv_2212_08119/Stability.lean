module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.Conversion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential Stability Equivalence and LPI Stability Criteria

This module formalizes exponential stability in the Sobolev $H$-norm and the $L_2$-norm, the
unitary property of state reconstruction $\mathcal{T}_{\text{state}}$, equivalence of $\|\cdot\|_X$
and $\|\cdot\|_H$ on $X$, equivalence of PDE and PIE exponential stability, and Lyapunov Linear PI
Inequality (LPI) stability criteria.

## Main declarations

- **Stability predicates**: `IsExpStablePDE`, `IsRegularExpStablePDE`, `IsClassicalExpStablePDE`,
  `IsClassicalRegularExpStablePDE`, `IsExpStablePIE`, `IsClassicalExpStablePIE`.
- **Unitary property and norm equivalence**: `piState_innerX`, `piState_normX`,
  `normX_le_normH`, `normH_piState_le`, `normH_le_const_mul_normX`.
- **Stability equivalence**: `expStablePIE_of_expStablePDE`, `expStablePDE_iff_expStablePIE`,
  `classicalExpStablePIE_of_classicalExpStablePDE`,
  `classicalExpStablePDE_iff_classicalExpStablePIE`, `expStablePDE_iff_expStablePIE_ode`,
  `classicalExpStablePDE_iff_classicalExpStablePIE_ode`.
- **Universal 1-point spike refutations**: `not_isExpStablePIE_of_pos_dim`,
  `not_isRegularExpStablePDE_of_pos_dim`, `not_isExpStablePDE_of_pos_dim`.
- **LPI stability criteria**: `lpi_stability_L2`, `lpi_stability_ode`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section VI (`\label{sec:stab_pde}`, Definitions 6 & 7): exponential stability of PDEs in
    $\|\cdot\|_H$ and of PIEs in $\|\cdot\|_{L_2}$.
  - Section VI (`\label{thm:unitary_T}`, Theorem 3, `\eqref{eq:ip_xv}`): inner-product
    preservation $\langle \mathcal{T}_{\text{state}}\mathbf{x},
    \mathcal{T}_{\text{state}}\mathbf{y} \rangle_X = \langle \mathbf{x}, \mathbf{y}
    \rangle_{L_2}$.
  - Section VI (`\label{lem:norm_equivalence}`, Lemma 4): norm equivalence between
    $\|\cdot\|_X$ and $\|\cdot\|_H$ on $X$.
  - Section VI (`\label{thm:stability_equivalence}`, Theorem 5): equivalence of PDE and PIE
    exponential stability.
  - Section VI (`\label{thm:LPI_stability}`, Theorem 6): Lyapunov LPI stability criterion.

## Formalization notes

- Under literal Definition 4 (`IsPDESolution`), the PDE-to-PIE direction of stability equivalence
  uses `HasPDEDomainDeriv` (`IsRegularExpStablePDE` / `IsClassicalRegularExpStablePDE`), which
  holds automatically in the pure-ODE case $n_1 = n_2 = 0$ (`expStablePDE_iff_expStablePIE_ode`);
  moreover, almost-everywhere differentiability in Definitions 3 and 4 admits 1-point spike,
  discontinuous jump, and Cantor singular trajectories falsifying literal exponential stability on
  all positive-dimensional systems (`not_isExpStablePIE_of_pos_dim`,
  `not_isRegularExpStablePDE_of_pos_dim`, `not_isExpStablePDE_of_pos_dim`).
- In Theorem 6, the LPI hypotheses yield $L_2$-norm exponential decay along classical trajectories
  (`lpi_stability_L2`) and full Sobolev $H$-norm decay when $n_1 = n_2 = 0$ (`lpi_stability_ode`),
  whereas Sobolev $H$-norm decay can fail when $n_1 + n_2 > 0$ (see
  `Papers/arxiv_2212_08119/README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open MeasureTheory

/-! ### Definitions of exponential stability -/

/-- Literal almost-everywhere exponential stability of the PDE defined by
$\{n, \mathbf{G}_b, \mathbf{G}_p\}$ with respect to the Sobolev norm $\|\cdot\|_H$, formalizing
Definition 6 (`\label{sec:stab_pde}`, Exponential Stability of a PDE) of `arXiv:2212.08119v1`.

Whenever `a < b`, `IsAdmissibleBC a b Gb`, and `0 < nxDim n₀ n₁ n₂`, this predicate is identically
`False` via the 1-point spike trajectory `x(t) = if t = 1 then y else 0`
(`not_isExpStablePDE_of_pos_dim`), whereas `IsClassicalExpStablePDE` and
`IsClassicalRegularExpStablePDE` are the non-vacuous classical formulations. -/
def IsExpStablePDE {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) : Prop :=
  ∃ M α : ℝ, 0 < M ∧ 0 < α ∧
    ∀ (x0 : SobolevState a b n₀ n₁ n₂) (x : ℝ → SobolevState a b n₀ n₁ n₂),
      inPDEDomain Gb x0 → SatisfiesPDE Gb Gp x0 x →
      ∀ t : ℝ, 0 ≤ t → SobolevState.normH (x t) ≤ M * SobolevState.normH x0 * Real.exp (-α * t)

/-- Unfolding equivalence for `IsExpStablePDE`. -/
theorem isExpStablePDE_iff {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) :
    IsExpStablePDE Gb Gp ↔
      ∃ M α : ℝ, 0 < M ∧ 0 < α ∧
        ∀ (x0 : SobolevState a b n₀ n₁ n₂) (x : ℝ → SobolevState a b n₀ n₁ n₂),
          inPDEDomain Gb x0 → SatisfiesPDE Gb Gp x0 x →
          ∀ t : ℝ, 0 ≤ t →
            SobolevState.normH (x t) ≤ M * SobolevState.normH x0 * Real.exp (-α * t) := by
  unfold IsExpStablePDE
  rfl

/-- Exponential stability of the PDE defined by $\{n, \mathbf{G}_b, \mathbf{G}_p\}$ over
regular trajectories whose $L_2$ time derivative lies almost everywhere in $X$.

Whenever `a < b`, `IsAdmissibleBC a b Gb`, and `0 < nxDim n₀ n₁ n₂`, this predicate is identically
`False` via the 1-point spike trajectory `x(t) = if t = 1 then y else 0`
(`not_isRegularExpStablePDE_of_pos_dim`), whereas `IsClassicalExpStablePDE` and
`IsClassicalRegularExpStablePDE` are the non-vacuous classical formulations. -/
def IsRegularExpStablePDE {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) : Prop :=
  ∃ M α : ℝ, 0 < M ∧ 0 < α ∧
    ∀ (x0 : SobolevState a b n₀ n₁ n₂) (x : ℝ → SobolevState a b n₀ n₁ n₂),
      inPDEDomain Gb x0 → SatisfiesRegularPDE Gb Gp x0 x →
      ∀ t : ℝ, 0 ≤ t → SobolevState.normH (x t) ≤ M * SobolevState.normH x0 * Real.exp (-α * t)

/-- Unfolding equivalence for `IsRegularExpStablePDE`. -/
theorem isRegularExpStablePDE_iff {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) :
    IsRegularExpStablePDE Gb Gp ↔
      ∃ M α : ℝ, 0 < M ∧ 0 < α ∧
        ∀ (x0 : SobolevState a b n₀ n₁ n₂) (x : ℝ → SobolevState a b n₀ n₁ n₂),
          inPDEDomain Gb x0 → SatisfiesRegularPDE Gb Gp x0 x →
          ∀ t : ℝ, 0 ≤ t →
            SobolevState.normH (x t) ≤ M * SobolevState.normH x0 * Real.exp (-α * t) := by
  unfold IsRegularExpStablePDE
  rfl

/-- Classical-solution exponential stability of the PDE defined by
$\{n, \mathbf{G}_b, \mathbf{G}_p\}$ with respect to $\|\cdot\|_H$, providing the non-vacuous
classical formulation of Definition 6 (`\label{sec:stab_pde}`, Exponential Stability of a PDE) of
`arXiv:2212.08119v1`. -/
def IsClassicalExpStablePDE {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) : Prop :=
  ∃ M α : ℝ, 0 < M ∧ 0 < α ∧
    ∀ (x0 : SobolevState a b n₀ n₁ n₂) (x : ℝ → SobolevState a b n₀ n₁ n₂)
      (dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)),
      inPDEDomain Gb x0 → IsClassicalPDESolution Gb Gp x0 x dx →
      ∀ t : ℝ, 0 ≤ t → SobolevState.normH (x t) ≤ M * SobolevState.normH x0 * Real.exp (-α * t)

/-- Unfolding equivalence for `IsClassicalExpStablePDE`. -/
theorem isClassicalExpStablePDE_iff {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) :
    IsClassicalExpStablePDE Gb Gp ↔
      ∃ M α : ℝ, 0 < M ∧ 0 < α ∧
        ∀ (x0 : SobolevState a b n₀ n₁ n₂) (x : ℝ → SobolevState a b n₀ n₁ n₂)
          (dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)),
          inPDEDomain Gb x0 → IsClassicalPDESolution Gb Gp x0 x dx →
          ∀ t : ℝ, 0 ≤ t →
            SobolevState.normH (x t) ≤ M * SobolevState.normH x0 * Real.exp (-α * t) := by
  unfold IsClassicalExpStablePDE
  rfl

/-- Classical-solution exponential stability of the PDE over trajectories whose time derivative
lies everywhere in $\iota_{L_2}(X)$ on $[0, \infty)$. -/
def IsClassicalRegularExpStablePDE {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) : Prop :=
  ∃ M α : ℝ, 0 < M ∧ 0 < α ∧
    ∀ (x0 : SobolevState a b n₀ n₁ n₂) (x : ℝ → SobolevState a b n₀ n₁ n₂)
      (dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)),
      inPDEDomain Gb x0 → IsClassicalPDESolution Gb Gp x0 x dx →
      HasEverywherePDEDomainDeriv Gb dx →
      ∀ t : ℝ, 0 ≤ t → SobolevState.normH (x t) ≤ M * SobolevState.normH x0 * Real.exp (-α * t)

/-- Unfolding equivalence for `IsClassicalRegularExpStablePDE`. -/
theorem isClassicalRegularExpStablePDE_iff {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) :
    IsClassicalRegularExpStablePDE Gb Gp ↔
      ∃ M α : ℝ, 0 < M ∧ 0 < α ∧
        ∀ (x0 : SobolevState a b n₀ n₁ n₂) (x : ℝ → SobolevState a b n₀ n₁ n₂)
          (dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)),
          inPDEDomain Gb x0 → IsClassicalPDESolution Gb Gp x0 x dx →
          HasEverywherePDEDomainDeriv Gb dx →
          ∀ t : ℝ, 0 ≤ t →
            SobolevState.normH (x t) ≤ M * SobolevState.normH x0 * Real.exp (-α * t) := by
  unfold IsClassicalRegularExpStablePDE
  rfl

/-- Literal almost-everywhere exponential stability of the PIE defined by
$\{\mathcal{T}, \mathcal{A}\}$ with respect to the $L_2$-norm, formalizing Definition 7
(`\label{sec:stab_pde}`, Exponential Stability of a PIE) of `arXiv:2212.08119v1`.

Whenever `a < b` and `0 < n`, this predicate is identically `False` via the 1-point spike
`xf(t) = if t = 1 then v else 0` (`not_isExpStablePIE_of_pos_dim`), whereas
`IsClassicalExpStablePIE` is the non-vacuous classical formulation. -/
def IsExpStablePIE {a b : ℝ} {n : ℕ}
    (T A : IntervalL2 a b n →L[ℝ] IntervalL2 a b n) : Prop :=
  ∃ M α : ℝ, 0 < M ∧ 0 < α ∧
    ∀ (xf0 : IntervalL2 a b n) (xf : ℝ → IntervalL2 a b n),
      SatisfiesPIE T A xf0 xf →
      ∀ t : ℝ, 0 ≤ t → ‖xf t‖ ≤ M * ‖xf0‖ * Real.exp (-α * t)

/-- Unfolding equivalence for `IsExpStablePIE`. -/
theorem isExpStablePIE_iff {a b : ℝ} {n : ℕ}
    (T A : IntervalL2 a b n →L[ℝ] IntervalL2 a b n) :
    IsExpStablePIE T A ↔
      ∃ M α : ℝ, 0 < M ∧ 0 < α ∧
        ∀ (xf0 : IntervalL2 a b n) (xf : ℝ → IntervalL2 a b n),
          SatisfiesPIE T A xf0 xf →
          ∀ t : ℝ, 0 ≤ t → ‖xf t‖ ≤ M * ‖xf0‖ * Real.exp (-α * t) := by
  unfold IsExpStablePIE
  rfl

/-- Classical-solution exponential stability of the PIE defined by $\{\mathcal{T}, \mathcal{A}\}$
with respect to the $L_2$-norm, providing the non-vacuous classical formulation of Definition 7
(`\label{sec:stab_pde}`, Exponential Stability of a PIE) of `arXiv:2212.08119v1`. -/
def IsClassicalExpStablePIE {a b : ℝ} {n : ℕ}
    (T A : IntervalL2 a b n →L[ℝ] IntervalL2 a b n) : Prop :=
  ∃ M α : ℝ, 0 < M ∧ 0 < α ∧
    ∀ (xf0 : IntervalL2 a b n) (xf dxf : ℝ → IntervalL2 a b n),
      IsClassicalPIESolution T A xf0 xf dxf →
      ∀ t : ℝ, 0 ≤ t → ‖xf t‖ ≤ M * ‖xf0‖ * Real.exp (-α * t)

/-- Unfolding equivalence for `IsClassicalExpStablePIE`. -/
theorem isClassicalExpStablePIE_iff {a b : ℝ} {n : ℕ}
    (T A : IntervalL2 a b n →L[ℝ] IntervalL2 a b n) :
    IsClassicalExpStablePIE T A ↔
      ∃ M α : ℝ, 0 < M ∧ 0 < α ∧
        ∀ (xf0 : IntervalL2 a b n) (xf dxf : ℝ → IntervalL2 a b n),
          IsClassicalPIESolution T A xf0 xf dxf →
          ∀ t : ℝ, 0 ≤ t → ‖xf t‖ ≤ M * ‖xf0‖ * Real.exp (-α * t) := by
  unfold IsClassicalExpStablePIE
  rfl

/-! ### Unitary property of $\mathcal{T}_{\text{state}}$ on $X$ -/

/-- The state reconstruction operator
$\mathcal{T}_{\text{state}} : L_2^{n_{\mathbf{x}}}[a, b] \to (X, \langle \cdot, \cdot \rangle_X)$
preserves the inner product:
$$\langle \mathcal{T}_{\text{state}}\mathbf{x}, \mathcal{T}_{\text{state}}\mathbf{y} \rangle_X =
\langle \mathbf{x}, \mathbf{y} \rangle_{L_2}.$$ -/
theorem piState_innerX (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf yf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    SobolevState.innerX (piState a b hab Gb xf) (piState a b hab Gb yf) = inner ℝ xf yf := by
  rw [SobolevState.innerX_eq_inner_diffOp, diffOp_piState, diffOp_piState]

/-- Norm-isometry identity: $\|\mathcal{T}_{\text{state}}\mathbf{x}\|_X = \|\mathbf{x}\|_{L_2}$. -/
theorem piState_normX (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    SobolevState.normX (piState a b hab Gb xf) = ‖xf‖ := by
  rw [SobolevState.normX_def, diffOp_piState]

/-! ### Norm equivalence on $X$ -/

private lemma norm_proj30_le {a b : ℝ} {m₀ m₁ m₂ : ℕ} (u : IntervalL2 a b (m₀ + m₁ + m₂)) :
    ‖IntervalL2.proj30 u‖ ≤ ‖u‖ := by
  nlinarith [sq_nonneg ‖IntervalL2.proj30 u‖, sq_nonneg ‖IntervalL2.proj31 u‖,
    sq_nonneg ‖IntervalL2.proj32 u‖, norm_nonneg u, norm_nonneg (IntervalL2.proj30 u),
    IntervalL2.norm_sq_split3 u]

private lemma norm_proj31_le {a b : ℝ} {m₀ m₁ m₂ : ℕ} (u : IntervalL2 a b (m₀ + m₁ + m₂)) :
    ‖IntervalL2.proj31 u‖ ≤ ‖u‖ := by
  nlinarith [sq_nonneg ‖IntervalL2.proj30 u‖, sq_nonneg ‖IntervalL2.proj31 u‖,
    sq_nonneg ‖IntervalL2.proj32 u‖, norm_nonneg u, norm_nonneg (IntervalL2.proj31 u),
    IntervalL2.norm_sq_split3 u]

private lemma norm_proj32_le {a b : ℝ} {m₀ m₁ m₂ : ℕ} (u : IntervalL2 a b (m₀ + m₁ + m₂)) :
    ‖IntervalL2.proj32 u‖ ≤ ‖u‖ := by
  nlinarith [sq_nonneg ‖IntervalL2.proj30 u‖, sq_nonneg ‖IntervalL2.proj31 u‖,
    sq_nonneg ‖IntervalL2.proj32 u‖, norm_nonneg u, norm_nonneg (IntervalL2.proj32 u),
    IntervalL2.norm_sq_split3 u]

private lemma norm_projRight_le {a b : ℝ} {m₁ m₂ : ℕ} (u : IntervalL2 a b (m₁ + m₂)) :
    ‖IntervalL2.projRight u‖ ≤ ‖u‖ := by
  have h1 : ‖IntervalL2.projRight (a := a) (b := b) (m₁ := m₁) (m₂ := m₂)‖ ≤ 1 := by
    rw [IntervalL2.projRight_def]
    refine le_trans (ContinuousLinearMap.norm_compLpL_le _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_)
    rw [one_mul]
    nlinarith [norm_sq_euclid_split x, norm_nonneg (euclidProjRight x), norm_nonneg x]
  exact le_trans (ContinuousLinearMap.le_opNorm _ _)
    (mul_le_of_le_one_left (norm_nonneg _) h1)

private lemma norm_incl30 {a b : ℝ} {m₀ m₁ m₂ : ℕ} (u : IntervalL2 a b m₀) :
    ‖IntervalL2.incl30 (m₁ := m₁) (m₂ := m₂) u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), IntervalL2.norm_sq_split3]
  simp

private lemma projRight_inclLeft {a b : ℝ} {m₁ m₂ : ℕ} (u : IntervalL2 a b m₁) :
    IntervalL2.projRight (IntervalL2.inclLeft (m₂ := m₂) u) = 0 := by
  apply Lp.ext_iff.mpr
  filter_upwards [IntervalL2.coeFn_projRight (IntervalL2.inclLeft (m₂ := m₂) u),
    IntervalL2.coeFn_inclLeft (m₂ := m₂) u,
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin m₂)) 2 (volume.restrict (Set.Ioo a b))] with
    s hs1 hs2 hs0
  rw [hs1, hs2, euclidProjRight_euclidInclLeft, hs0, Pi.zero_apply]

private lemma projRight_inclRight {a b : ℝ} {m₁ m₂ : ℕ} (v : IntervalL2 a b m₂) :
    IntervalL2.projRight (IntervalL2.inclRight (m₁ := m₁) v) = v := by
  apply Lp.ext_iff.mpr
  filter_upwards [IntervalL2.coeFn_projRight (IntervalL2.inclRight (m₁ := m₁) v),
    IntervalL2.coeFn_inclRight (m₁ := m₁) v] with s hs1 hs2
  rw [hs1, hs2, euclidProjRight_euclidInclRight]

/-- Norm equivalence lower bound: for every $\mathbf{x} \in W^n[a, b]$,
$\|\mathbf{x}\|_X \le \|\mathbf{x}\|_H$. -/
theorem normX_le_normH {a b : ℝ} {n₀ n₁ n₂ : ℕ} (x : SobolevState a b n₀ n₁ n₂) :
    SobolevState.normX x ≤ SobolevState.normH x := by
  rw [SobolevState.normX_def, SobolevState.diffOp_def, SobolevState.normH_def]
  calc
    ‖IntervalL2.incl30 x.x0 + IntervalL2.incl31 (IntervalH1.deriv x.x1) +
        IntervalL2.incl32 (IntervalH2.deriv2 x.x2)‖
        ≤ ‖IntervalL2.incl30 x.x0 + IntervalL2.incl31 (IntervalH1.deriv x.x1)‖ +
            ‖IntervalL2.incl32 (IntervalH2.deriv2 x.x2)‖ := norm_add_le _ _
    _ ≤ ‖IntervalL2.incl30 x.x0‖ + ‖IntervalL2.incl31 (IntervalH1.deriv x.x1)‖ +
          ‖IntervalL2.incl32 (IntervalH2.deriv2 x.x2)‖ := by
          gcongr
          exact norm_add_le _ _
    _ = ‖x.x0‖ + ‖IntervalH1.deriv x.x1‖ + ‖IntervalH2.deriv2 x.x2‖ := by
          have h1 : ‖IntervalL2.incl31 (m₀ := n₀) (m₂ := n₂) (IntervalH1.deriv x.x1)‖ =
              ‖IntervalH1.deriv x.x1‖ := by
            rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), IntervalL2.norm_sq_split3]
            simp
          have h2 : ‖IntervalL2.incl32 (m₀ := n₀) (m₁ := n₁) (IntervalH2.deriv2 x.x2)‖ =
              ‖IntervalH2.deriv2 x.x2‖ := by
            rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), IntervalL2.norm_sq_split3]
            simp
          rw [norm_incl30, h1, h2]
    _ ≤ ‖x.x0‖ + (‖IntervalH1.value x.x1‖ + ‖IntervalH1.deriv x.x1‖) +
          (‖IntervalH2.value x.x2‖ + ‖IntervalH2.deriv x.x2‖ + ‖IntervalH2.deriv2 x.x2‖) := by
          linarith [norm_nonneg (IntervalH1.value x.x1), norm_nonneg (IntervalH2.value x.x2),
            norm_nonneg (IntervalH2.deriv x.x2)]

/-- Quantitative Sobolev $H$-norm bound on reconstructed states:
$$\|\mathcal{T}_{\text{state}}\hat{\mathbf{x}}\|_H \le
(3 + 2\|\mathcal{T}\| + \|\mathcal{R}_D\|)\|\hat{\mathbf{x}}\|_{L_2}.$$ -/
theorem normH_piState_le (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (xf : IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    SobolevState.normH (piState a b hab Gb xf) ≤
      (3 + 2 * ‖piTOp a b Gb‖ + ‖rdOp a b Gb‖) * ‖xf‖ := by
  let y := piState a b hab Gb xf
  have hx0 : ‖y.x0‖ ≤ ‖xf‖ := by
    simpa [y, piState_def] using norm_proj30_le xf
  have hdx1 : ‖IntervalH1.deriv y.x1‖ ≤ ‖xf‖ := by
    simpa [y, piState_def] using norm_proj31_le xf
  have hddx2 : ‖IntervalH2.deriv2 y.x2‖ ≤ ‖xf‖ := by
    simpa [y, piState_def] using norm_proj32_le xf
  have hv1 : IntervalH1.value y.x1 = IntervalL2.proj31 (piTOp a b Gb xf) := by
    rw [← toL2_piState a b hab Gb xf]
    simp [y, SobolevState.toL2_def]
  have hv2 : IntervalH2.value y.x2 = IntervalL2.proj32 (piTOp a b Gb xf) := by
    rw [← toL2_piState a b hab Gb xf]
    simp [y, SobolevState.toL2_def]
  have hdx2 : IntervalH2.deriv y.x2 =
      IntervalL2.proj31 (IntervalL2.projRight (rdOp a b Gb xf)) := by
    rw [← allDerivs_piState a b hab Gb xf]
    simp [y, SobolevState.allDerivs_def, projRight_inclLeft, projRight_inclRight]
  have hnv1 : ‖IntervalH1.value y.x1‖ ≤ ‖piTOp a b Gb‖ * ‖xf‖ := by
    rw [hv1]
    exact le_trans (norm_proj31_le _) (ContinuousLinearMap.le_opNorm _ _)
  have hnv2 : ‖IntervalH2.value y.x2‖ ≤ ‖piTOp a b Gb‖ * ‖xf‖ := by
    rw [hv2]
    exact le_trans (norm_proj32_le _) (ContinuousLinearMap.le_opNorm _ _)
  have hndx2 : ‖IntervalH2.deriv y.x2‖ ≤ ‖rdOp a b Gb‖ * ‖xf‖ := by
    rw [hdx2]
    exact le_trans (norm_proj31_le _)
      (le_trans (norm_projRight_le _) (ContinuousLinearMap.le_opNorm _ _))
  change ‖y.x0‖ + (‖IntervalH1.value y.x1‖ + ‖IntervalH1.deriv y.x1‖) +
    (‖IntervalH2.value y.x2‖ + ‖IntervalH2.deriv y.x2‖ + ‖IntervalH2.deriv2 y.x2‖) ≤ _
  linarith

/-- Norm equivalence upper bound: when $\{n, \mathbf{G}_b\}$ is admissible, there exists a
constant $c_0 > 0$ such that $\|\mathbf{x}\|_H \le c_0 \|\mathbf{x}\|_X$ for all
$\mathbf{x} \in X$. -/
theorem normH_le_const_mul_normX (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ x : SobolevState a b n₀ n₁ n₂, inPDEDomain Gb x →
        SobolevState.normH x ≤ c₀ * SobolevState.normX x := by
  refine ⟨3 + 2 * ‖piTOp a b Gb‖ + ‖rdOp a b Gb‖, ?_, ?_⟩
  · linarith [norm_nonneg (piTOp a b Gb), norm_nonneg (rdOp a b Gb)]
  · intro x hx
    conv_lhs => rw [← piState_diffOp_of_mem_pdeDomain a b hab hadm hx]
    exact normH_piState_le a b hab Gb (SobolevState.diffOp x)

/-! ### Equivalence of PDE and PIE exponential stability -/

private lemma norm_le_mul_exp_of_piState_normH {a b : ℝ} (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    {c₀ M α t : ℝ} (hc₀ : ∀ x, inPDEDomain Gb x → SobolevState.normH x ≤ c₀ * SobolevState.normX x)
    (hM : 0 ≤ M) {xf0 xft : IntervalL2 a b (nxDim n₀ n₁ n₂)}
    (h2 : SobolevState.normH (piState a b hab Gb xft) ≤
      M * SobolevState.normH (piState a b hab Gb xf0) * Real.exp (-α * t)) :
    ‖xft‖ ≤ M * c₀ * ‖xf0‖ * Real.exp (-α * t) := by
  have hx0_dom : inPDEDomain Gb (piState a b hab Gb xf0) :=
    piState_mem_pdeDomain a b hab hadm xf0
  have h1 : ‖xft‖ ≤ SobolevState.normH (piState a b hab Gb xft) := by
    rw [← piState_normX a b hab Gb xft]
    exact normX_le_normH _
  have h3 : SobolevState.normH (piState a b hab Gb xf0) ≤ c₀ * ‖xf0‖ := by
    rw [← piState_normX a b hab Gb xf0]
    exact hc₀ _ hx0_dom
  calc
    ‖xft‖ ≤ SobolevState.normH (piState a b hab Gb xft) := h1
    _ ≤ M * SobolevState.normH (piState a b hab Gb xf0) * Real.exp (-α * t) := h2
    _ ≤ M * (c₀ * ‖xf0‖) * Real.exp (-α * t) := by gcongr
    _ = M * c₀ * ‖xf0‖ * Real.exp (-α * t) := by ring

/-- Forward stability implication: if the PDE $\{n, \mathbf{G}_b, \mathbf{G}_p\}$ is exponentially
stable under literal PDE solutions, then under admissible boundary conditions the PIE
$\{\mathcal{T}, \mathcal{A}\}$ is exponentially stable.

For every nontrivial system (`a < b`, `IsAdmissibleBC a b Gb`, and `0 < nxDim n₀ n₁ n₂`), both
sides are universally `False` via the 1-point spike at `t = 1` (`not_isExpStablePDE_of_pos_dim`,
`not_isExpStablePIE_of_pos_dim`), making this literal almost-everywhere implication `False → False`
on all nontrivial systems (and non-trivial `True → True` only when `n₀ = n₁ = n₂ = 0`);
`classicalExpStablePIE_of_classicalExpStablePDE` is the non-vacuous classical counterpart. -/
theorem expStablePIE_of_expStablePDE (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    (hpde : IsExpStablePDE Gb Gp) :
    IsExpStablePIE (piTOp a b Gb) (piAOp a b Gb Gp) := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := normH_le_const_mul_normX a b hab hadm
  rw [isExpStablePDE_iff] at hpde
  rw [isExpStablePIE_iff]
  obtain ⟨M, α, hM, hα, hstab⟩ := hpde
  refine ⟨M * c₀, α, mul_pos hM hc₀_pos, hα, ?_⟩
  intro xf0 xf hpie_sat t ht
  obtain ⟨dxf, hpie⟩ := (satisfiesPIE_iff _ _ _ _).mp hpie_sat
  have hpde_sol := pieSolution_to_pdeSolution a b hab hadm Gp hpie
  have hx0_dom : inPDEDomain Gb (piState a b hab Gb xf0) :=
    piState_mem_pdeDomain a b hab hadm xf0
  have h2 := hstab (piState a b hab Gb xf0) (fun τ ↦ piState a b hab Gb (xf τ))
    hx0_dom ((satisfiesPDE_iff _ _ _ _).mpr ⟨_, hpde_sol⟩) t ht
  exact norm_le_mul_exp_of_piState_normH hab hadm hc₀ hM.le h2

/-- Given admissible $\{n, \mathbf{G}_b\}$, exponential stability of the PDE over regular
trajectories is equivalent to exponential stability of the PIE $\{\mathcal{T}, \mathcal{A}\}$.

For every nontrivial system (`a < b`, `IsAdmissibleBC a b Gb`, and `0 < nxDim n₀ n₁ n₂`), both
sides are universally `False` via the 1-point spike at `t = 1`
(`not_isRegularExpStablePDE_of_pos_dim`, `not_isExpStablePIE_of_pos_dim`), making this literal
almost-everywhere equivalence `False ↔ False` on all nontrivial systems (and non-trivial
`True ↔ True` only when `n₀ = n₁ = n₂ = 0`); `classicalExpStablePDE_iff_classicalExpStablePIE`
is the non-vacuous classical counterpart. -/
theorem expStablePDE_iff_expStablePIE (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) :
    IsRegularExpStablePDE Gb Gp ↔ IsExpStablePIE (piTOp a b Gb) (piAOp a b Gb Gp) := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := normH_le_const_mul_normX a b hab hadm
  rw [isRegularExpStablePDE_iff, isExpStablePIE_iff]
  constructor
  · rintro ⟨M, α, hM, hα, hstab⟩
    refine ⟨M * c₀, α, mul_pos hM hc₀_pos, hα, ?_⟩
    intro xf0 xf hpie_sat t ht
    have hreg := pieSolution_to_regularPDESolution a b hab hadm Gp hpie_sat
    have hx0_dom : inPDEDomain Gb (piState a b hab Gb xf0) :=
      piState_mem_pdeDomain a b hab hadm xf0
    have h2 := hstab (piState a b hab Gb xf0) (fun τ ↦ piState a b hab Gb (xf τ))
      hx0_dom hreg t ht
    exact norm_le_mul_exp_of_piState_normH hab hadm hc₀ hM.le h2
  · rintro ⟨M, α, hM, hα, hstab⟩
    refine ⟨c₀ * M, α, mul_pos hc₀_pos hM, hα, ?_⟩
    intro x0 x hx0 hreg t ht
    have hpie := regularPDESolution_to_satisfiesPIE a b hab hadm Gp hreg
    rw [satisfiesRegularPDE_iff] at hreg
    rcases hreg with ⟨dx, hpde, _⟩
    have h1 := hc₀ (x t) (hpde.in_domain t ht)
    have h2 := hstab (SobolevState.diffOp x0) (fun τ ↦ SobolevState.diffOp (x τ)) hpie t ht
    have h3 : SobolevState.normX x0 ≤ SobolevState.normH x0 := normX_le_normH x0
    calc
      SobolevState.normH (x t) ≤ c₀ * SobolevState.normX (x t) := h1
      _ = c₀ * ‖SobolevState.diffOp (x t)‖ := rfl
      _ ≤ c₀ * (M * ‖SobolevState.diffOp x0‖ * Real.exp (-α * t)) := by gcongr
      _ = c₀ * (M * SobolevState.normX x0 * Real.exp (-α * t)) := rfl
      _ ≤ c₀ * (M * SobolevState.normH x0 * Real.exp (-α * t)) := by gcongr
      _ = c₀ * M * SobolevState.normH x0 * Real.exp (-α * t) := by ring

/-- Classical-solution forward stability implication: if the PDE $\{n, \mathbf{G}_b, \mathbf{G}_p\}$
is exponentially stable on classical trajectories, then under admissible boundary conditions the PIE
$\{\mathcal{T}, \mathcal{A}\}$ is exponentially stable on classical trajectories. -/
theorem classicalExpStablePIE_of_classicalExpStablePDE (a b : ℝ) (hab : a < b)
    {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    (hpde : IsClassicalExpStablePDE Gb Gp) :
    IsClassicalExpStablePIE (piTOp a b Gb) (piAOp a b Gb Gp) := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := normH_le_const_mul_normX a b hab hadm
  rw [isClassicalExpStablePDE_iff] at hpde
  rw [isClassicalExpStablePIE_iff]
  obtain ⟨M, α, hM, hα, hstab⟩ := hpde
  refine ⟨M * c₀, α, mul_pos hM hc₀_pos, hα, ?_⟩
  intro xf0 xf dxf hpie t ht
  have hpde_sol := classicalPIESolution_to_classicalPDESolution a b hab hadm Gp hpie
  have hx0_dom : inPDEDomain Gb (piState a b hab Gb xf0) :=
    piState_mem_pdeDomain a b hab hadm xf0
  have h2 := hstab (piState a b hab Gb xf0) (fun τ ↦ piState a b hab Gb (xf τ))
    (fun τ ↦ SobolevState.toL2 (piState a b hab Gb (dxf τ))) hx0_dom hpde_sol t ht
  exact norm_le_mul_exp_of_piState_normH hab hadm hc₀ hM.le h2

/-- Classical-solution equivalence of exponential stability: under admissible $\{n, \mathbf{G}_b\}$,
regular classical exponential stability of the PDE is equivalent to classical exponential stability
of the PIE $\{\mathcal{T}, \mathcal{A}\}$. -/
theorem classicalExpStablePDE_iff_classicalExpStablePIE (a b : ℝ) (hab : a < b)
    {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) :
    IsClassicalRegularExpStablePDE Gb Gp ↔
      IsClassicalExpStablePIE (piTOp a b Gb) (piAOp a b Gb Gp) := by
  classical
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := normH_le_const_mul_normX a b hab hadm
  rw [isClassicalRegularExpStablePDE_iff, isClassicalExpStablePIE_iff]
  constructor
  · rintro ⟨M, α, hM, hα, hstab⟩
    refine ⟨M * c₀, α, mul_pos hM hc₀_pos, hα, ?_⟩
    intro xf0 xf dxf hpie t ht
    have hpde_sol := classicalPIESolution_to_classicalPDESolution a b hab hadm Gp hpie
    have hx0_dom : inPDEDomain Gb (piState a b hab Gb xf0) :=
      piState_mem_pdeDomain a b hab hadm xf0
    have hdom_deriv : HasEverywherePDEDomainDeriv Gb
        (fun τ ↦ SobolevState.toL2 (piState a b hab Gb (dxf τ))) := by
      rw [hasEverywherePDEDomainDeriv_iff]
      exact fun τ _ ↦ ⟨piState a b hab Gb (dxf τ),
        piState_mem_pdeDomain a b hab hadm (dxf τ), rfl⟩
    have h2 := hstab (piState a b hab Gb xf0) (fun τ ↦ piState a b hab Gb (xf τ))
      (fun τ ↦ SobolevState.toL2 (piState a b hab Gb (dxf τ))) hx0_dom hpde_sol hdom_deriv t ht
    exact norm_le_mul_exp_of_piState_normH hab hadm hc₀ hM.le h2
  · rintro ⟨M, α, hM, hα, hstab⟩
    refine ⟨c₀ * M, α, mul_pos hc₀_pos hM, hα, ?_⟩
    intro x0 x dx _ hpde hdom t ht
    rw [hasEverywherePDEDomainDeriv_iff] at hdom
    let dxt : ℝ → SobolevState a b n₀ n₁ n₂ := fun τ ↦
      if h : ∃ d : SobolevState a b n₀ n₁ n₂, inPDEDomain Gb d ∧ SobolevState.toL2 d = dx τ then
        Classical.choose h
      else 0
    have hdxt : ∀ τ : ℝ, 0 ≤ τ →
        inPDEDomain Gb (dxt τ) ∧ SobolevState.toL2 (dxt τ) = dx τ := by
      intro τ hτ
      have hτ_ex := hdom τ hτ
      simp only [dxt, hτ_ex, ↓reduceDIte]
      exact Classical.choose_spec hτ_ex
    have hpie := classicalPDESolution_to_classicalPIESolution a b hab hadm Gp hpde dxt hdxt
    have h1 := hc₀ (x t) (hpde.in_domain t ht)
    have h2 := hstab (SobolevState.diffOp x0) (fun τ ↦ SobolevState.diffOp (x τ))
      (fun τ ↦ SobolevState.diffOp (dxt τ)) hpie t ht
    have h3 : SobolevState.normX x0 ≤ SobolevState.normH x0 := normX_le_normH x0
    calc
      SobolevState.normH (x t) ≤ c₀ * SobolevState.normX (x t) := h1
      _ = c₀ * ‖SobolevState.diffOp (x t)‖ := rfl
      _ ≤ c₀ * (M * ‖SobolevState.diffOp x0‖ * Real.exp (-α * t)) := by gcongr
      _ = c₀ * (M * SobolevState.normX x0 * Real.exp (-α * t)) := rfl
      _ ≤ c₀ * (M * SobolevState.normH x0 * Real.exp (-α * t)) := by gcongr
      _ = c₀ * M * SobolevState.normH x0 * Real.exp (-α * t) := by ring

/-! ### Pure-ODE reductions when $n_1 = n_2 = 0$ -/

private lemma intervalL2_zero_eq_zero {a b : ℝ} (v : IntervalL2 a b 0) : v = 0 := by
  apply Lp.ext_iff.mpr
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 0)) 2
    (volume.restrict (Set.Ioo a b))] with s hs
  rw [hs]
  ext i
  exact Fin.elim0 i

private lemma intervalH1_zero_eq_zero {a b : ℝ} (u : IntervalH1 a b 0) : u = 0 := by
  ext i
  exact Fin.elim0 i

private lemma intervalH2_zero_eq_zero {a b : ℝ} (u : IntervalH2 a b 0) : u = 0 := by
  ext i
  exact Fin.elim0 i

private lemma isAdmissibleBC_ode_nBC {a b : ℝ} {n₀ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ 0 0 nBC} (hadm : IsAdmissibleBC a b Gb) : nBC = 0 := by
  obtain ⟨hBC, _⟩ := (isAdmissibleBC_iff_det a b Gb).mp hadm
  exact hBC

private lemma inPDEDomain_ode {a b : ℝ} {n₀ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ 0 0 nBC} (hadm : IsAdmissibleBC a b Gb)
    (x : SobolevState a b n₀ 0 0) : inPDEDomain Gb x := by
  have hn : nBC = 0 := isAdmissibleBC_ode_nBC hadm
  subst hn
  rw [inPDEDomain_iff]
  ext i
  exact Fin.elim0 i

private lemma toL2_ode {a b : ℝ} {n₀ : ℕ} (x : SobolevState a b n₀ 0 0) :
    SobolevState.toL2 x = IntervalL2.incl30 x.x0 := by
  simp only [SobolevState.toL2_def, intervalH1_zero_eq_zero x.x1, intervalH2_zero_eq_zero x.x2,
    IntervalH1.value_zero, IntervalH2.value_zero, map_zero, add_zero]

private lemma incl30_proj30_ode {a b : ℝ} {n₀ : ℕ} (v : IntervalL2 a b (nxDim n₀ 0 0)) :
    IntervalL2.incl30 (m₁ := 0) (m₂ := 0) (IntervalL2.proj30 v) = v := by
  have h1 : IntervalL2.proj31 v = 0 := intervalL2_zero_eq_zero _
  have h2 : IntervalL2.proj32 v = 0 := intervalL2_zero_eq_zero _
  conv_rhs => rw [← IntervalL2.incl3_proj3_sum v]
  simp only [h1, h2, map_zero, add_zero]

private lemma hasEverywherePDEDomainDeriv_ode {a b : ℝ} {n₀ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ 0 0 nBC} (hadm : IsAdmissibleBC a b Gb)
    (dx : ℝ → IntervalL2 a b (nxDim n₀ 0 0)) :
    HasEverywherePDEDomainDeriv Gb dx := by
  rw [hasEverywherePDEDomainDeriv_iff]
  intro t _
  refine ⟨⟨IntervalL2.proj30 (dx t), 0, 0⟩, inPDEDomain_ode hadm _, ?_⟩
  rw [toL2_ode]
  exact incl30_proj30_ode (dx t)

private lemma hasPDEDomainDeriv_ode {a b : ℝ} {n₀ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ 0 0 nBC} (hadm : IsAdmissibleBC a b Gb)
    (dx : ℝ → IntervalL2 a b (nxDim n₀ 0 0)) :
    HasPDEDomainDeriv Gb dx := by
  rw [hasPDEDomainDeriv_iff]
  have h := (hasEverywherePDEDomainDeriv_iff Gb dx).mp (hasEverywherePDEDomainDeriv_ode hadm dx)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  exact h t ht

private lemma normH_eq_norm_toL2_ode {a b : ℝ} {n₀ : ℕ} (x : SobolevState a b n₀ 0 0) :
    SobolevState.normH x = ‖SobolevState.toL2 x‖ := by
  rw [SobolevState.normH_def, intervalH1_zero_eq_zero x.x1, intervalH2_zero_eq_zero x.x2,
    IntervalH1.value_zero, IntervalH1.deriv_zero, IntervalH2.value_zero, IntervalH2.deriv_zero,
    IntervalH2.deriv2_zero]
  simp only [norm_zero, add_zero]
  rw [toL2_ode, norm_incl30]

/-- Unconditional pure-ODE stability equivalence: when $n_1 = n_2 = 0$ and boundary conditions
are admissible, literal PDE exponential stability is equivalent to PIE exponential stability.

For every nontrivial ODE system (`a < b`, `IsAdmissibleBC a b Gb`, and `0 < n₀`, so that
`0 < nxDim n₀ 0 0`), both sides are universally `False` via the 1-point spike at `t = 1`
(`not_isExpStablePDE_of_pos_dim`, `not_isExpStablePIE_of_pos_dim`), making this literal
almost-everywhere equivalence `False ↔ False` on all nontrivial systems (and non-trivial
`True ↔ True` only when `n₀ = n₁ = n₂ = 0`);
`classicalExpStablePDE_iff_classicalExpStablePIE_ode` is the non-vacuous classical counterpart. -/
theorem expStablePDE_iff_expStablePIE_ode (a b : ℝ) (hab : a < b) {n₀ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ 0 0 nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ 0 0) :
    IsExpStablePDE Gb Gp ↔ IsExpStablePIE (piTOp a b Gb) (piAOp a b Gb Gp) := by
  have hreg : IsExpStablePDE Gb Gp ↔ IsRegularExpStablePDE Gb Gp := by
    rw [isExpStablePDE_iff, isRegularExpStablePDE_iff]
    refine exists_congr fun M ↦ exists_congr fun α ↦ ?_
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    refine forall_congr' fun x0 ↦ forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
    have hsat : SatisfiesRegularPDE Gb Gp x0 x ↔ SatisfiesPDE Gb Gp x0 x := by
      rw [satisfiesRegularPDE_iff, satisfiesPDE_iff]
      constructor
      · rintro ⟨dx, hsol, _⟩
        exact ⟨dx, hsol⟩
      · rintro ⟨dx, hsol⟩
        exact ⟨dx, hsol, hasPDEDomainDeriv_ode hadm dx⟩
    rw [hsat]
  rw [hreg]
  exact expStablePDE_iff_expStablePIE a b hab hadm Gp

/-- Unconditional pure-ODE classical stability equivalence: when $n_1 = n_2 = 0$ and boundary
conditions are admissible, classical PDE exponential stability is equivalent to classical PIE
exponential stability. -/
theorem classicalExpStablePDE_iff_classicalExpStablePIE_ode (a b : ℝ) (hab : a < b)
    {n₀ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ 0 0 nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ 0 0) :
    IsClassicalExpStablePDE Gb Gp ↔
      IsClassicalExpStablePIE (piTOp a b Gb) (piAOp a b Gb Gp) := by
  have hreg : IsClassicalExpStablePDE Gb Gp ↔ IsClassicalRegularExpStablePDE Gb Gp := by
    rw [isClassicalExpStablePDE_iff, isClassicalRegularExpStablePDE_iff]
    refine exists_congr fun M ↦ exists_congr fun α ↦ ?_
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    refine forall_congr' fun x0 ↦ forall_congr' fun x ↦ forall_congr' fun dx ↦ ?_
    refine forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
    have hdom := hasEverywherePDEDomainDeriv_ode hadm dx
    exact ⟨fun h _ ↦ h, fun h ↦ h hdom⟩
  rw [hreg]
  exact classicalExpStablePDE_iff_classicalExpStablePIE a b hab hadm Gp

/-! ### Universal 1-point spike refutation of literal a.e. exponential stability -/

/-- Universal 1-point spike refutation of literal almost-everywhere PIE exponential stability:
whenever $a < b$ and $n > 0$, no PIE $\{\mathcal{T}, \mathcal{A}\}$ on $L_2^n[a, b]$ satisfies
`IsExpStablePIE T A`, as witnessed by the trajectory $\mathbf{x}_f(t) = \mathbf{1}_{\{1\}}(t)v$
for a nonzero constant $v \in L_2^n[a, b]$. -/
theorem not_isExpStablePIE_of_pos_dim (a b : ℝ) (hab : a < b) {n : ℕ}
    (T A : IntervalL2 a b n →L[ℝ] IntervalL2 a b n) (hpos : 0 < n) :
    ¬ IsExpStablePIE T A := by
  intro hpie
  rw [isExpStablePIE_iff] at hpie
  rcases hpie with ⟨M, α, _hM, _hα, hstab⟩
  let u0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hpos⟩ (1 : ℝ)
  have hu0 : u0 ≠ 0 := by
    intro hu
    have h0 : u0 ⟨0, hpos⟩ = (0 : EuclideanSpace ℝ (Fin n)) ⟨0, hpos⟩ := by rw [hu]
    simp [u0] at h0
  have hv_mem : MemLp (fun _ : ℝ ↦ u0) 2 (volume.restrict (Set.Ioo a b)) := memLp_const u0
  let v : IntervalL2 a b n := hv_mem.toLp (fun _ : ℝ ↦ u0)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hae : ∀ᵐ _s ∂volume.restrict (Set.Ioo a b), u0 = 0 := by
      filter_upwards [MemLp.coeFn_toLp hv_mem,
        Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Set.Ioo a b))] with s h1 h2
      have hvs : (v : ℝ → EuclideanSpace ℝ (Fin n)) s =
          ((0 : IntervalL2 a b n) : ℝ → EuclideanSpace ℝ (Fin n)) s := by
        rw [hv0]
      rw [h1, h2, Pi.zero_apply] at hvs
      exact hvs
    have hae_univ : volume.restrict (Set.Ioo a b) Set.univ = 0 := by
      have hset : { _s : ℝ | ¬ u0 = 0 } = Set.univ := Set.eq_univ_of_forall fun _ ↦ hu0
      rw [← hset]
      exact ae_iff.mp hae
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hae_univ
    linarith
  classical
  let xf : ℝ → IntervalL2 a b n := fun t ↦ if t = 1 then v else 0
  let dxf : ℝ → IntervalL2 a b n := fun _ ↦ 0
  have hae_ne_one : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), t ≠ 1 := by
    rw [ae_iff]
    have hsub : {t : ℝ | ¬ t ≠ 1} ∩ Set.Ici (0 : ℝ) ⊆ ({1} : Set ℝ) :=
      fun _ ⟨ht, _⟩ ↦ not_not.mp ht
    rw [Measure.restrict_apply' measurableSet_Ici]
    exact measure_mono_null hsub Real.volume_singleton
  have hsol : IsPIESolution T A 0 xf dxf :=
    { ic := by
        dsimp only [xf]
        split_ifs with h
        · exact (zero_ne_one h).elim
        · rfl
      ae_diff := by
        filter_upwards [hae_ne_one] with t ht
        rw [HasTDerivAt_iff]
        have h0 : dxf t = 0 := rfl
        rw [h0, map_zero]
        refine (hasDerivAt_const t (0 : IntervalL2 a b n)).congr_of_eventuallyEq ?_
        filter_upwards [eventually_ne_nhds ht] with τ hτ
        dsimp only [xf]
        split_ifs with hτ1
        · exact (hτ hτ1).elim
        · exact map_zero T
      ae_eq := by
        filter_upwards [hae_ne_one] with t ht
        dsimp only [xf, dxf]
        split_ifs with ht1
        · exact (ht ht1).elim
        · rw [map_zero, map_zero] }
  have hsat : SatisfiesPIE T A 0 xf := (satisfiesPIE_iff T A 0 xf).mpr ⟨dxf, hsol⟩
  have hle := hstab 0 xf hsat 1 zero_le_one
  have hxf1 : xf 1 = v := by
    dsimp only [xf]
    split_ifs with h
    · rfl
    · exact (h rfl).elim
  rw [hxf1, norm_zero, mul_zero, zero_mul] at hle
  exact hv_ne (norm_le_zero_iff.mp hle)

/-- Universal 1-point spike refutation of literal almost-everywhere regular PDE exponential
stability: whenever $a < b$, $\{n, \mathbf{G}_b\}$ is admissible, and $n_{\mathbf{x}} > 0$,
no PDE satisfies `IsRegularExpStablePDE Gb Gp`. -/
theorem not_isRegularExpStablePDE_of_pos_dim (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) (hpos : 0 < nxDim n₀ n₁ n₂) :
    ¬ IsRegularExpStablePDE Gb Gp :=
  (expStablePDE_iff_expStablePIE a b hab hadm Gp).not.mpr
    (not_isExpStablePIE_of_pos_dim a b hab _ _ hpos)

/-- Universal 1-point spike refutation of literal almost-everywhere PDE exponential stability:
whenever $a < b$, $\{n, \mathbf{G}_b\}$ is admissible, and $n_{\mathbf{x}} > 0$, no PDE satisfies
`IsExpStablePDE Gb Gp`. -/
theorem not_isExpStablePDE_of_pos_dim (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) (hpos : 0 < nxDim n₀ n₁ n₂) :
    ¬ IsExpStablePDE Gb Gp :=
  fun hpde ↦ not_isExpStablePIE_of_pos_dim a b hab _ _ hpos
    (expStablePIE_of_expStablePDE a b hab hadm Gp hpde)

/-! ### Lyapunov LPI stability criterion -/

private lemma lyapunov_trajectory_decay {a b : ℝ} (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (R H : IntervalL2 a b (nxDim n₀ n₁ n₂) →L[ℝ] IntervalL2 a b (nxDim n₀ n₁ n₂))
    (hR_coerc : ∀ y : IntervalL2 a b (nxDim n₀ n₁ n₂), α * ‖y‖ ^ 2 ≤ inner ℝ y (R y))
    (hH_coerc : ∀ xf : IntervalL2 a b (nxDim n₀ n₁ n₂),
      δ * ‖piTOp a b Gb xf‖ ^ 2 ≤ inner ℝ xf (H xf))
    (hLyap : H =
      -((piTOp a b Gb).adjoint.comp (R.comp (piAOp a b Gb Gp)) +
        (piAOp a b Gb Gp).adjoint.comp (R.comp (piTOp a b Gb))))
    {x0 : SobolevState a b n₀ n₁ n₂}
    {x : ℝ → SobolevState a b n₀ n₁ n₂}
    {dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)}
    (hpde : IsClassicalPDESolution Gb Gp x0 x dx)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖SobolevState.toL2 (x t)‖ ≤
      Real.sqrt ((‖R‖ + 1) / α) * ‖SobolevState.toL2 x0‖ *
        Real.exp (-(δ / (2 * (‖R‖ + 1))) * t) := by
  let T := piTOp a b Gb
  let A := piAOp a b Gb Gp
  let xf : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂) := fun τ ↦ SobolevState.diffOp (x τ)
  let k : ℝ := ‖R‖ + 1
  have hk_pos : 0 < k := by linarith [norm_nonneg R]
  let lam : ℝ := δ / k
  have hlam_pos : 0 < lam := div_pos hδ hk_pos
  let V : ℝ → ℝ := fun τ ↦ inner ℝ (T (xf τ)) (R (T (xf τ)))
  let W : ℝ → ℝ := fun τ ↦ Real.exp (lam * τ) * V τ
  have hV_lower : ∀ τ : ℝ, α * ‖T (xf τ)‖ ^ 2 ≤ V τ := fun τ ↦ hR_coerc (T (xf τ))
  have hV_upper : ∀ τ : ℝ, V τ ≤ k * ‖T (xf τ)‖ ^ 2 := by
    intro τ
    calc
      V τ ≤ ‖T (xf τ)‖ * ‖R (T (xf τ))‖ := real_inner_le_norm _ _
      _ ≤ ‖T (xf τ)‖ * (‖R‖ * ‖T (xf τ)‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖R‖ * ‖T (xf τ)‖ ^ 2 := by ring
      _ ≤ (‖R‖ + 1) * ‖T (xf τ)‖ ^ 2 := by nlinarith [sq_nonneg ‖T (xf τ)‖]
  have hV_deriv : ∀ τ : ℝ, 0 ≤ τ →
      HasDerivWithinAt V (-inner ℝ (xf τ) (H (xf τ))) (Set.Ici 0) τ := by
    intro τ hτ
    have hT_diff : HasDerivWithinAt (fun s ↦ T (xf s)) (dx τ) (Set.Ici 0) τ :=
      classicalPDESolution_hasTDerivWithinAt a b hab hadm Gp hpde hτ
    have hdx_eq : dx τ = A (xf τ) := by
      dsimp [A, xf]
      rw [hpde.everywhere_eq τ hτ, pdeRHS_eq_piAOp_diffOp a b hab hadm Gp (hpde.in_domain τ hτ)]
    rw [hdx_eq] at hT_diff
    have hRT_diff : HasDerivWithinAt (fun s ↦ R (T (xf s))) (R (A (xf τ))) (Set.Ici 0) τ :=
      R.hasFDerivAt.comp_hasDerivWithinAt τ hT_diff
    have hinner := HasDerivWithinAt.inner ℝ hT_diff hRT_diff
    have hval : inner ℝ (T (xf τ)) (R (A (xf τ))) + inner ℝ (A (xf τ)) (R (T (xf τ))) =
        -inner ℝ (xf τ) (H (xf τ)) := by
      rw [hLyap, neg_apply, inner_neg_right, neg_neg, add_apply, inner_add_right,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    rwa [hval] at hinner
  have hW_deriv : ∀ τ : ℝ, 0 ≤ τ →
      HasDerivWithinAt W
        (Real.exp (lam * τ) * (-inner ℝ (xf τ) (H (xf τ)) + lam * V τ)) (Set.Ici 0) τ := by
    intro τ hτ
    have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam τ := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id τ).const_mul lam
    have hexp : HasDerivWithinAt (fun s ↦ Real.exp (lam * s))
        (Real.exp (lam * τ) * lam) (Set.Ici 0) τ :=
      hlin.exp.hasDerivWithinAt
    have hprod := hexp.mul (hV_deriv τ hτ)
    convert hprod using 1
    ring
  have hW_cont : ContinuousOn W (Set.Ici 0) := fun τ hτ ↦ (hW_deriv τ hτ).continuousWithinAt
  have hW_diff_open : DifferentiableOn ℝ W (interior (Set.Ici (0 : ℝ))) := by
    rw [interior_Ici]
    intro τ hτ
    have hd := (hW_deriv τ hτ.le).hasDerivAt (Ici_mem_nhds hτ)
    exact hd.differentiableAt.differentiableWithinAt
  have hW_nonpos : ∀ τ ∈ interior (Set.Ici (0 : ℝ)), deriv W τ ≤ 0 := by
    rw [interior_Ici]
    intro τ hτ
    have hd := (hW_deriv τ hτ.le).hasDerivAt (Ici_mem_nhds hτ)
    rw [hd.deriv]
    have hH_bound : δ * ‖T (xf τ)‖ ^ 2 ≤ inner ℝ (xf τ) (H (xf τ)) := hH_coerc (xf τ)
    have hV_bound : lam * V τ ≤ δ * ‖T (xf τ)‖ ^ 2 := by
      calc
        lam * V τ ≤ lam * (k * ‖T (xf τ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hV_upper τ) hlam_pos.le
        _ = (δ / k * k) * ‖T (xf τ)‖ ^ 2 := by ring
        _ = δ * ‖T (xf τ)‖ ^ 2 := by rw [div_mul_cancel₀ _ hk_pos.ne']
    have hsum : -inner ℝ (xf τ) (H (xf τ)) + lam * V τ ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsum
  have hW_anti : AntitoneOn W (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hW_cont hW_diff_open hW_nonpos
  have hWt_le_W0 : W t ≤ W 0 := hW_anti (Set.mem_Ici.mpr le_rfl) ht ht
  have hV0_bound : W 0 ≤ k * ‖SobolevState.toL2 x0‖ ^ 2 := by
    have h0 : T (xf 0) = SobolevState.toL2 x0 := by
      dsimp [T, xf]
      rw [hpde.ic, piTOp_diffOp a b hab hadm (hpde.ic ▸ hpde.in_domain 0 le_rfl)]
    simpa [W, h0] using hV_upper 0
  have hVt_exp : V t ≤ k * ‖SobolevState.toL2 x0‖ ^ 2 * Real.exp (-lam * t) := by
    have hmul : Real.exp (lam * t) * V t ≤ k * ‖SobolevState.toL2 x0‖ ^ 2 :=
      le_trans hWt_le_W0 hV0_bound
    calc
      V t = Real.exp (-(lam * t)) * (Real.exp (lam * t) * V t) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(lam * t)) * (k * ‖SobolevState.toL2 x0‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
      _ = k * ‖SobolevState.toL2 x0‖ ^ 2 * Real.exp (-lam * t) := by rw [neg_mul]; ring
  have hxt_eq : T (xf t) = SobolevState.toL2 (x t) := by
    dsimp [T, xf]
    exact piTOp_diffOp a b hab hadm (hpde.in_domain t ht)
  have hsq_bound : ‖SobolevState.toL2 (x t)‖ ^ 2 ≤
      (Real.sqrt (k / α) * ‖SobolevState.toL2 x0‖ * Real.exp (-(lam / 2) * t)) ^ 2 := by
    have h1 : α * ‖SobolevState.toL2 (x t)‖ ^ 2 ≤
        k * ‖SobolevState.toL2 x0‖ ^ 2 * Real.exp (-lam * t) := by
      rw [← hxt_eq]
      exact le_trans (hV_lower t) hVt_exp
    have h2 : ‖SobolevState.toL2 (x t)‖ ^ 2 ≤
        (k / α) * ‖SobolevState.toL2 x0‖ ^ 2 * Real.exp (-lam * t) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hα]
      linarith
    have hsqrt_sq : Real.sqrt (k / α) ^ 2 = k / α :=
      Real.sq_sqrt (div_nonneg hk_pos.le hα.le)
    have hexp_sq : Real.exp (-(lam / 2) * t) ^ 2 = Real.exp (-lam * t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    calc
      ‖SobolevState.toL2 (x t)‖ ^ 2 ≤
          (k / α) * ‖SobolevState.toL2 x0‖ ^ 2 * Real.exp (-lam * t) := h2
      _ = Real.sqrt (k / α) ^ 2 * ‖SobolevState.toL2 x0‖ ^ 2 * Real.exp (-(lam / 2) * t) ^ 2 := by
          rw [hsqrt_sq, hexp_sq]
      _ = (Real.sqrt (k / α) * ‖SobolevState.toL2 x0‖ * Real.exp (-(lam / 2) * t)) ^ 2 := by
          ring
  have hrhs_nonneg : 0 ≤ Real.sqrt (k / α) * ‖SobolevState.toL2 x0‖ * Real.exp (-(lam / 2) * t) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
  have hfinal := (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).mp hsq_bound
  have hlam2 : lam / 2 = δ / (2 * (‖R‖ + 1)) := by
    dsimp [lam, k]
    rw [div_div, mul_comm (‖R‖ + 1) 2]
  simpa [k, hlam2] using hfinal

/-- Lyapunov LPI $L_2$-decay criterion: suppose $\{n, \mathbf{G}_b\}$ is admissible and there
exist $\alpha, \delta > 0$ and bounded linear operators
$R, H \in \mathcal{L}(L_2^{n_{\mathbf{x}}}[a, b])$ satisfying $R \ge \alpha I$,
$H \ge \delta \mathcal{T}^*\mathcal{T}$, and
$H = -(\mathcal{T}^* R \mathcal{A} + \mathcal{A}^* R \mathcal{T})$. Then every classical PDE
solution $\mathbf{x}(t)$ decays exponentially in the $L_2$-norm. -/
theorem lpi_stability_L2 (a b : ℝ) (hab : a < b) {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (R H : IntervalL2 a b (nxDim n₀ n₁ n₂) →L[ℝ] IntervalL2 a b (nxDim n₀ n₁ n₂))
    (hR_coerc : ∀ y : IntervalL2 a b (nxDim n₀ n₁ n₂), α * ‖y‖ ^ 2 ≤ inner ℝ y (R y))
    (hH_coerc : ∀ xf : IntervalL2 a b (nxDim n₀ n₁ n₂),
      δ * ‖piTOp a b Gb xf‖ ^ 2 ≤ inner ℝ xf (H xf))
    (hLyap : H =
      -((piTOp a b Gb).adjoint.comp (R.comp (piAOp a b Gb Gp)) +
        (piAOp a b Gb Gp).adjoint.comp (R.comp (piTOp a b Gb)))) :
    ∃ M γ : ℝ, 0 < M ∧ 0 < γ ∧
      ∀ (x0 : SobolevState a b n₀ n₁ n₂) (x : ℝ → SobolevState a b n₀ n₁ n₂)
        (dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)),
        inPDEDomain Gb x0 → IsClassicalPDESolution Gb Gp x0 x dx →
        ∀ t : ℝ, 0 ≤ t →
          ‖SobolevState.toL2 (x t)‖ ≤ M * ‖SobolevState.toL2 x0‖ * Real.exp (-γ * t) := by
  refine ⟨Real.sqrt ((‖R‖ + 1) / α), δ / (2 * (‖R‖ + 1)), ?_, ?_, ?_⟩
  · exact Real.sqrt_pos.mpr (div_pos (by linarith [norm_nonneg R]) hα)
  · exact div_pos hδ (by linarith [norm_nonneg R])
  · intro x0 x dx _ hpde t ht
    exact lyapunov_trajectory_decay hab hadm Gp hα hδ R H hR_coerc hH_coerc hLyap hpde ht

/-- Unconditional Lyapunov LPI exponential stability in the pure-ODE case $n_1 = n_2 = 0$: under
admissible boundary conditions and the LPI hypotheses, the PDE is classically exponentially
stable in $\|\cdot\|_H$ (which coincides with $\|\cdot\|_{L_2}$). -/
theorem lpi_stability_ode (a b : ℝ) (hab : a < b) {n₀ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ 0 0 nBC} (hadm : IsAdmissibleBC a b Gb)
    (Gp : PDEDynamicsParams a b n₀ 0 0)
    {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (R H : IntervalL2 a b (nxDim n₀ 0 0) →L[ℝ] IntervalL2 a b (nxDim n₀ 0 0))
    (hR_coerc : ∀ y : IntervalL2 a b (nxDim n₀ 0 0), α * ‖y‖ ^ 2 ≤ inner ℝ y (R y))
    (hH_coerc : ∀ xf : IntervalL2 a b (nxDim n₀ 0 0),
      δ * ‖piTOp a b Gb xf‖ ^ 2 ≤ inner ℝ xf (H xf))
    (hLyap : H =
      -((piTOp a b Gb).adjoint.comp (R.comp (piAOp a b Gb Gp)) +
        (piAOp a b Gb Gp).adjoint.comp (R.comp (piTOp a b Gb)))) :
    IsClassicalExpStablePDE Gb Gp := by
  obtain ⟨M, γ, hM, hγ, hdec⟩ :=
    lpi_stability_L2 a b hab hadm Gp hα hδ R H hR_coerc hH_coerc hLyap
  rw [isClassicalExpStablePDE_iff]
  refine ⟨M, γ, hM, hγ, ?_⟩
  intro x0 x dx hx0 hpde t ht
  rw [normH_eq_norm_toL2_ode (x t), normH_eq_norm_toL2_ode x0]
  exact hdec x0 x dx hx0 hpde t ht

end Papers.arxiv_2212_08119
