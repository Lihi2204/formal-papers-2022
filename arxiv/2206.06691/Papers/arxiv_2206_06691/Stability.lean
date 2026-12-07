module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Pal, Swarup Poria, "Effect of
   Non-local Grazing on Dry-land Vegetation Dynamics", arXiv:2206.06691 (v2),
   https://arxiv.org/abs/2206.06691. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06691.Model
public import Papers.arxiv_2206_06691.SteadyStates
public import PaperLib.Analysis.ODE.PlanarStability
public import PaperLib.Analysis.ODE.RouthHurwitz

/-!
# Linear Stability and Turing Bifurcation Analysis of the Non-local Klausmeier Model

Formalizes the linear stability analysis of homogeneous steady states (HSSs) for the
dimensionless non-local grazing Klausmeier vegetation model from Section II.B.2 of Pal and Poria
(`arXiv:2206.06691v2`), together with non-vacuity and Turing instability benchmarks on the
parameter regime of Figs. 1–2.

## Main declarations

- `linearizedWaterRHS`, `linearizedVegRHS`, and `linearization_first_order_consistency`:
  linearized integro-differential perturbation system (eqs. (17)–(18)) and exact first-order
  expansion around any homogeneous steady state (eqs. (14)–(18)).
- `dispersionMatrix`, `dispersionMatrix_mulVec_fourier`, and `dispersion_charpoly_iff`:
  Fourier-mode dispersion matrix $L(k)$ (eq. (20)) and quadratic dispersion relation
  $\lambda^2 - \mathrm{Tr}(L)\lambda + \det(L) = 0$ (eq. (22)).
- `dispersionMatrix_bare`, `bareState_isHurwitzStable_homogeneous`, and
  `bareState_isHurwitzStable_heterogeneous`: unconditional Hurwitz stability of the bare state
  $\mathcal{B} = (a, 0)$ against both spatially homogeneous (eq. (24)) and heterogeneous
  perturbations for all three grazing types.
- `dispersionMatrix_vegetated`, `vegetated_trace_eq`, `vegetated_det_eq`,
  `vegetated_isHurwitzStable_iff`, `typeI_vegetated_det_zero_eq`,
  `no_hopf_instability_typeI_typeII`, and `turing_instability_of_det_neg`:
  simplified Jacobian $L_{\mathcal{V}}$ at vegetated states (eq. (25)), Type I saddle/node
  determinant factorization, absence of Hopf instability for homogeneously stable vegetated states
  under Type I and Type II grazing when $|\hat{\rho}(k)| \le 1$, and Turing instability for
  $\det L(k) < 0$.
- `paperBenchmarkParams` and concrete benchmark stability/instability theorems for Figs. 1–2.

## Source correspondence

- `Vegetation_PRE_Revision.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_06691

open MeasureTheory

/-! ### 1. Linearized Integro-Differential System and Dispersion Matrix -/

/-- Right-hand side of the linearized water equation (eq. (17)) for a small perturbation
$(\varepsilon_1 \psi, \varepsilon_2 \psi)$ around a homogeneous steady state $(w_{eq}, n_{eq})$:
$$\varepsilon_1 e\,\partial_{xx}\psi - \varepsilon_1(1 + n_{eq}^2)\psi
  - 2\varepsilon_2 w_{eq} n_{eq}\psi.$$ -/
def linearizedWaterRHS (p : DimensionlessParams) (wEq nEq eps1 eps2 psi psi_xx : ℝ) : ℝ :=
  eps1 * p.e * psi_xx - eps1 * (1 + nEq ^ 2) * psi - eps2 * (2 * wEq * nEq) * psi

/-- Defining equation for `linearizedWaterRHS`. -/
theorem linearizedWaterRHS_def (p : DimensionlessParams) (wEq nEq eps1 eps2 psi psi_xx : ℝ) :
    linearizedWaterRHS p wEq nEq eps1 eps2 psi psi_xx =
      eps1 * p.e * psi_xx - eps1 * (1 + nEq ^ 2) * psi - eps2 * (2 * wEq * nEq) * psi := by
  unfold linearizedWaterRHS; rfl

/-- Right-hand side of the linearized vegetation equation (eq. (18)) for a perturbation
$(\varepsilon_1 \psi, \varepsilon_2 \psi)$ around a homogeneous steady state $(w_{eq}, n_{eq})$
with spatial kernel convolution $I_\psi = \int \rho(|x - x'|)\psi(x')\,dx'$:
$$\varepsilon_1 n_{eq}^2 \psi + \varepsilon_2 \bigl(\partial_{xx}\psi +
  (-m_0 + 2 w_{eq} n_{eq} - G(n_{eq}))\psi - n_{eq} G'(n_{eq}) I_\psi\bigr).$$ -/
noncomputable def linearizedVegRHS (p : DimensionlessParams) (g : GrazingType)
    (wEq nEq eps1 eps2 psi psi_xx convPsi : ℝ) : ℝ :=
  eps1 * nEq ^ 2 * psi +
    eps2 * (psi_xx + (-p.m0 + 2 * wEq * nEq - grazingResponse p g nEq) * psi -
      nEq * grazingResponseDeriv p g nEq * convPsi)

/-- Defining equation for `linearizedVegRHS`. -/
theorem linearizedVegRHS_def (p : DimensionlessParams) (g : GrazingType)
    (wEq nEq eps1 eps2 psi psi_xx convPsi : ℝ) :
    linearizedVegRHS p g wEq nEq eps1 eps2 psi psi_xx convPsi =
      eps1 * nEq ^ 2 * psi +
        eps2 * (psi_xx + (-p.m0 + 2 * wEq * nEq - grazingResponse p g nEq) * psi -
          nEq * grazingResponseDeriv p g nEq * convPsi) := by
  unfold linearizedVegRHS; rfl

/-- **First-order linearization consistency** (eqs. (14)–(18)): when $(w_{eq}, n_{eq})$ is a
homogeneous steady state and $\rho$ is a normalized kernel, substituting
$w = w_{eq} + \varepsilon_1 \psi$, $n = n_{eq} + \varepsilon_2 \psi$ into the nonlinear PDE
right-hand sides reproduces `linearizedWaterRHS` and `linearizedVegRHS` up to explicit quadratic
remainder terms in $(\varepsilon_1, \varepsilon_2)$ and the grazing Taylor remainder. -/
theorem linearization_first_order_consistency {p : DimensionlessParams} {g : GrazingType}
    {wEq nEq : ℝ} (hss : IsHomogeneousSteadyState p g wEq nEq)
    {ρ ψ : ℝ → ℝ} (hρ : IsNormalizedKernel ρ)
    {x : ℝ} (hψ : Integrable (fun x' : ℝ ↦ ρ |x - x'| * ψ x'))
    (eps1 eps2 psi_xx : ℝ) :
    let wPert := wEq + eps1 * ψ x
    let nPert := nEq + eps2 * ψ x
    let convPsi := ∫ x' : ℝ, ρ |x - x'| * ψ x'
    let nBarPert := nonlocalWeightedDensity ρ (fun x' ↦ nEq + eps2 * ψ x') x
    let quadRem := (2 * eps1 * eps2 * nEq + eps2 ^ 2 * wEq + eps1 * eps2 ^ 2 * ψ x) * (ψ x) ^ 2
    let taylorRem := grazingResponse p g (nEq + eps2 * convPsi) - grazingResponse p g nEq -
      eps2 * grazingResponseDeriv p g nEq * convPsi
    (p.a - wPert - wPert * nPert ^ 2 + p.e * (eps1 * psi_xx) =
        linearizedWaterRHS p wEq nEq eps1 eps2 (ψ x) psi_xx - quadRem) ∧
      (wPert * nPert ^ 2 - (p.m0 + grazingResponse p g nBarPert) * nPert + eps2 * psi_xx =
        linearizedVegRHS p g wEq nEq eps1 eps2 (ψ x) psi_xx convPsi + quadRem -
          eps2 ^ 2 * grazingResponseDeriv p g nEq * convPsi * ψ x - taylorRem * nPert) := by
  rw [isHomogeneousSteadyState_iff] at hss
  rcases hss with ⟨hw, hn⟩
  dsimp only
  have hnBar : nonlocalWeightedDensity ρ (fun x' ↦ nEq + eps2 * ψ x') x =
      nEq + eps2 * ∫ x' : ℝ, ρ |x - x'| * ψ x' :=
    nonlocalWeightedDensity_perturb hρ nEq eps2 x hψ
  refine ⟨?_, ?_⟩
  · rw [linearizedWaterRHS_def]
    linear_combination hw
  · rw [hnBar, linearizedVegRHS_def]
    linear_combination hn

/-- Linearized dispersion matrix $L(k)$ (eq. (20)) for wave-number $k$ and kernel Fourier
transform $\hat{\rho}(k)$ at steady state $(w_{eq}, n_{eq})$:
$$L(k) = \begin{bmatrix} -e k^2 - 1 - n_{eq}^2 & -2 w_{eq} n_{eq} \\
  n_{eq}^2 & -k^2 - m_0 + 2 w_{eq} n_{eq} - G(n_{eq}) - n_{eq} G'(n_{eq}) \hat{\rho}(k)
\end{bmatrix}.$$ -/
noncomputable def dispersionMatrix (p : DimensionlessParams) (g : GrazingType)
    (wEq nEq k rhoHat : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-p.e * k ^ 2 - 1 - nEq ^ 2, -2 * wEq * nEq],
    ![nEq ^ 2,
      -k ^ 2 - p.m0 + 2 * wEq * nEq - grazingResponse p g nEq -
        nEq * grazingResponseDeriv p g nEq * rhoHat]]

/-- Defining equation for `dispersionMatrix`. -/
theorem dispersionMatrix_def (p : DimensionlessParams) (g : GrazingType)
    (wEq nEq k rhoHat : ℝ) :
    dispersionMatrix p g wEq nEq k rhoHat =
      ![![-p.e * k ^ 2 - 1 - nEq ^ 2, -2 * wEq * nEq],
        ![nEq ^ 2,
          -k ^ 2 - p.m0 + 2 * wEq * nEq - grazingResponse p g nEq -
            nEq * grazingResponseDeriv p g nEq * rhoHat]] := by
  unfold dispersionMatrix; rfl

@[simp]
theorem dispersionMatrix_zero_zero (p : DimensionlessParams) (g : GrazingType)
    (wEq nEq k rhoHat : ℝ) :
    dispersionMatrix p g wEq nEq k rhoHat 0 0 = -p.e * k ^ 2 - 1 - nEq ^ 2 := by
  rw [dispersionMatrix_def]; rfl

@[simp]
theorem dispersionMatrix_zero_one (p : DimensionlessParams) (g : GrazingType)
    (wEq nEq k rhoHat : ℝ) :
    dispersionMatrix p g wEq nEq k rhoHat 0 1 = -2 * wEq * nEq := by
  rw [dispersionMatrix_def]; rfl

@[simp]
theorem dispersionMatrix_one_zero (p : DimensionlessParams) (g : GrazingType)
    (wEq nEq k rhoHat : ℝ) :
    dispersionMatrix p g wEq nEq k rhoHat 1 0 = nEq ^ 2 := by
  rw [dispersionMatrix_def]; rfl

@[simp]
theorem dispersionMatrix_one_one (p : DimensionlessParams) (g : GrazingType)
    (wEq nEq k rhoHat : ℝ) :
    dispersionMatrix p g wEq nEq k rhoHat 1 1 =
      -k ^ 2 - p.m0 + 2 * wEq * nEq - grazingResponse p g nEq -
        nEq * grazingResponseDeriv p g nEq * rhoHat := by
  rw [dispersionMatrix_def]; rfl

/-- **Fourier-mode matrix representation** (eqs. (19)–(21)): on a normal mode of wave-number $k$
satisfying $\partial_{xx}\psi = -k^2 \psi$ and $I_\psi = \hat{\rho}(k)\psi$, the linearized
water and vegetation operators act via `dispersionMatrix p g wEq nEq k rhoHat`. -/
theorem dispersionMatrix_mulVec_fourier (p : DimensionlessParams) (g : GrazingType)
    (wEq nEq k rhoHat eps1 eps2 psi : ℝ) :
    ![linearizedWaterRHS p wEq nEq eps1 eps2 psi (-k ^ 2 * psi),
      linearizedVegRHS p g wEq nEq eps1 eps2 psi (-k ^ 2 * psi) (rhoHat * psi)] =
      psi • ((dispersionMatrix p g wEq nEq k rhoHat).mulVec ![eps1, eps2]) := by
  ext i
  match i with
  | 0 =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linearizedWaterRHS_def]
    ring
  | 1 =>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linearizedVegRHS_def]
    ring

/-- **Dispersion relation** (eq. (22)): $\lambda \in \mathbb{C}$ is an eigenvalue of $L(k)$ if and
only if $\lambda^2 - \mathrm{Tr}(L(k))\,\lambda + \det(L(k)) = 0$. -/
theorem dispersion_charpoly_iff (p : DimensionlessParams) (g : GrazingType)
    (wEq nEq k rhoHat : ℝ) (lam : ℂ) :
    ((dispersionMatrix p g wEq nEq k rhoHat).map Complex.ofReal).charpoly.eval lam = 0 ↔
      lam ^ 2 - ((dispersionMatrix p g wEq nEq k rhoHat).trace : ℂ) * lam +
        ((dispersionMatrix p g wEq nEq k rhoHat).det : ℂ) = 0 := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    Matrix.trace_fin_two, Matrix.det_fin_two]

/-! ### 2. Unconditional Linear Stability of the Bare State $\mathcal{B} = (a, 0)$ -/

/-- **Diagonal dispersion matrix at the bare state** (eq. (24) and line 392):
$$L_{\mathcal{B}}(k) = \mathrm{diag}\bigl(-e k^2 - 1,\; -k^2 - m_0 - G(0)\bigr).$$ -/
theorem dispersionMatrix_bare (p : DimensionlessParams) (g : GrazingType) (k rhoHat : ℝ) :
    dispersionMatrix p g p.a 0 k rhoHat =
      Matrix.diagonal ![-p.e * k ^ 2 - 1, -k ^ 2 - p.m0 - grazingResponseAtZero p g] := by
  ext i j
  match i, j with
  | 0, 0 => simp
  | 0, 1 => simp
  | 1, 0 => simp
  | 1, 1 => simp

private lemma grazingResponseAtZero_nonneg {p : DimensionlessParams} (hp : p.IsPos)
    (g : GrazingType) : 0 ≤ grazingResponseAtZero p g := by
  rw [DimensionlessParams.isPos_iff] at hp
  rcases hp with ⟨_, _, _, hmLoc, hmSus, hkSus, _, _⟩
  cases g with
  | localGrazing => simp [le_of_lt hmLoc]
  | sustainedGrazing =>
    simp only [grazingResponseAtZero_sustained]
    exact div_nonneg (le_of_lt hmSus) (le_of_lt hkSus)
  | naturalGrazing => simp

/-- **Heterogeneous linear stability of the bare state** (line 392): for positive model
parameters, the bare state $\mathcal{B} = (a, 0)$ is Hurwitz stable against perturbations of
arbitrary wave-number $k$ and kernel Fourier transform $\hat{\rho}(k)$ under all three grazing
types. -/
theorem bareState_isHurwitzStable_heterogeneous {p : DimensionlessParams} (hp : p.IsPos)
    (g : GrazingType) (k rhoHat : ℝ) :
    (dispersionMatrix p g p.a 0 k rhoHat).IsHurwitzStable := by
  rw [dispersionMatrix_bare, Matrix.isHurwitzStable_diagonal_iff]
  have hg0 : 0 ≤ grazingResponseAtZero p g := grazingResponseAtZero_nonneg hp g
  rw [DimensionlessParams.isPos_iff] at hp
  rcases hp with ⟨he, _, hm0, _, _, _, _, _⟩
  have hek : 0 ≤ p.e * k ^ 2 := mul_nonneg (le_of_lt he) (sq_nonneg k)
  have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
  intro i
  fin_cases i <;> simp <;> linarith

/-- **Homogeneous linear stability of the bare state** (eq. (24)): for positive model parameters,
the bare state $\mathcal{B} = (a, 0)$ is Hurwitz stable against spatially uniform perturbations
($k = 0$, $\hat{\rho}(0) = 1$) under all three grazing types. -/
theorem bareState_isHurwitzStable_homogeneous {p : DimensionlessParams} (hp : p.IsPos)
    (g : GrazingType) :
    (dispersionMatrix p g p.a 0 0 1).IsHurwitzStable :=
  bareState_isHurwitzStable_heterogeneous hp g 0 1

/-! ### 3. Vegetated Steady States, No-Hopf Criterion, and Turing Instability -/

/-- At any uniformly vegetated steady state ($n_{eq} \ne 0$), the equilibrium condition
$w_{eq} n_{eq} - m_0 - G(n_{eq}) = 0$ holds. -/
theorem vegetated_steady_state_eq {p : DimensionlessParams} {g : GrazingType} {wEq nEq : ℝ}
    (hss : IsHomogeneousSteadyState p g wEq nEq) (hn : nEq ≠ 0) :
    wEq * nEq - p.m0 - grazingResponse p g nEq = 0 := by
  rw [isHomogeneousSteadyState_iff] at hss
  exact (mul_eq_zero.mp hss.2).resolve_left hn

/-- **Simplified dispersion matrix at a vegetated HSS** (eq. (25) for $k = 0$, and general $k$):
using $w_{eq} n_{eq} - m_0 - G(n_{eq}) = 0$, entry $(1, 1)$ simplifies to
$-k^2 + w_{eq} n_{eq} - n_{eq} G'(n_{eq}) \hat{\rho}(k)$. -/
theorem dispersionMatrix_vegetated {p : DimensionlessParams} {g : GrazingType} {wEq nEq : ℝ}
    (hss : IsHomogeneousSteadyState p g wEq nEq) (hn : nEq ≠ 0) (k rhoHat : ℝ) :
    dispersionMatrix p g wEq nEq k rhoHat =
      ![![-p.e * k ^ 2 - 1 - nEq ^ 2, -2 * wEq * nEq],
        ![nEq ^ 2, -k ^ 2 + wEq * nEq - nEq * grazingResponseDeriv p g nEq * rhoHat]] := by
  have hveq : wEq * nEq - p.m0 - grazingResponse p g nEq = 0 := vegetated_steady_state_eq hss hn
  ext i j
  match i, j with
  | 0, 0 => simp
  | 0, 1 => simp
  | 1, 0 => simp
  | 1, 1 => simp; linarith

/-- Homogeneous Jacobian $L_{\mathcal{V}}$ at a vegetated HSS ($k = 0, \hat{\rho}(0) = 1$,
eq. (25)). -/
theorem dispersionMatrix_vegetated_homogeneous {p : DimensionlessParams} {g : GrazingType}
    {wEq nEq : ℝ} (hss : IsHomogeneousSteadyState p g wEq nEq) (hn : nEq ≠ 0) :
    dispersionMatrix p g wEq nEq 0 1 =
      ![![-1 - nEq ^ 2, -2 * wEq * nEq],
        ![nEq ^ 2, wEq * nEq - nEq * grazingResponseDeriv p g nEq]] := by
  rw [dispersionMatrix_vegetated hss hn 0 1]
  ext i j
  match i, j with
  | 0, 0 => simp
  | 0, 1 => simp
  | 1, 0 => simp
  | 1, 1 => simp

/-- Explicit trace of the dispersion matrix $L(k)$ at a vegetated HSS ($n_{eq} \ne 0$). -/
theorem vegetated_trace_eq {p : DimensionlessParams} {g : GrazingType} {wEq nEq : ℝ}
    (hss : IsHomogeneousSteadyState p g wEq nEq) (hn : nEq ≠ 0) (k rhoHat : ℝ) :
    (dispersionMatrix p g wEq nEq k rhoHat).trace =
      -(p.e + 1) * k ^ 2 - 1 - nEq ^ 2 + wEq * nEq -
        nEq * grazingResponseDeriv p g nEq * rhoHat := by
  have hveq : wEq * nEq - p.m0 - grazingResponse p g nEq = 0 := vegetated_steady_state_eq hss hn
  rw [Matrix.trace_fin_two, dispersionMatrix_zero_zero, dispersionMatrix_one_one]
  linarith

/-- Explicit determinant of the dispersion matrix $L(k)$ at a vegetated HSS ($n_{eq} \ne 0$). -/
theorem vegetated_det_eq {p : DimensionlessParams} {g : GrazingType} {wEq nEq : ℝ}
    (hss : IsHomogeneousSteadyState p g wEq nEq) (hn : nEq ≠ 0) (k rhoHat : ℝ) :
    (dispersionMatrix p g wEq nEq k rhoHat).det =
      (-p.e * k ^ 2 - 1 - nEq ^ 2) *
        (-k ^ 2 + wEq * nEq - nEq * grazingResponseDeriv p g nEq * rhoHat) +
        2 * wEq * nEq ^ 3 := by
  have hveq : wEq * nEq - p.m0 - grazingResponse p g nEq = 0 := vegetated_steady_state_eq hss hn
  rw [Matrix.det_fin_two, dispersionMatrix_zero_zero, dispersionMatrix_zero_one,
    dispersionMatrix_one_zero, dispersionMatrix_one_one]
  have h11 : -k ^ 2 - p.m0 + 2 * wEq * nEq - grazingResponse p g nEq -
      nEq * grazingResponseDeriv p g nEq * rhoHat =
      -k ^ 2 + wEq * nEq - nEq * grazingResponseDeriv p g nEq * rhoHat := by linarith
  rw [h11]
  ring

/-- Routh–Hurwitz characterization of linear stability for `dispersionMatrix`: $L(k)$ is Hurwitz
stable if and only if $\mathrm{Tr}(L(k)) < 0$ and $0 < \det(L(k))$. -/
theorem vegetated_isHurwitzStable_iff (p : DimensionlessParams) (g : GrazingType)
    (wEq nEq k rhoHat : ℝ) :
    (dispersionMatrix p g wEq nEq k rhoHat).IsHurwitzStable ↔
      (dispersionMatrix p g wEq nEq k rhoHat).trace < 0 ∧
        0 < (dispersionMatrix p g wEq nEq k rhoHat).det :=
  Matrix.isHurwitzStable_fin_two_iff _

/-- **Type I vegetated determinant factorization** (lines 231–232, 389): under local (Type I)
grazing, the homogeneous dispersion determinant at any vegetated HSS ($n_{eq} \ne 0$) factors as
$$\det L_{\mathcal{V}} = w_{eq} n_{eq} (n_{eq}^2 - 1).$$ -/
theorem typeI_vegetated_det_zero_eq {p : DimensionlessParams} {wEq nEq : ℝ}
    (hss : IsHomogeneousSteadyState p .localGrazing wEq nEq) (hn : nEq ≠ 0) :
    (dispersionMatrix p .localGrazing wEq nEq 0 1).det = wEq * nEq * (nEq ^ 2 - 1) := by
  rw [vegetated_det_eq hss hn 0 1, grazingResponseDeriv_local]
  ring

/-- Under Type I grazing with positive precipitation ($a > 0$), the lower vegetated branch
($0 < n_{eq} < 1$) is a saddle ($\det L_{\mathcal{V}} < 0$) and hence linearly unstable against
homogeneous perturbations. -/
theorem typeI_lower_branch_unstable {p : DimensionlessParams} (ha : 0 < p.a) {wEq nEq : ℝ}
    (hss : IsHomogeneousSteadyState p .localGrazing wEq nEq) (hnPos : 0 < nEq) (hnLt : nEq < 1) :
    (dispersionMatrix p .localGrazing wEq nEq 0 1).det < 0 ∧
      ∃ lam : ℝ, 0 < lam ∧
        ODE.IsPlanarCharRoot
          ((dispersionMatrix p .localGrazing wEq nEq 0 1) 0 0)
          ((dispersionMatrix p .localGrazing wEq nEq 0 1) 0 1)
          ((dispersionMatrix p .localGrazing wEq nEq 0 1) 1 0)
          ((dispersionMatrix p .localGrazing wEq nEq 0 1) 1 1) lam := by
  have hw_eq : wEq * (1 + nEq ^ 2) = p.a := by
    have h1 := (isHomogeneousSteadyState_iff p .localGrazing wEq nEq).mp hss |>.1
    linarith
  have hwPos : 0 < wEq := by nlinarith [sq_nonneg nEq]
  have hsq : nEq ^ 2 - 1 < 0 := by nlinarith
  have hdet : (dispersionMatrix p .localGrazing wEq nEq 0 1).det < 0 := by
    rw [typeI_vegetated_det_zero_eq hss (ne_of_gt hnPos)]
    exact mul_neg_of_pos_of_neg (mul_pos hwPos hnPos) hsq
  refine ⟨hdet, ?_⟩
  rw [Matrix.det_fin_two] at hdet
  exact ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet

/-- Under Type I grazing with positive precipitation ($a > 0$), the upper vegetated branch
($n_{eq} > 1$) has strictly positive homogeneous determinant and is Hurwitz stable whenever
$w_{eq} n_{eq} < 1 + n_{eq}^2$. -/
theorem typeI_upper_branch_isHurwitzStable_iff {p : DimensionlessParams} (ha : 0 < p.a)
    {wEq nEq : ℝ} (hss : IsHomogeneousSteadyState p .localGrazing wEq nEq) (hnGt : 1 < nEq) :
    (dispersionMatrix p .localGrazing wEq nEq 0 1).IsHurwitzStable ↔
      wEq * nEq < 1 + nEq ^ 2 := by
  have hnPos : 0 < nEq := by linarith
  have hw_eq : wEq * (1 + nEq ^ 2) = p.a := by
    have h1 := (isHomogeneousSteadyState_iff p .localGrazing wEq nEq).mp hss |>.1
    linarith
  have hwPos : 0 < wEq := by nlinarith [sq_nonneg nEq]
  have hsq : 0 < nEq ^ 2 - 1 := by nlinarith
  have hdetPos : 0 < (dispersionMatrix p .localGrazing wEq nEq 0 1).det := by
    rw [typeI_vegetated_det_zero_eq hss (ne_of_gt hnPos)]
    exact mul_pos (mul_pos hwPos hnPos) hsq
  rw [vegetated_isHurwitzStable_iff, vegetated_trace_eq hss (ne_of_gt hnPos) 0 1,
    grazingResponseDeriv_local]
  constructor
  · intro ⟨htr, _⟩; linarith
  · intro hlt; exact ⟨by linarith, hdetPos⟩

/-- **Absence of Hopf instability for Type I and Type II grazing** (line 411): if a vegetated
steady state ($n_{eq} > 0$) is Hurwitz stable against spatially homogeneous perturbations ($k = 0$,
$\hat{\rho}(0) = 1$) under Type I or Type II grazing and $|\hat{\rho}(k)| \le 1$, then
$\mathrm{Tr}(L(k)) < 0$ for all wave-numbers $k \in \mathbb{R}$. Consequently, instability of a
homogeneously stable vegetated state under Type I or Type II grazing can occur only via Turing
bifurcation ($\det L(k) < 0$), never via Hopf bifurcation. -/
theorem no_hopf_instability_typeI_typeII {p : DimensionlessParams} (hp : p.IsPos)
    {g : GrazingType} (hg : g = .localGrazing ∨ g = .sustainedGrazing)
    {wEq nEq : ℝ} (hss : IsHomogeneousSteadyState p g wEq nEq) (hn : 0 < nEq)
    (hstab0 : (dispersionMatrix p g wEq nEq 0 1).IsHurwitzStable)
    (k rhoHat : ℝ) (hrho : |rhoHat| ≤ 1) :
    (dispersionMatrix p g wEq nEq k rhoHat).trace < 0 := by
  have htr0 : (dispersionMatrix p g wEq nEq 0 1).trace < 0 :=
    ((vegetated_isHurwitzStable_iff p g wEq nEq 0 1).mp hstab0).1
  rw [vegetated_trace_eq hss (ne_of_gt hn) 0 1] at htr0
  rw [vegetated_trace_eq hss (ne_of_gt hn) k rhoHat]
  have hderiv_nonpos : grazingResponseDeriv p g nEq ≤ 0 := by
    rcases hg with rfl | rfl
    · simp
    · exact grazingResponseDeriv_sustained_nonpos hp nEq
  have hrho_le : rhoHat ≤ 1 := (abs_le.mp hrho).2
  have hdiff_nonneg : 0 ≤ nEq * (-grazingResponseDeriv p g nEq) * (1 - rhoHat) := by
    exact mul_nonneg (mul_nonneg (le_of_lt hn) (neg_nonneg.mpr hderiv_nonpos)) (by linarith)
  have hePos : 0 < p.e := ((DimensionlessParams.isPos_iff p).mp hp).1
  have hdiff_k : 0 ≤ (p.e + 1) * k ^ 2 := by positivity
  linarith

/-- **Turing instability criterion** (lines 411, 435): whenever the dispersion determinant
$\det L(k)$ becomes strictly negative for some wave-number $k$, there exists a strictly positive
real growth rate $\lambda > 0$ solving the dispersion relation, rendering the homogeneous steady
state linearly unstable against spatial perturbations of wave-number $k$. -/
theorem turing_instability_of_det_neg {p : DimensionlessParams} {g : GrazingType}
    {wEq nEq k rhoHat : ℝ}
    (hdet : (dispersionMatrix p g wEq nEq k rhoHat).det < 0) :
    ∃ lam : ℝ, 0 < lam ∧
      ODE.IsPlanarCharRoot
        ((dispersionMatrix p g wEq nEq k rhoHat) 0 0)
        ((dispersionMatrix p g wEq nEq k rhoHat) 0 1)
        ((dispersionMatrix p g wEq nEq k rhoHat) 1 0)
        ((dispersionMatrix p g wEq nEq k rhoHat) 1 1) lam := by
  rw [Matrix.det_fin_two] at hdet
  exact ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet

/-! ### 4. Non-Vacuity Benchmarks on Figs. 1–2 Parameters -/

/-- Dimensionless parameter set used in Figs. 1–2 (following Siero et al., 2019):
$e = 500$, $m_0 = 0.225$, $m_{loc} = 0.225$, $m_{sus} = m_{nat} = 1.5$,
$K_{sus} = K_{nat} = 0.3$, parameterized by dimensionless precipitation $a$. -/
def paperBenchmarkParams (a : ℝ) : DimensionlessParams where
  e := 500
  a := a
  m0 := 0.225
  mLoc := 0.225
  mSus := 1.5
  kSus := 0.3
  mNat := 1.5
  kNat := 0.3

/-- For every $a > 0$, `paperBenchmarkParams a` satisfies strict parameter positivity. -/
theorem paperBenchmarkParams_isPos {a : ℝ} (ha : 0 < a) :
    (paperBenchmarkParams a).IsPos := by
  rw [DimensionlessParams.isPos_iff]
  dsimp [paperBenchmarkParams]
  norm_num [ha]

/-- Benchmark verification 1: for all $a > 0$, all grazing types $g$, all wave-numbers $k$, and
all $\hat{\rho}(k) \in \mathbb{R}$, the bare state $\mathcal{B} = (a, 0)$ is Hurwitz stable on
`paperBenchmarkParams a`. -/
theorem benchmark_bareState_isHurwitzStable {a : ℝ} (ha : 0 < a) (g : GrazingType)
    (k rhoHat : ℝ) :
    (dispersionMatrix (paperBenchmarkParams a) g a 0 k rhoHat).IsHurwitzStable :=
  bareState_isHurwitzStable_heterogeneous (paperBenchmarkParams_isPos ha) g k rhoHat

/-- Benchmark verification 2 (Fig. 1a saddle-node threshold $a_{SN} = 2(m_0 + m_{loc}) = 0.9$):
at $a = 0.9$, $(w_*, n_*) = (0.45, 1)$ is a vegetated steady state for Type I grazing with
vanishing homogeneous determinant $\det L_{\mathcal{V}} = 0$. -/
theorem benchmark_typeI_saddle_node :
    IsHomogeneousSteadyState (paperBenchmarkParams 0.9) .localGrazing 0.45 1 ∧
      (dispersionMatrix (paperBenchmarkParams 0.9) .localGrazing 0.45 1 0 1).det = 0 := by
  have hss : IsHomogeneousSteadyState (paperBenchmarkParams 0.9) .localGrazing 0.45 1 := by
    rw [isHomogeneousSteadyState_iff]
    dsimp [paperBenchmarkParams]
    simp only [grazingResponse_local]
    norm_num
  refine ⟨hss, ?_⟩
  rw [typeI_vegetated_det_zero_eq hss one_ne_zero]
  norm_num

/-- Benchmark verification 3 (Fig. 1a and Turing instability for Type I grazing at $a = 1.5$):
$(w_N, n_N) = (0.15, 3)$ is a homogeneously Hurwitz-stable vegetated state that loses stability
via Turing bifurcation ($\det L(1/2) < 0$, positive real eigenvalue $\lambda > 0$) at wave-number
$k = 1/2$. -/
theorem benchmark_typeI_turing_instability :
    IsHomogeneousSteadyState (paperBenchmarkParams 1.5) .localGrazing 0.15 3 ∧
      (dispersionMatrix (paperBenchmarkParams 1.5) .localGrazing 0.15 3 0 1).IsHurwitzStable ∧
      (dispersionMatrix (paperBenchmarkParams 1.5) .localGrazing 0.15 3 (1 / 2) 1).det < 0 ∧
      ∃ lam : ℝ, 0 < lam ∧
        ODE.IsPlanarCharRoot
          ((dispersionMatrix (paperBenchmarkParams 1.5) .localGrazing 0.15 3 (1 / 2) 1) 0 0)
          ((dispersionMatrix (paperBenchmarkParams 1.5) .localGrazing 0.15 3 (1 / 2) 1) 0 1)
          ((dispersionMatrix (paperBenchmarkParams 1.5) .localGrazing 0.15 3 (1 / 2) 1) 1 0)
          ((dispersionMatrix (paperBenchmarkParams 1.5) .localGrazing 0.15 3 (1 / 2) 1) 1 1)
          lam := by
  have hss : IsHomogeneousSteadyState (paperBenchmarkParams 1.5) .localGrazing 0.15 3 := by
    rw [isHomogeneousSteadyState_iff]
    dsimp [paperBenchmarkParams]
    simp only [grazingResponse_local]
    norm_num
  have hstab :
      (dispersionMatrix (paperBenchmarkParams 1.5) .localGrazing 0.15 3 0 1).IsHurwitzStable := by
    rw [typeI_upper_branch_isHurwitzStable_iff (by dsimp [paperBenchmarkParams]; norm_num) hss
      (by norm_num)]
    norm_num
  have hdet :
      (dispersionMatrix (paperBenchmarkParams 1.5) .localGrazing 0.15 3 (1 / 2) 1).det < 0 := by
    rw [vegetated_det_eq hss (by norm_num) (1 / 2) 1, grazingResponseDeriv_local]
    dsimp [paperBenchmarkParams]
    norm_num
  exact ⟨hss, hstab, hdet, turing_instability_of_det_neg hdet⟩

/-- Benchmark verification 4 (Fig. 1b and Fig. 2a Turing instability for Type II sustained grazing
at $a = 24041/10800$): $(w_*, n_*) = (29/108, 27/10)$ is a homogeneously Hurwitz-stable vegetated
state that exhibits Turing instability ($\det L(1/2) < 0$, positive real eigenvalue $\lambda > 0$)
at wave-number $k = 1/2$ for both $\hat{\rho}(1/2) = 1$ and $\hat{\rho}(1/2) = 0$. -/
theorem benchmark_typeII_turing_instability :
    IsHomogeneousSteadyState (paperBenchmarkParams (24041 / 10800))
      .sustainedGrazing (29 / 108) (27 / 10) ∧
    (dispersionMatrix (paperBenchmarkParams (24041 / 10800))
      .sustainedGrazing (29 / 108) (27 / 10) 0 1).IsHurwitzStable ∧
    (dispersionMatrix (paperBenchmarkParams (24041 / 10800))
      .sustainedGrazing (29 / 108) (27 / 10) (1 / 2) 0).det < 0 ∧
    ∃ lam : ℝ, 0 < lam ∧
      ODE.IsPlanarCharRoot
        ((dispersionMatrix (paperBenchmarkParams (24041 / 10800))
          .sustainedGrazing (29 / 108) (27 / 10) (1 / 2) 0) 0 0)
        ((dispersionMatrix (paperBenchmarkParams (24041 / 10800))
          .sustainedGrazing (29 / 108) (27 / 10) (1 / 2) 0) 0 1)
        ((dispersionMatrix (paperBenchmarkParams (24041 / 10800))
          .sustainedGrazing (29 / 108) (27 / 10) (1 / 2) 0) 1 0)
        ((dispersionMatrix (paperBenchmarkParams (24041 / 10800))
          .sustainedGrazing (29 / 108) (27 / 10) (1 / 2) 0) 1 1) lam := by
  have hss : IsHomogeneousSteadyState (paperBenchmarkParams (24041 / 10800))
      .sustainedGrazing (29 / 108) (27 / 10) := by
    rw [isHomogeneousSteadyState_iff]
    dsimp [paperBenchmarkParams]
    simp only [grazingResponse_sustained]
    norm_num
  have hstab :
      (dispersionMatrix (paperBenchmarkParams (24041 / 10800))
        .sustainedGrazing (29 / 108) (27 / 10) 0 1).IsHurwitzStable := by
    rw [vegetated_isHurwitzStable_iff,
      vegetated_trace_eq hss (by norm_num) 0 1,
      vegetated_det_eq hss (by norm_num) 0 1]
    simp only [grazingResponseDeriv_sustained]
    dsimp [paperBenchmarkParams]
    norm_num
  have hdet :
      (dispersionMatrix (paperBenchmarkParams (24041 / 10800))
        .sustainedGrazing (29 / 108) (27 / 10) (1 / 2) 0).det < 0 := by
    rw [vegetated_det_eq hss (by norm_num) (1 / 2) 0]
    simp only [grazingResponseDeriv_sustained]
    dsimp [paperBenchmarkParams]
    norm_num
  exact ⟨hss, hstab, hdet, turing_instability_of_det_neg hdet⟩

end Papers.arxiv_2206_06691
