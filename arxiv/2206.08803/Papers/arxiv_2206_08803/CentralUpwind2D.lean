module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Shaoshuai Chu, Michael
   Herty, Alexander Kurganov, Maria Lukacova-Medvidova, "Local Characteristic Decomposition
   Based Central-Upwind Scheme", arXiv:2206.08803, https://arxiv.org/abs/2206.08803, DOI:
   https://doi.org/10.1016/j.jcp.2022.111718. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08803.LinearUpwindReduction

/-!
# 2-D LCD-Based Central-Upwind Scheme

Formalization of the dimension-by-dimension two-dimensional local characteristic decomposition
(LCD) central-upwind scheme from Section 4 of Chertock, Chu, Herty, Kurganov,
and Lukáčová-Medviďová (`arXiv:2206.08803`).

## Main declarations

- `Papers.arxiv_2206_08803.lcdCharEast2D`, `Papers.arxiv_2206_08803.lcdCharWest2D`,
  `Papers.arxiv_2206_08803.lcdCharNorth2D`, `Papers.arxiv_2206_08803.lcdCharSouth2D`,
  `Papers.arxiv_2206_08803.lcdStateEast2D`, `Papers.arxiv_2206_08803.lcdStateWest2D`,
  `Papers.arxiv_2206_08803.lcdStateNorth2D`, `Papers.arxiv_2206_08803.lcdStateSouth2D`,
  `Papers.arxiv_2206_08803.lcdStateEast2D_affine`,
  `Papers.arxiv_2206_08803.lcdStateWest2D_affine`,
  `Papers.arxiv_2206_08803.lcdStateNorth2D_affine`,
  `Papers.arxiv_2206_08803.lcdStateSouth2D_affine`:
  dimension-by-dimension 2-D LCD piecewise linear interface reconstructions $(\mathrm{E},
  \mathrm{W}, \mathrm{N}, \mathrm{S})$, constant-state preservation, and second-order affine
  profile exactness.
- `Papers.arxiv_2206_08803.oneSidedSpeeds2DX`, `Papers.arxiv_2206_08803.oneSidedSpeeds2DY`,
  `Papers.arxiv_2206_08803.cuFlux2DX`, `Papers.arxiv_2206_08803.cuFlux2DY`,
  `Papers.arxiv_2206_08803.cuFlux2DX_self`, `Papers.arxiv_2206_08803.cuFlux2DY_self`:
  2-D directional one-sided local propagation speeds and original 2-D central-upwind numerical
  fluxes with consistency.
- `Papers.arxiv_2206_08803.lcdDiffusion2DX`, `Papers.arxiv_2206_08803.lcdDiffusion2DY`,
  `Papers.arxiv_2206_08803.lcdFlux2DX`, `Papers.arxiv_2206_08803.lcdFlux2DY`,
  `Papers.arxiv_2206_08803.lcdFlux2DX_const`, `Papers.arxiv_2206_08803.lcdFlux2DY_const`,
  `Papers.arxiv_2206_08803.lcdFlux2DX_eq_cuFlux2DX_of_uniform_speeds`,
  `Papers.arxiv_2206_08803.lcdFlux2DY_eq_cuFlux2DY_of_uniform_speeds`,
  `Papers.arxiv_2206_08803.lcdSemiDiscreteRhs2D`: 2-D LCD numerical diffusions, numerical
  fluxes $\bm{\mathcal{F}}^{\mathrm{LCD}}_{j+1/2,k}$ and
  $\bm{\mathcal{G}}^{\mathrm{LCD}}_{j,k+1/2}$, consistency, reduction to `cuFlux2DX` /
  `cuFlux2DY` under uniform speeds, and the semi-discrete 2-D conservation-law ODE right-hand side.
- `Papers.arxiv_2206_08803.sum_Icc_lcdSemiDiscreteRhs2D`,
  `Papers.arxiv_2206_08803.shuOsherRK3_lcdSemiDiscreteRhs2D_sum_eq`: exact discrete 2-D
  conservation over rectangular index blocks $[j_-, j_+] \times [k_-, k_+]$ for both the
  semi-discrete scheme and the 3-stage 3rd-order SSP Runge–Kutta time integrator.
- `Papers.arxiv_2206_08803.lcdFlux2D_linear_eq_upwind`,
  `Papers.arxiv_2206_08803.lcdSemiDiscreteRhs2D_linear_eq_upwind`,
  `Papers.arxiv_2206_08803.lcd2D_intended_domain_witness`: 2-D linear upwind reduction for
  constant-coefficient systems $\mathbf{U}_t + A\mathbf{U}_x + B\mathbf{U}_y = \mathbf{0}$ and
  concrete $2 \times 2$ non-diagonal mixed-sign intended-domain witness at $\varepsilon = 10^{-10}$.
- `Papers.arxiv_2206_08803.lcdDiffusion2DYVerbatim`,
  `Papers.arxiv_2206_08803.lcdFlux2DYVerbatim_ne_lcdFlux2DY`: verbatim $y$-diffusion formula
  from `Chertock-Chu-Herty-Kurganov-Lukacova.tex:546` and counterexample showing the sign
  discrepancy in front of $M^{\mathrm{LCD}}_{j,k+1/2}$.

## Source correspondence

- `Chertock-Chu-Herty-Kurganov-Lukacova.tex` (`\label{sec5}`,
  lines `526`–`600`, and 2-D CU comparison in `\label{sec6}`):
  - Semi-discrete 2-D scheme & SSP-RK3 conservation (lines `529`–`532`): `lcdSemiDiscreteRhs2D`,
    `sum_Icc_lcdSemiDiscreteRhs2D`, `shuOsherRK3_lcdSemiDiscreteRhs2D_sum_eq`.
  - 2-D one-sided local propagation speeds & original 2-D CU fluxes: `oneSidedSpeeds2DX`,
    `oneSidedSpeeds2DY`, `cuFlux2DX`, `cuFlux2DY`, `cuFlux2DX_self`, `cuFlux2DY_self`.
  - 2-D LCD reconstructions & affine profile exactness (lines `557`–`559`): `lcdStateEast2D`,
    `lcdStateWest2D`, `lcdStateNorth2D`, `lcdStateSouth2D`, `lcdStateEast2D_affine`,
    `lcdStateWest2D_affine`, `lcdStateNorth2D_affine`, `lcdStateSouth2D_affine`.
  - Numerical fluxes & diffusions (lines `534`–`549`): `lcdFlux2DX`, `lcdFlux2DY`,
    `lcdFlux2DX_const`, `lcdFlux2DY_const`, `lcdFlux2DX_eq_cuFlux2DX_of_uniform_speeds`,
    `lcdFlux2DY_eq_cuFlux2DY_of_uniform_speeds`, `lcdDiffusion2DX`, `lcdDiffusion2DY`,
    `lcdDiffusion2DYVerbatim`.
  - Characteristic wave speeds, diagonal matrices & 2-D linear upwind reduction (lines
    `561`–`600`): `charSpeedPlus1D`, `charSpeedMinus1D`, `lcdDiagP`, `lcdDiagM`, `lcdDiagQ`,
    `lcdFlux2D_linear_eq_upwind`, `lcdSemiDiscreteRhs2D_linear_eq_upwind`,
    `lcd2D_intended_domain_witness`.

## Formalization notes

- In `Chertock-Chu-Herty-Kurganov-Lukacova.tex:546`, the second term of
  $\mathbf{D}^{\mathrm{LCD}}_{j,k+1/2}$ is printed with a leading minus sign
  (`- R_{j,k+1/2} M^{LCD}_{j,k+1/2} ...`) even though $(M^{\mathrm{LCD}}_i)_{j,k+1/2} =
  -(\mu^-_i)_{j,k+1/2}/\Delta(\mu_i)_{j,k+1/2} \ge 0$ already absorbs the sign of $\mu^-_i$
  (unlike the $x$-direction formula on line `543` and the 1-D formula `(3.7)`). `lcdDiffusion2DY`
  uses the consistent `+` sign; `lcdFlux2DYVerbatim_ne_lcdFlux2DY` demonstrates the discrepancy
  on a pure left-going wave $\mu_0 = -1$.
-/

@[expose] public section

namespace Papers.arxiv_2206_08803

open NumericalAnalysis.FiniteVolume

section Reconstruction2D

variable {d : ℕ}

/-- East-side ($x_{j+1/2}^-$) characteristic reconstruction $\bm{\Gamma}^{\mathrm{E}}_{j,k}$
along row $k$. -/
noncomputable def lcdCharEast2D (dx : ℝ) (RxInv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) : Fin d → ℝ :=
  lcdCharLeft1D dx RxInv (fun m ↦ Ubar m k) j

theorem lcdCharEast2D_def (dx : ℝ) (RxInv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) :
    lcdCharEast2D dx RxInv Ubar j k = lcdCharLeft1D dx RxInv (fun m ↦ Ubar m k) j := rfl

/-- West-side ($x_{j+1/2}^+$) characteristic reconstruction $\bm{\Gamma}^{\mathrm{W}}_{j+1,k}$
along row $k$. -/
noncomputable def lcdCharWest2D (dx : ℝ) (RxInv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) : Fin d → ℝ :=
  lcdCharRight1D dx RxInv (fun m ↦ Ubar m k) j

theorem lcdCharWest2D_def (dx : ℝ) (RxInv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) :
    lcdCharWest2D dx RxInv Ubar j k = lcdCharRight1D dx RxInv (fun m ↦ Ubar m k) j := rfl

/-- North-side ($y_{k+1/2}^-$) characteristic reconstruction $\bm{\Gamma}^{\mathrm{N}}_{j,k}$
along column $j$. -/
noncomputable def lcdCharNorth2D (dy : ℝ) (RyInv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) : Fin d → ℝ :=
  lcdCharLeft1D dy RyInv (fun m ↦ Ubar j m) k

theorem lcdCharNorth2D_def (dy : ℝ) (RyInv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) :
    lcdCharNorth2D dy RyInv Ubar j k = lcdCharLeft1D dy RyInv (fun m ↦ Ubar j m) k := rfl

/-- South-side ($y_{k+1/2}^+$) characteristic reconstruction $\bm{\Gamma}^{\mathrm{S}}_{j,k+1}$
along column $j$. -/
noncomputable def lcdCharSouth2D (dy : ℝ) (RyInv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) : Fin d → ℝ :=
  lcdCharRight1D dy RyInv (fun m ↦ Ubar j m) k

theorem lcdCharSouth2D_def (dy : ℝ) (RyInv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) :
    lcdCharSouth2D dy RyInv Ubar j k = lcdCharRight1D dy RyInv (fun m ↦ Ubar j m) k := rfl

/-- East-side conservative interface state $\mathbf{U}^{\mathrm{E}}_{j,k} =
R_{j+1/2,k}\bm{\Gamma}^{\mathrm{E}}_{j,k}$. -/
noncomputable def lcdStateEast2D (dx : ℝ) (Rx RxInv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) : Fin d → ℝ :=
  lcdStateLeft1D dx Rx RxInv (fun m ↦ Ubar m k) j

theorem lcdStateEast2D_def (dx : ℝ) (Rx RxInv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) :
    lcdStateEast2D dx Rx RxInv Ubar j k =
      lcdStateLeft1D dx Rx RxInv (fun m ↦ Ubar m k) j := rfl

/-- West-side conservative interface state $\mathbf{U}^{\mathrm{W}}_{j+1,k} =
R_{j+1/2,k}\bm{\Gamma}^{\mathrm{W}}_{j+1,k}$. -/
noncomputable def lcdStateWest2D (dx : ℝ) (Rx RxInv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) : Fin d → ℝ :=
  lcdStateRight1D dx Rx RxInv (fun m ↦ Ubar m k) j

theorem lcdStateWest2D_def (dx : ℝ) (Rx RxInv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) :
    lcdStateWest2D dx Rx RxInv Ubar j k =
      lcdStateRight1D dx Rx RxInv (fun m ↦ Ubar m k) j := rfl

/-- North-side conservative interface state $\mathbf{U}^{\mathrm{N}}_{j,k} =
R_{j,k+1/2}\bm{\Gamma}^{\mathrm{N}}_{j,k}$. -/
noncomputable def lcdStateNorth2D (dy : ℝ) (Ry RyInv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) : Fin d → ℝ :=
  lcdStateLeft1D dy Ry RyInv (fun m ↦ Ubar j m) k

theorem lcdStateNorth2D_def (dy : ℝ) (Ry RyInv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) :
    lcdStateNorth2D dy Ry RyInv Ubar j k =
      lcdStateLeft1D dy Ry RyInv (fun m ↦ Ubar j m) k := rfl

/-- South-side conservative interface state $\mathbf{U}^{\mathrm{S}}_{j,k+1} =
R_{j,k+1/2}\bm{\Gamma}^{\mathrm{S}}_{j,k+1}$. -/
noncomputable def lcdStateSouth2D (dy : ℝ) (Ry RyInv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) : Fin d → ℝ :=
  lcdStateRight1D dy Ry RyInv (fun m ↦ Ubar j m) k

theorem lcdStateSouth2D_def (dy : ℝ) (Ry RyInv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) :
    lcdStateSouth2D dy Ry RyInv Ubar j k =
      lcdStateRight1D dy Ry RyInv (fun m ↦ Ubar j m) k := rfl

/-- Constant-state preservation for 2-D East/West/North/South LCD reconstructions. -/
theorem lcdStateEast2D_const {dx : ℝ} {Rx RxInv : Matrix (Fin d) (Fin d) ℝ}
    (hInv : Rx * RxInv = 1) (c : Fin d → ℝ) (j k : ℤ) :
    lcdStateEast2D dx Rx RxInv (fun _ _ ↦ c) j k = c :=
  lcdStateLeft1D_const hInv c j

theorem lcdStateWest2D_const {dx : ℝ} {Rx RxInv : Matrix (Fin d) (Fin d) ℝ}
    (hInv : Rx * RxInv = 1) (c : Fin d → ℝ) (j k : ℤ) :
    lcdStateWest2D dx Rx RxInv (fun _ _ ↦ c) j k = c :=
  lcdStateRight1D_const hInv c j

theorem lcdStateNorth2D_const {dy : ℝ} {Ry RyInv : Matrix (Fin d) (Fin d) ℝ}
    (hInv : Ry * RyInv = 1) (c : Fin d → ℝ) (j k : ℤ) :
    lcdStateNorth2D dy Ry RyInv (fun _ _ ↦ c) j k = c :=
  lcdStateLeft1D_const hInv c k

theorem lcdStateSouth2D_const {dy : ℝ} {Ry RyInv : Matrix (Fin d) (Fin d) ℝ}
    (hInv : Ry * RyInv = 1) (c : Fin d → ℝ) (j k : ℤ) :
    lcdStateSouth2D dy Ry RyInv (fun _ _ ↦ c) j k = c :=
  lcdStateRight1D_const hInv c k

/-- Second-order exactness of 2-D East/West LCD reconstructions on $x$-affine profiles
$(m, n) \mapsto x_m \cdot \mathbf{s} + \mathbf{c}$ when $\Delta x \neq 0$ and
$R_x R_x^{-1} = I$. -/
theorem lcdStateEast2D_affine {dx : ℝ} (hdx : dx ≠ 0) {Rx RxInv : Matrix (Fin d) (Fin d) ℝ}
    (hInv : Rx * RxInv = 1) (s c : Fin d → ℝ) (j k : ℤ) :
    lcdStateEast2D dx Rx RxInv (fun m _ ↦ cellCenter dx m • s + c) j k =
      cellRightEdge dx j • s + c :=
  lcdStateLeft1D_affine hdx hInv s c j

theorem lcdStateWest2D_affine {dx : ℝ} (hdx : dx ≠ 0) {Rx RxInv : Matrix (Fin d) (Fin d) ℝ}
    (hInv : Rx * RxInv = 1) (s c : Fin d → ℝ) (j k : ℤ) :
    lcdStateWest2D dx Rx RxInv (fun m _ ↦ cellCenter dx m • s + c) j k =
      cellRightEdge dx j • s + c :=
  lcdStateRight1D_affine hdx hInv s c j

/-- Second-order exactness of 2-D North/South LCD reconstructions on $y$-affine profiles
$(m, n) \mapsto y_n \cdot \mathbf{s} + \mathbf{c}$ when $\Delta y \neq 0$ and
$R_y R_y^{-1} = I$. -/
theorem lcdStateNorth2D_affine {dy : ℝ} (hdy : dy ≠ 0) {Ry RyInv : Matrix (Fin d) (Fin d) ℝ}
    (hInv : Ry * RyInv = 1) (s c : Fin d → ℝ) (j k : ℤ) :
    lcdStateNorth2D dy Ry RyInv (fun _ n ↦ cellCenter dy n • s + c) j k =
      cellRightEdge dy k • s + c :=
  lcdStateLeft1D_affine hdy hInv s c k

theorem lcdStateSouth2D_affine {dy : ℝ} (hdy : dy ≠ 0) {Ry RyInv : Matrix (Fin d) (Fin d) ℝ}
    (hInv : Ry * RyInv = 1) (s c : Fin d → ℝ) (j k : ℤ) :
    lcdStateSouth2D dy Ry RyInv (fun _ n ↦ cellCenter dy n • s + c) j k =
      cellRightEdge dy k • s + c :=
  lcdStateRight1D_affine hdy hInv s c k

end Reconstruction2D

section Scheme2D

/-- 2-D $x$-direction one-sided local propagation speeds $(a^+_{j+1/2,k}, a^-_{j+1/2,k})$
estimated from the smallest and largest $A$-Jacobian eigenvalues at the East and West states. -/
noncomputable def oneSidedSpeeds2DX (lamMinE lamMaxE lamMinW lamMaxW : ℝ) : ℝ × ℝ :=
  oneSidedSpeeds1D lamMinE lamMaxE lamMinW lamMaxW

theorem oneSidedSpeeds2DX_def (lamMinE lamMaxE lamMinW lamMaxW : ℝ) :
    oneSidedSpeeds2DX lamMinE lamMaxE lamMinW lamMaxW =
      oneSidedSpeeds1D lamMinE lamMaxE lamMinW lamMaxW := rfl

/-- 2-D $y$-direction one-sided local propagation speeds $(b^+_{j,k+1/2}, b^-_{j,k+1/2})$
estimated from the smallest and largest $B$-Jacobian eigenvalues at the North and South states. -/
noncomputable def oneSidedSpeeds2DY (muMinN muMaxN muMinS muMaxS : ℝ) : ℝ × ℝ :=
  oneSidedSpeeds1D muMinN muMaxN muMinS muMaxS

theorem oneSidedSpeeds2DY_def (muMinN muMaxN muMinS muMaxS : ℝ) :
    oneSidedSpeeds2DY muMinN muMaxN muMinS muMaxS =
      oneSidedSpeeds1D muMinN muMaxN muMinS muMaxS := rfl

/-- Original 2-D $x$-direction central-upwind numerical flux $\bm{\mathcal{F}}_{j+1/2,k}$,
delegating to `cuFlux1D`. -/
noncomputable def cuFlux2DX {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (aPlus aMinus : ℝ) (uE uW : Fin d → ℝ) : Fin d → ℝ :=
  cuFlux1D F aPlus aMinus uE uW

theorem cuFlux2DX_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (aPlus aMinus : ℝ) (uE uW : Fin d → ℝ) :
    cuFlux2DX F aPlus aMinus uE uW = cuFlux1D F aPlus aMinus uE uW := rfl

/-- Original 2-D $y$-direction central-upwind numerical flux $\bm{\mathcal{G}}_{j,k+1/2}$,
delegating to `cuFlux1D`. -/
noncomputable def cuFlux2DY {d : ℕ} (G : (Fin d → ℝ) → (Fin d → ℝ))
    (bPlus bMinus : ℝ) (uN uS : Fin d → ℝ) : Fin d → ℝ :=
  cuFlux1D G bPlus bMinus uN uS

theorem cuFlux2DY_def {d : ℕ} (G : (Fin d → ℝ) → (Fin d → ℝ))
    (bPlus bMinus : ℝ) (uN uS : Fin d → ℝ) :
    cuFlux2DY G bPlus bMinus uN uS = cuFlux1D G bPlus bMinus uN uS := rfl

/-- Consistency of `cuFlux2DX`: on a uniform state $\mathbf{U}$ with $a^+ - a^- \neq 0$,
$\bm{\mathcal{F}}_{j+1/2,k} = \mathbf{F}(\mathbf{U})$. -/
theorem cuFlux2DX_self {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    {aPlus aMinus : ℝ} (hden : aPlus - aMinus ≠ 0) (U : Fin d → ℝ) :
    cuFlux2DX F aPlus aMinus U U = F U :=
  cuFlux1D_self F hden U

/-- Consistency of `cuFlux2DY`: on a uniform state $\mathbf{U}$ with $b^+ - b^- \neq 0$,
$\bm{\mathcal{G}}_{j,k+1/2} = \mathbf{G}(\mathbf{U})$. -/
theorem cuFlux2DY_self {d : ℕ} (G : (Fin d → ℝ) → (Fin d → ℝ))
    {bPlus bMinus : ℝ} (hden : bPlus - bMinus ≠ 0) (U : Fin d → ℝ) :
    cuFlux2DY G bPlus bMinus U U = G U :=
  cuFlux1D_self G hden U

/-- 2-D $x$-direction LCD numerical diffusion $\mathbf{D}^{\mathrm{LCD}}_{j+1/2,k}$. -/
noncomputable def lcdDiffusion2DX {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (Rx RxInv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ)
    (uCellL uCellR uE uW gammaE gammaW : Fin d → ℝ) : Fin d → ℝ :=
  lcdDiffusion1D F Rx RxInv eps lamPlus lamMinus uCellL uCellR uE uW gammaE gammaW

theorem lcdDiffusion2DX_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (Rx RxInv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ)
    (uCellL uCellR uE uW gammaE gammaW : Fin d → ℝ) :
    lcdDiffusion2DX F Rx RxInv eps lamPlus lamMinus uCellL uCellR uE uW gammaE gammaW =
      lcdDiffusion1D F Rx RxInv eps lamPlus lamMinus uCellL uCellR uE uW gammaE gammaW := rfl

/-- 2-D $y$-direction LCD numerical diffusion $\mathbf{D}^{\mathrm{LCD}}_{j,k+1/2}$ with the
consistent `+` sign on the $M^{\mathrm{LCD}}_{j,k+1/2}$ term. -/
noncomputable def lcdDiffusion2DY {d : ℕ} (G : (Fin d → ℝ) → (Fin d → ℝ))
    (Ry RyInv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (muPlus muMinus : Fin d → ℝ)
    (uCellB uCellT uN uS gammaN gammaS : Fin d → ℝ) : Fin d → ℝ :=
  lcdDiffusion1D G Ry RyInv eps muPlus muMinus uCellB uCellT uN uS gammaN gammaS

theorem lcdDiffusion2DY_def {d : ℕ} (G : (Fin d → ℝ) → (Fin d → ℝ))
    (Ry RyInv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (muPlus muMinus : Fin d → ℝ)
    (uCellB uCellT uN uS gammaN gammaS : Fin d → ℝ) :
    lcdDiffusion2DY G Ry RyInv eps muPlus muMinus uCellB uCellT uN uS gammaN gammaS =
      lcdDiffusion1D G Ry RyInv eps muPlus muMinus uCellB uCellT uN uS gammaN gammaS := rfl

/-- Verbatim 2-D $y$-direction LCD numerical diffusion from
`Chertock-Chu-Herty-Kurganov-Lukacova.tex:546` with a `-` sign before
$R_{j,k+1/2} M^{\mathrm{LCD}}_{j,k+1/2} R^{-1}_{j,k+1/2}[\mathbf{G}^{\mathrm{S}}_{j,k+1} -
\frac{\mathbf{G}_{j,k} + \mathbf{G}_{j,k+1}}{2}]$. -/
noncomputable def lcdDiffusion2DYVerbatim {d : ℕ} (G : (Fin d → ℝ) → (Fin d → ℝ))
    (Ry RyInv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (muPlus muMinus : Fin d → ℝ)
    (uCellB uCellT uN uS gammaN gammaS : Fin d → ℝ) : Fin d → ℝ :=
  let P := lcdDiagP eps muPlus muMinus
  let M := lcdDiagM eps muPlus muMinus
  let Q := lcdDiagQ eps muPlus muMinus
  let gAvg := (1 / 2 : ℝ) • (G uCellB + G uCellT)
  (Ry * P * RyInv).mulVec (G uN - gAvg) -
    (Ry * M * RyInv).mulVec (G uS - gAvg) +
    (Ry * Q).mulVec (gammaS - gammaN)

theorem lcdDiffusion2DYVerbatim_def {d : ℕ} (G : (Fin d → ℝ) → (Fin d → ℝ))
    (Ry RyInv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (muPlus muMinus : Fin d → ℝ)
    (uCellB uCellT uN uS gammaN gammaS : Fin d → ℝ) :
    lcdDiffusion2DYVerbatim G Ry RyInv eps muPlus muMinus uCellB uCellT uN uS gammaN gammaS =
      let P := lcdDiagP eps muPlus muMinus
      let M := lcdDiagM eps muPlus muMinus
      let Q := lcdDiagQ eps muPlus muMinus
      let gAvg := (1 / 2 : ℝ) • (G uCellB + G uCellT)
      (Ry * P * RyInv).mulVec (G uN - gAvg) -
        (Ry * M * RyInv).mulVec (G uS - gAvg) +
        (Ry * Q).mulVec (gammaS - gammaN) := rfl

/-- 2-D $x$-direction LCD numerical flux
$\bm{\mathcal{F}}^{\mathrm{LCD}}_{j+1/2,k} =
\frac{\mathbf{F}_{j,k} + \mathbf{F}_{j+1,k}}{2} + \mathbf{D}^{\mathrm{LCD}}_{j+1/2,k}$. -/
noncomputable def lcdFlux2DX {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (Rx RxInv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ)
    (uCellL uCellR uE uW gammaE gammaW : Fin d → ℝ) : Fin d → ℝ :=
  lcdFlux1D F Rx RxInv eps lamPlus lamMinus uCellL uCellR uE uW gammaE gammaW

theorem lcdFlux2DX_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (Rx RxInv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ)
    (uCellL uCellR uE uW gammaE gammaW : Fin d → ℝ) :
    lcdFlux2DX F Rx RxInv eps lamPlus lamMinus uCellL uCellR uE uW gammaE gammaW =
      lcdFlux1D F Rx RxInv eps lamPlus lamMinus uCellL uCellR uE uW gammaE gammaW := rfl

/-- 2-D $y$-direction LCD numerical flux
$\bm{\mathcal{G}}^{\mathrm{LCD}}_{j,k+1/2} =
\frac{\mathbf{G}_{j,k} + \mathbf{G}_{j,k+1}}{2} + \mathbf{D}^{\mathrm{LCD}}_{j,k+1/2}$. -/
noncomputable def lcdFlux2DY {d : ℕ} (G : (Fin d → ℝ) → (Fin d → ℝ))
    (Ry RyInv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (muPlus muMinus : Fin d → ℝ)
    (uCellB uCellT uN uS gammaN gammaS : Fin d → ℝ) : Fin d → ℝ :=
  lcdFlux1D G Ry RyInv eps muPlus muMinus uCellB uCellT uN uS gammaN gammaS

theorem lcdFlux2DY_def {d : ℕ} (G : (Fin d → ℝ) → (Fin d → ℝ))
    (Ry RyInv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (muPlus muMinus : Fin d → ℝ)
    (uCellB uCellT uN uS gammaN gammaS : Fin d → ℝ) :
    lcdFlux2DY G Ry RyInv eps muPlus muMinus uCellB uCellT uN uS gammaN gammaS =
      lcdFlux1D G Ry RyInv eps muPlus muMinus uCellB uCellT uN uS gammaN gammaS := rfl

/-- Consistency of `lcdFlux2DX`: on a uniform state $\mathbf{U}$,
$\bm{\mathcal{F}}^{\mathrm{LCD}}_{j+1/2,k} = \mathbf{F}(\mathbf{U})$. -/
theorem lcdFlux2DX_const {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (Rx RxInv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (lamPlus lamMinus : Fin d → ℝ)
    (U gamma : Fin d → ℝ) :
    lcdFlux2DX F Rx RxInv eps lamPlus lamMinus U U U U gamma gamma = F U :=
  lcdFlux1D_const F Rx RxInv eps lamPlus lamMinus U gamma

/-- Consistency of `lcdFlux2DY`: on a uniform state $\mathbf{U}$,
$\bm{\mathcal{G}}^{\mathrm{LCD}}_{j,k+1/2} = \mathbf{G}(\mathbf{U})$. -/
theorem lcdFlux2DY_const {d : ℕ} (G : (Fin d → ℝ) → (Fin d → ℝ))
    (Ry RyInv : Matrix (Fin d) (Fin d) ℝ) (eps : ℝ) (muPlus muMinus : Fin d → ℝ)
    (U gamma : Fin d → ℝ) :
    lcdFlux2DY G Ry RyInv eps muPlus muMinus U U U U gamma gamma = G U :=
  lcdFlux1D_const G Ry RyInv eps muPlus muMinus U gamma

/-- When all $x$-characteristic speeds share identical bounds $(a^+, a^-)$ with
$\varepsilon < a^+ - a^-$, $a^+ - a^- \neq 0$, and $R_x R_x^{-1} = I$, `lcdFlux2DX` reduces to
`cuFlux2DX`. -/
theorem lcdFlux2DX_eq_cuFlux2DX_of_uniform_speeds {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    {Rx RxInv : Matrix (Fin d) (Fin d) ℝ} (hInv : Rx * RxInv = 1)
    {eps aPlus aMinus : ℝ} (heps : eps < aPlus - aMinus) (hden : aPlus - aMinus ≠ 0)
    (uCellL uCellR uE uW gammaE gammaW : Fin d → ℝ)
    (hJump : uW - uE = Rx.mulVec (gammaW - gammaE)) :
    lcdFlux2DX F Rx RxInv eps (fun _ ↦ aPlus) (fun _ ↦ aMinus)
        uCellL uCellR uE uW gammaE gammaW =
      cuFlux2DX F aPlus aMinus uE uW :=
  lcdFlux1D_eq_cuFlux1D_of_uniform_speeds F hInv heps hden
    uCellL uCellR uE uW gammaE gammaW hJump

/-- When all $y$-characteristic speeds share identical bounds $(b^+, b^-)$ with
$\varepsilon < b^+ - b^-$, $b^+ - b^- \neq 0$, and $R_y R_y^{-1} = I$, `lcdFlux2DY` reduces to
`cuFlux2DY`. -/
theorem lcdFlux2DY_eq_cuFlux2DY_of_uniform_speeds {d : ℕ} (G : (Fin d → ℝ) → (Fin d → ℝ))
    {Ry RyInv : Matrix (Fin d) (Fin d) ℝ} (hInv : Ry * RyInv = 1)
    {eps bPlus bMinus : ℝ} (heps : eps < bPlus - bMinus) (hden : bPlus - bMinus ≠ 0)
    (uCellB uCellT uN uS gammaN gammaS : Fin d → ℝ)
    (hJump : uS - uN = Ry.mulVec (gammaS - gammaN)) :
    lcdFlux2DY G Ry RyInv eps (fun _ ↦ bPlus) (fun _ ↦ bMinus)
        uCellB uCellT uN uS gammaN gammaS =
      cuFlux2DY G bPlus bMinus uN uS :=
  lcdFlux1D_eq_cuFlux1D_of_uniform_speeds G hInv heps hden
    uCellB uCellT uN uS gammaN gammaS hJump

/-- Semi-discrete 2-D LCD-based central-upwind scheme right-hand side
$-\frac{\bm{\mathcal{F}}^{\mathrm{LCD}}_{j+1/2,k} -
\bm{\mathcal{F}}^{\mathrm{LCD}}_{j-1/2,k}}{\Delta x} -
\frac{\bm{\mathcal{G}}^{\mathrm{LCD}}_{j,k+1/2} -
\bm{\mathcal{G}}^{\mathrm{LCD}}_{j,k-1/2}}{\Delta y}$. -/
noncomputable def lcdSemiDiscreteRhs2D {d : ℕ} (dx dy : ℝ)
    (fluxX fluxY : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) : Fin d → ℝ :=
  -(dx⁻¹ • (fluxX j k - fluxX (j - 1) k)) - (dy⁻¹ • (fluxY j k - fluxY j (k - 1)))

theorem lcdSemiDiscreteRhs2D_def {d : ℕ} (dx dy : ℝ)
    (fluxX fluxY : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) :
    lcdSemiDiscreteRhs2D dx dy fluxX fluxY j k =
      -(dx⁻¹ • (fluxX j k - fluxX (j - 1) k)) -
        (dy⁻¹ • (fluxY j k - fluxY j (k - 1))) := rfl

/-- Vanishing of `lcdSemiDiscreteRhs2D` for spatially uniform interface fluxes. -/
theorem lcdSemiDiscreteRhs2D_const {d : ℕ} (dx dy : ℝ) (f0 g0 : Fin d → ℝ) (j k : ℤ) :
    lcdSemiDiscreteRhs2D dx dy (fun _ _ ↦ f0) (fun _ _ ↦ g0) j k = 0 := by
  simp [lcdSemiDiscreteRhs2D]

/-- Exact discrete 2-D conservation over any rectangular cell block
$[j_-, j_+] \times [k_-, k_+]$: the sum of `lcdSemiDiscreteRhs2D` reduces to boundary flux
differences along the four edges of the rectangle. -/
theorem sum_Icc_lcdSemiDiscreteRhs2D {d : ℕ} (dx dy : ℝ)
    (fluxX fluxY : ℤ → ℤ → (Fin d → ℝ))
    {jMin jMax kMin kMax : ℤ} (hj : jMin ≤ jMax) (hk : kMin ≤ kMax) :
    ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
        lcdSemiDiscreteRhs2D dx dy fluxX fluxY j k =
      -(dx⁻¹ • ∑ k ∈ Finset.Icc kMin kMax, (fluxX jMax k - fluxX (jMin - 1) k)) -
        (dy⁻¹ • ∑ j ∈ Finset.Icc jMin jMax, (fluxY j kMax - fluxY j (kMin - 1))) := by
  have hx : ∀ k : ℤ,
      ∑ j ∈ Finset.Icc jMin jMax, -(dx⁻¹ • (fluxX j k - fluxX (j - 1) k)) =
        -(dx⁻¹ • (fluxX jMax k - fluxX (jMin - 1) k)) := by
    intro k
    rw [Finset.sum_neg_distrib, ← Finset.smul_sum,
      sum_Icc_sub_pred_int (fun j ↦ fluxX j k) hj]
  have hy : ∀ j : ℤ,
      ∑ k ∈ Finset.Icc kMin kMax, -(dy⁻¹ • (fluxY j k - fluxY j (k - 1))) =
        -(dy⁻¹ • (fluxY j kMax - fluxY j (kMin - 1))) := by
    intro j
    rw [Finset.sum_neg_distrib, ← Finset.smul_sum,
      sum_Icc_sub_pred_int (fun k ↦ fluxY j k) hk]
  simp_rw [lcdSemiDiscreteRhs2D_def, sub_eq_add_neg, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp_rw [← sub_eq_add_neg, hx, Finset.sum_neg_distrib, ← Finset.smul_sum,
      Finset.sum_sub_distrib, sub_eq_add_neg]
  · simp_rw [← sub_eq_add_neg, hy, Finset.sum_neg_distrib, ← Finset.smul_sum,
      Finset.sum_sub_distrib, sub_eq_add_neg]

private lemma sum_Icc_lcdSemiDiscreteRhs2D_eq_zero {d : ℕ} (dx dy : ℝ)
    (fluxX fluxY : ℤ → ℤ → (Fin d → ℝ))
    {jMin jMax kMin kMax : ℤ} (hj : jMin ≤ jMax) (hk : kMin ≤ kMax)
    (hx : ∀ k ∈ Finset.Icc kMin kMax, fluxX jMax k = fluxX (jMin - 1) k)
    (hy : ∀ j ∈ Finset.Icc jMin jMax, fluxY j kMax = fluxY j (kMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
        lcdSemiDiscreteRhs2D dx dy fluxX fluxY j k = 0 := by
  rw [sum_Icc_lcdSemiDiscreteRhs2D dx dy fluxX fluxY hj hk]
  have hsumX : ∑ k ∈ Finset.Icc kMin kMax, (fluxX jMax k - fluxX (jMin - 1) k) = 0 :=
    Finset.sum_eq_zero fun k hkmem ↦ sub_eq_zero.mpr (hx k hkmem)
  have hsumY : ∑ j ∈ Finset.Icc jMin jMax, (fluxY j kMax - fluxY j (kMin - 1)) = 0 :=
    Finset.sum_eq_zero fun j hjmem ↦ sub_eq_zero.mpr (hy j hjmem)
  rw [hsumX, hsumY, smul_zero, smul_zero, neg_zero, sub_zero]

/-- Exact discrete 2-D conservation of the 3-stage 3rd-order SSP Runge–Kutta time integration
applied to `lcdSemiDiscreteRhs2D` over $[j_-, j_+] \times [k_-, k_+]$ whenever the $x$-boundary
fluxes match at $j_+$ and $j_- - 1$ and the $y$-boundary fluxes match at $k_+$ and $k_- - 1$ at
each stage ($s = 0, 1, 2$). -/
theorem shuOsherRK3_lcdSemiDiscreteRhs2D_sum_eq {d : ℕ} (dx dy dt : ℝ)
    (fluxXOp fluxYOp : (ℤ → ℤ → (Fin d → ℝ)) → ℤ → ℤ → (Fin d → ℝ))
    (u₀ : ℤ → ℤ → (Fin d → ℝ)) {jMin jMax kMin kMax : ℤ}
    (hj : jMin ≤ jMax) (hk : kMin ≤ kMax)
    (hfluxX : ∀ s < 3, ∀ k ∈ Finset.Icc kMin kMax,
      fluxXOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdSemiDiscreteRhs2D dx dy (fluxXOp u) (fluxYOp u)) dt u₀ s) jMax k =
      fluxXOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdSemiDiscreteRhs2D dx dy (fluxXOp u) (fluxYOp u)) dt u₀ s) (jMin - 1) k)
    (hfluxY : ∀ s < 3, ∀ j ∈ Finset.Icc jMin jMax,
      fluxYOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdSemiDiscreteRhs2D dx dy (fluxXOp u) (fluxYOp u)) dt u₀ s) j kMax =
      fluxYOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdSemiDiscreteRhs2D dx dy (fluxXOp u) (fluxYOp u)) dt u₀ s) j (kMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun u ↦ lcdSemiDiscreteRhs2D dx dy (fluxXOp u) (fluxYOp u)) dt u₀ 3 j k =
      ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax, u₀ j k := by
  let L : (ℤ → ℤ → (Fin d → ℝ)) → ℤ → ℤ → (Fin d → ℝ) :=
    fun u ↦ lcdSemiDiscreteRhs2D dx dy (fluxXOp u) (fluxYOp u)
  have hα_sum : ∀ i, 1 ≤ i → i ≤ 3 → (∑ s : Fin i, shuOsherRK3Alpha i s) = 1 := by
    intro i hi1 hi3
    interval_cases i
    · rw [Fin.sum_univ_one]; exact show shuOsherRK3Alpha 1 0 = 1 by rfl
    · rw [Fin.sum_univ_two]
      have h0 : shuOsherRK3Alpha 2 0 = 3 / 4 := rfl
      have h1 : shuOsherRK3Alpha 2 1 = 1 / 4 := rfl
      rw [Fin.val_zero, Fin.val_one, h0, h1]; norm_num
    · rw [Fin.sum_univ_three]
      have h0 : shuOsherRK3Alpha 3 0 = 1 / 3 := rfl
      have h1 : shuOsherRK3Alpha 3 1 = 0 := rfl
      have h2 : shuOsherRK3Alpha 3 2 = 2 / 3 := rfl
      rw [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2]; norm_num
  have hstage : ∀ i ≤ 3,
      ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
        shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ i j k =
      ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax, u₀ j k := by
    intro i hi
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero => simp [shuOsherStages_zero]
      | succ r =>
        rw [shuOsherStages_succ]
        simp_rw [Finset.sum_apply]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.Icc kMin kMax)]
        have hterm : ∀ s : Fin (r + 1),
            (∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
              (shuOsherRK3Alpha (r + 1) s •
                  shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ s +
                (dt * shuOsherRK3Beta (r + 1) s) •
                  L (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ s)) j k) =
              shuOsherRK3Alpha (r + 1) s •
                ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax, u₀ j k := fun s ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib]
          simp_rw [← Finset.smul_sum]
          rw [ih s s.isLt ((Nat.le_of_lt_succ s.isLt).trans (Nat.le_of_succ_le hi)),
            sum_Icc_lcdSemiDiscreteRhs2D_eq_zero dx dy
              (fluxXOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ s))
              (fluxYOp (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ s))
              hj hk (hfluxX s (lt_of_lt_of_le s.isLt hi))
              (hfluxY s (lt_of_lt_of_le s.isLt hi)),
            smul_zero, add_zero]
        rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun s _ ↦ hterm s, ← Finset.sum_smul,
          hα_sum (r + 1) (Nat.succ_pos r) hi, one_smul]
  exact hstage 3 le_rfl

/-- 2-D linear upwind reduction: for constant-coefficient linear hyperbolic systems
$\mathbf{U}_t + A\mathbf{U}_x + B\mathbf{U}_y = \mathbf{0}$, both `lcdFlux2DX` and `lcdFlux2DY`
reduce to the corresponding 1-D upwind fluxes $A^+\mathbf{U}^{\mathrm{E}} +
A^-\mathbf{U}^{\mathrm{W}}$ and $B^+\mathbf{U}^{\mathrm{N}} + B^-\mathbf{U}^{\mathrm{S}}$. -/
theorem lcdFlux2D_linear_eq_upwind {d : ℕ}
    {A Rx RxInv B Ry RyInv : Matrix (Fin d) (Fin d) ℝ}
    {lam mu : Fin d → ℝ} {eps : ℝ} (heps0 : 0 ≤ eps)
    (hlam : ∀ i, lam i ≠ 0 → eps < |lam i|) (hmu : ∀ i, mu i ≠ 0 → eps < |mu i|)
    (hRx : Rx * RxInv = 1) (hDiagX : RxInv * A * Rx = Matrix.diagonal lam)
    (hRy : Ry * RyInv = 1) (hDiagY : RyInv * B * Ry = Matrix.diagonal mu)
    (uCellL uCellR uE uW uCellB uCellT uN uS : Fin d → ℝ) :
    let lamPlus : Fin d → ℝ := fun i ↦ charSpeedPlus1D (lam i) (lam i)
    let lamMinus : Fin d → ℝ := fun i ↦ charSpeedMinus1D (lam i) (lam i)
    let muPlus : Fin d → ℝ := fun i ↦ charSpeedPlus1D (mu i) (mu i)
    let muMinus : Fin d → ℝ := fun i ↦ charSpeedMinus1D (mu i) (mu i)
    lcdFlux2DX (fun V ↦ A.mulVec V) Rx RxInv eps lamPlus lamMinus
        uCellL uCellR uE uW (RxInv.mulVec uE) (RxInv.mulVec uW) =
      upwindFlux1D (fluxSplitPlus Rx RxInv lam) (fluxSplitMinus Rx RxInv lam) uE uW ∧
    lcdFlux2DY (fun V ↦ B.mulVec V) Ry RyInv eps muPlus muMinus
        uCellB uCellT uN uS (RyInv.mulVec uN) (RyInv.mulVec uS) =
      upwindFlux1D (fluxSplitPlus Ry RyInv mu) (fluxSplitMinus Ry RyInv mu) uN uS :=
  ⟨lcdFlux1D_linear_eq_upwindFlux1D heps0 hlam hRx hDiagX uCellL uCellR uE uW,
    lcdFlux1D_linear_eq_upwindFlux1D heps0 hmu hRy hDiagY uCellB uCellT uN uS⟩

/-- Full 2-D semi-discrete linear upwind reduction: coupled with the dimension-by-dimension 2-D
LCD reconstructions (`lcdStateEast2D`, `lcdStateWest2D`, `lcdStateNorth2D`, `lcdStateSouth2D`),
`lcdSemiDiscreteRhs2D` for $\mathbf{U}_t + A\mathbf{U}_x + B\mathbf{U}_y = \mathbf{0}$
coincides with the dimension-by-dimension second-order semi-discrete upwind right-hand side. -/
theorem lcdSemiDiscreteRhs2D_linear_eq_upwind {d : ℕ}
    {A Rx RxInv B Ry RyInv : Matrix (Fin d) (Fin d) ℝ}
    {lam mu : Fin d → ℝ} {eps dx dy : ℝ} (heps0 : 0 ≤ eps)
    (hlam : ∀ i, lam i ≠ 0 → eps < |lam i|) (hmu : ∀ i, mu i ≠ 0 → eps < |mu i|)
    (hRx : Rx * RxInv = 1) (hDiagX : RxInv * A * Rx = Matrix.diagonal lam)
    (hRy : Ry * RyInv = 1) (hDiagY : RyInv * B * Ry = Matrix.diagonal mu)
    (Ubar : ℤ → ℤ → (Fin d → ℝ)) (j k : ℤ) :
    let lamPlus : Fin d → ℝ := fun i ↦ charSpeedPlus1D (lam i) (lam i)
    let lamMinus : Fin d → ℝ := fun i ↦ charSpeedMinus1D (lam i) (lam i)
    let muPlus : Fin d → ℝ := fun i ↦ charSpeedPlus1D (mu i) (mu i)
    let muMinus : Fin d → ℝ := fun i ↦ charSpeedMinus1D (mu i) (mu i)
    let uE := fun m n ↦ lcdStateEast2D dx Rx RxInv Ubar m n
    let uW := fun m n ↦ lcdStateWest2D dx Rx RxInv Ubar m n
    let uN := fun m n ↦ lcdStateNorth2D dy Ry RyInv Ubar m n
    let uS := fun m n ↦ lcdStateSouth2D dy Ry RyInv Ubar m n
    lcdSemiDiscreteRhs2D dx dy
        (fun m n ↦ lcdFlux2DX (fun V ↦ A.mulVec V) Rx RxInv eps lamPlus lamMinus
          (Ubar m n) (Ubar (m + 1) n) (uE m n) (uW m n)
          (lcdCharEast2D dx RxInv Ubar m n) (lcdCharWest2D dx RxInv Ubar m n))
        (fun m n ↦ lcdFlux2DY (fun V ↦ B.mulVec V) Ry RyInv eps muPlus muMinus
          (Ubar m n) (Ubar m (n + 1)) (uN m n) (uS m n)
          (lcdCharNorth2D dy RyInv Ubar m n) (lcdCharSouth2D dy RyInv Ubar m n)) j k =
      lcdSemiDiscreteRhs2D dx dy
        (fun m n ↦ upwindFlux1D (fluxSplitPlus Rx RxInv lam) (fluxSplitMinus Rx RxInv lam)
          (uE m n) (uW m n))
        (fun m n ↦ upwindFlux1D (fluxSplitPlus Ry RyInv mu) (fluxSplitMinus Ry RyInv mu)
          (uN m n) (uS m n)) j k := by
  dsimp only
  have hRxInv : RxInv * Rx = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (Fin d) (Fin d) ℝ rfl).mp hRx
  have hRyInv : RyInv * Ry = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (Fin d) (Fin d) ℝ rfl).mp hRy
  have hfx : ∀ m n : ℤ,
      lcdFlux2DX (fun V ↦ A.mulVec V) Rx RxInv eps
        (fun i ↦ charSpeedPlus1D (lam i) (lam i)) (fun i ↦ charSpeedMinus1D (lam i) (lam i))
        (Ubar m n) (Ubar (m + 1) n) (lcdStateEast2D dx Rx RxInv Ubar m n)
        (lcdStateWest2D dx Rx RxInv Ubar m n)
        (lcdCharEast2D dx RxInv Ubar m n) (lcdCharWest2D dx RxInv Ubar m n) =
      upwindFlux1D (fluxSplitPlus Rx RxInv lam) (fluxSplitMinus Rx RxInv lam)
        (lcdStateEast2D dx Rx RxInv Ubar m n) (lcdStateWest2D dx Rx RxInv Ubar m n) := by
    intro m n
    rw [lcdFlux2DX_def, lcdStateEast2D_def, lcdStateWest2D_def,
      lcdCharEast2D_def, lcdCharWest2D_def,
      ← mulVec_lcdStateLeft1D hRxInv (fun p ↦ Ubar p n) m,
      ← mulVec_lcdStateRight1D hRxInv (fun p ↦ Ubar p n) m]
    exact lcdFlux1D_linear_eq_upwindFlux1D heps0 hlam hRx hDiagX
      (Ubar m n) (Ubar (m + 1) n) _ _
  have hfy : ∀ m n : ℤ,
      lcdFlux2DY (fun V ↦ B.mulVec V) Ry RyInv eps
        (fun i ↦ charSpeedPlus1D (mu i) (mu i)) (fun i ↦ charSpeedMinus1D (mu i) (mu i))
        (Ubar m n) (Ubar m (n + 1)) (lcdStateNorth2D dy Ry RyInv Ubar m n)
        (lcdStateSouth2D dy Ry RyInv Ubar m n)
        (lcdCharNorth2D dy RyInv Ubar m n) (lcdCharSouth2D dy RyInv Ubar m n) =
      upwindFlux1D (fluxSplitPlus Ry RyInv mu) (fluxSplitMinus Ry RyInv mu)
        (lcdStateNorth2D dy Ry RyInv Ubar m n) (lcdStateSouth2D dy Ry RyInv Ubar m n) := by
    intro m n
    rw [lcdFlux2DY_def, lcdStateNorth2D_def, lcdStateSouth2D_def,
      lcdCharNorth2D_def, lcdCharSouth2D_def,
      ← mulVec_lcdStateLeft1D hRyInv (fun p ↦ Ubar m p) n,
      ← mulVec_lcdStateRight1D hRyInv (fun p ↦ Ubar m p) n]
    exact lcdFlux1D_linear_eq_upwindFlux1D heps0 hmu hRy hDiagY
      (Ubar m n) (Ubar m (n + 1)) _ _
  rw [lcdSemiDiscreteRhs2D_def, lcdSemiDiscreteRhs2D_def,
    hfx j k, hfx (j - 1) k, hfy j k, hfy j (k - 1)]

/-- Intended-domain non-vacuity witness for `lcdFlux2D_linear_eq_upwind` on concrete $2 \times 2$
non-diagonal $x$- and $y$-hyperbolic systems with mixed-sign eigenvalues
($\lambda = (2, -1)$, $\mu = (3, -2)$) and desingularization parameter $\varepsilon = 10^{-10}$. -/
theorem lcd2D_intended_domain_witness
    (uCellL uCellR uE uW uCellB uCellT uN uS : Fin 2 → ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 3 / 2; 3 / 2, 1 / 2]
    let Rx : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
    let RxInv : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, -1 / 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![-7, 10; -5, 8]
    let Ry : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 1, 1]
    let RyInv : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 2; 1, -1]
    let lam : Fin 2 → ℝ := ![2, -1]
    let mu : Fin 2 → ℝ := ![3, -2]
    let eps : ℝ := (10 : ℝ) ^ (-10 : ℤ)
    let lamPlus : Fin 2 → ℝ := fun i ↦ charSpeedPlus1D (lam i) (lam i)
    let lamMinus : Fin 2 → ℝ := fun i ↦ charSpeedMinus1D (lam i) (lam i)
    let muPlus : Fin 2 → ℝ := fun i ↦ charSpeedPlus1D (mu i) (mu i)
    let muMinus : Fin 2 → ℝ := fun i ↦ charSpeedMinus1D (mu i) (mu i)
    lcdFlux2DX (fun V ↦ A.mulVec V) Rx RxInv eps lamPlus lamMinus
        uCellL uCellR uE uW (RxInv.mulVec uE) (RxInv.mulVec uW) =
      upwindFlux1D (fluxSplitPlus Rx RxInv lam) (fluxSplitMinus Rx RxInv lam) uE uW ∧
    lcdFlux2DY (fun V ↦ B.mulVec V) Ry RyInv eps muPlus muMinus
        uCellB uCellT uN uS (RyInv.mulVec uN) (RyInv.mulVec uS) =
      upwindFlux1D (fluxSplitPlus Ry RyInv mu) (fluxSplitMinus Ry RyInv mu) uN uS := by
  dsimp only
  have heps0 : (0 : ℝ) ≤ (10 : ℝ) ^ (-10 : ℤ) := by norm_num
  have hlam : ∀ i : Fin 2, (![2, -1] : Fin 2 → ℝ) i ≠ 0 →
      (10 : ℝ) ^ (-10 : ℤ) < |((![2, -1] : Fin 2 → ℝ) i)| := by
    intro i _
    fin_cases i <;> norm_num
  have hmu : ∀ i : Fin 2, (![3, -2] : Fin 2 → ℝ) i ≠ 0 →
      (10 : ℝ) ^ (-10 : ℤ) < |((![3, -2] : Fin 2 → ℝ) i)| := by
    intro i _
    fin_cases i <;> norm_num
  have hRx : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![1 / 2, 1 / 2; 1 / 2, -1 / 2] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hDiagX : (!![1 / 2, 1 / 2; 1 / 2, -1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![1 / 2, 3 / 2; 3 / 2, 1 / 2] * !![1, 1; 1, -1] = Matrix.diagonal ![2, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hRy : (!![1, 2; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![-1, 2; 1, -1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hDiagY : (!![-1, 2; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![-7, 10; -5, 8] * !![1, 2; 1, 1] = Matrix.diagonal ![3, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact lcdFlux2D_linear_eq_upwind heps0 hlam hmu hRx hDiagX hRy hDiagY
    uCellL uCellR uE uW uCellB uCellT uN uS

/-- Counterexample demonstrating the sign discrepancy in `lcdDiffusion2DYVerbatim`: for a pure
left-going wave ($d = 1$, $B = [-1]$, $\varepsilon = 0$, $u_{\mathrm{B}} = u^{\mathrm{N}} = 0$,
$u_{\mathrm{T}} = u^{\mathrm{S}} = 2$), the verbatim formula yields $0$ instead of the physical
upwind flux $B u^{\mathrm{S}} = -2$. -/
theorem lcdFlux2DYVerbatim_ne_lcdFlux2DY :
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
    let Ry : Matrix (Fin 1) (Fin 1) ℝ := 1
    let mu : Fin 1 → ℝ := fun _ ↦ (-1 : ℝ)
    let muPlus : Fin 1 → ℝ := fun i ↦ charSpeedPlus1D (mu i) (mu i)
    let muMinus : Fin 1 → ℝ := fun i ↦ charSpeedMinus1D (mu i) (mu i)
    let uB : Fin 1 → ℝ := fun _ ↦ 0
    let uT : Fin 1 → ℝ := fun _ ↦ 2
    let uN : Fin 1 → ℝ := fun _ ↦ 0
    let uS : Fin 1 → ℝ := fun _ ↦ 2
    (1 / 2 : ℝ) • (B.mulVec uB + B.mulVec uT) +
        lcdDiffusion2DYVerbatim (fun V ↦ B.mulVec V) Ry Ry 0 muPlus muMinus uB uT uN uS uN uS ≠
      lcdFlux2DY (fun V ↦ B.mulVec V) Ry Ry 0 muPlus muMinus uB uT uN uS uN uS := by
  dsimp only
  intro hEq
  have h0 := congr_fun hEq 0
  simp only [lcdFlux2DY, lcdFlux1D_def, lcdDiffusion2DYVerbatim, lcdDiffusion1D_def,
    lcdDiagP_def, lcdDiagM_def, lcdDiagQ_def, lcdCoeffTriple_def, charSpeedPlus1D_def,
    charSpeedMinus1D_def, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.of_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] at h0
  norm_num at h0

end Scheme2D

end Papers.arxiv_2206_08803
