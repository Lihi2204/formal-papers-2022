module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Kovtunenko, L. Karpenko-Jereb, "Study
   of voltage cycling conditions on Pt oxidation and dissolution in polymer electrolyte fuel
   cells", arXiv:2201.09768v1, https://arxiv.org/abs/2201.09768v1, DOI:
   https://doi.org/10.1016/j.jpowsour.2021.229693. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Reaction Kinetics and Catalyst Layer Parameters for PEMFC Pt/C Degradation

Formalization under standard Lean axioms of the physical parameters, geometric catalyst-layer
relations, modified Butler–Volmer electrochemical reaction rates, equilibrium characterizations,
Gibbs–Thomson particle-size dependence, and temperature dependence from Section 2 and Section 4
(Table 1) of V. A. Kovtunenko and L. Karpenko-Jereb, *Study of voltage cycling conditions on Pt
oxidation and dissolution in polymer electrolyte fuel cells* (`arXiv:2201.09768v1`).

## Main declarations

All public declarations reside in `namespace Papers.arxiv_2201_09768.PtDegradation`:

- **Catalyst parameters, geometric quantities, and Table 1 instance**:
  - `PtCatalyst`: structure collecting the 27 catalyst-layer, physical, dissolution,
    and oxide-formation parameters.
  - `PtCatalyst.epsPt`, `PtCatalyst.volPt`, `PtCatalyst.numConcPt`, `PtCatalyst.B3`,
    `PtCatalyst.B3_mul_dPt_cube`, `PtCatalyst.B3_mul_dPt_cube_div_three_omega`: platinum volume
    fraction, single nanoparticle volume, number concentration, stoichiometric factor $B_3$, and
    exact cancellations with $d_{\mathrm{Pt}}^3$.
  - `PtCatalyst.IsPhysical`: physical positivity and transfer-coefficient regime.
  - `tableOneCatalyst`, `stdTemp`, `idleVoltage`, `tableOneCatalyst_isPhysical`,
    `tableOneCatalyst_epsPt_bounds`, `tableOneCatalyst_volPt_bounds`,
    `tableOneCatalyst_numConcPt_bounds`: concrete Table 1 parameter set and rigorous numerical
    enclosures.
- **Physical state space and modified Butler–Volmer reaction rates**:
  - `IsPhysicalState`: pointwise state constraints $c \ge 0$, $d \ge 0$, $0 \le \theta \le 1$.
  - `PtCatalyst.gamma0`, `PtCatalyst.continuousOn_gamma0`,
    `PtCatalyst.tendsto_gamma0_nhdsWithin_zero`, `PtCatalyst.hasDerivAt_gamma0`: oxide-modified
    surface tension $\gamma_0$, its continuity on $[0, 1]$, right-hand limit at $\theta = 0$, and
    Frumkin–Langmuir derivative on $(0, 1)$.
  - `PtCatalyst.B1`, `PtCatalyst.B2`, `PtCatalyst.B4`: Butler–Volmer kinetic and Gibbs–Thomson
    factors.
  - `PtCatalyst.rDissolForward`, `PtCatalyst.rDissolBackward`, `PtCatalyst.rDissol`,
    `PtCatalyst.rOxideForward`, `PtCatalyst.rOxideBackward`, `PtCatalyst.rOxide`: forward,
    backward, and net Pt dissolution and PtO formation reaction rates.
- **Analytical properties of the reaction kinetics**:
  - `PtCatalyst.dissolEquilConc`, `PtCatalyst.rDissol_strictAnti_conc`,
    `PtCatalyst.rDissol_eq_zero_iff`, `PtCatalyst.rDissol_pos_iff`,
    `PtCatalyst.rDissol_neg_iff`: affine concentration dependence and unique Nernst/Gibbs–Thomson
    dissolution equilibrium concentration.
  - `PtCatalyst.rDissol_strictMono_voltage`, `PtCatalyst.oxideEquilVoltage`,
    `PtCatalyst.rOxide_strictMono_voltage`, `PtCatalyst.rOxide_eq_zero_iff`: strict monotonicity
    in applied voltage and unique Nernst oxide equilibrium voltage for $\theta < 2$.
  - `PtCatalyst.rDissolForward_strictAntiOn_diam`, `PtCatalyst.rDissol_strictAntiOn_diam`:
    Gibbs–Thomson acceleration of dissolution for smaller Pt nanoparticles at $\theta = 0$.
  - `PtCatalyst.oxideTempCrossVoltage`,
    `PtCatalyst.rOxideForward_strictMonoOn_temp_of_lt`,
    `PtCatalyst.rOxideForward_strictAntiOn_temp_of_gt`,
    `tableOneCatalyst_rOxide_lt_at_high_voltage`, `tableOneCatalyst_rOxide_gt_at_low_voltage`,
    `tableOneCatalyst_rDissol_strictMonoOn_temp`: exact Arrhenius crossover voltage for the
    forward oxidation rate, Figure 2 temperature-dependence witnesses on Table 1, and strict
    temperature growth of `rDissol` across the full Figure 2 operating window.

## Source correspondence

- `kjkR1.tex` (`arXiv:2201.09768v1`):
  - Section 2 (`\label{sec2}`, lines 662–674) and Section 3 (`\eqref{5a}`, line 787):
    `PtCatalyst.epsPt`, `PtCatalyst.volPt`, `PtCatalyst.numConcPt`, `PtCatalyst.B3`,
    `tableOneCatalyst_epsPt_bounds`, `tableOneCatalyst_volPt_bounds`,
    `tableOneCatalyst_numConcPt_bounds`.
  - Section 2 (`\eqref{2}`, `\eqref{3a}`, `\eqref{3b}`, `\eqref{4}`, lines 680–721), Section 5
    (line 1175), and Appendix A (`\label{A}`, lines 1315–1316):
    `IsPhysicalState`, `PtCatalyst.gamma0`, `PtCatalyst.B1`, `PtCatalyst.B2`, `PtCatalyst.B4`,
    `PtCatalyst.rDissol`, `PtCatalyst.rOxide`, `PtCatalyst.B1_theta_one`,
    `PtCatalyst.B2_theta_one`, `PtCatalyst.rDissol_theta_one`.
  - Section 2 (Figure 2 `\label{fig_rateVdT}`, lines 739–772):
    `PtCatalyst.rDissol_strictAnti_conc`, `PtCatalyst.rDissol_strictMono_voltage`,
    `PtCatalyst.rOxide_strictMono_voltage`, `PtCatalyst.rDissolForward_strictAntiOn_diam`,
    `PtCatalyst.rDissol_strictAntiOn_diam`, `PtCatalyst.oxideTempCrossVoltage`,
    `PtCatalyst.rOxideForward_strictMonoOn_temp_of_lt`,
    `PtCatalyst.rOxideForward_strictAntiOn_temp_of_gt`,
    `tableOneCatalyst_rOxide_lt_at_high_voltage`, `tableOneCatalyst_rOxide_gt_at_low_voltage`,
    `tableOneCatalyst_rDissol_strictMonoOn_temp`.
  - Section 4 (lines 903–905 and Table 1 `\label{tab1}`, lines 907–951):
    `tableOneCatalyst`, `stdTemp`, `idleVoltage`, `tableOneCatalyst_isPhysical`.
-/

@[expose] public section

namespace Papers.arxiv_2201_09768.PtDegradation

/-! ### 1. PEMFC Pt/C Catalyst Layer Parameters and Geometric Relations -/

/-- Physical, geometric, and electrochemical kinetic parameters of a PEMFC cathode Pt/C catalyst
layer for coupled platinum dissolution and platinum oxide formation. -/
@[ext]
structure PtCatalyst where
  /-- Thickness $L$ of the cathode catalyst layer ($\mathrm{cm}$). -/
  L : ℝ
  /-- Initial diameter $d_{\mathrm{Pt}}$ of a spherical Pt nanoparticle ($\mathrm{cm}$). -/
  dPt : ℝ
  /-- Platinum mass loading $p_{\mathrm{Pt}}$ on the carbon support ($\mathrm{g/cm^2}$). -/
  pPt : ℝ
  /-- Mass density $\rho_{\mathrm{Pt}}$ of platinum nanoparticles ($\mathrm{g/cm^3}$). -/
  rhoPt : ℝ
  /-- Volume fraction $\varepsilon$ of ionomer in the cathode catalyst layer. -/
  eps : ℝ
  /-- Universal gas constant $R$ ($\mathrm{J/(mol \cdot K)}$). -/
  R : ℝ
  /-- Faraday constant $F$ ($\mathrm{C/mol}$). -/
  F : ℝ
  /-- Forward dissolution attempt frequency $\nu_1$ ($\mathrm{Hz}$). -/
  nu1 : ℝ
  /-- Backward redeposition rate factor $\nu_2$ ($\mathrm{Hz}$). -/
  nu2 : ℝ
  /-- Butler–Volmer transfer coefficient $\beta_1$ for Pt dissolution. -/
  beta1 : ℝ
  /-- Number $n$ of electrons transferred during Pt dissolution. -/
  n : ℝ
  /-- Bulk equilibrium voltage $U_{\mathrm{eq}}$ for Pt dissolution ($\mathrm{V}$). -/
  Ueq : ℝ
  /-- Molar volume $\Omega$ of platinum ($\mathrm{cm^3/mol}$). -/
  Omega : ℝ
  /-- Clean $\mathrm{Pt}[1\,1\,1]$ surface tension $\gamma$ ($\mathrm{J/cm^2}$). -/
  gamma : ℝ
  /-- Reference $\mathrm{Pt}^{2+}$ molar concentration $c_{\mathrm{ref}}$ ($\mathrm{mol/cm^3}$). -/
  cref : ℝ
  /-- Fitted Pt dissolution activation enthalpy $H_{1,\mathrm{fit}}$ ($\mathrm{J/mol}$). -/
  H1fit : ℝ
  /-- Diffusion coefficient $D_{\mathrm{Pt}}$ of $\mathrm{Pt}^{2+}$ in the ionomer
  ($\mathrm{cm^2/s}$). -/
  DPt : ℝ
  /-- Proton activity index $\mathrm{pH}$ in the ionomer phase. -/
  pH : ℝ
  /-- Forward Pt oxide formation rate constant $\nu_1^\star$ ($\mathrm{Hz}$). -/
  nu1Star : ℝ
  /-- Backward Pt oxide reduction rate constant $\nu_2^\star$ ($\mathrm{Hz}$). -/
  nu2Star : ℝ
  /-- Platinum surface site density $\Gamma$ ($\mathrm{mol/cm^2}$). -/
  Gamma : ℝ
  /-- Butler–Volmer transfer coefficient $\beta_2$ for PtO formation. -/
  beta2 : ℝ
  /-- Number $n_2$ of electrons transferred during Pt oxide formation. -/
  n2 : ℝ
  /-- Bulk equilibrium voltage $U_{\mathrm{fit}}$ for Pt oxide formation ($\mathrm{V}$). -/
  Ufit : ℝ
  /-- Oxide-coverage-dependent kinetic barrier constant $\lambda$ ($\mathrm{J/mol}$). -/
  lam : ℝ
  /-- Lateral Pt oxide–oxide interaction energy $\omega$ ($\mathrm{J/mol}$). -/
  omega : ℝ
  /-- Fitted partial molar oxide formation activation enthalpy $H_{2,\mathrm{fit}}$
  ($\mathrm{J/mol}$). -/
  H2fit : ℝ

namespace PtCatalyst

/-- Platinum volume fraction $\varepsilon_{\mathrm{Pt}} = (p_{\mathrm{Pt}} / \rho_{\mathrm{Pt}})
/ L$ across the cathode catalyst layer. -/
noncomputable def epsPt (P : PtCatalyst) : ℝ := (P.pPt / P.rhoPt) / P.L

theorem epsPt_def (P : PtCatalyst) : P.epsPt = (P.pPt / P.rhoPt) / P.L := rfl

/-- Positivity of the platinum volume fraction under positive thickness, loading, and density. -/
theorem epsPt_pos {P : PtCatalyst} (hL : 0 < P.L) (hpPt : 0 < P.pPt) (hrhoPt : 0 < P.rhoPt) :
    0 < P.epsPt := by
  rw [epsPt_def]; positivity

/-- Volume $V_{\mathrm{Pt}} = \frac{4}{3}\pi (d_{\mathrm{Pt}} / 2)^3$ of a single spherical Pt
nanoparticle of initial diameter $d_{\mathrm{Pt}}$. -/
noncomputable def volPt (P : PtCatalyst) : ℝ := (4 / 3 : ℝ) * Real.pi * (P.dPt / 2) ^ 3

theorem volPt_def (P : PtCatalyst) : P.volPt = (4 / 3 : ℝ) * Real.pi * (P.dPt / 2) ^ 3 := rfl

/-- Algebraic simplification $V_{\mathrm{Pt}} = \frac{\pi}{6} d_{\mathrm{Pt}}^3$. -/
theorem volPt_eq_pi_div_six (P : PtCatalyst) : P.volPt = Real.pi / 6 * P.dPt ^ 3 := by
  rw [volPt_def]; ring

/-- Positivity of single-nanoparticle volume for positive initial diameter $d_{\mathrm{Pt}}$. -/
theorem volPt_pos {P : PtCatalyst} (hdPt : 0 < P.dPt) : 0 < P.volPt := by
  rw [volPt_eq_pi_div_six]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Number concentration $N_{\mathrm{Pt}} = \varepsilon_{\mathrm{Pt}} / V_{\mathrm{Pt}}$ of Pt
nanoparticles per unit catalyst-layer volume. -/
noncomputable def numConcPt (P : PtCatalyst) : ℝ := P.epsPt / P.volPt

theorem numConcPt_def (P : PtCatalyst) : P.numConcPt = P.epsPt / P.volPt := rfl

/-- Positivity of nanoparticle number concentration under positive geometric parameters. -/
theorem numConcPt_pos {P : PtCatalyst} (hL : 0 < P.L) (hdPt : 0 < P.dPt) (hpPt : 0 < P.pPt)
    (hrhoPt : 0 < P.rhoPt) : 0 < P.numConcPt :=
  div_pos (P.epsPt_pos hL hpPt hrhoPt) (P.volPt_pos hdPt)

/-- Stoichiometric geometric factor $B_3 = \pi N_{\mathrm{Pt}} / (2 \varepsilon)$ coupling particle
surface area to ionomer-phase $\mathrm{Pt}^{2+}$ concentration. -/
noncomputable def B3 (P : PtCatalyst) : ℝ := Real.pi * P.numConcPt / (2 * P.eps)

theorem B3_def (P : PtCatalyst) : P.B3 = Real.pi * P.numConcPt / (2 * P.eps) := rfl

/-- Positivity of $B_3$ under positive geometric and ionomer-fraction parameters. -/
theorem B3_pos {P : PtCatalyst} (hL : 0 < P.L) (hdPt : 0 < P.dPt) (hpPt : 0 < P.pPt)
    (hrhoPt : 0 < P.rhoPt) (heps : 0 < P.eps) : 0 < P.B3 := by
  rw [B3_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hN : 0 < P.numConcPt := P.numConcPt_pos hL hdPt hpPt hrhoPt
  positivity

/-- Exact cancellation of $\pi$ and $d_{\mathrm{Pt}}^3$ in $B_3 d_{\mathrm{Pt}}^3 =
3 \varepsilon_{\mathrm{Pt}} / \varepsilon$. -/
theorem B3_mul_dPt_cube {P : PtCatalyst} (hd : P.dPt ≠ 0) :
    P.B3 * P.dPt ^ 3 = 3 * P.epsPt / P.eps := by
  rw [B3_def, numConcPt_def, volPt_eq_pi_div_six]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd3 : P.dPt ^ 3 ≠ 0 := pow_ne_zero 3 hd
  by_cases heps : P.eps = 0
  · simp [heps]
  · field_simp [hpi, hd3, heps]; ring

/-- Exact stoichiometric identity $\frac{B_3 d_{\mathrm{Pt}}^3}{3 \Omega} =
\frac{\varepsilon_{\mathrm{Pt}}}{\varepsilon \Omega}$ relating initial solid Pt inventory to the
volume fraction $\varepsilon_{\mathrm{Pt}}$. -/
theorem B3_mul_dPt_cube_div_three_omega {P : PtCatalyst} (hd : P.dPt ≠ 0)
    (hOmega : P.Omega ≠ 0) :
    P.B3 * P.dPt ^ 3 / (3 * P.Omega) = P.epsPt / (P.eps * P.Omega) := by
  rw [P.B3_mul_dPt_cube hd, div_eq_iff (mul_ne_zero three_ne_zero hOmega)]
  calc
    3 * P.epsPt / P.eps = (3 * P.epsPt) * P.Omega / (P.eps * P.Omega) :=
      (mul_div_mul_right (3 * P.epsPt) P.eps hOmega).symm
    _ = P.epsPt / (P.eps * P.Omega) * (3 * P.Omega) := by ring

/-- Physical admissibility of a `PtCatalyst` parameter tuple: strict positivity of geometric,
thermodynamic, transport, and rate-constant parameters, transfer coefficients $\beta_1, \beta_2 \in
(0, 1)$, and volume-fraction bound $\varepsilon_{\mathrm{Pt}} < 1$. -/
def IsPhysical (P : PtCatalyst) : Prop :=
  0 < P.L ∧ 0 < P.dPt ∧ 0 < P.pPt ∧ 0 < P.rhoPt ∧ 0 < P.eps ∧
    0 < P.R ∧ 0 < P.F ∧ 0 < P.nu1 ∧ 0 < P.nu2 ∧
    0 < P.beta1 ∧ P.beta1 < 1 ∧ 0 < P.n ∧ 0 < P.Omega ∧ 0 < P.gamma ∧
    0 < P.cref ∧ 0 < P.DPt ∧ 0 < P.nu1Star ∧ 0 < P.nu2Star ∧ 0 < P.Gamma ∧
    0 < P.beta2 ∧ P.beta2 < 1 ∧ 0 < P.n2 ∧ P.epsPt < 1

theorem isPhysical_def (P : PtCatalyst) :
    P.IsPhysical =
      (0 < P.L ∧ 0 < P.dPt ∧ 0 < P.pPt ∧ 0 < P.rhoPt ∧ 0 < P.eps ∧
        0 < P.R ∧ 0 < P.F ∧ 0 < P.nu1 ∧ 0 < P.nu2 ∧
        0 < P.beta1 ∧ P.beta1 < 1 ∧ 0 < P.n ∧ 0 < P.Omega ∧ 0 < P.gamma ∧
        0 < P.cref ∧ 0 < P.DPt ∧ 0 < P.nu1Star ∧ 0 < P.nu2Star ∧ 0 < P.Gamma ∧
        0 < P.beta2 ∧ P.beta2 < 1 ∧ 0 < P.n2 ∧ P.epsPt < 1) := rfl

@[simp, grind =]
theorem isPhysical_iff (P : PtCatalyst) :
    P.IsPhysical ↔
      0 < P.L ∧ 0 < P.dPt ∧ 0 < P.pPt ∧ 0 < P.rhoPt ∧ 0 < P.eps ∧
        0 < P.R ∧ 0 < P.F ∧ 0 < P.nu1 ∧ 0 < P.nu2 ∧
        0 < P.beta1 ∧ P.beta1 < 1 ∧ 0 < P.n ∧ 0 < P.Omega ∧ 0 < P.gamma ∧
        0 < P.cref ∧ 0 < P.DPt ∧ 0 < P.nu1Star ∧ 0 < P.nu2Star ∧ 0 < P.Gamma ∧
        0 < P.beta2 ∧ P.beta2 < 1 ∧ 0 < P.n2 ∧ P.epsPt < 1 := Iff.rfl

namespace IsPhysical

/-- Positive catalyst-layer thickness $0 < L$. -/
theorem L_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.L := h.1
/-- Positive initial nanoparticle diameter $0 < d_{\mathrm{Pt}}$. -/
theorem dPt_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.dPt := h.2.1
/-- Positive platinum mass loading $0 < p_{\mathrm{Pt}}$. -/
theorem pPt_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.pPt := h.2.2.1
/-- Positive platinum mass density $0 < \rho_{\mathrm{Pt}}$. -/
theorem rhoPt_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.rhoPt := h.2.2.2.1
/-- Positive ionomer volume fraction $0 < \varepsilon$. -/
theorem eps_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.eps := h.2.2.2.2.1
/-- Positive universal gas constant $0 < R$. -/
theorem R_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.R := h.2.2.2.2.2.1
/-- Positive Faraday constant $0 < F$. -/
theorem F_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.F := h.2.2.2.2.2.2.1
/-- Positive forward dissolution attempt frequency $0 < \nu_1$. -/
theorem nu1_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.nu1 := h.2.2.2.2.2.2.2.1
/-- Positive backward redeposition rate factor $0 < \nu_2$. -/
theorem nu2_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.nu2 := h.2.2.2.2.2.2.2.2.1
/-- Positive dissolution transfer coefficient $0 < \beta_1$. -/
theorem beta1_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.beta1 := h.2.2.2.2.2.2.2.2.2.1
/-- Upper bound $\beta_1 < 1$ on the dissolution transfer coefficient. -/
theorem beta1_lt_one {P : PtCatalyst} (h : P.IsPhysical) : P.beta1 < 1 :=
  h.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of $1 - \beta_1$ for the anodic dissolution transfer factor. -/
theorem one_sub_beta1_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < 1 - P.beta1 :=
  sub_pos.mpr h.beta1_lt_one
/-- Positive electron transfer number $0 < n$ for Pt dissolution. -/
theorem n_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.n := h.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positive molar volume $0 < \Omega$ of platinum. -/
theorem Omega_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.Omega :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positive clean $\mathrm{Pt}[1\,1\,1]$ surface tension $0 < \gamma$. -/
theorem gamma_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.gamma :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positive reference $\mathrm{Pt}^{2+}$ concentration $0 < c_{\mathrm{ref}}$. -/
theorem cref_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.cref :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positive ionomer $\mathrm{Pt}^{2+}$ diffusion coefficient $0 < D_{\mathrm{Pt}}$. -/
theorem DPt_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.DPt :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positive forward Pt oxide formation rate constant $0 < \nu_1^\star$. -/
theorem nu1Star_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.nu1Star :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positive backward Pt oxide reduction rate constant $0 < \nu_2^\star$. -/
theorem nu2Star_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.nu2Star :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positive platinum surface site density $0 < \Gamma$. -/
theorem Gamma_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.Gamma :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positive oxide-formation transfer coefficient $0 < \beta_2$. -/
theorem beta2_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.beta2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Upper bound $\beta_2 < 1$ on the oxide-formation transfer coefficient. -/
theorem beta2_lt_one {P : PtCatalyst} (h : P.IsPhysical) : P.beta2 < 1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of $1 - \beta_2$ for the anodic oxidation transfer factor. -/
theorem one_sub_beta2_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < 1 - P.beta2 :=
  sub_pos.mpr h.beta2_lt_one
/-- Positive electron transfer number $0 < n_2$ for Pt oxide formation. -/
theorem n2_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.n2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Platinum volume-fraction upper bound $\varepsilon_{\mathrm{Pt}} < 1$. -/
theorem epsPt_lt_one {P : PtCatalyst} (h : P.IsPhysical) : P.epsPt < 1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
/-- Positivity of the platinum volume fraction $\varepsilon_{\mathrm{Pt}}$. -/
theorem epsPt_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.epsPt :=
  P.epsPt_pos h.L_pos h.pPt_pos h.rhoPt_pos
/-- Positivity of the single-nanoparticle volume $V_{\mathrm{Pt}}$. -/
theorem volPt_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.volPt := P.volPt_pos h.dPt_pos
/-- Positivity of the nanoparticle number concentration $N_{\mathrm{Pt}}$. -/
theorem numConcPt_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.numConcPt :=
  P.numConcPt_pos h.L_pos h.dPt_pos h.pPt_pos h.rhoPt_pos
/-- Positivity of the stoichiometric geometric factor $B_3$. -/
theorem B3_pos {P : PtCatalyst} (h : P.IsPhysical) : 0 < P.B3 :=
  P.B3_pos h.L_pos h.dPt_pos h.pPt_pos h.rhoPt_pos h.eps_pos

end IsPhysical

end PtCatalyst

/-! ### 2. Benchmark PEMFC Pt/C Catalyst Parameters and Geometric Enclosures -/

/-- Benchmark PEMFC Pt/C catalyst parameter set at standard cathode operating conditions. -/
def tableOneCatalyst : PtCatalyst where
  L := 1e-3
  dPt := 3e-7
  pPt := 4e-4
  rhoPt := 21.45
  eps := 0.2
  R := 8.31445985
  F := 96485.3329
  nu1 := 1e4
  nu2 := 8e5
  beta1 := 0.5
  n := 2
  Ueq := 1.18
  Omega := 9.09
  gamma := 2.4e-4
  cref := 1
  H1fit := 4e4
  DPt := 1e-6
  pH := 0
  nu1Star := 1e4
  nu2Star := 2e-2
  Gamma := 2.2e-9
  beta2 := 0.5
  n2 := 2
  Ufit := 0.8
  lam := 2e4
  omega := 5e4
  H2fit := 1.2e4

/-- Standard simulation temperature $T = 353.15\,\mathrm{K}$ ($80\,{}^\circ\mathrm{C}$). -/
def stdTemp : ℝ := 353.15

theorem stdTemp_def : stdTemp = 353.15 := rfl

/-- Positivity of the standard operating temperature $T = 353.15\,\mathrm{K}$. -/
theorem stdTemp_pos : 0 < stdTemp := by rw [stdTemp_def]; norm_num

/-- Reference constant idle voltage $V = 0.65\,\mathrm{V}$. -/
def idleVoltage : ℝ := 0.65

theorem idleVoltage_def : idleVoltage = 0.65 := rfl

/-- Positivity of the reference idle voltage $V = 0.65\,\mathrm{V}$. -/
theorem idleVoltage_pos : 0 < idleVoltage := by rw [idleVoltage_def]; norm_num

@[simp, grind =] theorem tableOneCatalyst_L : tableOneCatalyst.L = 1e-3 := rfl
@[simp, grind =] theorem tableOneCatalyst_dPt : tableOneCatalyst.dPt = 3e-7 := rfl
@[simp, grind =] theorem tableOneCatalyst_pPt : tableOneCatalyst.pPt = 4e-4 := rfl
@[simp, grind =] theorem tableOneCatalyst_rhoPt : tableOneCatalyst.rhoPt = 21.45 := rfl
@[simp, grind =] theorem tableOneCatalyst_eps : tableOneCatalyst.eps = 0.2 := rfl
@[simp, grind =] theorem tableOneCatalyst_R : tableOneCatalyst.R = 8.31445985 := rfl
@[simp, grind =] theorem tableOneCatalyst_F : tableOneCatalyst.F = 96485.3329 := rfl
@[simp, grind =] theorem tableOneCatalyst_nu1 : tableOneCatalyst.nu1 = 1e4 := rfl
@[simp, grind =] theorem tableOneCatalyst_nu2 : tableOneCatalyst.nu2 = 8e5 := rfl
@[simp, grind =] theorem tableOneCatalyst_beta1 : tableOneCatalyst.beta1 = 0.5 := rfl
@[simp, grind =] theorem tableOneCatalyst_n : tableOneCatalyst.n = 2 := rfl
@[simp, grind =] theorem tableOneCatalyst_Ueq : tableOneCatalyst.Ueq = 1.18 := rfl
@[simp, grind =] theorem tableOneCatalyst_Omega : tableOneCatalyst.Omega = 9.09 := rfl
@[simp, grind =] theorem tableOneCatalyst_gamma : tableOneCatalyst.gamma = 2.4e-4 := rfl
@[simp, grind =] theorem tableOneCatalyst_cref : tableOneCatalyst.cref = 1 := rfl
@[simp, grind =] theorem tableOneCatalyst_H1fit : tableOneCatalyst.H1fit = 4e4 := rfl
@[simp, grind =] theorem tableOneCatalyst_DPt : tableOneCatalyst.DPt = 1e-6 := rfl
@[simp, grind =] theorem tableOneCatalyst_pH : tableOneCatalyst.pH = 0 := rfl
@[simp, grind =] theorem tableOneCatalyst_nu1Star : tableOneCatalyst.nu1Star = 1e4 := rfl
@[simp, grind =] theorem tableOneCatalyst_nu2Star : tableOneCatalyst.nu2Star = 2e-2 := rfl
@[simp, grind =] theorem tableOneCatalyst_Gamma : tableOneCatalyst.Gamma = 2.2e-9 := rfl
@[simp, grind =] theorem tableOneCatalyst_beta2 : tableOneCatalyst.beta2 = 0.5 := rfl
@[simp, grind =] theorem tableOneCatalyst_n2 : tableOneCatalyst.n2 = 2 := rfl
@[simp, grind =] theorem tableOneCatalyst_Ufit : tableOneCatalyst.Ufit = 0.8 := rfl
@[simp, grind =] theorem tableOneCatalyst_lam : tableOneCatalyst.lam = 2e4 := rfl
@[simp, grind =] theorem tableOneCatalyst_omega : tableOneCatalyst.omega = 5e4 := rfl
@[simp, grind =] theorem tableOneCatalyst_H2fit : tableOneCatalyst.H2fit = 1.2e4 := rfl

/-- Enclosure $0.018 < \varepsilon_{\mathrm{Pt}} < 0.02$ for `tableOneCatalyst`
($\varepsilon_{\mathrm{Pt}} = 8 / 429 \approx 1.86\%$). -/
theorem tableOneCatalyst_epsPt_bounds :
    0.018 < tableOneCatalyst.epsPt ∧ tableOneCatalyst.epsPt < 0.02 := by
  rw [PtCatalyst.epsPt_def]
  simp only [tableOneCatalyst_pPt, tableOneCatalyst_rhoPt, tableOneCatalyst_L]
  norm_num

/-- Enclosure $1.4 \times 10^{-20} < V_{\mathrm{Pt}} < 1.5 \times 10^{-20}$ ($\mathrm{cm^3}$) for
`tableOneCatalyst`. -/
theorem tableOneCatalyst_volPt_bounds :
    1.4e-20 < tableOneCatalyst.volPt ∧ tableOneCatalyst.volPt < 1.5e-20 := by
  rw [PtCatalyst.volPt_eq_pi_div_six, tableOneCatalyst_dPt]
  have hgt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hlt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  constructor <;> linarith

/-- Enclosure $1.31 \times 10^{18} < N_{\mathrm{Pt}} < 1.33 \times 10^{18}$ ($\mathrm{cm^{-3}}$)
for `tableOneCatalyst`. -/
theorem tableOneCatalyst_numConcPt_bounds :
    1.31e18 < tableOneCatalyst.numConcPt ∧ tableOneCatalyst.numConcPt < 1.33e18 := by
  rw [PtCatalyst.numConcPt_def, PtCatalyst.epsPt_def, PtCatalyst.volPt_eq_pi_div_six]
  simp only [tableOneCatalyst_pPt, tableOneCatalyst_rhoPt, tableOneCatalyst_L,
    tableOneCatalyst_dPt]
  have hgt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hlt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hvpos : 0 < Real.pi / 6 * (3e-7 : ℝ) ^ 3 := by positivity
  exact ⟨(lt_div_iff₀ hvpos).mpr (by linarith), (div_lt_iff₀ hvpos).mpr (by linarith)⟩

/-- Physical admissibility of the benchmark PEMFC Pt/C catalyst parameter set
`tableOneCatalyst`. -/
theorem tableOneCatalyst_isPhysical : tableOneCatalyst.IsPhysical := by
  rw [PtCatalyst.isPhysical_iff]
  have hepsPt : tableOneCatalyst.epsPt < 0.02 := tableOneCatalyst_epsPt_bounds.2
  simp only [tableOneCatalyst_L, tableOneCatalyst_dPt, tableOneCatalyst_pPt,
    tableOneCatalyst_rhoPt, tableOneCatalyst_eps, tableOneCatalyst_R, tableOneCatalyst_F,
    tableOneCatalyst_nu1, tableOneCatalyst_nu2, tableOneCatalyst_beta1, tableOneCatalyst_n,
    tableOneCatalyst_Omega, tableOneCatalyst_gamma, tableOneCatalyst_cref, tableOneCatalyst_DPt,
    tableOneCatalyst_nu1Star, tableOneCatalyst_nu2Star, tableOneCatalyst_Gamma,
    tableOneCatalyst_beta2, tableOneCatalyst_n2]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by linarith⟩

/-! ### 3. Physical State Constraints and Modified Butler–Volmer Kinetics -/

/-- Pointwise physical admissibility of the state triple $(c, d, \theta)$: nonnegative
$\mathrm{Pt}^{2+}$ concentration $c \ge 0$, nonnegative nanoparticle diameter $d \ge 0$, and oxide
coverage ratio $0 \le \theta \le 1$. -/
def IsPhysicalState (c d θ : ℝ) : Prop := 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ θ ∧ θ ≤ 1

theorem isPhysicalState_def (c d θ : ℝ) :
    IsPhysicalState c d θ = (0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ θ ∧ θ ≤ 1) := rfl

@[simp, grind =]
theorem isPhysicalState_iff (c d θ : ℝ) :
    IsPhysicalState c d θ ↔ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ θ ∧ θ ≤ 1 := Iff.rfl

namespace IsPhysicalState

/-- Nonnegativity of $\mathrm{Pt}^{2+}$ concentration $c \ge 0$ for a physical state. -/
theorem conc_nonneg {c d θ : ℝ} (h : IsPhysicalState c d θ) : 0 ≤ c := h.1
/-- Nonnegativity of nanoparticle diameter $d \ge 0$ for a physical state. -/
theorem diam_nonneg {c d θ : ℝ} (h : IsPhysicalState c d θ) : 0 ≤ d := h.2.1
/-- Nonnegativity of oxide surface coverage $\theta \ge 0$ for a physical state. -/
theorem theta_nonneg {c d θ : ℝ} (h : IsPhysicalState c d θ) : 0 ≤ θ := h.2.2.1
/-- Monolayer upper bound $\theta \le 1$ on oxide surface coverage for a physical state. -/
theorem theta_le_one {c d θ : ℝ} (h : IsPhysicalState c d θ) : θ ≤ 1 := h.2.2.2

end IsPhysicalState

namespace PtCatalyst

/-- Oxide-coverage-dependent platinum surface tension $\gamma_0(T, \theta)$ incorporating Frumkin
interaction and configurational entropy of PtO surface sites. -/
noncomputable def gamma0 (P : PtCatalyst) (T θ : ℝ) : ℝ :=
  P.gamma + P.Gamma * P.R * T *
    (θ * Real.log (P.nu2Star / P.nu1Star * (10 : ℝ) ^ (-2 * P.pH)) +
      θ * (2 * P.n2 * P.F * P.Ufit + P.omega * θ) / (2 * P.R * T) +
      θ * Real.log (θ / 2) +
      (2 - θ) * Real.log (1 - θ / 2))

theorem gamma0_def (P : PtCatalyst) (T θ : ℝ) :
    P.gamma0 T θ =
      P.gamma + P.Gamma * P.R * T *
        (θ * Real.log (P.nu2Star / P.nu1Star * (10 : ℝ) ^ (-2 * P.pH)) +
          θ * (2 * P.n2 * P.F * P.Ufit + P.omega * θ) / (2 * P.R * T) +
          θ * Real.log (θ / 2) +
          (2 - θ) * Real.log (1 - θ / 2)) := rfl

@[simp, grind =]
theorem gamma0_zero (P : PtCatalyst) (T : ℝ) : P.gamma0 T 0 = P.gamma := by
  rw [gamma0_def]; simp

private lemma continuous_gamma0 (P : PtCatalyst) (T : ℝ) : Continuous (P.gamma0 T) := by
  have h_eq : P.gamma0 T = fun θ ↦
      P.gamma + P.Gamma * P.R * T *
        (θ * Real.log (P.nu2Star / P.nu1Star * (10 : ℝ) ^ (-2 * P.pH)) +
          θ * (2 * P.n2 * P.F * P.Ufit + P.omega * θ) / (2 * P.R * T) +
          2 * ((θ / 2) * Real.log (θ / 2)) +
          2 * ((1 - θ / 2) * Real.log (1 - θ / 2))) := by
    ext θ; rw [gamma0_def]; ring
  rw [h_eq]
  have hlog1 : Continuous fun θ : ℝ ↦ (θ / 2) * Real.log (θ / 2) :=
    Real.continuous_mul_log.comp (continuous_id.div_const (2 : ℝ))
  have hlog2 : Continuous fun θ : ℝ ↦ (1 - θ / 2) * Real.log (1 - θ / 2) :=
    Real.continuous_mul_log.comp (continuous_const.sub (continuous_id.div_const (2 : ℝ)))
  fun_prop

/-- The oxide-modified surface tension $\theta \mapsto \gamma_0(T, \theta)$ is continuous on the
physical coverage interval $[0, 1]$, including at $\theta = 0$ where $\theta \ln(\theta / 2) \to
0$. -/
theorem continuousOn_gamma0 (P : PtCatalyst) (T : ℝ) :
    ContinuousOn (P.gamma0 T) (Set.Icc 0 1) :=
  (P.continuous_gamma0 T).continuousOn

/-- As $\theta \to 0^+$, the oxide-modified surface tension $\gamma_0(T, \theta)$ converges to the
clean Pt surface tension $\gamma$. -/
theorem tendsto_gamma0_nhdsWithin_zero (P : PtCatalyst) (T : ℝ) :
    Filter.Tendsto (P.gamma0 T) (nhdsWithin 0 (Set.Ioi 0)) (nhds P.gamma) := by
  simpa only [gamma0_zero] using
    ((P.continuous_gamma0 T).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- Frumkin–Langmuir derivative of $\theta \mapsto \gamma_0(T, \theta)$ on the open coverage
interval $(0, 1)$. -/
theorem hasDerivAt_gamma0 {P : PtCatalyst} {T θ : ℝ}
    (hR : 0 < P.R) (hT : 0 < T) (hnu1 : 0 < P.nu1Star) (hnu2 : 0 < P.nu2Star)
    (hθ : θ ∈ Set.Ioo 0 1) :
    HasDerivAt (P.gamma0 T)
      (P.Gamma * (P.n2 * P.F * P.Ufit + P.omega * θ +
        P.R * T * Real.log (P.nu2Star / P.nu1Star * (10 : ℝ) ^ (-2 * P.pH) * (θ / (2 - θ)))))
      θ := by
  have hθ0 : 0 < θ := hθ.1
  have hθ2 : 0 < 2 - θ := by linarith [hθ.2]
  have hhalf_pos : 0 < θ / 2 := by positivity
  have hone_sub_pos : 0 < 1 - θ / 2 := by linarith [hθ.2]
  have hK_pos : 0 < P.nu2Star / P.nu1Star * (10 : ℝ) ^ (-2 * P.pH) := by
    have hpow : 0 < (10 : ℝ) ^ (-2 * P.pH) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  set K := P.nu2Star / P.nu1Star * (10 : ℝ) ^ (-2 * P.pH)
  have hd1 : HasDerivAt (fun x : ℝ ↦ x * Real.log K) (1 * Real.log K) θ :=
    (hasDerivAt_id' θ).mul_const (Real.log K)
  have hd2 : HasDerivAt (fun x : ℝ ↦ x * (2 * P.n2 * P.F * P.Ufit + P.omega * x) / (2 * P.R * T))
      ((1 * (2 * P.n2 * P.F * P.Ufit + P.omega * θ) + θ * (P.omega * 1)) / (2 * P.R * T)) θ :=
    ((hasDerivAt_id' θ).mul
      (((hasDerivAt_id' θ).const_mul P.omega).const_add (2 * P.n2 * P.F * P.Ufit))).div_const
      (2 * P.R * T)
  have hd3 : HasDerivAt (fun x : ℝ ↦ x * Real.log (x / 2))
      (1 * Real.log (θ / 2) + θ * ((1 / 2 : ℝ) / (θ / 2))) θ :=
    (hasDerivAt_id' θ).mul (((hasDerivAt_id' θ).div_const (2 : ℝ)).log hhalf_pos.ne')
  have hd4 : HasDerivAt (fun x : ℝ ↦ (2 - x) * Real.log (1 - x / 2))
      ((0 - 1) * Real.log (1 - θ / 2) + (2 - θ) * ((0 - (1 / 2 : ℝ)) / (1 - θ / 2))) θ :=
    ((hasDerivAt_const θ (2 : ℝ)).sub (hasDerivAt_id' θ)).mul
      (((hasDerivAt_const θ (1 : ℝ)).sub ((hasDerivAt_id' θ).div_const (2 : ℝ))).log
        hone_sub_pos.ne')
  have hg := (hasDerivAt_const θ P.gamma).add
    ((((hd1.add hd2).add hd3).add hd4).const_mul (P.Gamma * P.R * T))
  refine hg.congr_deriv ?_
  have hlog_combine :
      Real.log K + Real.log (θ / 2) - Real.log (1 - θ / 2) =
        Real.log (K * (θ / (2 - θ))) := by
    have hdiv_eq : (θ / 2) / (1 - θ / 2) = θ / (2 - θ) := by
      field_simp [hθ2.ne', hone_sub_pos.ne']
    rw [add_sub_assoc, ← Real.log_div hhalf_pos.ne' hone_sub_pos.ne', hdiv_eq,
      ← Real.log_mul hK_pos.ne' (div_pos hθ0 hθ2).ne']
  have hcancel1 : θ * ((1 / 2 : ℝ) / (θ / 2)) = 1 := by field_simp [hθ0.ne']
  have hcancel2 : (2 - θ) * ((0 - (1 / 2 : ℝ)) / (1 - θ / 2)) = -1 := by
    have h1 : 1 - θ / 2 = (2 - θ) / 2 := by ring
    rw [h1]; field_simp [hθ2.ne']; ring
  rw [hcancel1, hcancel2]
  have hRT_ne : P.R * T ≠ 0 := mul_ne_zero hR.ne' hT.ne'
  have halg :
      0 + P.Gamma * P.R * T *
        (1 * Real.log K +
          (1 * (2 * P.n2 * P.F * P.Ufit + P.omega * θ) + θ * (P.omega * 1)) / (2 * P.R * T) +
          (1 * Real.log (θ / 2) + 1) +
          ((0 - 1) * Real.log (1 - θ / 2) + -1)) =
      P.Gamma * (P.n2 * P.F * P.Ufit + P.omega * θ +
        P.R * T * (Real.log K + Real.log (θ / 2) - Real.log (1 - θ / 2))) := by
    field_simp [hRT_ne]; ring
  rw [halg, hlog_combine]

/-- Forward Butler–Volmer kinetic prefactor $B_1(T, d, \theta)$ for platinum dissolution
($\mathrm{mol/(cm^2 \cdot s)}$). -/
noncomputable def B1 (P : PtCatalyst) (T d θ : ℝ) : ℝ :=
  P.nu1 * P.Gamma * (1 - θ) *
    Real.exp ((1 / (P.R * T)) *
      (-P.H1fit - P.n * P.F * (1 - P.beta1) *
        (P.Ueq - 4 * P.Omega * P.gamma0 T θ / (P.n * P.F * d))))

theorem B1_def (P : PtCatalyst) (T d θ : ℝ) :
    P.B1 T d θ =
      P.nu1 * P.Gamma * (1 - θ) *
        Real.exp ((1 / (P.R * T)) *
          (-P.H1fit - P.n * P.F * (1 - P.beta1) *
            (P.Ueq - 4 * P.Omega * P.gamma0 T θ / (P.n * P.F * d)))) := rfl

/-- Backward Butler–Volmer kinetic prefactor $B_2(T, d, \theta)$ for platinum redeposition
($\mathrm{cm/s}$). -/
noncomputable def B2 (P : PtCatalyst) (T d θ : ℝ) : ℝ :=
  (P.nu2 * P.Gamma / P.cref) * (1 - θ) *
    Real.exp ((1 / (P.R * T)) *
      (-P.H1fit + P.n * P.F * P.beta1 *
        (P.Ueq - 4 * P.Omega * P.gamma0 T θ / (P.n * P.F * d))))

theorem B2_def (P : PtCatalyst) (T d θ : ℝ) :
    P.B2 T d θ =
      (P.nu2 * P.Gamma / P.cref) * (1 - θ) *
        Real.exp ((1 / (P.R * T)) *
          (-P.H1fit + P.n * P.F * P.beta1 *
            (P.Ueq - 4 * P.Omega * P.gamma0 T θ / (P.n * P.F * d)))) := rfl

/-- Effective inverse thermal voltage factor $B_4(T, d, \theta) = \frac{F}{R T}\left(n -
\frac{4 \Omega \Gamma n_2 \theta}{d}\right)$ ($\mathrm{C/J}$). -/
noncomputable def B4 (P : PtCatalyst) (T d θ : ℝ) : ℝ :=
  (P.F / (P.R * T)) * (P.n - 4 * P.Omega * P.Gamma * P.n2 * θ / d)

theorem B4_def (P : PtCatalyst) (T d θ : ℝ) :
    P.B4 T d θ = (P.F / (P.R * T)) * (P.n - 4 * P.Omega * P.Gamma * P.n2 * θ / d) := rfl

/-- Complete PtO surface coverage ($\theta = 1$) reduces the forward dissolution prefactor $B_1$
to zero. -/
@[simp, grind =]
theorem B1_theta_one (P : PtCatalyst) (T d : ℝ) : P.B1 T d 1 = 0 := by rw [B1_def]; ring

/-- Complete PtO surface coverage ($\theta = 1$) reduces the backward redeposition prefactor $B_2$
to zero. -/
@[simp, grind =]
theorem B2_theta_one (P : PtCatalyst) (T d : ℝ) : P.B2 T d 1 = 0 := by rw [B2_def]; ring

@[simp, grind =]
theorem B4_theta_zero (P : PtCatalyst) (T d : ℝ) : P.B4 T d 0 = P.F / (P.R * T) * P.n := by
  rw [B4_def]; simp

/-- Strict positivity of $B_1(T, d, \theta)$ below full oxide blockage ($\theta < 1$). -/
theorem B1_pos {P : PtCatalyst} (hnu1 : 0 < P.nu1) (hGamma : 0 < P.Gamma) {θ : ℝ}
    (hθ : θ < 1) (T d : ℝ) : 0 < P.B1 T d θ := by
  rw [B1_def]
  have h1 : 0 < 1 - θ := sub_pos.mpr hθ
  positivity

/-- Nonnegativity of $B_1(T, d, \theta)$ for $\theta \le 1$. -/
theorem B1_nonneg {P : PtCatalyst} (hnu1 : 0 ≤ P.nu1) (hGamma : 0 ≤ P.Gamma) {θ : ℝ}
    (hθ : θ ≤ 1) (T d : ℝ) : 0 ≤ P.B1 T d θ := by
  rw [B1_def]
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ
  positivity

/-- Strict positivity of $B_2(T, d, \theta)$ below full oxide blockage ($\theta < 1$). -/
theorem B2_pos {P : PtCatalyst} (hnu2 : 0 < P.nu2) (hGamma : 0 < P.Gamma) (hcref : 0 < P.cref)
    {θ : ℝ} (hθ : θ < 1) (T d : ℝ) : 0 < P.B2 T d θ := by
  rw [B2_def]
  have h1 : 0 < 1 - θ := sub_pos.mpr hθ
  positivity

/-- Nonnegativity of $B_2(T, d, \theta)$ for $\theta \le 1$. -/
theorem B2_nonneg {P : PtCatalyst} (hnu2 : 0 ≤ P.nu2) (hGamma : 0 ≤ P.Gamma) (hcref : 0 ≤ P.cref)
    {θ : ℝ} (hθ : θ ≤ 1) (T d : ℝ) : 0 ≤ P.B2 T d θ := by
  rw [B2_def]
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ
  positivity

/-- Strict positivity of $B_4(T, d, \theta)$ whenever $4 \Omega \Gamma n_2 \theta < n d$. -/
theorem B4_pos {P : PtCatalyst} (hP : P.IsPhysical) {T d θ : ℝ} (hT : 0 < T) (hd : 0 < d)
    (hθd : 4 * P.Omega * P.Gamma * P.n2 * θ < P.n * d) : 0 < P.B4 T d θ := by
  rw [B4_def]
  have hF : 0 < P.F := hP.F_pos
  have hR : 0 < P.R := hP.R_pos
  have hsub : 0 < P.n - 4 * P.Omega * P.Gamma * P.n2 * θ / d :=
    sub_pos.mpr ((div_lt_iff₀ hd).mpr hθd)
  positivity

/-- Strict positivity of $B_4(T, d, 0) = \frac{F}{R T} n$ for any physical catalyst and $T > 0$. -/
theorem B4_theta_zero_pos {P : PtCatalyst} (hP : P.IsPhysical) {T : ℝ} (hT : 0 < T) (d : ℝ) :
    0 < P.B4 T d 0 := by
  rw [B4_theta_zero]
  have hF : 0 < P.F := hP.F_pos
  have hR : 0 < P.R := hP.R_pos
  have hn : 0 < P.n := hP.n_pos
  positivity

/-- Forward platinum dissolution rate $B_1(T, d, \theta) e^{(1 - \beta_1) B_4(T, d, \theta) V}$
($\mathrm{mol/(cm^2 \cdot s)}$). -/
noncomputable def rDissolForward (P : PtCatalyst) (T d θ V : ℝ) : ℝ :=
  P.B1 T d θ * Real.exp ((1 - P.beta1) * P.B4 T d θ * V)

theorem rDissolForward_def (P : PtCatalyst) (T d θ V : ℝ) :
    P.rDissolForward T d θ V = P.B1 T d θ * Real.exp ((1 - P.beta1) * P.B4 T d θ * V) := rfl

/-- Backward platinum redeposition rate $c B_2(T, d, \theta) e^{-\beta_1 B_4(T, d, \theta) V}$
($\mathrm{mol/(cm^2 \cdot s)}$). -/
noncomputable def rDissolBackward (P : PtCatalyst) (T c d θ V : ℝ) : ℝ :=
  c * P.B2 T d θ * Real.exp (-P.beta1 * P.B4 T d θ * V)

theorem rDissolBackward_def (P : PtCatalyst) (T c d θ V : ℝ) :
    P.rDissolBackward T c d θ V = c * P.B2 T d θ * Real.exp (-P.beta1 * P.B4 T d θ * V) := rfl

/-- Net modified Butler–Volmer platinum dissolution rate $r_{\mathrm{dissol}}(T, c, d, \theta, V)$
($\mathrm{mol/(cm^2 \cdot s)}$). -/
noncomputable def rDissol (P : PtCatalyst) (T c d θ V : ℝ) : ℝ :=
  P.B1 T d θ * Real.exp ((1 - P.beta1) * P.B4 T d θ * V) -
    c * P.B2 T d θ * Real.exp (-P.beta1 * P.B4 T d θ * V)

theorem rDissol_def (P : PtCatalyst) (T c d θ V : ℝ) :
    P.rDissol T c d θ V =
      P.B1 T d θ * Real.exp ((1 - P.beta1) * P.B4 T d θ * V) -
        c * P.B2 T d θ * Real.exp (-P.beta1 * P.B4 T d θ * V) := rfl

/-- Explicit difference formula for `rDissol` in terms of `B1`, `B2`, and `B4`. -/
theorem rDissol_eq_sub (P : PtCatalyst) (T c d θ V : ℝ) :
    P.rDissol T c d θ V =
      P.B1 T d θ * Real.exp ((1 - P.beta1) * P.B4 T d θ * V) -
        c * P.B2 T d θ * Real.exp (-P.beta1 * P.B4 T d θ * V) := rfl

/-- Decomposition of net Pt dissolution into forward dissolution minus backward redeposition. -/
theorem rDissol_eq_forward_sub_backward (P : PtCatalyst) (T c d θ V : ℝ) :
    P.rDissol T c d θ V = P.rDissolForward T d θ V - P.rDissolBackward T c d θ V := rfl

@[simp, grind =]
theorem rDissolBackward_conc_zero (P : PtCatalyst) (T d θ V : ℝ) :
    P.rDissolBackward T 0 d θ V = 0 := by rw [rDissolBackward_def]; ring

@[simp, grind =]
theorem rDissol_conc_zero (P : PtCatalyst) (T d θ V : ℝ) :
    P.rDissol T 0 d θ V = P.rDissolForward T d θ V := by
  rw [rDissol_eq_forward_sub_backward, rDissolBackward_conc_zero, sub_zero]

@[simp, grind =]
theorem rDissolForward_theta_one (P : PtCatalyst) (T d V : ℝ) :
    P.rDissolForward T d 1 V = 0 := by rw [rDissolForward_def, B1_theta_one, zero_mul]

@[simp, grind =]
theorem rDissolBackward_theta_one (P : PtCatalyst) (T c d V : ℝ) :
    P.rDissolBackward T c d 1 V = 0 := by rw [rDissolBackward_def, B2_theta_one]; ring

/-- Complete PtO surface coverage ($\theta = 1$) passivates the nanoparticle against dissolution
and redeposition ($r_{\mathrm{dissol}} = 0$). -/
@[simp, grind =]
theorem rDissol_theta_one (P : PtCatalyst) (T c d V : ℝ) :
    P.rDissol T c d 1 V = 0 := by
  rw [rDissol_eq_forward_sub_backward, rDissolForward_theta_one, rDissolBackward_theta_one,
    sub_self]

/-- Forward platinum oxidation rate $r_{\mathrm{oxide}}^{\mathrm{fwd}}(T, \theta, V)$
($\mathrm{mol/(cm^2 \cdot s)}$). -/
noncomputable def rOxideForward (P : PtCatalyst) (T θ V : ℝ) : ℝ :=
  P.Gamma * Real.exp (-(1 / (P.R * T)) * (P.H2fit + P.lam * θ)) *
    (P.nu1Star * (1 - θ / 2) *
      Real.exp (-(P.n2 * P.F * (1 - P.beta2) / (P.R * T)) *
          (P.Ufit + P.omega * θ / (P.n2 * P.F)) +
        (1 - P.beta2) * (P.n2 * P.F / (P.R * T)) * V))

theorem rOxideForward_def (P : PtCatalyst) (T θ V : ℝ) :
    P.rOxideForward T θ V =
      P.Gamma * Real.exp (-(1 / (P.R * T)) * (P.H2fit + P.lam * θ)) *
        (P.nu1Star * (1 - θ / 2) *
          Real.exp (-(P.n2 * P.F * (1 - P.beta2) / (P.R * T)) *
              (P.Ufit + P.omega * θ / (P.n2 * P.F)) +
            (1 - P.beta2) * (P.n2 * P.F / (P.R * T)) * V)) := rfl

/-- Backward platinum oxide reduction rate $r_{\mathrm{oxide}}^{\mathrm{bwd}}(T, \theta, V)$
($\mathrm{mol/(cm^2 \cdot s)}$). -/
noncomputable def rOxideBackward (P : PtCatalyst) (T θ V : ℝ) : ℝ :=
  P.Gamma * Real.exp (-(1 / (P.R * T)) * (P.H2fit + P.lam * θ)) *
    (P.nu2Star * (10 : ℝ) ^ (-2 * P.pH) *
      Real.exp ((P.n2 * P.F * P.beta2 / (P.R * T)) *
          (P.Ufit + P.omega * θ / (P.n2 * P.F)) -
        P.beta2 * (P.n2 * P.F / (P.R * T)) * V))

theorem rOxideBackward_def (P : PtCatalyst) (T θ V : ℝ) :
    P.rOxideBackward T θ V =
      P.Gamma * Real.exp (-(1 / (P.R * T)) * (P.H2fit + P.lam * θ)) *
        (P.nu2Star * (10 : ℝ) ^ (-2 * P.pH) *
          Real.exp ((P.n2 * P.F * P.beta2 / (P.R * T)) *
              (P.Ufit + P.omega * θ / (P.n2 * P.F)) -
            P.beta2 * (P.n2 * P.F / (P.R * T)) * V)) := rfl

/-- Net modified Butler–Volmer platinum oxide formation rate $r_{\mathrm{oxide}}(T, \theta, V)$
($\mathrm{mol/(cm^2 \cdot s)}$). -/
noncomputable def rOxide (P : PtCatalyst) (T θ V : ℝ) : ℝ :=
  P.Gamma * Real.exp (-(1 / (P.R * T)) * (P.H2fit + P.lam * θ)) *
    (P.nu1Star * (1 - θ / 2) *
        Real.exp (-(P.n2 * P.F * (1 - P.beta2) / (P.R * T)) *
            (P.Ufit + P.omega * θ / (P.n2 * P.F)) +
          (1 - P.beta2) * (P.n2 * P.F / (P.R * T)) * V) -
      P.nu2Star * (10 : ℝ) ^ (-2 * P.pH) *
        Real.exp ((P.n2 * P.F * P.beta2 / (P.R * T)) *
            (P.Ufit + P.omega * θ / (P.n2 * P.F)) -
          P.beta2 * (P.n2 * P.F / (P.R * T)) * V))

theorem rOxide_def (P : PtCatalyst) (T θ V : ℝ) :
    P.rOxide T θ V =
      P.Gamma * Real.exp (-(1 / (P.R * T)) * (P.H2fit + P.lam * θ)) *
        (P.nu1Star * (1 - θ / 2) *
            Real.exp (-(P.n2 * P.F * (1 - P.beta2) / (P.R * T)) *
                (P.Ufit + P.omega * θ / (P.n2 * P.F)) +
              (1 - P.beta2) * (P.n2 * P.F / (P.R * T)) * V) -
          P.nu2Star * (10 : ℝ) ^ (-2 * P.pH) *
            Real.exp ((P.n2 * P.F * P.beta2 / (P.R * T)) *
                (P.Ufit + P.omega * θ / (P.n2 * P.F)) -
              P.beta2 * (P.n2 * P.F / (P.R * T)) * V)) := rfl

/-- Decomposition of net PtO formation rate into forward oxidation minus backward reduction. -/
theorem rOxide_eq_forward_sub_backward (P : PtCatalyst) (T θ V : ℝ) :
    P.rOxide T θ V = P.rOxideForward T θ V - P.rOxideBackward T θ V := by
  rw [rOxide_def, rOxideForward_def, rOxideBackward_def]; ring

/-- Strict positivity of the forward Pt dissolution rate below full oxide coverage ($\theta < 1$).
-/
theorem rDissolForward_pos {P : PtCatalyst} (hP : P.IsPhysical) {θ : ℝ} (hθ : θ < 1)
    (T d V : ℝ) : 0 < P.rDissolForward T d θ V :=
  mul_pos (P.B1_pos hP.nu1_pos hP.Gamma_pos hθ T d) (Real.exp_pos _)

/-- Nonnegativity of the forward Pt dissolution rate for $\theta \le 1$. -/
theorem rDissolForward_nonneg {P : PtCatalyst} (hP : P.IsPhysical) {θ : ℝ} (hθ : θ ≤ 1)
    (T d V : ℝ) : 0 ≤ P.rDissolForward T d θ V :=
  mul_nonneg (P.B1_nonneg hP.nu1_pos.le hP.Gamma_pos.le hθ T d) (Real.exp_pos _).le

/-- Strict positivity of the forward Pt oxidation rate for $\theta < 2$. -/
theorem rOxideForward_pos {P : PtCatalyst} (hP : P.IsPhysical) {θ : ℝ} (hθ : θ < 2)
    (T V : ℝ) : 0 < P.rOxideForward T θ V := by
  rw [rOxideForward_def]
  have hG := hP.Gamma_pos
  have hnu := hP.nu1Star_pos
  have h1θ : 0 < 1 - θ / 2 := by linarith
  positivity

/-- Strict positivity of the backward PtO reduction rate at all temperatures, coverages, and
voltages. -/
theorem rOxideBackward_pos {P : PtCatalyst} (hP : P.IsPhysical) (T θ V : ℝ) :
    0 < P.rOxideBackward T θ V := by
  rw [rOxideBackward_def]
  have hG := hP.Gamma_pos
  have hnu := hP.nu2Star_pos
  have hpow : 0 < (10 : ℝ) ^ (-2 * P.pH) := Real.rpow_pos_of_pos (by norm_num) _
  positivity

/-! ### 4. Analytical Properties of the Reaction Kinetics -/

/-- Nernst/Gibbs–Thomson equilibrium $\mathrm{Pt}^{2+}$ concentration
$c_{\mathrm{eq}}(T, d, \theta, V) = \frac{B_1(T, d, \theta)}{B_2(T, d, \theta)}
e^{B_4(T, d, \theta) V}$ at which dissolution and redeposition balance. -/
noncomputable def dissolEquilConc (P : PtCatalyst) (T d θ V : ℝ) : ℝ :=
  (P.B1 T d θ / P.B2 T d θ) * Real.exp (P.B4 T d θ * V)

theorem dissolEquilConc_def (P : PtCatalyst) (T d θ V : ℝ) :
    P.dissolEquilConc T d θ V = (P.B1 T d θ / P.B2 T d θ) * Real.exp (P.B4 T d θ * V) := rfl

/-- Strict positivity of the equilibrium $\mathrm{Pt}^{2+}$ concentration for $\theta < 1$. -/
theorem dissolEquilConc_pos {P : PtCatalyst} (hP : P.IsPhysical) {θ : ℝ} (hθ : θ < 1)
    (T d V : ℝ) : 0 < P.dissolEquilConc T d θ V := by
  rw [dissolEquilConc_def]
  have hB1 : 0 < P.B1 T d θ := P.B1_pos hP.nu1_pos hP.Gamma_pos hθ T d
  have hB2 : 0 < P.B2 T d θ := P.B2_pos hP.nu2_pos hP.Gamma_pos hP.cref_pos hθ T d
  positivity

/-- Exact affine factorization $r_{\mathrm{dissol}}(T, c, d, \theta, V) =
(c_{\mathrm{eq}}(T, d, \theta, V) - c) B_2(T, d, \theta) e^{-\beta_1 B_4(T, d, \theta) V}$
for $\theta < 1$. -/
theorem rDissol_eq_dissolEquilConc_sub_mul {P : PtCatalyst} (hP : P.IsPhysical) {θ : ℝ}
    (hθ : θ < 1) (T c d V : ℝ) :
    P.rDissol T c d θ V =
      (P.dissolEquilConc T d θ V - c) *
        (P.B2 T d θ * Real.exp (-P.beta1 * P.B4 T d θ * V)) := by
  rw [rDissol_def, dissolEquilConc_def]
  have hB2 : P.B2 T d θ ≠ 0 := (P.B2_pos hP.nu2_pos hP.Gamma_pos hP.cref_pos hθ T d).ne'
  have hexp :
      Real.exp (P.B4 T d θ * V) * Real.exp (-P.beta1 * P.B4 T d θ * V) =
        Real.exp ((1 - P.beta1) * P.B4 T d θ * V) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    P.B1 T d θ * Real.exp ((1 - P.beta1) * P.B4 T d θ * V) -
        c * P.B2 T d θ * Real.exp (-P.beta1 * P.B4 T d θ * V)
      = (P.B1 T d θ / P.B2 T d θ * P.B2 T d θ) *
          (Real.exp (P.B4 T d θ * V) * Real.exp (-P.beta1 * P.B4 T d θ * V)) -
        c * P.B2 T d θ * Real.exp (-P.beta1 * P.B4 T d θ * V) := by
          rw [div_mul_cancel₀ _ hB2, hexp]
    _ = (P.B1 T d θ / P.B2 T d θ * Real.exp (P.B4 T d θ * V) - c) *
          (P.B2 T d θ * Real.exp (-P.beta1 * P.B4 T d θ * V)) := by ring

/-- At $c = c_{\mathrm{eq}}(T, d, \theta, V)$ and $\theta < 1$, net Pt dissolution vanishes. -/
theorem rDissol_dissolEquilConc {P : PtCatalyst} (hP : P.IsPhysical) {θ : ℝ} (hθ : θ < 1)
    (T d V : ℝ) : P.rDissol T (P.dissolEquilConc T d θ V) d θ V = 0 := by
  rw [P.rDissol_eq_dissolEquilConc_sub_mul hP hθ, sub_self, zero_mul]

/-- For $\theta < 1$, the net dissolution rate $c \mapsto r_{\mathrm{dissol}}(T, c, d, \theta, V)$
is strictly decreasing in the $\mathrm{Pt}^{2+}$ concentration $c$. -/
theorem rDissol_strictAnti_conc {P : PtCatalyst} (hP : P.IsPhysical) {θ : ℝ} (hθ : θ < 1)
    (T d V : ℝ) : StrictAnti (fun c ↦ P.rDissol T c d θ V) := by
  intro c₁ c₂ hc
  dsimp only
  rw [P.rDissol_eq_dissolEquilConc_sub_mul hP hθ T c₁ d V,
    P.rDissol_eq_dissolEquilConc_sub_mul hP hθ T c₂ d V]
  have hk : 0 < P.B2 T d θ * Real.exp (-P.beta1 * P.B4 T d θ * V) :=
    mul_pos (P.B2_pos hP.nu2_pos hP.Gamma_pos hP.cref_pos hθ T d) (Real.exp_pos _)
  exact mul_lt_mul_of_pos_right (by linarith) hk

/-- For $\theta < 1$, net Pt dissolution vanishes if and only if $c$ equals the equilibrium
concentration `P.dissolEquilConc T d θ V`. -/
theorem rDissol_eq_zero_iff {P : PtCatalyst} (hP : P.IsPhysical) {θ : ℝ} (hθ : θ < 1)
    {T c d V : ℝ} :
    P.rDissol T c d θ V = 0 ↔ c = P.dissolEquilConc T d θ V := by
  rw [← P.rDissol_dissolEquilConc hP hθ T d V]
  exact (P.rDissol_strictAnti_conc hP hθ T d V).injective.eq_iff

/-- For $\theta < 1$, forward dissolution dominates ($r_{\mathrm{dissol}} > 0$) if and only if
$c < c_{\mathrm{eq}}(T, d, \theta, V)$. -/
theorem rDissol_pos_iff {P : PtCatalyst} (hP : P.IsPhysical) {θ : ℝ} (hθ : θ < 1)
    {T c d V : ℝ} :
    0 < P.rDissol T c d θ V ↔ c < P.dissolEquilConc T d θ V := by
  rw [← P.rDissol_dissolEquilConc hP hθ T d V]
  exact (P.rDissol_strictAnti_conc hP hθ T d V).lt_iff_gt

/-- For $\theta < 1$, backward redeposition dominates ($r_{\mathrm{dissol}} < 0$) if and only if
$c > c_{\mathrm{eq}}(T, d, \theta, V)$. -/
theorem rDissol_neg_iff {P : PtCatalyst} (hP : P.IsPhysical) {θ : ℝ} (hθ : θ < 1)
    {T c d V : ℝ} :
    P.rDissol T c d θ V < 0 ↔ P.dissolEquilConc T d θ V < c := by
  rw [← P.rDissol_dissolEquilConc hP hθ T d V]
  exact (P.rDissol_strictAnti_conc hP hθ T d V).lt_iff_gt

/-- Strict monotonicity of the forward dissolution rate $V \mapsto
r_{\mathrm{dissol}}^{\mathrm{fwd}}(T, d, \theta, V)$ when $\theta < 1$ and $B_4(T, d, \theta) >
0$. -/
theorem rDissolForward_strictMono_voltage {P : PtCatalyst} (hP : P.IsPhysical) {T d θ : ℝ}
    (hθ : θ < 1) (hB4 : 0 < P.B4 T d θ) :
    StrictMono (fun V ↦ P.rDissolForward T d θ V) := by
  intro V₁ V₂ hV
  dsimp only
  rw [rDissolForward_def, rDissolForward_def]
  have hB1 : 0 < P.B1 T d θ := P.B1_pos hP.nu1_pos hP.Gamma_pos hθ T d
  have hslope : 0 < (1 - P.beta1) * P.B4 T d θ := mul_pos hP.one_sub_beta1_pos hB4
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hV hslope)) hB1

/-- Strict monotonicity of the net dissolution rate $V \mapsto
r_{\mathrm{dissol}}(T, c, d, \theta, V)$ in applied voltage when $\theta < 1$, $c \ge 0$, and
$B_4(T, d, \theta) > 0$. -/
theorem rDissol_strictMono_voltage {P : PtCatalyst} (hP : P.IsPhysical) {T c d θ : ℝ}
    (hθ : θ < 1) (hc : 0 ≤ c) (hB4 : 0 < P.B4 T d θ) :
    StrictMono (fun V ↦ P.rDissol T c d θ V) := by
  intro V₁ V₂ hV
  dsimp only
  rw [rDissol_eq_forward_sub_backward, rDissol_eq_forward_sub_backward]
  have hfwd : P.rDissolForward T d θ V₁ < P.rDissolForward T d θ V₂ :=
    P.rDissolForward_strictMono_voltage hP hθ hB4 hV
  have hbwd : P.rDissolBackward T c d θ V₂ ≤ P.rDissolBackward T c d θ V₁ := by
    rw [rDissolBackward_def, rDissolBackward_def]
    have hcoeff : 0 ≤ c * P.B2 T d θ :=
      mul_nonneg hc (P.B2_nonneg hP.nu2_pos.le hP.Gamma_pos.le hP.cref_pos.le hθ.le T d)
    have hexp : -P.beta1 * P.B4 T d θ * V₂ ≤ -P.beta1 * P.B4 T d θ * V₁ := by
      have hpos : 0 < P.beta1 * P.B4 T d θ := mul_pos hP.beta1_pos hB4
      nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hcoeff
  linarith

/-- Strict voltage monotonicity of `rDissol` whenever $T > 0$, $d > 0$, $\theta < 1$, $c \ge 0$,
and $4 \Omega \Gamma n_2 \theta < n d$. -/
theorem rDissol_strictMono_voltage_of_lt {P : PtCatalyst} (hP : P.IsPhysical) {T c d θ : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hθ : θ < 1) (hc : 0 ≤ c)
    (hθd : 4 * P.Omega * P.Gamma * P.n2 * θ < P.n * d) :
    StrictMono (fun V ↦ P.rDissol T c d θ V) :=
  P.rDissol_strictMono_voltage hP hθ hc (P.B4_pos hP hT hd hθd)

/-- Strict voltage monotonicity of `rDissol` at clean surface coverage $\theta = 0$ for any $T > 0$
and $c \ge 0$. -/
theorem rDissol_strictMono_voltage_theta_zero {P : PtCatalyst} (hP : P.IsPhysical) {T c : ℝ}
    (hT : 0 < T) (hc : 0 ≤ c) (d : ℝ) :
    StrictMono (fun V ↦ P.rDissol T c d 0 V) :=
  P.rDissol_strictMono_voltage hP zero_lt_one hc (P.B4_theta_zero_pos hP hT d)

/-- Nernst/Frumkin equilibrium voltage $V_{\mathrm{eq,oxide}}(T, \theta)$ at which forward Pt
oxidation and backward PtO reduction balance. -/
noncomputable def oxideEquilVoltage (P : PtCatalyst) (T θ : ℝ) : ℝ :=
  P.Ufit + P.omega * θ / (P.n2 * P.F) +
    (P.R * T / (P.n2 * P.F)) *
      Real.log (P.nu2Star * (10 : ℝ) ^ (-2 * P.pH) / (P.nu1Star * (1 - θ / 2)))

theorem oxideEquilVoltage_def (P : PtCatalyst) (T θ : ℝ) :
    P.oxideEquilVoltage T θ =
      P.Ufit + P.omega * θ / (P.n2 * P.F) +
        (P.R * T / (P.n2 * P.F)) *
          Real.log (P.nu2Star * (10 : ℝ) ^ (-2 * P.pH) / (P.nu1Star * (1 - θ / 2))) := rfl

/-- For any $T > 0$ and $\theta < 2$ (including full monolayer coverage $\theta = 1$), the net Pt
oxide formation rate $V \mapsto r_{\mathrm{oxide}}(T, \theta, V)$ is strictly increasing in $V$. -/
theorem rOxide_strictMono_voltage {P : PtCatalyst} (hP : P.IsPhysical) {T θ : ℝ}
    (hT : 0 < T) (hθ : θ < 2) :
    StrictMono (fun V ↦ P.rOxide T θ V) := by
  intro V₁ V₂ hV
  dsimp only
  rw [rOxide_def, rOxide_def]
  have hpre : 0 < P.Gamma * Real.exp (-(1 / (P.R * T)) * (P.H2fit + P.lam * θ)) :=
    mul_pos hP.Gamma_pos (Real.exp_pos _)
  have hc1 : 0 < P.nu1Star * (1 - θ / 2) := mul_pos hP.nu1Star_pos (by linarith)
  have hc2 : 0 < P.nu2Star * (10 : ℝ) ^ (-2 * P.pH) :=
    mul_pos hP.nu2Star_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hk : 0 < P.n2 * P.F / (P.R * T) :=
    div_pos (mul_pos hP.n2_pos hP.F_pos) (mul_pos hP.R_pos hT)
  have hf := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by
    have hmul := mul_lt_mul_of_pos_left hV (mul_pos hP.one_sub_beta2_pos hk)
    linarith :
      -(P.n2 * P.F * (1 - P.beta2) / (P.R * T)) * (P.Ufit + P.omega * θ / (P.n2 * P.F)) +
          (1 - P.beta2) * (P.n2 * P.F / (P.R * T)) * V₁ <
        -(P.n2 * P.F * (1 - P.beta2) / (P.R * T)) * (P.Ufit + P.omega * θ / (P.n2 * P.F)) +
          (1 - P.beta2) * (P.n2 * P.F / (P.R * T)) * V₂)) hc1
  have hb := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by
    have hmul := mul_lt_mul_of_pos_left hV (mul_pos hP.beta2_pos hk)
    linarith :
      (P.n2 * P.F * P.beta2 / (P.R * T)) * (P.Ufit + P.omega * θ / (P.n2 * P.F)) -
          P.beta2 * (P.n2 * P.F / (P.R * T)) * V₂ <
        (P.n2 * P.F * P.beta2 / (P.R * T)) * (P.Ufit + P.omega * θ / (P.n2 * P.F)) -
          P.beta2 * (P.n2 * P.F / (P.R * T)) * V₁)) hc2
  exact mul_lt_mul_of_pos_left (by linarith) hpre

/-- At $V = V_{\mathrm{eq,oxide}}(T, \theta)$, the net PtO formation rate vanishes for all $T > 0$
and $\theta < 2$. -/
theorem rOxide_oxideEquilVoltage {P : PtCatalyst} (hP : P.IsPhysical) {T θ : ℝ}
    (hT : 0 < T) (hθ : θ < 2) :
    P.rOxide T θ (P.oxideEquilVoltage T θ) = 0 := by
  rw [rOxide_def, oxideEquilVoltage_def]
  have hc1 : 0 < P.nu1Star * (1 - θ / 2) := mul_pos hP.nu1Star_pos (by linarith)
  have hc2 : 0 < P.nu2Star * (10 : ℝ) ^ (-2 * P.pH) :=
    mul_pos hP.nu2Star_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hratio : 0 < P.nu2Star * (10 : ℝ) ^ (-2 * P.pH) / (P.nu1Star * (1 - θ / 2)) :=
    div_pos hc2 hc1
  set L := Real.log (P.nu2Star * (10 : ℝ) ^ (-2 * P.pH) / (P.nu1Star * (1 - θ / 2)))
  have hR_ne : P.R ≠ 0 := hP.R_pos.ne'
  have hT_ne : T ≠ 0 := hT.ne'
  have hn2_ne : P.n2 ≠ 0 := hP.n2_pos.ne'
  have hF_ne : P.F ≠ 0 := hP.F_pos.ne'
  have hexp1 :
      -(P.n2 * P.F * (1 - P.beta2) / (P.R * T)) * (P.Ufit + P.omega * θ / (P.n2 * P.F)) +
          (1 - P.beta2) * (P.n2 * P.F / (P.R * T)) *
            (P.Ufit + P.omega * θ / (P.n2 * P.F) + P.R * T / (P.n2 * P.F) * L) =
        L - P.beta2 * L := by
    field_simp [hR_ne, hT_ne, hn2_ne, hF_ne]; ring
  have hexp2 :
      (P.n2 * P.F * P.beta2 / (P.R * T)) * (P.Ufit + P.omega * θ / (P.n2 * P.F)) -
          P.beta2 * (P.n2 * P.F / (P.R * T)) *
            (P.Ufit + P.omega * θ / (P.n2 * P.F) + P.R * T / (P.n2 * P.F) * L) =
        -(P.beta2 * L) := by
    field_simp [hR_ne, hT_ne, hn2_ne, hF_ne]; ring
  rw [hexp1, hexp2, sub_eq_add_neg L (P.beta2 * L), Real.exp_add, Real.exp_log hratio,
    ← mul_assoc, mul_div_cancel₀ _ hc1.ne', sub_self, mul_zero]

/-- For $T > 0$ and $\theta < 2$ (including $\theta = 1$), $r_{\mathrm{oxide}}(T, \theta, V) = 0$
if and only if $V$ equals the unique Nernst oxide equilibrium voltage
`P.oxideEquilVoltage T θ`. -/
theorem rOxide_eq_zero_iff {P : PtCatalyst} (hP : P.IsPhysical) {T θ V : ℝ}
    (hT : 0 < T) (hθ : θ < 2) :
    P.rOxide T θ V = 0 ↔ V = P.oxideEquilVoltage T θ := by
  rw [← P.rOxide_oxideEquilVoltage hP hT hθ]
  exact (P.rOxide_strictMono_voltage hP hT hθ).injective.eq_iff

/-- For $T > 0$ and $\theta < 2$, net PtO formation is strictly positive if and only if
$V > V_{\mathrm{eq,oxide}}(T, \theta)$. -/
theorem rOxide_pos_iff {P : PtCatalyst} (hP : P.IsPhysical) {T θ V : ℝ}
    (hT : 0 < T) (hθ : θ < 2) :
    0 < P.rOxide T θ V ↔ P.oxideEquilVoltage T θ < V := by
  rw [← P.rOxide_oxideEquilVoltage hP hT hθ]
  exact (P.rOxide_strictMono_voltage hP hT hθ).lt_iff_lt

/-- For $T > 0$ and $\theta < 2$, net PtO reduction dominates ($r_{\mathrm{oxide}} < 0$) if and
only if $V < V_{\mathrm{eq,oxide}}(T, \theta)$. -/
theorem rOxide_neg_iff {P : PtCatalyst} (hP : P.IsPhysical) {T θ V : ℝ}
    (hT : 0 < T) (hθ : θ < 2) :
    P.rOxide T θ V < 0 ↔ V < P.oxideEquilVoltage T θ := by
  rw [← P.rOxide_oxideEquilVoltage hP hT hθ]
  exact (P.rOxide_strictMono_voltage hP hT hθ).lt_iff_lt

/-! ### 5. Gibbs–Thomson Nanoparticle Size Dependence -/

/-- Gibbs–Thomson size effect on forward dissolution: at clean coverage $\theta = 0$ and $T > 0$,
$d \mapsto r_{\mathrm{dissol}}^{\mathrm{fwd}}(T, d, 0, V)$ is strictly decreasing on $(0, \infty)$,
so smaller Pt nanoparticles dissolve strictly faster. -/
theorem rDissolForward_strictAntiOn_diam {P : PtCatalyst} (hP : P.IsPhysical) {T : ℝ}
    (hT : 0 < T) (V : ℝ) :
    StrictAntiOn (fun d ↦ P.rDissolForward T d 0 V) (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hd
  dsimp only
  rw [Set.mem_Ioi] at hd₁ hd₂
  rw [rDissolForward_def, rDissolForward_def, B4_theta_zero, B4_theta_zero]
  refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
  rw [B1_def, B1_def, gamma0_zero]
  have hpre : 0 < P.nu1 * P.Gamma * (1 - 0) := by
    have h1 := hP.nu1_pos; have h2 := hP.Gamma_pos; positivity
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hpre
  refine mul_lt_mul_of_pos_left ?_ (div_pos one_pos (mul_pos hP.R_pos hT))
  have hnF1 : 0 < P.n * P.F * (1 - P.beta1) :=
    mul_pos (mul_pos hP.n_pos hP.F_pos) hP.one_sub_beta1_pos
  have hnum : 0 < 4 * P.Omega * P.gamma := by
    have hO := hP.Omega_pos; have hg := hP.gamma_pos; positivity
  have hgt_shift :
      4 * P.Omega * P.gamma / (P.n * P.F * d₂) < 4 * P.Omega * P.gamma / (P.n * P.F * d₁) :=
    div_lt_div_of_pos_left hnum (mul_pos (mul_pos hP.n_pos hP.F_pos) hd₁)
      (mul_lt_mul_of_pos_left hd (mul_pos hP.n_pos hP.F_pos))
  have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_left hgt_shift P.Ueq) hnF1
  linarith

/-- Gibbs–Thomson size effect on net dissolution: at clean coverage $\theta = 0$, $T > 0$, and
$c \ge 0$, $d \mapsto r_{\mathrm{dissol}}(T, c, d, 0, V)$ is strictly decreasing on $(0, \infty)$
(both forward dissolution increases and backward redeposition decreases as $d$ shrinks). -/
theorem rDissol_strictAntiOn_diam {P : PtCatalyst} (hP : P.IsPhysical) {T c : ℝ}
    (hT : 0 < T) (hc : 0 ≤ c) (V : ℝ) :
    StrictAntiOn (fun d ↦ P.rDissol T c d 0 V) (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hd
  dsimp only
  rw [rDissol_eq_forward_sub_backward, rDissol_eq_forward_sub_backward]
  have hfwd : P.rDissolForward T d₂ 0 V < P.rDissolForward T d₁ 0 V :=
    P.rDissolForward_strictAntiOn_diam hP hT V hd₁ hd₂ hd
  rw [Set.mem_Ioi] at hd₁ hd₂
  have hbwd : P.rDissolBackward T c d₁ 0 V ≤ P.rDissolBackward T c d₂ 0 V := by
    rw [rDissolBackward_def, rDissolBackward_def, B4_theta_zero, B4_theta_zero]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc) (Real.exp_pos _).le
    rw [B2_def, B2_def, gamma0_zero]
    have hpre : 0 ≤ P.nu2 * P.Gamma / P.cref * (1 - 0) := by
      have h1 := hP.nu2_pos; have h2 := hP.Gamma_pos; have h3 := hP.cref_pos; positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hpre
    refine mul_le_mul_of_nonneg_left ?_ (div_pos one_pos (mul_pos hP.R_pos hT)).le
    have hnFb : 0 ≤ P.n * P.F * P.beta1 :=
      (mul_pos (mul_pos hP.n_pos hP.F_pos) hP.beta1_pos).le
    have hnum : 0 < 4 * P.Omega * P.gamma := by
      have hO := hP.Omega_pos; have hg := hP.gamma_pos; positivity
    have hgt_shift :
        4 * P.Omega * P.gamma / (P.n * P.F * d₂) ≤ 4 * P.Omega * P.gamma / (P.n * P.F * d₁) :=
      (div_lt_div_of_pos_left hnum (mul_pos (mul_pos hP.n_pos hP.F_pos) hd₁)
        (mul_lt_mul_of_pos_left hd (mul_pos hP.n_pos hP.F_pos))).le
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hgt_shift P.Ueq) hnFb
    linarith
  linarith

/-! ### 6. Temperature Dependence and Arrhenius Crossover Regimes -/

/-- Exact Arrhenius temperature-crossover voltage $V_{\mathrm{cross,oxide}}(\theta)$ at which the
effective activation barrier of `rOxideForward` changes sign. -/
noncomputable def oxideTempCrossVoltage (P : PtCatalyst) (θ : ℝ) : ℝ :=
  P.Ufit + (P.H2fit + (P.lam + (1 - P.beta2) * P.omega) * θ) / ((1 - P.beta2) * P.n2 * P.F)

theorem oxideTempCrossVoltage_def (P : PtCatalyst) (θ : ℝ) :
    P.oxideTempCrossVoltage θ =
      P.Ufit + (P.H2fit + (P.lam + (1 - P.beta2) * P.omega) * θ) /
        ((1 - P.beta2) * P.n2 * P.F) := rfl

private lemma mul_exp_mul_mul_exp (a x b y : ℝ) :
    a * Real.exp x * (b * Real.exp y) = (a * b) * Real.exp (x + y) := by
  rw [Real.exp_add]; ring

private lemma rOxideForward_eq_exp_inv_RT {P : PtCatalyst} (hP : P.IsPhysical) (T θ V : ℝ) :
    P.rOxideForward T θ V =
      P.Gamma * P.nu1Star * (1 - θ / 2) *
        Real.exp (((1 - P.beta2) * P.n2 * P.F * (V - P.oxideTempCrossVoltage θ)) / (P.R * T)) := by
  rw [rOxideForward_def, oxideTempCrossVoltage_def, mul_exp_mul_mul_exp, ← mul_assoc]
  have hb2 : 1 - P.beta2 ≠ 0 := hP.one_sub_beta2_pos.ne'
  have hn2 : P.n2 ≠ 0 := hP.n2_pos.ne'
  have hF : P.F ≠ 0 := hP.F_pos.ne'
  by_cases hRT : P.R * T = 0
  · simp [hRT]
  · congr 2; field_simp [hRT, hb2, hn2, hF]; ring

/-- Below the crossover voltage $V_{\mathrm{cross,oxide}}(\theta)$, the forward Pt oxidation rate
$T \mapsto r_{\mathrm{oxide}}^{\mathrm{fwd}}(T, \theta, V)$ strictly increases with temperature on
$(0, \infty)$. -/
theorem rOxideForward_strictMonoOn_temp_of_lt {P : PtCatalyst} (hP : P.IsPhysical) {θ V : ℝ}
    (hθ : θ < 2) (hV : V < P.oxideTempCrossVoltage θ) :
    StrictMonoOn (fun T ↦ P.rOxideForward T θ V) (Set.Ioi 0) := by
  intro T₁ hT₁ T₂ hT₂ hT
  dsimp only
  rw [Set.mem_Ioi] at hT₁ hT₂
  rw [P.rOxideForward_eq_exp_inv_RT hP T₁ θ V, P.rOxideForward_eq_exp_inv_RT hP T₂ θ V]
  have hpre : 0 < P.Gamma * P.nu1Star * (1 - θ / 2) :=
    mul_pos (mul_pos hP.Gamma_pos hP.nu1Star_pos) (by linarith)
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hpre
  have hA_neg : (1 - P.beta2) * P.n2 * P.F * (V - P.oxideTempCrossVoltage θ) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (mul_pos hP.one_sub_beta2_pos hP.n2_pos) hP.F_pos)
      (sub_neg.mpr hV)
  have hinv : (P.R * T₂)⁻¹ < (P.R * T₁)⁻¹ :=
    inv_strictAnti₀ (mul_pos hP.R_pos hT₁) (mul_lt_mul_of_pos_left hT hP.R_pos)
  simpa only [div_eq_mul_inv] using mul_lt_mul_of_neg_left hinv hA_neg

/-- Above the crossover voltage $V_{\mathrm{cross,oxide}}(\theta)$, the forward Pt oxidation rate
$T \mapsto r_{\mathrm{oxide}}^{\mathrm{fwd}}(T, \theta, V)$ strictly decreases with temperature on
$(0, \infty)$. -/
theorem rOxideForward_strictAntiOn_temp_of_gt {P : PtCatalyst} (hP : P.IsPhysical) {θ V : ℝ}
    (hθ : θ < 2) (hV : P.oxideTempCrossVoltage θ < V) :
    StrictAntiOn (fun T ↦ P.rOxideForward T θ V) (Set.Ioi 0) := by
  intro T₁ hT₁ T₂ hT₂ hT
  dsimp only
  rw [Set.mem_Ioi] at hT₁ hT₂
  rw [P.rOxideForward_eq_exp_inv_RT hP T₁ θ V, P.rOxideForward_eq_exp_inv_RT hP T₂ θ V]
  have hpre : 0 < P.Gamma * P.nu1Star * (1 - θ / 2) :=
    mul_pos (mul_pos hP.Gamma_pos hP.nu1Star_pos) (by linarith)
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hpre
  have hA_pos : 0 < (1 - P.beta2) * P.n2 * P.F * (V - P.oxideTempCrossVoltage θ) :=
    mul_pos (mul_pos (mul_pos hP.one_sub_beta2_pos hP.n2_pos) hP.F_pos) (sub_pos.mpr hV)
  have hinv : (P.R * T₂)⁻¹ < (P.R * T₁)⁻¹ :=
    inv_strictAnti₀ (mul_pos hP.R_pos hT₁) (mul_lt_mul_of_pos_left hT hP.R_pos)
  simpa only [div_eq_mul_inv] using mul_lt_mul_of_pos_left hinv hA_pos

/-- Exactly at $V = V_{\mathrm{cross,oxide}}(\theta)$, the forward Pt oxidation rate is independent
of temperature and equals $\Gamma \nu_1^\star (1 - \theta / 2)$. -/
theorem rOxideForward_at_oxideTempCrossVoltage {P : PtCatalyst} (hP : P.IsPhysical)
    (T θ : ℝ) :
    P.rOxideForward T θ (P.oxideTempCrossVoltage θ) =
      P.Gamma * P.nu1Star * (1 - θ / 2) := by
  rw [P.rOxideForward_eq_exp_inv_RT hP T θ (P.oxideTempCrossVoltage θ)]; simp

end PtCatalyst

/-- For `tableOneCatalyst` at $\theta = 0$, the oxidation temperature-crossover voltage lies
strictly inside $(0.924, 0.925)$ ($\approx 0.9244\,\mathrm{V}$), within the high-potential
operating interval $[0.9, 1.2]\,\mathrm{V}$. -/
theorem tableOneCatalyst_oxideTempCrossVoltage_zero_bounds :
    0.924 < tableOneCatalyst.oxideTempCrossVoltage 0 ∧
      tableOneCatalyst.oxideTempCrossVoltage 0 < 0.925 := by
  rw [PtCatalyst.oxideTempCrossVoltage_def]
  simp only [tableOneCatalyst_Ufit, tableOneCatalyst_H2fit, tableOneCatalyst_lam,
    tableOneCatalyst_beta2, tableOneCatalyst_omega, tableOneCatalyst_n2, tableOneCatalyst_F]
  norm_num

private lemma strictAntiOn_mul_exp_sub_mul_exp {s : Set ℝ} (hs : Convex ℝ s)
    (C₁ E₁ C₂ E₂ : ℝ)
    (hneg : ∀ u ∈ interior s, C₁ * E₁ * Real.exp ((E₁ - E₂) * u) - C₂ * E₂ < 0) :
    StrictAntiOn (fun u ↦ C₁ * Real.exp (E₁ * u) - C₂ * Real.exp (E₂ * u)) s := by
  have hcont : ContinuousOn (fun u ↦ C₁ * Real.exp (E₁ * u) - C₂ * Real.exp (E₂ * u)) s :=
    (by fun_prop : Continuous fun u ↦ C₁ * Real.exp (E₁ * u) - C₂ * Real.exp (E₂ * u)).continuousOn
  refine strictAntiOn_of_hasDerivWithinAt_neg hs hcont
    (f' := fun u ↦ C₁ * (Real.exp (E₁ * u) * (E₁ * 1)) -
      C₂ * (Real.exp (E₂ * u) * (E₂ * 1))) ?_ ?_
  · intro u _
    exact (((hasDerivAt_id' u).const_mul E₁).exp.const_mul C₁ |>.sub
      (((hasDerivAt_id' u).const_mul E₂).exp.const_mul C₂)).hasDerivWithinAt
  · intro u hu
    have hexp : Real.exp (E₂ * u) * Real.exp ((E₁ - E₂) * u) = Real.exp (E₁ * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hfac :
        C₁ * (Real.exp (E₁ * u) * (E₁ * 1)) - C₂ * (Real.exp (E₂ * u) * (E₂ * 1)) =
          Real.exp (E₂ * u) * (C₁ * E₁ * Real.exp ((E₁ - E₂) * u) - C₂ * E₂) := by
      rw [← hexp]; ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hneg u hu)

private lemma tableOneCatalyst_rOxide_zero_eq (T V : ℝ) (hT : T ≠ 0) :
    tableOneCatalyst.rOxide T 0 V =
      (2.2e-9 : ℝ) *
        ((1e4 : ℝ) * Real.exp ((-1.2e4 + 96485.3329 * (V - 0.8)) * (1 / (8.31445985 * T))) -
          (2e-2 : ℝ) * Real.exp ((-1.2e4 - 96485.3329 * (V - 0.8)) * (1 / (8.31445985 * T)))) := by
  rw [PtCatalyst.rOxide_eq_forward_sub_backward, PtCatalyst.rOxideForward_def,
    PtCatalyst.rOxideBackward_def]
  simp only [tableOneCatalyst_Gamma, tableOneCatalyst_R, tableOneCatalyst_H2fit,
    tableOneCatalyst_lam, tableOneCatalyst_nu1Star, tableOneCatalyst_n2, tableOneCatalyst_F,
    tableOneCatalyst_beta2, tableOneCatalyst_Ufit, tableOneCatalyst_omega,
    tableOneCatalyst_nu2Star, tableOneCatalyst_pH]
  rw [PtCatalyst.mul_exp_mul_mul_exp, PtCatalyst.mul_exp_mul_mul_exp]
  have hRT : (8.31445985 : ℝ) * T ≠ 0 := mul_ne_zero (by norm_num) hT
  have he1 :
      -(1 / (8.31445985 * T)) * (1.2e4 + 2e4 * 0) +
          (-(2 * 96485.3329 * (1 - 0.5) / (8.31445985 * T)) *
              (0.8 + 5e4 * 0 / (2 * 96485.3329)) +
            (1 - 0.5) * (2 * 96485.3329 / (8.31445985 * T)) * V) =
        (-1.2e4 + 96485.3329 * (V - 0.8)) * (1 / (8.31445985 * T)) := by
    field_simp [hRT]; norm_num; ring
  have he2 :
      -(1 / (8.31445985 * T)) * (1.2e4 + 2e4 * 0) +
          ((2 * 96485.3329 * 0.5 / (8.31445985 * T)) *
              (0.8 + 5e4 * 0 / (2 * 96485.3329)) -
            0.5 * (2 * 96485.3329 / (8.31445985 * T)) * V) =
        (-1.2e4 - 96485.3329 * (V - 0.8)) * (1 / (8.31445985 * T)) := by
    field_simp [hRT]; norm_num; ring
  have hpow : (10 : ℝ) ^ (-2 * (0 : ℝ)) = 1 := by simp
  rw [he1, he2, hpow]
  ring

/-- At $V = 1.2\,\mathrm{V}$ (above the clean-surface crossover voltage
$\approx 0.9244\,\mathrm{V}$), the net Pt oxidation rate on `tableOneCatalyst` at $\theta = 0$ is
strictly smaller at $T = 363.15\,\mathrm{K}$ than at $T = 323.15\,\mathrm{K}$. -/
theorem tableOneCatalyst_rOxide_lt_at_high_voltage :
    tableOneCatalyst.rOxide 363.15 0 1.2 < tableOneCatalyst.rOxide 323.15 0 1.2 := by
  rw [tableOneCatalyst_rOxide_zero_eq 363.15 1.2 (by norm_num),
    tableOneCatalyst_rOxide_zero_eq 323.15 1.2 (by norm_num)]
  set u₁ : ℝ := 1 / (8.31445985 * 323.15)
  set u₂ : ℝ := 1 / (8.31445985 * 363.15)
  have hu : u₂ < u₁ := by dsimp only [u₁, u₂]; norm_num
  have hf :
      (1e4 : ℝ) * Real.exp ((-1.2e4 + 96485.3329 * (1.2 - 0.8)) * u₂) <
        (1e4 : ℝ) * Real.exp ((-1.2e4 + 96485.3329 * (1.2 - 0.8)) * u₁) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hu (by norm_num)))
      (by norm_num)
  have hb :
      (2e-2 : ℝ) * Real.exp ((-1.2e4 - 96485.3329 * (1.2 - 0.8)) * u₁) <
        (2e-2 : ℝ) * Real.exp ((-1.2e4 - 96485.3329 * (1.2 - 0.8)) * u₂) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hu (by norm_num)))
      (by norm_num)
  exact mul_lt_mul_of_pos_left (by linarith) (by norm_num)

/-- At $V = 0.9\,\mathrm{V}$ (below the clean-surface crossover voltage
$\approx 0.9244\,\mathrm{V}$), the net Pt oxidation rate on `tableOneCatalyst` at $\theta = 0$ is
strictly larger at $T = 363.15\,\mathrm{K}$ than at $T = 323.15\,\mathrm{K}$. -/
theorem tableOneCatalyst_rOxide_gt_at_low_voltage :
    tableOneCatalyst.rOxide 323.15 0 0.9 < tableOneCatalyst.rOxide 363.15 0 0.9 := by
  rw [tableOneCatalyst_rOxide_zero_eq 323.15 0.9 (by norm_num),
    tableOneCatalyst_rOxide_zero_eq 363.15 0.9 (by norm_num)]
  set E₁ : ℝ := -1.2e4 + 96485.3329 * (0.9 - 0.8)
  set E₂ : ℝ := -1.2e4 - 96485.3329 * (0.9 - 0.8)
  have hanti : StrictAntiOn (fun u ↦ (1e4 : ℝ) * Real.exp (E₁ * u) -
      (2e-2 : ℝ) * Real.exp (E₂ * u)) (Set.Ioi 0) := by
    refine strictAntiOn_mul_exp_sub_mul_exp (convex_Ioi 0) 1e4 E₁ 2e-2 E₂ ?_
    intro u hu
    rw [isOpen_Ioi.interior_eq, Set.mem_Ioi] at hu
    have hdiff_pos : 0 ≤ (E₁ - E₂) * u := by
      have hE : 0 < E₁ - E₂ := by dsimp only [E₁, E₂]; norm_num
      positivity
    have hexp_ge : 1 ≤ Real.exp ((E₁ - E₂) * u) := Real.one_le_exp hdiff_pos
    have hCE₁_neg : (1e4 : ℝ) * E₁ < -2.35e7 := by dsimp only [E₁]; norm_num
    have hCE₂_le : -(2e-2 : ℝ) * E₂ < 433 := by dsimp only [E₂]; norm_num
    have hmul : (1e4 : ℝ) * E₁ * Real.exp ((E₁ - E₂) * u) ≤ (1e4 : ℝ) * E₁ * 1 :=
      mul_le_mul_of_nonpos_left hexp_ge (by linarith)
    linarith
  have hu₂_pos : (1 / (8.31445985 * 363.15) : ℝ) ∈ Set.Ioi 0 := by rw [Set.mem_Ioi]; norm_num
  have hu₁_pos : (1 / (8.31445985 * 323.15) : ℝ) ∈ Set.Ioi 0 := by rw [Set.mem_Ioi]; norm_num
  have hu_lt : (1 / (8.31445985 * 363.15) : ℝ) < 1 / (8.31445985 * 323.15) := by norm_num
  exact mul_lt_mul_of_pos_left (hanti hu₂_pos hu₁_pos hu_lt) (by norm_num)

/-- Across $c = 3 \times 10^{-10}\,\mathrm{mol/cm^3}$, $\theta = 0$,
$d \in [2 \times 10^{-7}, 4 \times 10^{-7}]\,\mathrm{cm}$, and $V \in [0.9, 1.2]\,\mathrm{V}$,
the net Pt dissolution rate on `tableOneCatalyst` strictly increases with temperature
$T \in [323.15, 363.15]\,\mathrm{K}$. -/
theorem tableOneCatalyst_rDissol_strictMonoOn_temp {d V : ℝ}
    (hd : d ∈ Set.Icc (2e-7 : ℝ) (4e-7 : ℝ)) (hV : V ∈ Set.Icc (0.9 : ℝ) (1.2 : ℝ)) :
    StrictMonoOn (fun T ↦ tableOneCatalyst.rDissol T (3e-10 : ℝ) d 0 V)
      (Set.Icc (323.15 : ℝ) (363.15 : ℝ)) := by
  have hd_pos : 0 < d := by linarith [hd.1]
  set E₁ : ℝ := -4e4 + 96485.3329 * (V - 1.18) + 2 * 9.09 * 2.4e-4 / d
  set E₂ : ℝ := -4e4 - 96485.3329 * (V - 1.18) - 2 * 9.09 * 2.4e-4 / d
  have hshift_lo : (10908 : ℝ) ≤ 2 * 9.09 * 2.4e-4 / d :=
    (le_div_iff₀ hd_pos).mpr (by linarith [hd.2])
  have hshift_hi : 2 * 9.09 * 2.4e-4 / d ≤ (21816 : ℝ) :=
    (div_le_iff₀ hd_pos).mpr (by linarith [hd.1])
  have hE₁_hi : E₁ ≤ -16254 := by dsimp only [E₁]; linarith [hV.2, hshift_hi]
  have hE₂_lo : -63746 ≤ E₂ := by dsimp only [E₂]; linarith [hV.2, hshift_hi]
  have hdiff_lo : -32216 ≤ E₁ - E₂ := by
    have hdiff_eq : E₁ - E₂ = 2 * 96485.3329 * (V - 1.18) + 2 * (2 * 9.09 * 2.4e-4 / d) := by
      dsimp only [E₁, E₂]; ring
    rw [hdiff_eq]; linarith [hV.1, hshift_lo]
  have hexp_neg12 : (4e-7 : ℝ) ≤ Real.exp (-12) := by
    have h23 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by
      linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
    have hpow : (2 / 3 : ℝ) ^ (36 : ℕ) ≤ (Real.exp (-1 / 3)) ^ (36 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h23 36
    have hexp36 : (Real.exp (-1 / 3)) ^ (36 : ℕ) = Real.exp (-12) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hnum : (4e-7 : ℝ) ≤ (2 / 3 : ℝ) ^ (36 : ℕ) := by norm_num
    linarith
  have hanti :
      StrictAntiOn (fun u ↦ (2.2e-5 : ℝ) * Real.exp (E₁ * u) -
        (5.28e-13 : ℝ) * Real.exp (E₂ * u)) (Set.Icc 0 (1 / 2686 : ℝ)) := by
    refine strictAntiOn_mul_exp_sub_mul_exp (convex_Icc 0 (1 / 2686 : ℝ))
      2.2e-5 E₁ 5.28e-13 E₂ ?_
    intro u hu
    rw [interior_Icc, Set.mem_Ioo] at hu
    have hu_pos : 0 < u := hu.1
    have hu_hi : u < 1 / 2686 := hu.2
    have hdu_lo : (-12 : ℝ) ≤ (E₁ - E₂) * u :=
      (by linarith : (-12 : ℝ) ≤ -32216 * u).trans (mul_le_mul_of_nonneg_right hdiff_lo hu_pos.le)
    have hexp_ge : (4e-7 : ℝ) ≤ Real.exp ((E₁ - E₂) * u) :=
      hexp_neg12.trans (Real.exp_le_exp.mpr hdu_lo)
    have hCE₁_neg : (2.2e-5 : ℝ) * E₁ < -0.35 := by linarith
    have hCE₂_hi : -(5.28e-13 : ℝ) * E₂ < 3.4e-8 := by linarith
    have hmul : (2.2e-5 : ℝ) * E₁ * Real.exp ((E₁ - E₂) * u) ≤ (2.2e-5 : ℝ) * E₁ * 4e-7 :=
      mul_le_mul_of_nonpos_left hexp_ge (by linarith)
    linarith
  have heq : ∀ T : ℝ, T ≠ 0 →
      tableOneCatalyst.rDissol T (3e-10 : ℝ) d 0 V =
        (2.2e-5 : ℝ) * Real.exp (E₁ * (1 / (8.31445985 * T))) -
          (5.28e-13 : ℝ) * Real.exp (E₂ * (1 / (8.31445985 * T))) := by
    intro T hT
    rw [PtCatalyst.rDissol_def, PtCatalyst.B1_def, PtCatalyst.B2_def,
      PtCatalyst.B4_theta_zero, PtCatalyst.gamma0_zero]
    simp only [tableOneCatalyst_nu1, tableOneCatalyst_Gamma, tableOneCatalyst_R,
      tableOneCatalyst_H1fit, tableOneCatalyst_n, tableOneCatalyst_F, tableOneCatalyst_beta1,
      tableOneCatalyst_Ueq, tableOneCatalyst_Omega, tableOneCatalyst_gamma,
      tableOneCatalyst_nu2, tableOneCatalyst_cref]
    rw [mul_assoc (1e4 * 2.2e-9 * (1 - 0 : ℝ)), ← Real.exp_add,
      mul_assoc (3e-10 : ℝ), mul_assoc (8e5 * 2.2e-9 / 1 * (1 - 0 : ℝ)), ← Real.exp_add]
    have hRT : (8.31445985 : ℝ) * T ≠ 0 := mul_ne_zero (by norm_num) hT
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have he1 :
        1 / (8.31445985 * T) * (-4e4 - 2 * 96485.3329 * (1 - 0.5) *
            (1.18 - 4 * 9.09 * 2.4e-4 / (2 * 96485.3329 * d))) +
          (1 - 0.5) * (96485.3329 / (8.31445985 * T) * 2) * V =
        E₁ * (1 / (8.31445985 * T)) := by
      dsimp only [E₁]; field_simp [hRT, hd_ne]; norm_num; ring
    have he2 :
        1 / (8.31445985 * T) * (-4e4 + 2 * 96485.3329 * 0.5 *
            (1.18 - 4 * 9.09 * 2.4e-4 / (2 * 96485.3329 * d))) +
          -0.5 * (96485.3329 / (8.31445985 * T) * 2) * V =
        E₂ * (1 / (8.31445985 * T)) := by
      dsimp only [E₂]; field_simp [hRT, hd_ne]; norm_num; ring
    rw [he1, he2]
    ring
  intro T₁ hT₁ T₂ hT₂ hT
  dsimp only
  have hT₁_pos : 0 < T₁ := by linarith [hT₁.1]
  have hT₂_pos : 0 < T₂ := by linarith [hT₂.1]
  rw [heq T₁ hT₁_pos.ne', heq T₂ hT₂_pos.ne']
  have hu₂_mem : (1 / (8.31445985 * T₂) : ℝ) ∈ Set.Icc 0 (1 / 2686 : ℝ) :=
    ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith [hT₂.1])⟩
  have hu₁_mem : (1 / (8.31445985 * T₁) : ℝ) ∈ Set.Icc 0 (1 / 2686 : ℝ) :=
    ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith [hT₁.1])⟩
  have hu_lt : 1 / (8.31445985 * T₂) < 1 / (8.31445985 * T₁) :=
    div_lt_div_of_pos_left one_pos (by positivity) (mul_lt_mul_of_pos_left hT (by norm_num))
  exact hanti hu₂_mem hu₁_mem hu_lt

end Papers.arxiv_2201_09768.PtDegradation
