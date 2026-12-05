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

public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Domain Types and Benchmark Material Properties

Core mechanical material structures, isotropic Lamé conversions, physical admissibility
predicates, discrete time-grid types, and benchmark material instances for Andrew Akerson,
*Optimal Structures for Failure Resistance Under Impact* (`arXiv:2207.09678v1`), formalized
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2207.09678».ElastoplasticMaterial`,
  `Papers.«arxiv-2207.09678».isotropicBulk3D`, `Papers.«arxiv-2207.09678».isotropicShear`,
  `Papers.«arxiv-2207.09678».isotropicPWaveModulus`,
  `Papers.«arxiv-2207.09678».ElastoplasticMaterial.ofIsotropic3D`,
  `Papers.«arxiv-2207.09678».ElastoplasticMaterial.pWaveModulus`,
  `Papers.«arxiv-2207.09678».ElastoplasticMaterial.longitudinalWaveSpeed`,
  `Papers.«arxiv-2207.09678».ElastoplasticMaterial.IsPhysical`.
- `Papers.«arxiv-2207.09678».SolidVoidInterpolation`,
  `Papers.«arxiv-2207.09678».SolidVoidInterpolation.IsAdmissible`,
  `Papers.«arxiv-2207.09678».fig4Interpolation`,
  `Papers.«arxiv-2207.09678».earlySolidVoidInterpolation`,
  `Papers.«arxiv-2207.09678».lateSolidVoidInterpolation`.
- `Papers.«arxiv-2207.09678».TwoMaterialComposite`,
  `Papers.«arxiv-2207.09678».TwoMaterialComposite.IsAdmissible`,
  `Papers.«arxiv-2207.09678».table2Composite`,
  `Papers.«arxiv-2207.09678».table2LateComposite`.
- `Papers.«arxiv-2207.09678».ImpactObjectiveWeights`,
  `Papers.«arxiv-2207.09678».blastObjectiveWeights`,
  `Papers.«arxiv-2207.09678».AdmmPenaltyRule`,
  `Papers.«arxiv-2207.09678».defaultAdmmRule`,
  `Papers.«arxiv-2207.09678».TimeGrid`,
  `Papers.«arxiv-2207.09678».uniformTimeGrid`.
- Tabulated materials: `Papers.«arxiv-2207.09678».table1Material`,
  `Papers.«arxiv-2207.09678».table2ToughMaterial`,
  `Papers.«arxiv-2207.09678».table2StrongMaterial`.

## Source correspondence

- `main.tex` (`arXiv:2207.09678v1`), Sections 2.1 (Eqs. (2)–(8)),
  3.1.2 (Eqs. (22), (30)–(33)), 4.1 (Eqs. (48)–(60), `\label{fig:interpo}`), 4.2, 5.1
  (Eqs. (61)–(64), `\label{tab:solidvoidparams}`), and 5.2 (Eqs. (65)–(66),
  `\label{tab:multiparams}`).
-/

public section

namespace Papers.arxiv_2207_09678

/-! ### 1. Isotropic Elastic Conversions and Elastoplastic Damage Material -/

/-- Three-dimensional isotropic bulk modulus $K = E / (3 (1 - 2\nu))$. -/
noncomputable def isotropicBulk3D (youngMod poissonRatio : ℝ) : ℝ :=
  youngMod / (3 * (1 - 2 * poissonRatio))

theorem isotropicBulk3D_def (youngMod poissonRatio : ℝ) :
    isotropicBulk3D youngMod poissonRatio = youngMod / (3 * (1 - 2 * poissonRatio)) := by rfl

/-- Isotropic shear modulus $\mu = E / (2 (1 + \nu))$. -/
noncomputable def isotropicShear (youngMod poissonRatio : ℝ) : ℝ :=
  youngMod / (2 * (1 + poissonRatio))

theorem isotropicShear_def (youngMod poissonRatio : ℝ) :
    isotropicShear youngMod poissonRatio = youngMod / (2 * (1 + poissonRatio)) := by rfl

/-- Longitudinal P-wave modulus $M = E (1 - \nu) / ((1 + \nu)(1 - 2\nu))$. -/
noncomputable def isotropicPWaveModulus (youngMod poissonRatio : ℝ) : ℝ :=
  youngMod * (1 - poissonRatio) / ((1 + poissonRatio) * (1 - 2 * poissonRatio))

theorem isotropicPWaveModulus_def (youngMod poissonRatio : ℝ) :
    isotropicPWaveModulus youngMod poissonRatio =
      youngMod * (1 - poissonRatio) / ((1 + poissonRatio) * (1 - 2 * poissonRatio)) := by rfl

/-- Exact three-dimensional identity $K + \frac{4}{3}\mu = E(1-\nu) / ((1+\nu)(1-2\nu))$. -/
theorem isotropicBulk3D_add_shear_eq_pWaveModulus {E nu : ℝ}
    (h1 : 1 + nu ≠ 0) (h2 : 1 - 2 * nu ≠ 0) :
    isotropicBulk3D E nu + 4 / 3 * isotropicShear E nu = isotropicPWaveModulus E nu := by
  rw [isotropicBulk3D_def, isotropicShear_def, isotropicPWaveModulus_def]
  field_simp [h1, h2]
  ring

/-- Constitutive moduli and hardening/fracture scales for an isotropic small-strain
rate-dependent $J_2$ elastic–plastic material coupled with gradient phase-field damage. -/
@[ext]
structure ElastoplasticMaterial where
  /-- Mass density $\rho$. -/
  rho : ℝ
  /-- Elastic bulk modulus $K$. -/
  bulkModulus : ℝ
  /-- Elastic shear modulus $\mu$. -/
  shearModulus : ℝ
  /-- Initial plastic yield stress $\sigma_y$. -/
  yieldStress : ℝ
  /-- Reference plastic strain $\varepsilon^p_0$. -/
  refPlasticStrain : ℝ
  /-- Isotropic power-law hardening exponent $n$. -/
  hardeningPower : ℝ
  /-- Reference plastic strain rate $\dot{\varepsilon}^p_0$. -/
  refPlasticRate : ℝ
  /-- Plastic rate-sensitivity exponent $m$. -/
  ratePower : ℝ
  /-- Griffith fracture toughness $G_c$. -/
  toughness : ℝ
  /-- Phase-field damage regularization length scale $\ell$. -/
  lengthScale : ℝ
  /-- Damage energy normalization constant $c_w$. -/
  cw : ℝ
  /-- Residual stiffness factor $d_1$ in $d(a) = (1-a)^2 + d_1 a^2$. -/
  residualStiffness : ℝ
  /-- Linear damage-hardening weight $w_1 \in [0, 1]$. -/
  damageLinearWeight : ℝ

/-- Constructs an `ElastoplasticMaterial` from three-dimensional isotropic Young's modulus $E$
and Poisson ratio $\nu$ together with plastic and phase-field damage scales. -/
noncomputable def ElastoplasticMaterial.ofIsotropic3D
    (rho youngMod poissonRatio yieldStress refPlasticStrain hardeningPower
      refPlasticRate ratePower toughness lengthScale cw residualStiffness
      damageLinearWeight : ℝ) : ElastoplasticMaterial where
  rho := rho
  bulkModulus := isotropicBulk3D youngMod poissonRatio
  shearModulus := isotropicShear youngMod poissonRatio
  yieldStress := yieldStress
  refPlasticStrain := refPlasticStrain
  hardeningPower := hardeningPower
  refPlasticRate := refPlasticRate
  ratePower := ratePower
  toughness := toughness
  lengthScale := lengthScale
  cw := cw
  residualStiffness := residualStiffness
  damageLinearWeight := damageLinearWeight

@[simp]
theorem ElastoplasticMaterial.ofIsotropic3D_rho
    (rho E nu sy ep0 n epd0 m gc ell cw d1 w1 : ℝ) :
    (ElastoplasticMaterial.ofIsotropic3D rho E nu sy ep0 n epd0 m gc ell cw d1 w1).rho = rho :=
  by rfl

@[simp]
theorem ElastoplasticMaterial.ofIsotropic3D_bulkModulus
    (rho E nu sy ep0 n epd0 m gc ell cw d1 w1 : ℝ) :
    (ElastoplasticMaterial.ofIsotropic3D rho E nu sy ep0 n epd0 m gc ell cw d1 w1).bulkModulus =
      isotropicBulk3D E nu := by rfl

@[simp]
theorem ElastoplasticMaterial.ofIsotropic3D_shearModulus
    (rho E nu sy ep0 n epd0 m gc ell cw d1 w1 : ℝ) :
    (ElastoplasticMaterial.ofIsotropic3D rho E nu sy ep0 n epd0 m gc ell cw d1 w1).shearModulus =
      isotropicShear E nu := by rfl

@[simp]
theorem ElastoplasticMaterial.ofIsotropic3D_yieldStress
    (rho E nu sy ep0 n epd0 m gc ell cw d1 w1 : ℝ) :
    (ElastoplasticMaterial.ofIsotropic3D rho E nu sy ep0 n epd0 m gc ell cw d1 w1).yieldStress =
      sy := by rfl

@[simp]
theorem ElastoplasticMaterial.ofIsotropic3D_refPlasticStrain
    (rho E nu sy ep0 n epd0 m gc ell cw d1 w1 : ℝ) :
    (ElastoplasticMaterial.ofIsotropic3D
      rho E nu sy ep0 n epd0 m gc ell cw d1 w1).refPlasticStrain = ep0 := by rfl

@[simp]
theorem ElastoplasticMaterial.ofIsotropic3D_hardeningPower
    (rho E nu sy ep0 n epd0 m gc ell cw d1 w1 : ℝ) :
    (ElastoplasticMaterial.ofIsotropic3D
      rho E nu sy ep0 n epd0 m gc ell cw d1 w1).hardeningPower = n := by rfl

@[simp]
theorem ElastoplasticMaterial.ofIsotropic3D_refPlasticRate
    (rho E nu sy ep0 n epd0 m gc ell cw d1 w1 : ℝ) :
    (ElastoplasticMaterial.ofIsotropic3D
      rho E nu sy ep0 n epd0 m gc ell cw d1 w1).refPlasticRate = epd0 := by rfl

@[simp]
theorem ElastoplasticMaterial.ofIsotropic3D_ratePower
    (rho E nu sy ep0 n epd0 m gc ell cw d1 w1 : ℝ) :
    (ElastoplasticMaterial.ofIsotropic3D rho E nu sy ep0 n epd0 m gc ell cw d1 w1).ratePower =
      m := by rfl

@[simp]
theorem ElastoplasticMaterial.ofIsotropic3D_toughness
    (rho E nu sy ep0 n epd0 m gc ell cw d1 w1 : ℝ) :
    (ElastoplasticMaterial.ofIsotropic3D rho E nu sy ep0 n epd0 m gc ell cw d1 w1).toughness =
      gc := by rfl

@[simp]
theorem ElastoplasticMaterial.ofIsotropic3D_lengthScale
    (rho E nu sy ep0 n epd0 m gc ell cw d1 w1 : ℝ) :
    (ElastoplasticMaterial.ofIsotropic3D rho E nu sy ep0 n epd0 m gc ell cw d1 w1).lengthScale =
      ell := by rfl

@[simp]
theorem ElastoplasticMaterial.ofIsotropic3D_cw
    (rho E nu sy ep0 n epd0 m gc ell cw d1 w1 : ℝ) :
    (ElastoplasticMaterial.ofIsotropic3D rho E nu sy ep0 n epd0 m gc ell cw d1 w1).cw = cw :=
  by rfl

@[simp]
theorem ElastoplasticMaterial.ofIsotropic3D_residualStiffness
    (rho E nu sy ep0 n epd0 m gc ell cw d1 w1 : ℝ) :
    (ElastoplasticMaterial.ofIsotropic3D
      rho E nu sy ep0 n epd0 m gc ell cw d1 w1).residualStiffness = d1 := by rfl

@[simp]
theorem ElastoplasticMaterial.ofIsotropic3D_damageLinearWeight
    (rho E nu sy ep0 n epd0 m gc ell cw d1 w1 : ℝ) :
    (ElastoplasticMaterial.ofIsotropic3D
      rho E nu sy ep0 n epd0 m gc ell cw d1 w1).damageLinearWeight = w1 := by rfl

/-- Dimension-$d$ longitudinal P-wave modulus $K + \frac{2(d-1)}{d}\mu$. -/
noncomputable def ElastoplasticMaterial.pWaveModulus (p : ElastoplasticMaterial) (d : ℕ) : ℝ :=
  p.bulkModulus + 2 * ((d : ℝ) - 1) / (d : ℝ) * p.shearModulus

theorem ElastoplasticMaterial.pWaveModulus_def (p : ElastoplasticMaterial) (d : ℕ) :
    p.pWaveModulus d = p.bulkModulus + 2 * ((d : ℝ) - 1) / (d : ℝ) * p.shearModulus := by rfl

/-- Dimension-$d$ longitudinal wave speed $c_L = \sqrt{M / \rho}$. -/
noncomputable def ElastoplasticMaterial.longitudinalWaveSpeed
    (p : ElastoplasticMaterial) (d : ℕ) : ℝ :=
  Real.sqrt (p.pWaveModulus d / p.rho)

theorem ElastoplasticMaterial.longitudinalWaveSpeed_def (p : ElastoplasticMaterial) (d : ℕ) :
    p.longitudinalWaveSpeed d = Real.sqrt (p.pWaveModulus d / p.rho) := by rfl

/-- For `ofIsotropic3D` in dimension $3$, `pWaveModulus` equals `isotropicPWaveModulus E nu`. -/
theorem ElastoplasticMaterial.pWaveModulus_ofIsotropic3D_three
    {rho E nu sy ep0 n epd0 m gc ell cw d1 w1 : ℝ}
    (h1 : 1 + nu ≠ 0) (h2 : 1 - 2 * nu ≠ 0) :
    (ElastoplasticMaterial.ofIsotropic3D
      rho E nu sy ep0 n epd0 m gc ell cw d1 w1).pWaveModulus 3 =
      isotropicPWaveModulus E nu := by
  rw [pWaveModulus_def, ofIsotropic3D_bulkModulus, ofIsotropic3D_shearModulus]
  norm_num
  exact isotropicBulk3D_add_shear_eq_pWaveModulus h1 h2

/-- Physical admissibility predicate for `ElastoplasticMaterial`: strictly positive mechanical,
plastic, and phase-field scales, $d_1 \in (0, 1)$, and $w_1 \in [0, 1]$. -/
def ElastoplasticMaterial.IsPhysical (p : ElastoplasticMaterial) : Prop :=
  0 < p.rho ∧ 0 < p.bulkModulus ∧ 0 < p.shearModulus ∧ 0 < p.yieldStress ∧
    0 < p.refPlasticStrain ∧ 0 < p.hardeningPower ∧ 0 < p.refPlasticRate ∧
    0 < p.ratePower ∧ 0 < p.toughness ∧ 0 < p.lengthScale ∧ 0 < p.cw ∧
    0 < p.residualStiffness ∧ p.residualStiffness < 1 ∧
    0 ≤ p.damageLinearWeight ∧ p.damageLinearWeight ≤ 1

theorem ElastoplasticMaterial.isPhysical_iff (p : ElastoplasticMaterial) :
    p.IsPhysical ↔
      0 < p.rho ∧ 0 < p.bulkModulus ∧ 0 < p.shearModulus ∧ 0 < p.yieldStress ∧
        0 < p.refPlasticStrain ∧ 0 < p.hardeningPower ∧ 0 < p.refPlasticRate ∧
        0 < p.ratePower ∧ 0 < p.toughness ∧ 0 < p.lengthScale ∧ 0 < p.cw ∧
        0 < p.residualStiffness ∧ p.residualStiffness < 1 ∧
        0 ≤ p.damageLinearWeight ∧ p.damageLinearWeight ≤ 1 := by rfl

/-- Physical admissibility criterion for materials constructed via `ofIsotropic3D`. -/
theorem ElastoplasticMaterial.isPhysical_ofIsotropic3D
    {rho E nu sy ep0 n epd0 m gc ell cw d1 w1 : ℝ}
    (hrho : 0 < rho) (hE : 0 < E) (hnu1 : -1 < nu) (hnu2 : nu < 1 / 2)
    (hsy : 0 < sy) (hep0 : 0 < ep0) (hn : 0 < n) (hepd0 : 0 < epd0) (hm : 0 < m)
    (hgc : 0 < gc) (hell : 0 < ell) (hcw : 0 < cw)
    (hd1 : 0 < d1) (hd1lt : d1 < 1) (hw1 : 0 ≤ w1) (hw1le : w1 ≤ 1) :
    (ElastoplasticMaterial.ofIsotropic3D
      rho E nu sy ep0 n epd0 m gc ell cw d1 w1).IsPhysical := by
  refine ⟨hrho, div_pos hE ?_, div_pos hE ?_, hsy, hep0, hn, hepd0, hm, hgc, hell, hcw,
    hd1, hd1lt, hw1, hw1le⟩ <;> [linarith; linarith]

/-- Under `IsPhysical`, the P-wave modulus is strictly positive in dimension $d \ge 1$. -/
theorem ElastoplasticMaterial.pWaveModulus_pos {p : ElastoplasticMaterial} (hp : p.IsPhysical)
    {d : ℕ} (hd : 0 < d) : 0 < p.pWaveModulus d := by
  rw [pWaveModulus_def]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnonneg : 0 ≤ 2 * ((d : ℝ) - 1) / (d : ℝ) * p.shearModulus := by
    apply mul_nonneg _ hp.2.2.1.le
    apply div_nonneg (by linarith) (by positivity)
  linarith [hp.2.1]

/-- Under `IsPhysical`, the longitudinal wave speed $c_L$ is strictly positive for $d \ge 1$. -/
theorem ElastoplasticMaterial.longitudinalWaveSpeed_pos {p : ElastoplasticMaterial}
    (hp : p.IsPhysical) {d : ℕ} (hd : 0 < d) : 0 < p.longitudinalWaveSpeed d := by
  rw [longitudinalWaveSpeed_def]
  exact Real.sqrt_pos.mpr (div_pos (p.pWaveModulus_pos hp hd) hp.1)

/-! ### 2. Solid–Void Bézier, Two-Material, Objective, ADMM, and Time-Grid Structures -/

/-- Cubic Bézier and shifted-Bézier interpolation scheme for solid–void topology optimization. -/
@[ext]
structure SolidVoidInterpolation where
  /-- Initial derivative $k_1 = \mathrm{d}B_e / \mathrm{d}\eta$ at $\eta = 0$. -/
  k1 : ℝ
  /-- Endpoint derivative $k_2 = \mathrm{d}B_e / \mathrm{d}\eta$ at $\eta = 1$. -/
  k2 : ℝ
  /-- Minimum void pseudo-density $\eta_{\min} \ll 1$. -/
  etaMin : ℝ
  /-- Plastic shift $\delta_p$ in $B_p(\eta) = (B_e(\eta) + \delta_p) / (1 + \delta_p)$. -/
  deltaP : ℝ
  /-- Damage shift $\delta_a$ in $B_a(\eta) = (B_e(\eta) + \delta_a) / (1 + \delta_a)$. -/
  deltaA : ℝ
  /-- Upper bound $\tau_p$ on $B_p(\eta) / B_e(\eta)$ across $[\eta_1, \eta_2]$. -/
  tauP : ℝ
  /-- Upper bound $\tau_a$ on $B_a(\eta) / B_e(\eta)$ across $[\eta_1, \eta_2]$. -/
  tauA : ℝ
  /-- Lower intermediate density threshold $\eta_1 > \eta_{\min}$. -/
  eta1 : ℝ
  /-- Upper intermediate density threshold $\eta_2 < 1$. -/
  eta2 : ℝ

/-- Admissibility conditions for `SolidVoidInterpolation`: $0 < k_1 < 1 < k_2$,
$0 < \eta_{\min} < \eta_1 < \eta_2 < 1$, $0 < \delta_p < \delta_a < 1$, and
$1 < \tau_p, \tau_a$. -/
def SolidVoidInterpolation.IsAdmissible (p : SolidVoidInterpolation) : Prop :=
  0 < p.k1 ∧ p.k1 < 1 ∧ 1 < p.k2 ∧
    0 < p.etaMin ∧ p.etaMin < p.eta1 ∧ p.eta1 < p.eta2 ∧ p.eta2 < 1 ∧
    0 < p.deltaP ∧ p.deltaP < p.deltaA ∧ p.deltaA < 1 ∧
    1 < p.tauP ∧ 1 < p.tauA

theorem SolidVoidInterpolation.isAdmissible_iff (p : SolidVoidInterpolation) :
    p.IsAdmissible ↔
      0 < p.k1 ∧ p.k1 < 1 ∧ 1 < p.k2 ∧
        0 < p.etaMin ∧ p.etaMin < p.eta1 ∧ p.eta1 < p.eta2 ∧ p.eta2 < 1 ∧
        0 < p.deltaP ∧ p.deltaP < p.deltaA ∧ p.deltaA < 1 ∧
        1 < p.tauP ∧ 1 < p.tauA := by rfl

/-- Two-material impact design pairing a tough phase ($\eta = 0$) and a strong phase ($\eta = 1$)
with power-law interpolation exponent and linear-elastic flyer geometry/moduli. -/
@[ext]
structure TwoMaterialComposite where
  /-- Tough solid phase ($\eta = 0$, index $1$). -/
  tough : ElastoplasticMaterial
  /-- Strong solid phase ($\eta = 1$, index $2$). -/
  strong : ElastoplasticMaterial
  /-- Power-law penalization exponent $p$. -/
  powerExp : ℝ
  /-- Target domain length $L$. -/
  domainLength : ℝ
  /-- Target domain height $H$. -/
  domainHeight : ℝ
  /-- Elastic flyer length $L_0$. -/
  flyerLength : ℝ
  /-- Elastic flyer height $H_0$. -/
  flyerHeight : ℝ
  /-- Elastic flyer density $\rho_0$. -/
  flyerDensity : ℝ
  /-- Elastic flyer Young's modulus $E_0$. -/
  flyerYoungModulus : ℝ
  /-- Elastic flyer Poisson ratio $\nu_0$. -/
  flyerPoissonRatio : ℝ

/-- Admissibility for `TwoMaterialComposite`: both solid phases are physical, $1 \le p$, flyer
moduli lie in the stable isotropic range, and the strength–toughness trade-offs hold:
$K_1 < K_2$, $\mu_1 < \mu_2$, $\sigma_{y,1} < \sigma_{y,2}$, and $G_{c,2} < G_{c,1}$. -/
def TwoMaterialComposite.IsAdmissible (m : TwoMaterialComposite) : Prop :=
  m.tough.IsPhysical ∧ m.strong.IsPhysical ∧ 1 ≤ m.powerExp ∧
    0 < m.domainLength ∧ 0 < m.domainHeight ∧ 0 < m.flyerLength ∧ 0 < m.flyerHeight ∧
    0 < m.flyerDensity ∧ 0 < m.flyerYoungModulus ∧
    -1 < m.flyerPoissonRatio ∧ m.flyerPoissonRatio < 1 / 2 ∧
    m.tough.bulkModulus < m.strong.bulkModulus ∧
    m.tough.shearModulus < m.strong.shearModulus ∧
    m.tough.yieldStress < m.strong.yieldStress ∧
    m.strong.toughness < m.tough.toughness

theorem TwoMaterialComposite.isAdmissible_iff (m : TwoMaterialComposite) :
    m.IsAdmissible ↔
      m.tough.IsPhysical ∧ m.strong.IsPhysical ∧ 1 ≤ m.powerExp ∧
        0 < m.domainLength ∧ 0 < m.domainHeight ∧ 0 < m.flyerLength ∧ 0 < m.flyerHeight ∧
        0 < m.flyerDensity ∧ 0 < m.flyerYoungModulus ∧
        -1 < m.flyerPoissonRatio ∧ m.flyerPoissonRatio < 1 / 2 ∧
        m.tough.bulkModulus < m.strong.bulkModulus ∧
        m.tough.shearModulus < m.strong.shearModulus ∧
        m.tough.yieldStress < m.strong.yieldStress ∧
        m.strong.toughness < m.tough.toughness := by rfl

/-- Weights and exponents for the dynamic impact trajectory objective functional. -/
@[ext]
structure ImpactObjectiveWeights where
  /-- Normalization yield strength $\sigma_{y0}$. -/
  sigmaY0 : ℝ
  /-- Characteristic domain length $L$. -/
  domainLength : ℝ
  /-- Final simulation time $T$. -/
  finalTime : ℝ
  /-- Temporal $L^s$ norm exponent $s$. -/
  timeExp : ℝ
  /-- Weight $c_p$ on plastic dissipation $\mathcal{D}^p$. -/
  plasticWeight : ℝ
  /-- Weight $c_a$ on damage dissipation $\mathcal{D}^a$. -/
  damageWeight : ℝ
  /-- Concave objective density-penalization exponent $p_O$. -/
  concavityPower : ℝ

/-- Admissibility for `ImpactObjectiveWeights`: positive normalization scales, $1 \le s$,
nonnegative dissipation weights, and $1 \le p_O$. -/
def ImpactObjectiveWeights.IsAdmissible (o : ImpactObjectiveWeights) : Prop :=
  0 < o.sigmaY0 ∧ 0 < o.domainLength ∧ 0 < o.finalTime ∧ 1 ≤ o.timeExp ∧
    0 ≤ o.plasticWeight ∧ 0 ≤ o.damageWeight ∧ 1 ≤ o.concavityPower

theorem ImpactObjectiveWeights.isAdmissible_iff (o : ImpactObjectiveWeights) :
    o.IsAdmissible ↔
      0 < o.sigmaY0 ∧ 0 < o.domainLength ∧ 0 < o.finalTime ∧ 1 ≤ o.timeExp ∧
        0 ≤ o.plasticWeight ∧ 0 ≤ o.damageWeight ∧ 1 ≤ o.concavityPower := by rfl

/-- Stopping tolerances and adaptive penalty scaling rule for the damage ADMM solver. -/
@[ext]
structure AdmmPenaltyRule where
  /-- Initial augmented Lagrangian penalty $r_0$. -/
  initPenalty : ℝ
  /-- Lower bound $r_{\min}$ for adaptive penalty updates. -/
  rMin : ℝ
  /-- Upper bound $r_{\max}$ for adaptive penalty updates. -/
  rMax : ℝ
  /-- Residual imbalance threshold $\tau > 1$ for adaptive penalty updates. -/
  tau : ℝ
  /-- Multiplicative penalty scaling factor $\gamma_r > 1$. -/
  gammaR : ℝ
  /-- Absolute primal/dual residual tolerance $r^{\mathrm{tol}}_{\mathrm{abs}}$. -/
  tolAbs : ℝ
  /-- Relative primal/dual residual tolerance $r^{\mathrm{tol}}_{\mathrm{rel}}$. -/
  tolRel : ℝ
  /-- Number of discrete scalar damage degrees of freedom $n_a$. -/
  numDamageNodes : ℕ

/-- Admissibility for `AdmmPenaltyRule`: $0 < r_{\min} \le r_0 \le r_{\max}$, $\tau > 1$,
$\gamma_r > 1$, positive tolerances, and $n_a \ge 1$. -/
def AdmmPenaltyRule.IsAdmissible (a : AdmmPenaltyRule) : Prop :=
  0 < a.rMin ∧ a.rMin ≤ a.initPenalty ∧ a.initPenalty ≤ a.rMax ∧
    1 < a.tau ∧ 1 < a.gammaR ∧ 0 < a.tolAbs ∧ 0 < a.tolRel ∧ 0 < a.numDamageNodes

theorem AdmmPenaltyRule.isAdmissible_iff (a : AdmmPenaltyRule) :
    a.IsAdmissible ↔
      0 < a.rMin ∧ a.rMin ≤ a.initPenalty ∧ a.initPenalty ≤ a.rMax ∧
        1 < a.tau ∧ 1 < a.gammaR ∧ 0 < a.tolAbs ∧ 0 < a.tolRel ∧ 0 < a.numDamageNodes :=
  Iff.rfl

/-- Discrete time grid $t_0, t_1, \dots, t_N$ over `N` steps (`Fin (N + 1) → ℝ`). -/
@[ext]
structure TimeGrid (steps : ℕ) where
  /-- Nodal time instants $t_0, \dots, t_N$. -/
  times : Fin (steps + 1) → ℝ

/-- Forward step size $\Delta t^{n+1/2} = t_{n+1} - t_n$. -/
def TimeGrid.dt {N : ℕ} (g : TimeGrid N) (n : Fin N) : ℝ :=
  g.times n.succ - g.times n.castSucc

@[simp]
theorem TimeGrid.dt_def {N : ℕ} (g : TimeGrid N) (n : Fin N) :
    g.dt n = g.times n.succ - g.times n.castSucc := by rfl

/-- Averaged nodal step size $\Delta t^n = \frac{1}{2}(\Delta t^{n+1/2} + \Delta t^{n-1/2})$ for
staggered central-difference velocity updates. -/
noncomputable def TimeGrid.avgDt {N : ℕ} (g : TimeGrid N) (n : Fin N) (m : Fin N) : ℝ :=
  (g.dt n + g.dt m) / 2

theorem TimeGrid.avgDt_def {N : ℕ} (g : TimeGrid N) (n m : Fin N) :
    g.avgDt n m = (g.dt n + g.dt m) / 2 := by rfl

/-- Strictly increasing grid condition ($t_n < t_{n+1}$). -/
def TimeGrid.IsStrictlyIncreasing {N : ℕ} (g : TimeGrid N) : Prop :=
  StrictMono g.times

theorem TimeGrid.isStrictlyIncreasing_iff {N : ℕ} (g : TimeGrid N) :
    g.IsStrictlyIncreasing ↔ StrictMono g.times := by rfl

theorem TimeGrid.dt_pos {N : ℕ} {g : TimeGrid N} (hg : g.IsStrictlyIncreasing) (n : Fin N) :
    0 < g.dt n := by
  rw [dt_def, sub_pos]
  exact hg Fin.castSucc_lt_succ

/-- Uniform partition of $[0, T]$ into `N` equal subintervals of length $T / N$. -/
noncomputable def uniformTimeGrid (N : ℕ) (T : ℝ) : TimeGrid N where
  times k := (k : ℝ) * (T / (N : ℝ))

@[simp]
theorem uniformTimeGrid_times (N : ℕ) (T : ℝ) (k : Fin (N + 1)) :
    (uniformTimeGrid N T).times k = (k : ℝ) * (T / (N : ℝ)) := by rfl

theorem uniformTimeGrid_dt {N : ℕ} (T : ℝ) (n : Fin N) :
    (uniformTimeGrid N T).dt n = T / (N : ℝ) := by
  rw [TimeGrid.dt_def, uniformTimeGrid_times, uniformTimeGrid_times]
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem uniformTimeGrid_isStrictlyIncreasing {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (uniformTimeGrid N T).IsStrictlyIncreasing := by
  intro a b hab
  simp only [uniformTimeGrid_times]
  have hstep : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hstep

/-! ### 3. Concrete Benchmark Materials and Interpolation Schemes -/

/-- Solid-phase material for blast-loaded solid–void design ($E = 0.5$, $\nu = 0.3$, $\rho = 0.05$,
$\sigma_{y0} = 0.005$, $\varepsilon^p_0 = 0.1$, $n = 10$, $\dot{\varepsilon}^p_0 = 1$, $m = 6$,
$G_{c0} = 1.5\times 10^{-4}$, $\ell = 0.02$, $c_w = 1/2$, $d_1 = 0.01$, $w_1 = 0.95$). -/
noncomputable def table1Material : ElastoplasticMaterial :=
  ElastoplasticMaterial.ofIsotropic3D
    (1 / 20) (1 / 2) (3 / 10) (1 / 200) (1 / 10) 10 1 6
    (3 / 20000) (1 / 50) (1 / 2) (1 / 100) (19 / 20)

theorem table1Material_def :
    table1Material = ElastoplasticMaterial.ofIsotropic3D
      (1 / 20) (1 / 2) (3 / 10) (1 / 200) (1 / 10) 10 1 6
      (3 / 20000) (1 / 50) (1 / 2) (1 / 100) (19 / 20) := by rfl

@[simp] theorem table1Material_rho : table1Material.rho = 1 / 20 := by rfl
@[simp] theorem table1Material_bulkModulus :
    table1Material.bulkModulus = isotropicBulk3D (1 / 2) (3 / 10) := by rfl
@[simp] theorem table1Material_shearModulus :
    table1Material.shearModulus = isotropicShear (1 / 2) (3 / 10) := by rfl
@[simp] theorem table1Material_yieldStress : table1Material.yieldStress = 1 / 200 := by rfl
@[simp] theorem table1Material_refPlasticStrain : table1Material.refPlasticStrain = 1 / 10 :=
  by rfl
@[simp] theorem table1Material_hardeningPower : table1Material.hardeningPower = 10 := by rfl
@[simp] theorem table1Material_refPlasticRate : table1Material.refPlasticRate = 1 := by rfl
@[simp] theorem table1Material_ratePower : table1Material.ratePower = 6 := by rfl
@[simp] theorem table1Material_toughness : table1Material.toughness = 3 / 20000 := by rfl
@[simp] theorem table1Material_lengthScale : table1Material.lengthScale = 1 / 50 := by rfl
@[simp] theorem table1Material_cw : table1Material.cw = 1 / 2 := by rfl
@[simp] theorem table1Material_residualStiffness :
    table1Material.residualStiffness = 1 / 100 := by rfl
@[simp] theorem table1Material_damageLinearWeight :
    table1Material.damageLinearWeight = 19 / 20 := by rfl

theorem table1Material_isPhysical : table1Material.IsPhysical := by
  rw [table1Material_def]
  apply ElastoplasticMaterial.isPhysical_ofIsotropic3D <;> norm_num

/-- Tough solid phase for two-material impact design ($E_1 = 0.5$, $\nu = 0.3$, $\rho = 0.05$,
$(\sigma_{y0})_1 = 0.5\times 10^{-2}$, $n = 3$, $m = 3$, $(G_{c0})_1 = 10^{-4}$, $\ell = 0.01$). -/
noncomputable def table2ToughMaterial : ElastoplasticMaterial :=
  ElastoplasticMaterial.ofIsotropic3D
    (1 / 20) (1 / 2) (3 / 10) (1 / 200) (1 / 10) 3 1 3
    (1 / 10000) (1 / 100) (1 / 2) (1 / 100) (19 / 20)

theorem table2ToughMaterial_def :
    table2ToughMaterial = ElastoplasticMaterial.ofIsotropic3D
      (1 / 20) (1 / 2) (3 / 10) (1 / 200) (1 / 10) 3 1 3
      (1 / 10000) (1 / 100) (1 / 2) (1 / 100) (19 / 20) := by rfl

@[simp] theorem table2ToughMaterial_yieldStress : table2ToughMaterial.yieldStress = 1 / 200 :=
  by rfl
@[simp] theorem table2ToughMaterial_toughness : table2ToughMaterial.toughness = 1 / 10000 :=
  by rfl

theorem table2ToughMaterial_isPhysical : table2ToughMaterial.IsPhysical := by
  rw [table2ToughMaterial_def]
  apply ElastoplasticMaterial.isPhysical_ofIsotropic3D <;> norm_num

/-- Strong solid phase for two-material impact design ($E_2 = 1.0$, $\nu = 0.3$, $\rho = 0.05$,
$(\sigma_{y0})_2 = 1.0\times 10^{-2}$, $n = 3$, $m = 3$, $(G_{c0})_2 = 0.5\times 10^{-4}$,
$\ell = 0.01$). -/
noncomputable def table2StrongMaterial : ElastoplasticMaterial :=
  ElastoplasticMaterial.ofIsotropic3D
    (1 / 20) 1 (3 / 10) (1 / 100) (1 / 10) 3 1 3
    (1 / 20000) (1 / 100) (1 / 2) (1 / 100) (19 / 20)

theorem table2StrongMaterial_def :
    table2StrongMaterial = ElastoplasticMaterial.ofIsotropic3D
      (1 / 20) 1 (3 / 10) (1 / 100) (1 / 10) 3 1 3
      (1 / 20000) (1 / 100) (1 / 2) (1 / 100) (19 / 20) := by rfl

@[simp] theorem table2StrongMaterial_yieldStress : table2StrongMaterial.yieldStress = 1 / 100 :=
  by rfl
@[simp] theorem table2StrongMaterial_toughness : table2StrongMaterial.toughness = 1 / 20000 :=
  by rfl

theorem table2StrongMaterial_isPhysical : table2StrongMaterial.IsPhysical := by
  rw [table2StrongMaterial_def]
  apply ElastoplasticMaterial.isPhysical_ofIsotropic3D <;> norm_num

/-- Fig. 4 reference solid–void Bézier interpolation scheme ($k_1 = 0.2$, $k_2 = 5.0$,
$\eta_{\min} = 0.01$, $\delta_p = 0.002$, $\delta_a = 0.018$). -/
noncomputable def fig4Interpolation : SolidVoidInterpolation where
  k1 := 1 / 5
  k2 := 5
  etaMin := 1 / 100
  deltaP := 1 / 500
  deltaA := 9 / 500
  tauP := 2
  tauA := 10
  eta1 := 1 / 5
  eta2 := 4 / 5

@[simp] theorem fig4Interpolation_k1 : fig4Interpolation.k1 = 1 / 5 := by rfl
@[simp] theorem fig4Interpolation_k2 : fig4Interpolation.k2 = 5 := by rfl
@[simp] theorem fig4Interpolation_etaMin : fig4Interpolation.etaMin = 1 / 100 := by rfl
@[simp] theorem fig4Interpolation_deltaP : fig4Interpolation.deltaP = 1 / 500 := by rfl
@[simp] theorem fig4Interpolation_deltaA : fig4Interpolation.deltaA = 9 / 500 := by rfl
@[simp] theorem fig4Interpolation_tauP : fig4Interpolation.tauP = 2 := by rfl
@[simp] theorem fig4Interpolation_tauA : fig4Interpolation.tauA = 10 := by rfl
@[simp] theorem fig4Interpolation_eta1 : fig4Interpolation.eta1 = 1 / 5 := by rfl
@[simp] theorem fig4Interpolation_eta2 : fig4Interpolation.eta2 = 4 / 5 := by rfl

theorem fig4Interpolation_isAdmissible : fig4Interpolation.IsAdmissible := by
  rw [SolidVoidInterpolation.isAdmissible_iff]
  simp only [fig4Interpolation_k1, fig4Interpolation_k2, fig4Interpolation_etaMin,
    fig4Interpolation_deltaP, fig4Interpolation_deltaA, fig4Interpolation_tauP,
    fig4Interpolation_tauA, fig4Interpolation_eta1, fig4Interpolation_eta2]
  norm_num

/-- Initial solid–void continuation interpolation ($k_1 = 0.5$, $k_2 = 2.0$,
$\eta_{\min} = 0.01$, $\delta_p = 0.005$, $\delta_a = 0.045$). -/
noncomputable def earlySolidVoidInterpolation : SolidVoidInterpolation where
  k1 := 1 / 2
  k2 := 2
  etaMin := 1 / 100
  deltaP := 1 / 200
  deltaA := 9 / 200
  tauP := 2
  tauA := 10
  eta1 := 1 / 5
  eta2 := 4 / 5

@[simp] theorem earlySolidVoidInterpolation_k1 : earlySolidVoidInterpolation.k1 = 1 / 2 := by rfl
@[simp] theorem earlySolidVoidInterpolation_k2 : earlySolidVoidInterpolation.k2 = 2 := by rfl
@[simp] theorem earlySolidVoidInterpolation_etaMin :
    earlySolidVoidInterpolation.etaMin = 1 / 100 := by rfl
@[simp] theorem earlySolidVoidInterpolation_deltaP :
    earlySolidVoidInterpolation.deltaP = 1 / 200 := by rfl
@[simp] theorem earlySolidVoidInterpolation_deltaA :
    earlySolidVoidInterpolation.deltaA = 9 / 200 := by rfl

theorem earlySolidVoidInterpolation_isAdmissible : earlySolidVoidInterpolation.IsAdmissible := by
  rw [SolidVoidInterpolation.isAdmissible_iff]
  dsimp [earlySolidVoidInterpolation]
  norm_num

/-- Final solid–void continuation interpolation ($k_1 = 0.125$, $k_2 = 8.0$,
$\eta_{\min} = 0.01$, $\delta_p = 0.00125$, $\delta_a = 0.01125$). -/
noncomputable def lateSolidVoidInterpolation : SolidVoidInterpolation where
  k1 := 1 / 8
  k2 := 8
  etaMin := 1 / 100
  deltaP := 1 / 800
  deltaA := 9 / 800
  tauP := 2
  tauA := 10
  eta1 := 1 / 5
  eta2 := 4 / 5

@[simp] theorem lateSolidVoidInterpolation_k1 : lateSolidVoidInterpolation.k1 = 1 / 8 := by rfl
@[simp] theorem lateSolidVoidInterpolation_k2 : lateSolidVoidInterpolation.k2 = 8 := by rfl
@[simp] theorem lateSolidVoidInterpolation_etaMin :
    lateSolidVoidInterpolation.etaMin = 1 / 100 := by rfl
@[simp] theorem lateSolidVoidInterpolation_deltaP :
    lateSolidVoidInterpolation.deltaP = 1 / 800 := by rfl
@[simp] theorem lateSolidVoidInterpolation_deltaA :
    lateSolidVoidInterpolation.deltaA = 9 / 800 := by rfl

theorem lateSolidVoidInterpolation_isAdmissible : lateSolidVoidInterpolation.IsAdmissible := by
  rw [SolidVoidInterpolation.isAdmissible_iff]
  dsimp [lateSolidVoidInterpolation]
  norm_num

/-- Two-material benchmark composite at initial power-law penalty $p = 2$. -/
noncomputable def table2Composite : TwoMaterialComposite where
  tough := table2ToughMaterial
  strong := table2StrongMaterial
  powerExp := 2
  domainLength := 1
  domainHeight := 1 / 4
  flyerLength := 3 / 5
  flyerHeight := 1 / 10
  flyerDensity := 1 / 50
  flyerYoungModulus := 3 / 10
  flyerPoissonRatio := 2 / 5

@[simp] theorem table2Composite_tough : table2Composite.tough = table2ToughMaterial := by rfl
@[simp] theorem table2Composite_strong : table2Composite.strong = table2StrongMaterial := by rfl
@[simp] theorem table2Composite_powerExp : table2Composite.powerExp = 2 := by rfl
@[simp] theorem table2Composite_domainLength : table2Composite.domainLength = 1 := by rfl
@[simp] theorem table2Composite_domainHeight : table2Composite.domainHeight = 1 / 4 := by rfl
@[simp] theorem table2Composite_flyerDensity : table2Composite.flyerDensity = 1 / 50 := by rfl
@[simp] theorem table2Composite_flyerYoungModulus :
    table2Composite.flyerYoungModulus = 3 / 10 := by rfl
@[simp] theorem table2Composite_flyerPoissonRatio :
    table2Composite.flyerPoissonRatio = 2 / 5 := by rfl

theorem table2Composite_isAdmissible : table2Composite.IsAdmissible := by
  refine ⟨table2ToughMaterial_isPhysical, table2StrongMaterial_isPhysical, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp [table2Composite, table2ToughMaterial, table2StrongMaterial,
    ElastoplasticMaterial.ofIsotropic3D, isotropicBulk3D, isotropicShear]
  all_goals norm_num

/-- Two-material benchmark composite at final continuation penalty $p = 8$. -/
noncomputable def table2LateComposite : TwoMaterialComposite :=
  { table2Composite with powerExp := 8 }

@[simp] theorem table2LateComposite_tough : table2LateComposite.tough = table2ToughMaterial :=
  by rfl
@[simp] theorem table2LateComposite_strong :
    table2LateComposite.strong = table2StrongMaterial := by rfl
@[simp] theorem table2LateComposite_powerExp : table2LateComposite.powerExp = 8 := by rfl

theorem table2LateComposite_isAdmissible : table2LateComposite.IsAdmissible := by
  refine ⟨table2ToughMaterial_isPhysical, table2StrongMaterial_isPhysical, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp [table2LateComposite, table2Composite, table2ToughMaterial,
    table2StrongMaterial, ElastoplasticMaterial.ofIsotropic3D, isotropicBulk3D, isotropicShear]
  all_goals norm_num

/-- Blast-loading objective weights ($s = 4$, $c_p = 5$, $c_a = 50$, $\sigma_{y0} = 0.005$,
$L = 1$, $p_O = 2$). -/
noncomputable def blastObjectiveWeights : ImpactObjectiveWeights where
  sigmaY0 := 1 / 200
  domainLength := 1
  finalTime := 1
  timeExp := 4
  plasticWeight := 5
  damageWeight := 50
  concavityPower := 2

@[simp] theorem blastObjectiveWeights_sigmaY0 : blastObjectiveWeights.sigmaY0 = 1 / 200 := by rfl
@[simp] theorem blastObjectiveWeights_domainLength : blastObjectiveWeights.domainLength = 1 :=
  by rfl
@[simp] theorem blastObjectiveWeights_finalTime : blastObjectiveWeights.finalTime = 1 := by rfl
@[simp] theorem blastObjectiveWeights_timeExp : blastObjectiveWeights.timeExp = 4 := by rfl
@[simp] theorem blastObjectiveWeights_plasticWeight :
    blastObjectiveWeights.plasticWeight = 5 := by rfl
@[simp] theorem blastObjectiveWeights_damageWeight :
    blastObjectiveWeights.damageWeight = 50 := by rfl
@[simp] theorem blastObjectiveWeights_concavityPower :
    blastObjectiveWeights.concavityPower = 2 := by rfl

theorem blastObjectiveWeights_isAdmissible : blastObjectiveWeights.IsAdmissible := by
  dsimp [ImpactObjectiveWeights.IsAdmissible, blastObjectiveWeights]
  norm_num

/-- Reference ADMM tolerance and adaptive penalty parameters ($\tau = 10$, $\gamma_r = 2$,
$r^{\mathrm{tol}}_{\mathrm{abs}} = r^{\mathrm{tol}}_{\mathrm{rel}} = 10^{-7}$). -/
noncomputable def defaultAdmmRule : AdmmPenaltyRule where
  initPenalty := 1
  rMin := 1 / 100
  rMax := 10000
  tau := 10
  gammaR := 2
  tolAbs := 1 / 10000000
  tolRel := 1 / 10000000
  numDamageNodes := 2601

@[simp] theorem defaultAdmmRule_initPenalty : defaultAdmmRule.initPenalty = 1 := by rfl
@[simp] theorem defaultAdmmRule_rMin : defaultAdmmRule.rMin = 1 / 100 := by rfl
@[simp] theorem defaultAdmmRule_rMax : defaultAdmmRule.rMax = 10000 := by rfl
@[simp] theorem defaultAdmmRule_tau : defaultAdmmRule.tau = 10 := by rfl
@[simp] theorem defaultAdmmRule_gammaR : defaultAdmmRule.gammaR = 2 := by rfl
@[simp] theorem defaultAdmmRule_tolAbs : defaultAdmmRule.tolAbs = 1 / 10000000 := by rfl
@[simp] theorem defaultAdmmRule_tolRel : defaultAdmmRule.tolRel = 1 / 10000000 := by rfl
@[simp] theorem defaultAdmmRule_numDamageNodes : defaultAdmmRule.numDamageNodes = 2601 := by rfl

theorem defaultAdmmRule_isAdmissible : defaultAdmmRule.IsAdmissible := by
  dsimp [AdmmPenaltyRule.IsAdmissible, defaultAdmmRule]
  norm_num

end Papers.arxiv_2207_09678
