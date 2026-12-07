module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucy E. Barnes and Andrew N. W. Hone,
"Similarity reductions of peakon equations: the $b$-family", arXiv:2201.00265 (v5),
https://arxiv.org/abs/2201.00265 (DOI: 10.1134/S0040577922080104). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2201_00265.DegasperisProcesiPainleve

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Example 3.4 (Part II) & Remark 3.5: Degasperis–Procesi Bessel-0 Hierarchy & $b = -1$ Case

Continuation of Section 3, Example 3.4 and Remark 3.5 (lines 1088–1125) of Lucy E. Barnes and
Andrew N. W. Hone, *"Similarity reductions of peakon equations: the $b$-family"*
(`arXiv:2201.00265v5`):
* **Bessel-0 cylinder solutions at $a = 3 / 2$ ($\beta = 2$, lines 1088–1112)**: linear ODE and
  Riccati equation for $\varphi(\xi) = c_1 J_0(\xi) + c_2 Y_0(\xi)$, Painlevé III `(0, 2, 1, -1)`
  seed `dpBesselSeedW` and Forrester–Witte Proposition 4.3 `(0, 4, 4, -4)` rescaling (`\cite{fw}`),
  Degasperis–Procesi lift `dpBesselSeedP`, Bäcklund shifts `dpBacklundPos` / `dpBacklundNeg`,
  iterated hierarchy `dpBesselHierarchyW` / `dpBesselHierarchyP` at $a = 3n + 3 / 2$ and
  reflections $a = 3(-n - 1) + 3 / 2$, and non-vacuity on $(c_1, c_2) = (1, 0)$.
* **Remark 3.5 ($b = -1$, lines 1114–1125)**: perturbation $-1 / (Z P)$ from the quadrature-
  integrable Painlevé III `(0, a, 0, -1)` equation and destruction of its first integral.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2201_00265

private lemma hasDerivAt_fun_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y) ^ 2) (2 * f x * f') x := (hf.pow 2).congr_deriv (by ring)

/-! #### Bessel-0 cylinder solutions at $a = 3 / 2$ ($\beta = 2$, lines 1088–1112) -/

/-- General order-0 cylinder function $\varphi(\xi) = c_1 J_0(\xi) + c_2 Y_0(\xi)$ on
$(0, \infty)$ (, line 1091). -/
def besselZeroCylinder (c₁ c₂ ξ : ℝ) : ℝ := c₁ * Real.besselJ 0 ξ + c₂ * Real.besselYInt 0 ξ

@[simp, grind =] theorem besselZeroCylinder_apply (c₁ c₂ ξ : ℝ) :
    besselZeroCylinder c₁ c₂ ξ = c₁ * Real.besselJ 0 ξ + c₂ * Real.besselYInt 0 ξ := by rfl

private lemma hasDerivAt_besselZeroCylinder (c₁ c₂ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (besselZeroCylinder c₁ c₂)
      (c₁ * deriv (Real.besselJ 0) ξ + c₂ * deriv (Real.besselYInt 0) ξ) ξ :=
  (((Real.hasDerivAt_besselJ_div 0 hξ).differentiableAt.hasDerivAt.const_mul c₁).fun_add
    ((Real.hasDerivAt_besselYInt_zero hξ).differentiableAt.hasDerivAt.const_mul c₂)).congr_deriv
    (by ring)

private lemma hasDerivAt_deriv_besselZeroCylinder (c₁ c₂ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (deriv (besselZeroCylinder c₁ c₂))
      (c₁ * deriv (deriv (Real.besselJ 0)) ξ + c₂ * deriv (deriv (Real.besselYInt 0)) ξ) ξ := by
  have hdJ : DifferentiableAt ℝ (deriv (Real.besselJ 0)) ξ :=
    (((Real.hasDerivAt_besselJ_div (-1) hξ).differentiableAt.sub
      (Real.hasDerivAt_besselJ_div 1 hξ).differentiableAt).div_const 2).congr_of_eventuallyEq
      (eventually_of_mem (lt_mem_nhds hξ) fun _ hy ↦ by
        simpa using Real.deriv_besselJ_eq_sub_div 0 hy)
  have hdY : DifferentiableAt ℝ (deriv (Real.besselYInt 0)) ξ :=
    (((Real.hasDerivAt_besselYInt_div (-1) hξ).differentiableAt.sub
      (Real.hasDerivAt_besselYInt_div 1 hξ).differentiableAt).div_const 2).congr_of_eventuallyEq
      (eventually_of_mem (lt_mem_nhds hξ) fun _ hy ↦ by
        simpa using Real.deriv_besselYInt_eq_sub_div 0 hy)
  exact ((hdJ.hasDerivAt.const_mul c₁).fun_add (hdY.hasDerivAt.const_mul c₂)).congr_of_eventuallyEq
    (eventually_of_mem (lt_mem_nhds hξ) fun _ hy ↦ (hasDerivAt_besselZeroCylinder c₁ c₂ hy).deriv)

private lemma besselZeroCylinder_diff_ev (c₁ c₂ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    (∀ᶠ y in 𝓝 ξ, DifferentiableAt ℝ (besselZeroCylinder c₁ c₂) y) ∧
      (∀ᶠ y in 𝓝 ξ, DifferentiableAt ℝ (deriv (besselZeroCylinder c₁ c₂)) y) :=
  ⟨eventually_of_mem (lt_mem_nhds hξ) fun _ hy ↦
    (hasDerivAt_besselZeroCylinder c₁ c₂ hy).differentiableAt,
   eventually_of_mem (lt_mem_nhds hξ) fun _ hy ↦
    (hasDerivAt_deriv_besselZeroCylinder c₁ c₂ hy).differentiableAt⟩

/-- **Order-0 Bessel differential equation** $\xi^2 \varphi''(\xi) + \xi \varphi'(\xi) +
\xi^2 \varphi(\xi) = 0$ on $(0, \infty)$ for $\varphi = c_1 J_0 + c_2 Y_0$. -/
theorem besselZeroCylinder_ode (c₁ c₂ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ξ ^ 2 * deriv (deriv (besselZeroCylinder c₁ c₂)) ξ +
      ξ * deriv (besselZeroCylinder c₁ c₂) ξ + ξ ^ 2 * besselZeroCylinder c₁ c₂ ξ = 0 := by
  have hJ := Real.sq_mul_deriv_deriv_besselJ_add 0 hξ
  have hY := Real.sq_mul_deriv_deriv_besselYInt_add 0 hξ
  simp only [sq, zero_mul, sub_zero] at hJ hY
  rw [(hasDerivAt_deriv_besselZeroCylinder c₁ c₂ hξ).deriv,
    (hasDerivAt_besselZeroCylinder c₁ c₂ hξ).deriv, besselZeroCylinder_apply]
  linear_combination c₁ * hJ + c₂ * hY

/-- Logarithmic derivative $u(\xi) = \varphi'(\xi) / \varphi(\xi)$ of `besselZeroCylinder`. -/
def besselZeroLogDeriv (c₁ c₂ ξ : ℝ) : ℝ :=
  deriv (besselZeroCylinder c₁ c₂) ξ / besselZeroCylinder c₁ c₂ ξ

@[simp, grind =] theorem besselZeroLogDeriv_apply (c₁ c₂ ξ : ℝ) :
    besselZeroLogDeriv c₁ c₂ ξ =
      deriv (besselZeroCylinder c₁ c₂) ξ / besselZeroCylinder c₁ c₂ ξ := by rfl

/-- **Riccati equation** $u'(\xi) + u(\xi)^2 + \frac{u(\xi)}{\xi} + 1 = 0$ on $(0, \infty)$ for
$u = \varphi' / \varphi$ (line 1095). -/
theorem besselZeroLogDeriv_riccati (c₁ c₂ : ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (hφ : besselZeroCylinder c₁ c₂ ξ ≠ 0) :
    deriv (besselZeroLogDeriv c₁ c₂) ξ + (besselZeroLogDeriv c₁ c₂ ξ) ^ 2 +
      besselZeroLogDeriv c₁ c₂ ξ / ξ + 1 = 0 := by
  rcases besselZeroCylinder_diff_ev c₁ c₂ hξ with ⟨hd1, hd2⟩
  have hd := hd2.self_of_nhds.hasDerivAt.fun_div hd1.self_of_nhds.hasDerivAt hφ
  have hmul : ξ ^ 2 * (deriv (besselZeroLogDeriv c₁ c₂) ξ + (besselZeroLogDeriv c₁ c₂ ξ) ^ 2 +
      besselZeroLogDeriv c₁ c₂ ξ / ξ + 1) = 0 := by
    rw [show deriv (besselZeroLogDeriv c₁ c₂) ξ = deriv (fun y ↦
      deriv (besselZeroCylinder c₁ c₂) y / besselZeroCylinder c₁ c₂ y) ξ from rfl,
      hd.deriv, besselZeroLogDeriv_apply]; field_simp [hξ.ne', hφ]
    linear_combination besselZeroCylinder c₁ c₂ ξ * besselZeroCylinder_ode c₁ c₂ hξ
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hξ.ne')

/-- Bessel seed solution $w(\zeta) = -u(\zeta)$ for Painlevé III `(0, 2, 1, -1)` at $a = 3 / 2$. -/
def dpBesselSeedW (c₁ c₂ ζ : ℝ) : ℝ := -besselZeroLogDeriv c₁ c₂ ζ

@[simp, grind =] theorem dpBesselSeedW_apply (c₁ c₂ ζ : ℝ) :
    dpBesselSeedW c₁ c₂ ζ = -besselZeroLogDeriv c₁ c₂ ζ := by rfl

/-- Degasperis–Procesi Bessel seed profile $P(Z) = (Z/3)^{1/4} w(\zeta)$ at $a = 3 / 2$. -/
def dpBesselSeedP (c₁ c₂ Z : ℝ) : ℝ :=
  (Z / 3) ^ (1 / 4 : ℝ) * dpBesselSeedW c₁ c₂ (dpToPainleveZeta Z)

@[simp, grind =] theorem dpBesselSeedP_apply (c₁ c₂ Z : ℝ) :
    dpBesselSeedP c₁ c₂ Z =
      (Z / 3) ^ (1 / 4 : ℝ) * dpBesselSeedW c₁ c₂ (dpToPainleveZeta Z) := by rfl

private lemma dpBesselSeedW_riccati (c₁ c₂ : ℝ) {η : ℝ} (hη : 0 < η)
    (hφη : besselZeroCylinder c₁ c₂ η ≠ 0) :
    deriv (dpBesselSeedW c₁ c₂) η =
      (dpBesselSeedW c₁ c₂ η) ^ 2 - dpBesselSeedW c₁ c₂ η / η + 1 := by
  have hr := besselZeroLogDeriv_riccati c₁ c₂ hη hφη
  rw [dpBesselSeedW_apply, show deriv (dpBesselSeedW c₁ c₂) η =
    -deriv (besselZeroLogDeriv c₁ c₂) η from deriv.neg]; linear_combination -hr

private lemma dpBesselSeedW_hasDerivAt_deriv (c₁ c₂ : ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (hφ : besselZeroCylinder c₁ c₂ ζ ≠ 0) :
    HasDerivAt (deriv (dpBesselSeedW c₁ c₂))
      (2 * dpBesselSeedW c₁ c₂ ζ * deriv (dpBesselSeedW c₁ c₂) ζ -
        (deriv (dpBesselSeedW c₁ c₂) ζ * ζ - dpBesselSeedW c₁ c₂ ζ) / ζ ^ 2) ζ := by
  rcases besselZeroCylinder_diff_ev c₁ c₂ hζ with ⟨hd1, hd2⟩
  have hev : deriv (dpBesselSeedW c₁ c₂) =ᶠ[𝓝 ζ]
      fun η ↦ (dpBesselSeedW c₁ c₂ η) ^ 2 - dpBesselSeedW c₁ c₂ η / η + 1 :=
    eventuallyEq_of_mem (inter_mem (lt_mem_nhds hζ)
      (hd1.self_of_nhds.continuousAt.eventually_ne hφ)) fun _ h ↦
        dpBesselSeedW_riccati c₁ c₂ h.1 h.2
  have hwd : DifferentiableAt ℝ (dpBesselSeedW c₁ c₂) ζ :=
    (hd2.self_of_nhds.div hd1.self_of_nhds hφ).neg
  exact ((((hasDerivAt_fun_sq hwd.hasDerivAt).fun_sub
    (hwd.hasDerivAt.fun_div (hasDerivAt_id' ζ) hζ.ne')).add_const 1).congr_deriv
      (by ring)).congr_of_eventuallyEq hev

/-- **Classical Bessel-0 solution of Painlevé III (, line 1105)**: at
$\beta = \frac{4}{3} a = 2$ ($a = 3 / 2$), $w(\zeta) = -\varphi'(\zeta) / \varphi(\zeta)$ solves
Painlevé III `(0, 2, 1, -1)` on
$\{\zeta > 0 : \varphi(\zeta) \ne 0 \land \varphi'(\zeta) \ne 0\}$. -/
theorem dpBesselSeedW_solves_painleveIII (c₁ c₂ : ℝ) :
    IsPainleveIIISol 0 2 1 (-1) (dpBesselSeedW c₁ c₂)
      {ζ ∈ Ioi 0 | besselZeroCylinder c₁ c₂ ζ ≠ 0 ∧ deriv (besselZeroCylinder c₁ c₂) ζ ≠ 0} := by
  rw [isPainleveIIISol_iff]; rintro ζ ⟨hζ, hφ, hdφ⟩
  rcases besselZeroCylinder_diff_ev c₁ c₂ hζ with ⟨hd1, hd2⟩
  have hw_ne : dpBesselSeedW c₁ c₂ ζ ≠ 0 := neg_ne_zero.mpr (div_ne_zero hdφ hφ)
  have hwd : DifferentiableAt ℝ (dpBesselSeedW c₁ c₂) ζ :=
    (hd2.self_of_nhds.div hd1.self_of_nhds hφ).neg
  have hd' := dpBesselSeedW_hasDerivAt_deriv c₁ c₂ hζ hφ
  refine ⟨hζ.ne', hw_ne, hwd, hd'.differentiableAt, ?_⟩
  rw [hd'.deriv, dpBesselSeedW_riccati c₁ c₂ hζ hφ, painleveIIIRHS_apply]
  field_simp [hζ.ne', hw_ne]; ring

/-- Half-argument rescaling $\eta \mapsto w(2\eta)$ solves Painlevé III `(0, 4, 4, -4)` under
the **Forrester–Witte** Proposition 4.3 normalization (`\cite{fw}`, ,
`main.tex:1089–1102`) at $v_1 = v_2 = 0$. -/
theorem dpBesselSeedW_fw_solves_painleveIII (c₁ c₂ : ℝ) :
    IsPainleveIIISol 0 4 4 (-4) (fun η ↦ dpBesselSeedW c₁ c₂ (2 * η))
      {η ∈ Ioi 0 | besselZeroCylinder c₁ c₂ (2 * η) ≠ 0 ∧
        deriv (besselZeroCylinder c₁ c₂) (2 * η) ≠ 0} := by
  rw [isPainleveIIISol_iff]; rintro η ⟨hη, hφ, hdφ⟩; have h2η : 0 < 2 * η := mul_pos two_pos hη
  have hw_ode := (isPainleveIIISol_iff.mp (dpBesselSeedW_solves_painleveIII c₁ c₂)
    (2 * η) ⟨h2η, hφ, hdφ⟩).2.2.2.2
  rcases besselZeroCylinder_diff_ev c₁ c₂ h2η with ⟨hd1, hd2⟩
  have hd_s : ∀ {f : ℝ → ℝ} {x : ℝ}, DifferentiableAt ℝ f (2 * x) →
      HasDerivAt (fun θ ↦ f (2 * θ)) (deriv f (2 * x) * 2) x := fun hf ↦ by
    simpa [Function.comp_def] using hf.hasDerivAt.comp _ ((hasDerivAt_id' _).const_mul 2)
  have hev : deriv (fun θ ↦ dpBesselSeedW c₁ c₂ (2 * θ)) =ᶠ[𝓝 η]
      fun θ ↦ deriv (dpBesselSeedW c₁ c₂) (2 * θ) * 2 := by
    have hc2 : ContinuousAt (fun θ : ℝ ↦ 2 * θ) η := continuousAt_const.mul continuousAt_id
    filter_upwards [lt_mem_nhds hη, hc2.eventually (hd1.self_of_nhds.continuousAt.eventually_ne hφ),
      hc2.eventually hd1, hc2.eventually hd2] with θ _ hφθ hd1θ hd2θ
    exact (hd_s (f := dpBesselSeedW c₁ c₂) (hd2θ.div hd1θ hφθ).neg).deriv
  have hd2s := (hd_s (dpBesselSeedW_hasDerivAt_deriv c₁ c₂ h2η hφ).differentiableAt).mul_const 2
  have hw_ne : dpBesselSeedW c₁ c₂ (2 * η) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hdφ hφ)
  refine ⟨hη.ne', hw_ne, (hd_s (f := dpBesselSeedW c₁ c₂)
      (hd2.self_of_nhds.div hd1.self_of_nhds hφ).neg).differentiableAt,
    hd2s.differentiableAt.congr_of_eventuallyEq hev, ?_⟩
  rw [hev.deriv_eq, hd2s.deriv, hev.self_of_nhds, hw_ode, painleveIIIRHS_apply,
    painleveIIIRHS_apply]; field_simp [hη.ne', hw_ne]; ring

/-- **Degasperis–Procesi Bessel-0 seed solution (`main.tex:1103–1106`)**: at $a = 3 / 2$,
`dpBesselSeedP c₁ c₂` solves on the open preimage where $\varphi(\zeta) \ne 0$
and $\varphi'(\zeta) \ne 0$. -/
theorem dpBesselSeedP_solves_piiib3 (c₁ c₂ : ℝ) :
    IsSimilarityPainleveLikeSol 3 (3 / 2) (dpBesselSeedP c₁ c₂)
      {Z ∈ Ioi (0 : ℝ) | besselZeroCylinder c₁ c₂ (dpToPainleveZeta Z) ≠ 0 ∧
        deriv (besselZeroCylinder c₁ c₂) (dpToPainleveZeta Z) ≠ 0} := by
  let V : Set ℝ := {ζ ∈ Ioi (0 : ℝ) |
    besselZeroCylinder c₁ c₂ ζ ≠ 0 ∧ deriv (besselZeroCylinder c₁ c₂) ζ ≠ 0}
  have hV_open : IsOpen V := isOpen_iff_mem_nhds.mpr fun ζ ⟨hζ, hφ, hdφ⟩ ↦ by
    rcases besselZeroCylinder_diff_ev c₁ c₂ hζ with ⟨hd1, hd2⟩
    filter_upwards [lt_mem_nhds hζ, hd1.self_of_nhds.continuousAt.eventually_ne hφ,
      hd2.self_of_nhds.continuousAt.eventually_ne hdφ] with η hη hφη hdφη
    exact ⟨hη, hφη, hdφη⟩
  have hw : IsPainleveIIISol 0 (4 / 3 * (3 / 2)) 1 (-1) (dpBesselSeedW c₁ c₂) V := by
    rw [show (4 / 3 : ℝ) * (3 / 2) = 2 by norm_num]; exact dpBesselSeedW_solves_painleveIII c₁ c₂
  simpa only [V, dp_preimage_Ioi_eq] using
    dp_lift_of_painleveIII (3 / 2) (funext (dpBesselSeedP_apply c₁ c₂)) hV_open (fun _ h ↦ h.1) hw

/-- Negated Bessel-0 seed `-dpBesselSeedP` solves at $a = -3 / 2$
(`main.tex:1110–1111`). -/
theorem neg_dpBesselSeedP_solves_piiib3 (c₁ c₂ : ℝ) :
    IsSimilarityPainleveLikeSol 3 (-(3 / 2)) (fun Z ↦ -dpBesselSeedP c₁ c₂ Z)
      {Z ∈ Ioi (0 : ℝ) | besselZeroCylinder c₁ c₂ (dpToPainleveZeta Z) ≠ 0 ∧
        deriv (besselZeroCylinder c₁ c₂) (dpToPainleveZeta Z) ≠ 0} :=
  isSimilarityPainleveLikeSol_neg (dpBesselSeedP_solves_piiib3 c₁ c₂)

/-- Forward Bäcklund step on Degasperis–Procesi profiles $P$, shifting $a \mapsto a + 3$ via
`piiiBacklundComp` (`main.tex:1022–1023, 1107–1109`). -/
def dpBacklundPos (a Z : ℝ) (P : ℝ → ℝ) : ℝ :=
  (Z / 3) ^ (1 / 4 : ℝ) * piiiBacklundComp 0 (4 / 3 * a) (dpToPainleveZeta Z) (dpToPainleveW P)

@[simp, grind =] theorem dpBacklundPos_apply (a Z : ℝ) (P : ℝ → ℝ) : dpBacklundPos a Z P =
    (Z / 3) ^ (1 / 4 : ℝ) * piiiBacklundComp 0 (4 / 3 * a) (dpToPainleveZeta Z) (dpToPainleveW P) :=
  by rfl

/-- Inverse Bäcklund step on Degasperis–Procesi profiles $P$, shifting $a \mapsto a - 3$ via
`piiiBacklundCompInv` (`main.tex:1022–1023, 1107–1109`). -/
def dpBacklundNeg (a Z : ℝ) (P : ℝ → ℝ) : ℝ :=
  (Z / 3) ^ (1 / 4 : ℝ) * piiiBacklundCompInv 0 (4 / 3 * a) (dpToPainleveZeta Z) (dpToPainleveW P)

@[simp, grind =] theorem dpBacklundNeg_apply (a Z : ℝ) (P : ℝ → ℝ) : dpBacklundNeg a Z P =
    (Z / 3) ^ (1 / 4 : ℝ) *
      piiiBacklundCompInv 0 (4 / 3 * a) (dpToPainleveZeta Z) (dpToPainleveW P) := by rfl

/-- Forward Bäcklund shift lemma for: sends solutions at parameter $a$ to
solutions at $a + 3$ via `piiiBacklundComp`. -/
theorem dpBacklundPos_solves_piiib3 {a : ℝ} {P : ℝ → ℝ} {V : Set ℝ}
    (hV_open : IsOpen V) (hV_sub : V ⊆ Ioi (0 : ℝ))
    (hP_sol : IsSimilarityPainleveLikeSol 3 a P {Z ∈ Ioi (0 : ℝ) | dpToPainleveZeta Z ∈ V})
    (hD₁ : ∀ ζ ∈ V, let w := dpToPainleveW P; ζ * (deriv w ζ + (w ζ) ^ 2 + 1) + w ζ ≠ 0)
    (hw₁ : ∀ ζ ∈ V,
      let w := dpToPainleveW P; piiiBacklundW1 0 (4 / 3 * a) ζ (w ζ) (deriv w ζ) ≠ 0)
    (hD₂ : ∀ ζ ∈ V,
      let w := dpToPainleveW P
      let w₁ : ℝ → ℝ := fun η ↦ piiiBacklundW1 0 (4 / 3 * a) η (w η) (deriv w η)
      ζ * (deriv w₁ ζ - (w₁ ζ) ^ 2 + 1) - w₁ ζ ≠ 0)
    (hw₂ : ∀ ζ ∈ V, piiiBacklundComp 0 (4 / 3 * a) ζ (dpToPainleveW P) ≠ 0) :
    IsSimilarityPainleveLikeSol 3 (a + 3) (fun Z ↦ dpBacklundPos a Z P)
      {Z ∈ Ioi (0 : ℝ) | dpToPainleveZeta Z ∈ V} := by
  have hP_at := isSimilarityPainleveLikeSol_iff.mp hP_sol
  have hw_sol := (dp_solves_painleveIII_on_iff a hV_open hV_sub
    (fun Z hZ ↦ (hP_at Z hZ).2.2.1) (fun Z hZ ↦ (hP_at Z hZ).2.2.2.1)).mp hP_sol
  have hcomp := piiiBacklundComp_solves hV_open hw_sol (fun ζ hζ ↦ by simpa using hD₁ ζ hζ) hw₁
    (fun ζ hζ h0 ↦ hD₂ ζ hζ (by dsimp only at h0 ⊢; linear_combination h0)) hw₂
  rw [show (4 / 3 : ℝ) * a + 4 = 4 / 3 * (a + 3) by ring] at hcomp
  exact dp_lift_of_painleveIII (a + 3) (funext fun Z ↦ dpBacklundPos_apply a Z P)
    hV_open hV_sub hcomp

/-- Inverse Bäcklund shift lemma for: sends solutions at parameter $a$ to
solutions at $a - 3$ via `piiiBacklundCompInv`. -/
theorem dpBacklundNeg_solves_piiib3 {a : ℝ} {P : ℝ → ℝ} {V : Set ℝ}
    (hV_open : IsOpen V) (hV_sub : V ⊆ Ioi (0 : ℝ))
    (hP_sol : IsSimilarityPainleveLikeSol 3 a P {Z ∈ Ioi (0 : ℝ) | dpToPainleveZeta Z ∈ V})
    (hD₁ : ∀ ζ ∈ V, let w := dpToPainleveW P; ζ * (-deriv w ζ + (w ζ) ^ 2 + 1) - w ζ ≠ 0)
    (hw₁ : ∀ ζ ∈ V,
      let w := dpToPainleveW P; piiiBacklundW1 0 (-(4 / 3 * a)) ζ (-w ζ) (-deriv w ζ) ≠ 0)
    (hD₂ : ∀ ζ ∈ V,
      let w := dpToPainleveW P
      let v₁ : ℝ → ℝ := fun η ↦ piiiBacklundW1 0 (-(4 / 3 * a)) η (-w η) (-deriv w η)
      ζ * (deriv v₁ ζ - (v₁ ζ) ^ 2 + 1) - v₁ ζ ≠ 0)
    (hw₂ : ∀ ζ ∈ V, piiiBacklundCompInv 0 (4 / 3 * a) ζ (dpToPainleveW P) ≠ 0) :
    IsSimilarityPainleveLikeSol 3 (a - 3) (fun Z ↦ dpBacklundNeg a Z P)
      {Z ∈ Ioi (0 : ℝ) | dpToPainleveZeta Z ∈ V} := by
  have hP_at := isSimilarityPainleveLikeSol_iff.mp hP_sol
  have hw_sol := (dp_solves_painleveIII_on_iff a hV_open hV_sub
    (fun Z hZ ↦ (hP_at Z hZ).2.2.1) (fun Z hZ ↦ (hP_at Z hZ).2.2.2.1)).mp hP_sol
  have hcomp := piiiBacklundCompInv_solves hV_open hw_sol
    (fun ζ hζ ↦ by simpa using hD₁ ζ hζ) (fun ζ hζ ↦ by simpa using hw₁ ζ hζ)
    (fun ζ hζ h0 ↦ hD₂ ζ hζ (by
      dsimp only at h0 ⊢; simp only [neg_zero] at h0; linear_combination h0)) hw₂
  rw [show (4 / 3 : ℝ) * a - 4 = 4 / 3 * (a - 3) by ring] at hcomp
  exact dp_lift_of_painleveIII (a - 3) (funext fun Z ↦ dpBacklundNeg_apply a Z P)
    hV_open hV_sub hcomp

/-- Iterated Bäcklund Painlevé III hierarchy starting from the Bessel-0 seed
`dpBesselSeedW c₁ c₂` at $\beta = 4n + 2$ ($a = 3n + 3/2$). -/
def dpBesselHierarchyW (c₁ c₂ : ℝ) : ℕ → ℝ → ℝ
  | 0, ζ => dpBesselSeedW c₁ c₂ ζ
  | n + 1, ζ => piiiBacklundComp 0 (4 * (n : ℝ) + 2) ζ (dpBesselHierarchyW c₁ c₂ n)

@[simp, grind =] theorem dpBesselHierarchyW_zero (c₁ c₂ ζ : ℝ) :
    dpBesselHierarchyW c₁ c₂ 0 ζ = dpBesselSeedW c₁ c₂ ζ := by rfl

@[simp, grind =] theorem dpBesselHierarchyW_succ (c₁ c₂ : ℝ) (n : ℕ) (ζ : ℝ) :
    dpBesselHierarchyW c₁ c₂ (n + 1) ζ =
      piiiBacklundComp 0 (4 * (n : ℝ) + 2) ζ (dpBesselHierarchyW c₁ c₂ n) := by rfl

/-- Iterated Degasperis–Procesi Bessel hierarchy $P_n$ at $a = 3n + 3/2$ (`main.tex:1107–1109`). -/
def dpBesselHierarchyP (c₁ c₂ : ℝ) (n : ℕ) (Z : ℝ) : ℝ :=
  (Z / 3) ^ (1 / 4 : ℝ) * dpBesselHierarchyW c₁ c₂ n (dpToPainleveZeta Z)

@[simp, grind =] theorem dpBesselHierarchyP_apply (c₁ c₂ : ℝ) (n : ℕ) (Z : ℝ) :
    dpBesselHierarchyP c₁ c₂ n Z =
      (Z / 3) ^ (1 / 4 : ℝ) * dpBesselHierarchyW c₁ c₂ n (dpToPainleveZeta Z) := by rfl

/-- Inductive Bäcklund hierarchy on Painlevé III: `dpBesselHierarchyW c₁ c₂ n` solves
Painlevé III `(0, 4n + 2, 1, -1)` on any open set $V \subseteq (0, \infty)$ where the seed and
intermediate Bäcklund denominators and values do not vanish. -/
theorem dpBesselHierarchyW_solves_painleveIII (c₁ c₂ : ℝ) (n : ℕ) {V : Set ℝ}
    (hV_open : IsOpen V) (hV_sub : V ⊆ Ioi (0 : ℝ))
    (hseed : ∀ ζ ∈ V, besselZeroCylinder c₁ c₂ ζ ≠ 0 ∧ deriv (besselZeroCylinder c₁ c₂) ζ ≠ 0)
    (hsteps : ∀ k < n, ∀ ζ ∈ V,
      let wk := dpBesselHierarchyW c₁ c₂ k; let βk : ℝ := 4 * (k : ℝ) + 2
      let w1 := fun η ↦ piiiBacklundW1 0 βk η (wk η) (deriv wk η)
      (ζ * (deriv wk ζ + (wk ζ) ^ 2 + 1) + wk ζ ≠ 0) ∧ w1 ζ ≠ 0 ∧
        (ζ * (deriv w1 ζ - (w1 ζ) ^ 2 + 1) - w1 ζ ≠ 0) ∧ dpBesselHierarchyW c₁ c₂ (k + 1) ζ ≠ 0) :
    IsPainleveIIISol 0 (4 * (n : ℝ) + 2) 1 (-1) (dpBesselHierarchyW c₁ c₂ n) V := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero, zero_add, show dpBesselHierarchyW c₁ c₂ 0 = dpBesselSeedW c₁ c₂
      from funext (dpBesselHierarchyW_zero c₁ c₂), isPainleveIIISol_iff]
    exact fun ζ hζ ↦ isPainleveIIISol_iff.mp (dpBesselSeedW_solves_painleveIII c₁ c₂) ζ
      ⟨hV_sub hζ, (hseed ζ hζ).1, (hseed ζ hζ).2⟩
  | succ n ih =>
    have hstep := hsteps n (Nat.lt_succ_self n)
    have hcomp := piiiBacklundComp_solves hV_open (ih fun k hk ↦ hsteps k (Nat.lt_succ_of_lt hk))
      (fun ζ hζ ↦ by simpa using (hstep ζ hζ).1) (fun ζ hζ ↦ (hstep ζ hζ).2.1)
      (fun ζ hζ h0 ↦ (hstep ζ hζ).2.2.1 (by dsimp only at h0 ⊢; linear_combination h0))
      (fun ζ hζ ↦ by simpa only [dpBesselHierarchyW_succ] using (hstep ζ hζ).2.2.2)
    have hfn : (fun ζ ↦ piiiBacklundComp 0 (4 * (n : ℝ) + 2) ζ (dpBesselHierarchyW c₁ c₂ n)) =
        dpBesselHierarchyW c₁ c₂ (n + 1) :=
      funext fun ζ ↦ (dpBesselHierarchyW_succ c₁ c₂ n ζ).symm
    rwa [hfn, show (4 : ℝ) * (n : ℝ) + 2 + 4 = 4 * ((n + 1 : ℕ) : ℝ) + 2 by
      push_cast; ring] at hcomp

/-- **Bäcklund hierarchy for Bessel-0 profiles (`main.tex:1107–1109`)**:
`dpBesselHierarchyP c₁ c₂ n` solves at $a = 3n + 3 / 2$. -/
theorem dpBesselHierarchyP_solves_piiib3 (c₁ c₂ : ℝ) (n : ℕ) {V : Set ℝ}
    (hV_open : IsOpen V) (hV_sub : V ⊆ Ioi (0 : ℝ))
    (hseed : ∀ ζ ∈ V, besselZeroCylinder c₁ c₂ ζ ≠ 0 ∧ deriv (besselZeroCylinder c₁ c₂) ζ ≠ 0)
    (hsteps : ∀ k < n, ∀ ζ ∈ V,
      let wk := dpBesselHierarchyW c₁ c₂ k; let βk : ℝ := 4 * (k : ℝ) + 2
      let w1 := fun η ↦ piiiBacklundW1 0 βk η (wk η) (deriv wk η)
      (ζ * (deriv wk ζ + (wk ζ) ^ 2 + 1) + wk ζ ≠ 0) ∧ w1 ζ ≠ 0 ∧
        (ζ * (deriv w1 ζ - (w1 ζ) ^ 2 + 1) - w1 ζ ≠ 0) ∧ dpBesselHierarchyW c₁ c₂ (k + 1) ζ ≠ 0) :
    IsSimilarityPainleveLikeSol 3 (3 * (n : ℝ) + 3 / 2) (dpBesselHierarchyP c₁ c₂ n)
      {Z ∈ Ioi (0 : ℝ) | dpToPainleveZeta Z ∈ V} := by
  have hw := dpBesselHierarchyW_solves_painleveIII c₁ c₂ n hV_open hV_sub hseed hsteps
  rw [← show 4 / 3 * (3 * (n : ℝ) + 3 / 2) = 4 * (n : ℝ) + 2 by ring] at hw
  exact dp_lift_of_painleveIII (3 * (n : ℝ) + 3 / 2)
    (funext (dpBesselHierarchyP_apply c₁ c₂ n)) hV_open hV_sub hw

/-- Reflected Bessel-0 hierarchy `-dpBesselHierarchyP c₁ c₂ n` solving at
the negative-integer parameters $a = 3(-n - 1) + 3 / 2 = -(3n + 3 / 2)$ (`main.tex:1109–1111`). -/
theorem neg_dpBesselHierarchyP_solves_piiib3 (c₁ c₂ : ℝ) (n : ℕ) {V : Set ℝ}
    (hV_open : IsOpen V) (hV_sub : V ⊆ Ioi (0 : ℝ))
    (hseed : ∀ ζ ∈ V, besselZeroCylinder c₁ c₂ ζ ≠ 0 ∧ deriv (besselZeroCylinder c₁ c₂) ζ ≠ 0)
    (hsteps : ∀ k < n, ∀ ζ ∈ V,
      let wk := dpBesselHierarchyW c₁ c₂ k; let βk : ℝ := 4 * (k : ℝ) + 2
      let w1 := fun η ↦ piiiBacklundW1 0 βk η (wk η) (deriv wk η)
      (ζ * (deriv wk ζ + (wk ζ) ^ 2 + 1) + wk ζ ≠ 0) ∧ w1 ζ ≠ 0 ∧
        (ζ * (deriv w1 ζ - (w1 ζ) ^ 2 + 1) - w1 ζ ≠ 0) ∧ dpBesselHierarchyW c₁ c₂ (k + 1) ζ ≠ 0) :
    IsSimilarityPainleveLikeSol 3 (3 * (-(n + 1 : ℤ) : ℝ) + 3 / 2)
      (fun Z ↦ -dpBesselHierarchyP c₁ c₂ n Z) {Z ∈ Ioi (0 : ℝ) | dpToPainleveZeta Z ∈ V} := by
  have ha : -(3 * (n : ℝ) + 3 / 2) = 3 * (-(n + 1 : ℤ) : ℝ) + 3 / 2 := by push_cast; ring
  simpa only [ha] using isSimilarityPainleveLikeSol_neg
    (dpBesselHierarchyP_solves_piiib3 c₁ c₂ n hV_open hV_sub hseed hsteps)

/-- **Non-vacuity of the Bessel-0 seed (`(c₁, c₂) = (1, 0)`)**: there exists $Z > 0$ where
$J_0(\zeta(Z)) \ne 0$, $J_0'(\zeta(Z)) \ne 0$, and `dpBesselSeedP 1 0 Z ≠ 0`. -/
theorem dpBesselSeedP_nonvacuous :
    ∃ Z : ℝ, 0 < Z ∧ besselZeroCylinder 1 0 (dpToPainleveZeta Z) ≠ 0 ∧
      deriv (besselZeroCylinder 1 0) (dpToPainleveZeta Z) ≠ 0 ∧ dpBesselSeedP 1 0 Z ≠ 0 := by
  have hcyl : besselZeroCylinder 1 0 = Real.besselJ 0 := by
    ext x; rw [besselZeroCylinder_apply]; ring
  have hev_pos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < Real.besselJ 0 x :=
    (by simpa using (Real.continuous_besselJ_natCast 0).continuousAt :
      ContinuousAt (Real.besselJ 0) 0).eventually
      (by rw [Real.besselJ_zero_zero]; exact lt_mem_nhds one_pos)
  rcases Metric.mem_nhds_iff.mp hev_pos with ⟨δ, hδ, hball⟩
  have hJpos : ∀ {x : ℝ}, x ∈ Ioo 0 δ → 0 < Real.besselJ 0 x := fun {x} hx ↦
    hball (Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2))
  have hex : ∃ ζ ∈ Ioo 0 δ, deriv (Real.besselJ 0) ζ ≠ 0 := by
    by_contra! hall; set ζ := δ / 2; have hζ : ζ ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
    have hev : deriv (Real.besselJ 0) =ᶠ[𝓝 ζ] fun _ ↦ 0 :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hζ) hall
    have hdd : deriv (deriv (Real.besselJ 0)) ζ = 0 := by rw [hev.deriv_eq, deriv_const]
    have hode' : ζ ^ 2 * Real.besselJ 0 ζ = 0 := by
      linear_combination Real.sq_mul_deriv_deriv_besselJ_add 0 hζ.1 - ζ ^ 2 * hdd - ζ * hall ζ hζ
    exact mul_ne_zero (pow_ne_zero 2 hζ.1.ne') (hJpos hζ).ne' hode'
  rcases hex with ⟨ζ, hζ_mem, hdζ⟩; set Z : ℝ := 3 * (ζ / 4) ^ (4 / 3 : ℝ)
  have hZ : 0 < Z := dp_Z_pos hζ_mem.1; have hzeta := dp_zeta_of_Z_eq hζ_mem.1
  have hc10 : besselZeroCylinder 1 0 ζ ≠ 0 := by rw [hcyl]; exact (hJpos hζ_mem).ne'
  have hdc10 : deriv (besselZeroCylinder 1 0) ζ ≠ 0 := by rwa [hcyl]
  refine ⟨Z, hZ, hzeta ▸ hc10, hzeta ▸ hdc10, ?_⟩
  rw [dpBesselSeedP_apply, hzeta, dpBesselSeedW_apply, besselZeroLogDeriv_apply]
  exact mul_ne_zero (Real.rpow_pos_of_pos (div_pos hZ (by norm_num)) _).ne'
    (neg_ne_zero.mpr (div_ne_zero hdc10 hc10))

/-! ### 3.9 Remark 3.5: The $b = -1$ Degenerate Case -/

/-- Right-hand side $\frac{1}{P} P_Z^2 - \frac{1}{Z} P_Z + \frac{a}{Z} -
\left(1 + \frac{1}{Z}\right)\frac{1}{P}$ of the $b = -1$ similarity ODE (Remark 3.5,
line 1117). -/
def bm1SimilarityRHS (a Z P P' : ℝ) : ℝ := P' ^ 2 / P - P' / Z + a / Z - (1 + 1 / Z) * (1 / P)

@[simp, grind =] theorem bm1SimilarityRHS_apply (a Z P P' : ℝ) :
    bm1SimilarityRHS a Z P P' = P' ^ 2 / P - P' / Z + a / Z - (1 + 1 / Z) * (1 / P) := by rfl

/-- At $b = -1$, `similarityPainleveLikeRHS (-1) a Z P P'` simplifies to `bm1SimilarityRHS`
(Remark 3.5). -/
theorem similarityPainleveLikeRHS_neg_one (a Z P P' : ℝ) :
    similarityPainleveLikeRHS (-1) a Z P P' = bm1SimilarityRHS a Z P P' := by
  rw [similarityPainleveLikeRHS_apply, bm1SimilarityRHS_apply, Real.rpow_neg_one]; ring

/-- Equivalence between `IsSimilarityPainleveLikeSol (-1) a` and the $b = -1$ similarity ODE
`bm1SimilarityRHS` (Remark 3.5). -/
theorem bm1SimilaritySol_iff (a : ℝ) (P : ℝ → ℝ) (S : Set ℝ) :
    IsSimilarityPainleveLikeSol (-1) a P S ↔
      ∀ Z ∈ S, Z ≠ 0 ∧ P Z ≠ 0 ∧ DifferentiableAt ℝ P Z ∧ DifferentiableAt ℝ (deriv P) Z ∧
        deriv (deriv P) Z = bm1SimilarityRHS a Z (P Z) (deriv P Z) := by
  rw [isSimilarityPainleveLikeSol_iff]; simp only [similarityPainleveLikeRHS_neg_one]

/-- **Remark 3.5**: the $b = -1$ equation differs from the quadrature-integrable Painlevé III
`(0, a, 0, -1)` equation solely by the perturbation $-1 / (Z P)$. -/
theorem bm1SimilarityRHS_sub_painleveIIIRHS (a Z P P' : ℝ) :
    bm1SimilarityRHS a Z P P' - painleveIIIRHS 0 a 0 (-1) Z P P' = -1 / (Z * P) := by
  rw [bm1SimilarityRHS_apply, painleveIIIRHS_apply]; ring

/-- Whenever $Z \ne 0$ and $P \ne 0$, the $b = -1$ equation is strictly distinct from Painlevé III
`(0, a, 0, -1)` (Remark 3.5). -/
theorem similarityPainleveLikeRHS_neg_one_ne_painleveIIIRHS {a Z P P' : ℝ}
    (hZ : Z ≠ 0) (hP : P ≠ 0) :
    similarityPainleveLikeRHS (-1) a Z P P' ≠ painleveIIIRHS 0 a 0 (-1) Z P P' := by
  rw [similarityPainleveLikeRHS_neg_one, ← sub_ne_zero, bm1SimilarityRHS_sub_painleveIIIRHS]
  exact div_ne_zero (by norm_num) (mul_ne_zero hZ hP)

/-- Exact first integral $(Z P' / P - 1)^2 + 2 a Z / P - Z^2 / P^2$ for the degenerate
Painlevé III `(0, a, 0, -1)` equation (Remark 3.5, lines 1119–1123). -/
def painleveIII0a0m1FirstIntegral (a Z P P' : ℝ) : ℝ :=
  (Z * P' / P - 1) ^ 2 + 2 * a * Z / P - Z ^ 2 / P ^ 2

@[simp, grind =] theorem painleveIII0a0m1FirstIntegral_apply (a Z P P' : ℝ) :
    painleveIII0a0m1FirstIntegral a Z P P' =
      (Z * P' / P - 1) ^ 2 + 2 * a * Z / P - Z ^ 2 / P ^ 2 := by rfl

private lemma hasDerivAt_painleveIII0a0m1FirstIntegral (a : ℝ) {P : ℝ → ℝ} {Z : ℝ}
    (hP : P Z ≠ 0) (hPd : DifferentiableAt ℝ P Z) (hdPd : DifferentiableAt ℝ (deriv P) Z) :
    HasDerivAt (fun W ↦ painleveIII0a0m1FirstIntegral a W (P W) (deriv P W))
      (2 * (Z * deriv P Z / P Z - 1) *
          ((deriv P Z + Z * deriv (deriv P) Z) * P Z - Z * (deriv P Z) ^ 2) / (P Z) ^ 2 +
        (2 * a * P Z - 2 * a * Z * deriv P Z) / (P Z) ^ 2 -
        (2 * Z * (P Z) ^ 2 - Z ^ 2 * (2 * P Z * deriv P Z)) / ((P Z) ^ 2) ^ 2) Z := by
  rw [show (fun W ↦ painleveIII0a0m1FirstIntegral a W (P W) (deriv P W)) =
      fun W ↦ (W * deriv P W / P W - 1) ^ 2 + 2 * a * W / P W - W ^ 2 / (P W) ^ 2 from
    funext fun W ↦ painleveIII0a0m1FirstIntegral_apply a W (P W) (deriv P W)]
  have h1 := hasDerivAt_fun_sq ((((hasDerivAt_id' Z).fun_mul hdPd.hasDerivAt).fun_div
    hPd.hasDerivAt hP).sub_const 1)
  have h2 := ((hasDerivAt_id' Z).const_mul (2 * a)).fun_div hPd.hasDerivAt hP
  have h3 := (hasDerivAt_pow 2 Z).fun_div (hasDerivAt_fun_sq hPd.hasDerivAt) (pow_ne_zero 2 hP)
  refine ((h1.fun_add h2).fun_sub h3).congr_deriv ?_; field_simp [hP]; ring

/-- **Quadrature reduction of Painlevé III `(0, a, 0, -1)` (Remark 3.5)**: for any solution of
`IsPainleveIIISol 0 a 0 (-1) P S`, `painleveIII0a0m1FirstIntegral` has zero derivative on $S$. -/
theorem hasDerivAt_painleveIII0a0m1FirstIntegral_eq_zero {a : ℝ} {P : ℝ → ℝ} {S : Set ℝ}
    (hP_sol : IsPainleveIIISol 0 a 0 (-1) P S) {Z : ℝ} (hZ : Z ∈ S) :
    HasDerivAt (fun W ↦ painleveIII0a0m1FirstIntegral a W (P W) (deriv P W)) 0 Z := by
  rcases (isPainleveIIISol_iff.mp hP_sol) Z hZ with ⟨hZ0, hP0, hPd, hdPd, hode⟩
  refine (hasDerivAt_painleveIII0a0m1FirstIntegral a hP0 hPd hdPd).congr_deriv ?_
  rw [hode, painleveIIIRHS_apply]; field_simp [hZ0, hP0]; ring

/-- **Obstruction to quadrature at $b = -1$ (Remark 3.5)**: along a $b = -1$ solution
`IsSimilarityPainleveLikeSol (-1) a P S`, the perturbation $-1/(ZP)$ produces a non-vanishing
drift $2 (P - Z P_Z) / P^3$ in `painleveIII0a0m1FirstIntegral`. -/
theorem hasDerivAt_painleveIII0a0m1FirstIntegral_bm1 {a : ℝ} {P : ℝ → ℝ} {S : Set ℝ}
    (hP_sol : IsSimilarityPainleveLikeSol (-1) a P S) {Z : ℝ} (hZ : Z ∈ S) :
    HasDerivAt (fun W ↦ painleveIII0a0m1FirstIntegral a W (P W) (deriv P W))
      (2 * (P Z - Z * deriv P Z) / (P Z) ^ 3) Z := by
  rcases (bm1SimilaritySol_iff a P S).mp hP_sol Z hZ with ⟨hZ0, hP0, hPd, hdPd, hode⟩
  refine (hasDerivAt_painleveIII0a0m1FirstIntegral a hP0 hPd hdPd).congr_deriv ?_
  rw [hode, bm1SimilarityRHS_apply]; field_simp [hZ0, hP0]; ring

end Papers.arxiv_2201_00265

end
