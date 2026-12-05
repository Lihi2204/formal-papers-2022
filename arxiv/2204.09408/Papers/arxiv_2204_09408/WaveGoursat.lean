module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "Curvilinear
   parallelogram identity and mean-value property for a semilinear hyperbolic equation of
   second-order", arXiv:2204.09408, https://arxiv.org/abs/2204.09408, DOI:
   https://doi.org/10.32523/2077-9879-2024-15-2-61-74. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09408.PlanarCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wave Equation: Characteristic Parallelogram Identity and Goursat Problem

This module specializes the general curvilinear characteristic parallelogram theory to the
one-dimensional wave operator `A u = ∂_{x₁}² u - a² ∂_{x₂}² u` (`a > 0`), formalizing Section 5.1,
Section 5.1.1 (the parallelogram identity, Eq. (5.1)), and Section 5.1.2 (the Goursat problem,
Eq. (5.2)) of `char_pal_gen.tex`.

## Main declarations

* `waveA`, `waveB`, `waveC`, `waveGamma₁`, `waveGamma₂`, `waveGammaInv` (with API lemmas
  `waveA_def`, `waveB_def`, `waveC_def`, `waveGamma₁_def`, `waveGamma₂_def`, `waveGammaInv_def`,
  `waveA_apply`, `waveB_apply`, `waveC_apply`, `waveGamma₁_apply`, `waveGamma₂_apply`,
  `waveGammaInv_apply`): wave-equation coefficients, characteristic coordinates
  `γ₁(x) = x₂ - a x₁`, `γ₂(x) = x₂ + a x₁`, and inverse transformation.
* `isHyperbolicOn_wave`, `isCharacteristicOn_wave₁`, `isCharacteristicOn_wave₂`,
  `isCharDiffeoOn_wave`, `hyperbolicOp_wave_eq`, `hyperbolicOp_wave_gamma₁`,
  `hyperbolicOp_wave_gamma₂`, `betaCoeff_wave`, `kernelKTilde_wave`: characteristic verification,
  `A γ₁ = A γ₂ = 0`, `β = -4 a²`, and simplified kernel `K̃`.
* `wave_parallelogram_identity`, `wave_parallelogram_identity_oriented`: Eq. (5.1), parallelogram
  identity for `C²` solutions of `∂_{x₁}² u - a² ∂_{x₂}² u = 0`.
* `goursatCone`, `openGoursatCone`, `waveGoursatSol`, `waveGoursat_representation`,
  `waveGoursat_classical_solution`: Section 5.1.2 Goursat characteristic cone, representation
  formula, uniqueness/derivation from Eq. (4.1), and classical `C²` existence.

## Source correspondence

* `char_pal_gen.tex`:
  - Section 5.1 (line 336): `waveA`, `waveB`, `waveC`, `waveGamma₁`, `waveGamma₂`,
    `waveGammaInv`, `hyperbolicOp_wave_gamma₁`, `hyperbolicOp_wave_gamma₂`, `betaCoeff_wave`.
  - Section 5.1.1 (, lines 338–351): `wave_parallelogram_identity`,
    `wave_parallelogram_identity_oriented`.
  - Section 5.1.2 (, lines 353–374): `goursatCone`, `openGoursatCone`,
    `waveGoursatSol`, `waveGoursat_representation`, `waveGoursat_classical_solution`.

## Formalization Notes

* In `char_pal_gen.tex` Eq. (5.2) line 359, the boundary condition
  along `x₂ = -a x₁` prints `\phi^{(1)}(x_2)` as a typographical error for `\phi^{(2)}(x_1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09408

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Wave equation characteristic package (Section 5.1) -/

section WavePackage

/-- Leading coefficient `a(x) = 1` of the wave operator `∂_{x₁}² u - a² ∂_{x₂}² u`. -/
def waveA : ℝ × ℝ → ℝ := fun _ ↦ 1

/-- Mixed coefficient `b(x) = 0` of the wave operator `∂_{x₁}² u - a² ∂_{x₂}² u`. -/
def waveB : ℝ × ℝ → ℝ := fun _ ↦ 0

/-- Second-order `x₂`-coefficient `c(x) = -a²` of the wave operator
`∂_{x₁}² u - a² ∂_{x₂}² u`. -/
def waveC (a : ℝ) : ℝ × ℝ → ℝ := fun _ ↦ -a ^ 2

/-- First characteristic coordinate `γ₁(x₁, x₂) = x₂ - a x₁` of the wave equation. -/
def waveGamma₁ (a : ℝ) (x : ℝ × ℝ) : ℝ := x.2 - a * x.1

/-- Second characteristic coordinate `γ₂(x₁, x₂) = x₂ + a x₁` of the wave equation. -/
def waveGamma₂ (a : ℝ) (x : ℝ × ℝ) : ℝ := x.2 + a * x.1

/-- Inverse characteristic coordinate map
`γ⁻¹(y₁, y₂) = ((y₂ - y₁) / (2 a), (y₁ + y₂) / 2)`. -/
def waveGammaInv (a : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  ((y.2 - y.1) / (2 * a), (y.1 + y.2) / 2)

theorem waveA_def : waveA = fun _ ↦ (1 : ℝ) := by rfl

@[simp]
theorem waveA_apply (x : ℝ × ℝ) : waveA x = 1 := by rfl

theorem waveB_def : waveB = fun _ ↦ (0 : ℝ) := by rfl

@[simp]
theorem waveB_apply (x : ℝ × ℝ) : waveB x = 0 := by rfl

theorem waveC_def (a : ℝ) : waveC a = fun _ ↦ -a ^ 2 := by rfl

@[simp]
theorem waveC_apply (a : ℝ) (x : ℝ × ℝ) : waveC a x = -a ^ 2 := by rfl

theorem waveGamma₁_def (a : ℝ) : waveGamma₁ a = fun x ↦ x.2 - a * x.1 := by rfl

@[simp]
theorem waveGamma₁_apply (a : ℝ) (x : ℝ × ℝ) : waveGamma₁ a x = x.2 - a * x.1 := by rfl

theorem waveGamma₂_def (a : ℝ) : waveGamma₂ a = fun x ↦ x.2 + a * x.1 := by rfl

@[simp]
theorem waveGamma₂_apply (a : ℝ) (x : ℝ × ℝ) : waveGamma₂ a x = x.2 + a * x.1 := by rfl

theorem waveGammaInv_def (a : ℝ) :
    waveGammaInv a = fun y ↦ ((y.2 - y.1) / (2 * a), (y.1 + y.2) / 2) := by rfl

@[simp]
theorem waveGammaInv_apply (a : ℝ) (y : ℝ × ℝ) :
    waveGammaInv a y = ((y.2 - y.1) / (2 * a), (y.1 + y.2) / 2) := by rfl

/-- Left inverse identity `waveGammaInv a (waveGamma₁ a x, waveGamma₂ a x) = x` when `a ≠ 0`. -/
theorem waveGamma_leftInv {a : ℝ} (ha : a ≠ 0) (x : ℝ × ℝ) :
    waveGammaInv a (waveGamma₁ a x, waveGamma₂ a x) = x := by
  simp only [waveGammaInv_apply, waveGamma₁_apply, waveGamma₂_apply]
  ext <;> field_simp [ha] <;> ring

/-- Right inverse identity `(waveGamma₁ a (waveGammaInv a y), waveGamma₂ a (waveGammaInv a y)) = y`
when `a ≠ 0`. -/
theorem waveGamma_rightInv {a : ℝ} (ha : a ≠ 0) (y : ℝ × ℝ) :
    (waveGamma₁ a (waveGammaInv a y), waveGamma₂ a (waveGammaInv a y)) = y := by
  simp only [waveGamma₁_apply, waveGamma₂_apply, waveGammaInv_apply]
  ext <;> field_simp [ha] <;> ring

/-- Smoothness (`C²`) of the forward wave characteristic map `x ↦ (waveGamma₁ a x, waveGamma₂ a x)`.
-/
theorem contDiff_waveGamma (a : ℝ) :
    ContDiff ℝ 2 (fun x : ℝ × ℝ ↦ (waveGamma₁ a x, waveGamma₂ a x)) := by
  have h1 : ContDiff ℝ 2 (waveGamma₁ a) :=
    contDiff_snd.sub (contDiff_const.mul contDiff_fst)
  have h2 : ContDiff ℝ 2 (waveGamma₂ a) :=
    contDiff_snd.add (contDiff_const.mul contDiff_fst)
  exact h1.prodMk h2

/-- Smoothness (`C²`) of the inverse wave characteristic map `waveGammaInv a`. -/
theorem contDiff_waveGammaInv (a : ℝ) : ContDiff ℝ 2 (waveGammaInv a) := by
  have h1 : ContDiff ℝ 2 (fun y : ℝ × ℝ ↦ (y.2 - y.1) / (2 * a)) :=
    (contDiff_snd.sub contDiff_fst).div_const (2 * a)
  have h2 : ContDiff ℝ 2 (fun y : ℝ × ℝ ↦ (y.1 + y.2) / 2) :=
    (contDiff_fst.add contDiff_snd).div_const 2
  exact h1.prodMk h2

private lemma hasFDerivAt_waveGamma₁ (a : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (waveGamma₁ a)
      (ContinuousLinearMap.snd ℝ ℝ ℝ - a • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
  have h : waveGamma₁ a = fun y : ℝ × ℝ ↦ y.2 - a * y.1 := waveGamma₁_def a
  rw [h]
  exact (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).sub
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul a)

private lemma hasFDerivAt_waveGamma₂ (a : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (waveGamma₂ a)
      (ContinuousLinearMap.snd ℝ ℝ ℝ + a • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
  have h : waveGamma₂ a = fun y : ℝ × ℝ ↦ y.2 + a * y.1 := waveGamma₂_def a
  rw [h]
  exact (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).add
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul a)

private lemma partialX₁_waveGamma₁_eq (a : ℝ) : partialX₁ (waveGamma₁ a) = fun _ ↦ -a := by
  ext x
  rw [partialX₁_apply, (hasFDerivAt_waveGamma₁ a x).fderiv]
  simp

private lemma partialX₂_waveGamma₁_eq (a : ℝ) : partialX₂ (waveGamma₁ a) = fun _ ↦ 1 := by
  ext x
  rw [partialX₂_apply, (hasFDerivAt_waveGamma₁ a x).fderiv]
  simp

private lemma partialX₁_waveGamma₂_eq (a : ℝ) : partialX₁ (waveGamma₂ a) = fun _ ↦ a := by
  ext x
  rw [partialX₁_apply, (hasFDerivAt_waveGamma₂ a x).fderiv]
  simp

private lemma partialX₂_waveGamma₂_eq (a : ℝ) : partialX₂ (waveGamma₂ a) = fun _ ↦ 1 := by
  ext x
  rw [partialX₂_apply, (hasFDerivAt_waveGamma₂ a x).fderiv]
  simp

/-- Strict hyperbolicity `b² - ac > 0` for the wave operator when `0 < a`. -/
theorem isHyperbolicOn_wave {a : ℝ} (ha : 0 < a) (Ω : Set (ℝ × ℝ)) :
    IsHyperbolicOn waveA waveB (waveC a) Ω := by
  rw [isHyperbolicOn_iff]
  intro x _
  simp only [waveA_apply, waveB_apply, waveC_apply]
  nlinarith [sq_pos_of_pos ha]

/-- First characteristic equation for `waveGamma₁ a x = x.2 - a * x.1`. -/
theorem isCharacteristicOn_wave₁ (a : ℝ) (Ω : Set (ℝ × ℝ)) :
    IsCharacteristicOn waveA waveB (waveC a) (waveGamma₁ a) Ω := by
  rw [isCharacteristicOn_iff]
  intro x _
  simp only [waveA_apply, waveB_apply, waveC_apply,
    partialX₁_waveGamma₁_eq, partialX₂_waveGamma₁_eq]
  ring

/-- Second characteristic equation for `waveGamma₂ a x = x.2 + a * x.1`. -/
theorem isCharacteristicOn_wave₂ (a : ℝ) (Ω : Set (ℝ × ℝ)) :
    IsCharacteristicOn waveA waveB (waveC a) (waveGamma₂ a) Ω := by
  rw [isCharacteristicOn_iff]
  intro x _
  simp only [waveA_apply, waveB_apply, waveC_apply,
    partialX₁_waveGamma₂_eq, partialX₂_waveGamma₂_eq]
  ring

/-- `IsCharDiffeoOn` for the wave characteristic transformation between open sets `Ω` and `Ω'`. -/
theorem isCharDiffeoOn_wave {a : ℝ} (ha : 0 < a) {Ω Ω' : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hfwd : MapsTo (fun x ↦ (waveGamma₁ a x, waveGamma₂ a x)) Ω Ω')
    (hinv : MapsTo (waveGammaInv a) Ω' Ω) :
    IsCharDiffeoOn (waveGamma₁ a) (waveGamma₂ a) (waveGammaInv a) Ω Ω' := by
  rw [isCharDiffeoOn_iff]
  refine ⟨hΩ, hΩ', (contDiff_waveGamma a).contDiffOn, (contDiff_waveGammaInv a).contDiffOn,
    hfwd, hinv, ?_, ?_⟩
  · intro x _
    exact waveGamma_leftInv ha.ne' x
  · intro y _
    exact waveGamma_rightInv ha.ne' y

/-- Evaluation of the wave hyperbolic operator:
`hyperbolicOp waveA waveB (waveC a) u x = ∂_{x₁}² u(x) - a² ∂_{x₂}² u(x)`. -/
theorem hyperbolicOp_wave_eq (a : ℝ) (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    hyperbolicOp waveA waveB (waveC a) u x = partialX₁X₁ u x - a ^ 2 * partialX₂X₂ u x := by
  simp only [hyperbolicOp_apply, waveA_apply, waveB_apply, waveC_apply]
  ring

/-- `A γ₁ = 0` everywhere for the first wave characteristic `γ₁(x₁, x₂) = x₂ - a x₁`. -/
theorem hyperbolicOp_wave_gamma₁ (a : ℝ) (x : ℝ × ℝ) :
    hyperbolicOp waveA waveB (waveC a) (waveGamma₁ a) x = 0 := by
  rw [hyperbolicOp_wave_eq, partialX₁X₁_apply, partialX₂X₂_apply,
    partialX₁_waveGamma₁_eq, partialX₂_waveGamma₁_eq]
  simp

/-- `A γ₂ = 0` everywhere for the second wave characteristic `γ₂(x₁, x₂) = x₂ + a x₁`. -/
theorem hyperbolicOp_wave_gamma₂ (a : ℝ) (x : ℝ × ℝ) :
    hyperbolicOp waveA waveB (waveC a) (waveGamma₂ a) x = 0 := by
  rw [hyperbolicOp_wave_eq, partialX₁X₁_apply, partialX₂X₂_apply,
    partialX₁_waveGamma₂_eq, partialX₂_waveGamma₂_eq]
  simp

/-- Transformed mixed coefficient `β = -4 a²` for the wave equation. -/
theorem betaCoeff_wave (a : ℝ) (x : ℝ × ℝ) :
    betaCoeff waveA waveB (waveC a) (waveGamma₁ a) (waveGamma₂ a) x = -4 * a ^ 2 := by
  simp only [betaCoeff_apply, waveA_apply, waveB_apply, waveC_apply,
    partialX₁_waveGamma₁_eq, partialX₂_waveGamma₁_eq,
    partialX₁_waveGamma₂_eq, partialX₂_waveGamma₂_eq]
  ring

/-- Transformed normalized kernel `K̃(z, p, q, r) = -(4 a²)⁻¹ f(γ⁻¹(z), (p, q, r))`
for the wave equation. -/
theorem kernelKTilde_wave (a : ℝ) (f : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ)
    (z : ℝ × ℝ) (p q r : ℝ) :
    kernelKTilde waveA waveB (waveC a) f (waveGamma₁ a) (waveGamma₂ a) (waveGammaInv a)
      z p q r = -(4 * a ^ 2)⁻¹ * f (waveGammaInv a z, (p, q, r)) := by
  rw [kernelKTilde_apply, kernelK_apply, betaCoeff_wave,
    hyperbolicOp_wave_gamma₁, hyperbolicOp_wave_gamma₂]
  simp only [zero_mul, sub_zero]
  rw [show (-4 * a ^ 2 : ℝ) = -(4 * a ^ 2) by ring, inv_neg]

end WavePackage

/-! ### Section 5.1.1: Parallelogram identity for the wave equation (Eq. (5.1)) -/

section ParallelogramIdentity

/-- **Eq. (5.1) (Oriented parallelogram identity for the wave equation)**:
for any `0 < a`, open set `Ω`, `C²` solution `u` of `∂_{x₁}² u - a² ∂_{x₂}² u = 0` on `Ω`, and
any real numbers `l₁, l₂, r₁, r₂` whose characteristic rectangle maps via `waveGammaInv a` into `Ω`,
`u((r₁ - l₁)/(2a), (l₁ + r₁)/2) - u((r₂ - l₁)/(2a), (l₁ + r₂)/2) +`
`u((r₂ - l₂)/(2a), (l₂ + r₂)/2) - u((r₁ - l₂)/(2a), (l₂ + r₁)/2) = 0`. -/
theorem wave_parallelogram_identity_oriented {a : ℝ} {Ω : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    {l₁ l₂ r₁ r₂ : ℝ} (ha : 0 < a) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hu_pde : ∀ x ∈ Ω, partialX₁X₁ u x - a ^ 2 * partialX₂X₂ u x = 0)
    (hrect : waveGammaInv a '' (uIcc l₁ l₂ ×ˢ uIcc r₁ r₂) ⊆ Ω) :
    u ((r₁ - l₁) / (2 * a), (l₁ + r₁) / 2) - u ((r₂ - l₁) / (2 * a), (l₁ + r₂) / 2) +
        u ((r₂ - l₂) / (2 * a), (l₂ + r₂) / 2) - u ((r₁ - l₂) / (2 * a), (l₂ + r₁) / 2) = 0 := by
  let Ω' : Set (ℝ × ℝ) := waveGammaInv a ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (contDiff_waveGammaInv a).continuous
  have hfwd : MapsTo (fun x ↦ (waveGamma₁ a x, waveGamma₂ a x)) Ω Ω' := by
    intro x hx
    change waveGammaInv a (waveGamma₁ a x, waveGamma₂ a x) ∈ Ω
    rwa [waveGamma_leftInv ha.ne' x]
  have hinv : MapsTo (waveGammaInv a) Ω' Ω := fun _ hz ↦ hz
  have hd := isCharDiffeoOn_wave ha hΩ hΩ' hfwd hinv
  have hsol : IsSemilinearSolution waveA waveB (waveC a) (fun _ ↦ 0) u Ω := by
    rw [isSemilinearSolution_iff]
    intro x hx
    rw [hyperbolicOp_wave_eq]
    exact hu_pde x hx
  have hrect' : uIcc l₁ l₂ ×ˢ uIcc r₁ r₂ ⊆ Ω' := fun z hz ↦ hrect ⟨z, hz, rfl⟩
  have hthm := theorem_4_1_oriented (isHyperbolicOn_wave ha Ω)
    (isCharacteristicOn_wave₁ a Ω) (isCharacteristicOn_wave₂ a Ω) hd hu hsol hrect'
  simp only [waveGammaInv_apply, kernelKTilde_wave, mul_zero, intervalIntegral.integral_zero]
    at hthm
  exact hthm

/-- **Eq. (5.1) (Parallelogram identity for the wave equation)**:
ordered version (`l₁ ≤ l₂`, `r₁ ≤ r₂`) derived via `theorem_4_1`. -/
theorem wave_parallelogram_identity {a : ℝ} {Ω : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    {l₁ l₂ r₁ r₂ : ℝ} (ha : 0 < a) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hu_pde : ∀ x ∈ Ω, partialX₁X₁ u x - a ^ 2 * partialX₂X₂ u x = 0)
    (hl : l₁ ≤ l₂) (hr : r₁ ≤ r₂)
    (hrect : waveGammaInv a '' (Icc l₁ l₂ ×ˢ Icc r₁ r₂) ⊆ Ω) :
    u ((r₁ - l₁) / (2 * a), (l₁ + r₁) / 2) - u ((r₂ - l₁) / (2 * a), (l₁ + r₂) / 2) +
        u ((r₂ - l₂) / (2 * a), (l₂ + r₂) / 2) - u ((r₁ - l₂) / (2 * a), (l₂ + r₁) / 2) = 0 := by
  have hrect_u : waveGammaInv a '' (uIcc l₁ l₂ ×ˢ uIcc r₁ r₂) ⊆ Ω := by
    rwa [uIcc_of_le hl, uIcc_of_le hr]
  exact wave_parallelogram_identity_oriented ha hΩ hu hu_pde hrect_u

end ParallelogramIdentity

/-! ### Section 5.1.2: Goursat problem for the wave equation (Eq. (5.2)) -/

section GoursatProblem

/-- Closed characteristic cone `{(x₁, x₂) | 0 ≤ x₁ ∧ -a x₁ ≤ x₂ ∧ x₂ ≤ a x₁}` for the
Goursat problem (5.2). -/
def goursatCone (a : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ -a * x.1 ≤ x.2 ∧ x.2 ≤ a * x.1}

/-- Open characteristic cone `{(x₁, x₂) | 0 < x₁ ∧ -a x₁ < x₂ ∧ x₂ < a x₁}` for the
Goursat problem (5.2). -/
def openGoursatCone (a : ℝ) : Set (ℝ × ℝ) :=
  {x | 0 < x.1 ∧ -a * x.1 < x.2 ∧ x.2 < a * x.1}

@[simp]
theorem mem_goursatCone_iff (a : ℝ) (x : ℝ × ℝ) :
    x ∈ goursatCone a ↔ 0 ≤ x.1 ∧ -a * x.1 ≤ x.2 ∧ x.2 ≤ a * x.1 := by
  rfl

@[simp]
theorem mem_openGoursatCone_iff (a : ℝ) (x : ℝ × ℝ) :
    x ∈ openGoursatCone a ↔ 0 < x.1 ∧ -a * x.1 < x.2 ∧ x.2 < a * x.1 := by
  rfl

/-- Explicit solution formula for the Goursat problem (5.2):
`u(x₁, x₂) = φ₁((a x₁ + x₂)/(2a)) + φ₂((a x₁ - x₂)/(2a)) - φ₁(0) -`
`(4 a²)⁻¹ ∫₀^{x₂ - a x₁} dy₁ ∫₀^{x₂ + a x₁} f(γ⁻¹(y₁, y₂)) dy₂`. -/
def waveGoursatSol (a : ℝ) (f : ℝ × ℝ → ℝ) (φ₁ φ₂ : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  φ₁ ((a * x.1 + x.2) / (2 * a)) + φ₂ ((a * x.1 - x.2) / (2 * a)) - φ₁ 0 -
    (4 * a ^ 2)⁻¹ *
      ∫ y₁ in (0 : ℝ)..(x.2 - a * x.1),
        ∫ y₂ in (0 : ℝ)..(x.2 + a * x.1), f (waveGammaInv a (y₁, y₂))

theorem waveGoursatSol_def (a : ℝ) (f : ℝ × ℝ → ℝ) (φ₁ φ₂ : ℝ → ℝ) :
    waveGoursatSol a f φ₁ φ₂ = fun x ↦
      φ₁ ((a * x.1 + x.2) / (2 * a)) + φ₂ ((a * x.1 - x.2) / (2 * a)) - φ₁ 0 -
        (4 * a ^ 2)⁻¹ *
          ∫ y₁ in (0 : ℝ)..(x.2 - a * x.1),
            ∫ y₂ in (0 : ℝ)..(x.2 + a * x.1), f (waveGammaInv a (y₁, y₂)) := by
  rfl

@[simp]
theorem waveGoursatSol_apply (a : ℝ) (f : ℝ × ℝ → ℝ) (φ₁ φ₂ : ℝ → ℝ) (x : ℝ × ℝ) :
    waveGoursatSol a f φ₁ φ₂ x =
      φ₁ ((a * x.1 + x.2) / (2 * a)) + φ₂ ((a * x.1 - x.2) / (2 * a)) - φ₁ 0 -
        (4 * a ^ 2)⁻¹ *
          ∫ y₁ in (0 : ℝ)..(x.2 - a * x.1),
            ∫ y₂ in (0 : ℝ)..(x.2 + a * x.1), f (waveGammaInv a (y₁, y₂)) := by
  rfl

/-- `openGoursatCone a` is open. -/
theorem isOpen_openGoursatCone (a : ℝ) : IsOpen (openGoursatCone a) := by
  have h1 : IsOpen {x : ℝ × ℝ | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {x : ℝ × ℝ | -a * x.1 < x.2} :=
    isOpen_lt (continuous_const.mul continuous_fst) continuous_snd
  have h3 : IsOpen {x : ℝ × ℝ | x.2 < a * x.1} :=
    isOpen_lt continuous_snd (continuous_const.mul continuous_fst)
  have heq : openGoursatCone a =
      {x : ℝ × ℝ | 0 < x.1} ∩ ({x : ℝ × ℝ | -a * x.1 < x.2} ∩ {x : ℝ × ℝ | x.2 < a * x.1}) := by
    ext x
    simp [mem_openGoursatCone_iff, Set.mem_ofPred_eq]
  rw [heq]
  exact h1.inter (h2.inter h3)

/-- `openGoursatCone a ⊆ goursatCone a`. -/
theorem openGoursatCone_subset_goursatCone (a : ℝ) :
    openGoursatCone a ⊆ goursatCone a := by
  intro x hx
  rw [mem_openGoursatCone_iff] at hx
  rw [mem_goursatCone_iff]
  exact ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

/-- `goursatCone a` lies in the closure of `openGoursatCone a` when `0 < a`. -/
theorem goursatCone_subset_closure_openGoursatCone {a : ℝ} (ha : 0 < a) :
    goursatCone a ⊆ closure (openGoursatCone a) := by
  intro x hx
  rw [mem_goursatCone_iff] at hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(x.1 + ε / 2, x.2), ?_, ?_⟩
  · rw [mem_openGoursatCone_iff]
    refine ⟨by linarith [hx.1], ?_, ?_⟩
    · nlinarith [hx.2.1]
    · nlinarith [hx.2.2]
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
      sub_add_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
    exact max_lt (by linarith) hε

private lemma mapsTo_waveGamma_goursatCone (a : ℝ) :
    MapsTo (fun x ↦ (waveGamma₁ a x, waveGamma₂ a x)) (goursatCone a) (Iic 0 ×ˢ Ici 0) := by
  intro x hx
  rw [mem_goursatCone_iff] at hx
  refine ⟨?_, ?_⟩ <;> simp only [waveGamma₁_apply, waveGamma₂_apply, mem_Iic, mem_Ici] <;>
    linarith [hx.2.1, hx.2.2]

private lemma mapsTo_waveGamma_openGoursatCone (a : ℝ) :
    MapsTo (fun x ↦ (waveGamma₁ a x, waveGamma₂ a x)) (openGoursatCone a) (Iio 0 ×ˢ Ioi 0) := by
  intro x hx
  rw [mem_openGoursatCone_iff] at hx
  refine ⟨?_, ?_⟩ <;> simp only [waveGamma₁_apply, waveGamma₂_apply, mem_Iio, mem_Ioi] <;>
    linarith [hx.2.1, hx.2.2]

private lemma mapsTo_waveGammaInv_goursatCone {a : ℝ} (ha : 0 < a) :
    MapsTo (waveGammaInv a) (Iic 0 ×ˢ Ici 0) (goursatCone a) := by
  rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
  rw [mem_Iic] at hy₁
  rw [mem_Ici] at hy₂
  rw [mem_goursatCone_iff, waveGammaInv_apply]
  refine ⟨div_nonneg (sub_nonneg.mpr (hy₁.trans hy₂)) (by linarith), ?_, ?_⟩
  · have h1 : -a * ((y₂ - y₁) / (2 * a)) = (y₁ - y₂) / 2 := by
      field_simp [ha.ne']
      ring
    rw [h1]
    linarith
  · have h2 : a * ((y₂ - y₁) / (2 * a)) = (y₂ - y₁) / 2 := by field_simp [ha.ne']
    rw [h2]
    linarith

private lemma mapsTo_waveGammaInv_openGoursatCone {a : ℝ} (ha : 0 < a) :
    MapsTo (waveGammaInv a) (Iio 0 ×ˢ Ioi 0) (openGoursatCone a) := by
  rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
  rw [mem_Iio] at hy₁
  rw [mem_Ioi] at hy₂
  rw [mem_openGoursatCone_iff, waveGammaInv_apply]
  refine ⟨div_pos (sub_pos.mpr (hy₁.trans hy₂)) (by linarith), ?_, ?_⟩
  · have h1 : -a * ((y₂ - y₁) / (2 * a)) = (y₁ - y₂) / 2 := by
      field_simp [ha.ne']
      ring
    rw [h1]
    linarith
  · have h2 : a * ((y₂ - y₁) / (2 * a)) = (y₂ - y₁) / 2 := by field_simp [ha.ne']
    rw [h2]
    linarith

/-- **Section 5.1.2 (Eq. (5.2) uniqueness / representation via Eq. (4.1))**:
any function `u` continuous on `goursatCone a`, `C²` on `openGoursatCone a`, solving
`∂_{x₁}² u - a² ∂_{x₂}² u = f` on `openGoursatCone a`, and satisfying the Goursat boundary
conditions `u(x₁, a x₁) = φ₁(x₁)` and `u(x₁, -a x₁) = φ₂(x₁)` for `x₁ > 0` equals
`waveGoursatSol a f φ₁ φ₂` on all of `goursatCone a`. -/
theorem waveGoursat_representation {a : ℝ} {f : ℝ × ℝ → ℝ} {φ₁ φ₂ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (ha : 0 < a)
    (hf : ContinuousOn f (goursatCone a))
    (hφ₁ : ContinuousOn φ₁ (Ici 0)) (hφ₂ : ContinuousOn φ₂ (Ici 0))
    (hφ0 : φ₁ 0 = φ₂ 0)
    (hu_cont : ContinuousOn u (goursatCone a))
    (hu_smooth : ContDiffOn ℝ 2 u (openGoursatCone a))
    (hu_pde : ∀ x ∈ openGoursatCone a, partialX₁X₁ u x - a ^ 2 * partialX₂X₂ u x = f x)
    (hu_bc₁ : ∀ x₁ > 0, u (x₁, a * x₁) = φ₁ x₁)
    (hu_bc₂ : ∀ x₁ > 0, u (x₁, -a * x₁) = φ₂ x₁) :
    ∀ x ∈ goursatCone a, u x = waveGoursatSol a f φ₁ φ₂ x := by
  have hu0 : u (0, 0) = φ₁ 0 := by
    have h_line_cont : Tendsto (fun t : ℝ ↦ (t, -a * t)) (𝓝[Ioi 0] 0)
        (𝓝[goursatCone a] (0, 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ ↦ (t, -a * t)) :=
          continuous_id.prodMk (continuous_const.mul continuous_id)
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      · refine eventually_mem_nhdsWithin.mono fun t ht ↦ ?_
        rw [mem_goursatCone_iff]
        have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
        exact ⟨ht0, le_rfl, by nlinarith⟩
    have h_lim_u : Tendsto (fun t : ℝ ↦ u (t, -a * t)) (𝓝[Ioi 0] 0) (𝓝 (u (0, 0))) :=
      (hu_cont (0, 0) (by rw [mem_goursatCone_iff]; norm_num)).tendsto.comp h_line_cont
    have h_lim_φ : Tendsto φ₂ (𝓝[Ioi 0] 0) (𝓝 (φ₂ 0)) :=
      (hφ₂ 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have h_eq : (fun t : ℝ ↦ u (t, -a * t)) =ᶠ[𝓝[Ioi 0] 0] φ₂ :=
      eventually_mem_nhdsWithin.mono fun t ht ↦ hu_bc₂ t ht
    exact (tendsto_nhds_unique (h_lim_u.congr' h_eq) h_lim_φ).trans hφ0.symm
  have h_open : ∀ x ∈ openGoursatCone a, u x = waveGoursatSol a f φ₁ φ₂ x := by
    intro x hx
    have hx' := hx
    rw [mem_openGoursatCone_iff] at hx'
    let l₁ : ℝ := x.2 - a * x.1
    let r₂ : ℝ := x.2 + a * x.1
    have hl : l₁ < 0 := by dsimp [l₁]; linarith [hx'.2.2]
    have hr : 0 < r₂ := by dsimp [r₂]; linarith [hx'.2.1]
    let v : ℝ × ℝ → ℝ := u ∘ waveGammaInv a
    let W : ℝ × ℝ → ℝ := fun z ↦ -(4 * a ^ 2)⁻¹ * f (waveGammaInv a z)
    have hrect_sub : Icc l₁ 0 ×ˢ Icc 0 r₂ ⊆ Iic 0 ×ˢ Ici 0 :=
      Set.prod_mono Icc_subset_Iic_self Icc_subset_Ici_self
    have hv_cont : ContinuousOn v (Icc l₁ 0 ×ˢ Icc 0 r₂) :=
      hu_cont.comp (contDiff_waveGammaInv a).continuous.continuousOn
        ((mapsTo_waveGammaInv_goursatCone ha).mono_left hrect_sub)
    have hW_cont : ContinuousOn W (Icc l₁ 0 ×ˢ Icc 0 r₂) :=
      continuousOn_const.mul (hf.comp (contDiff_waveGammaInv a).continuous.continuousOn
        ((mapsTo_waveGammaInv_goursatCone ha).mono_left hrect_sub))
    have hopen_sub : Ioo l₁ 0 ×ˢ Ioo 0 r₂ ⊆ Iio 0 ×ˢ Ioi 0 :=
      Set.prod_mono Ioo_subset_Iio_self Ioo_subset_Ioi_self
    have hv_smooth : ContDiffOn ℝ 2 v (Ioo l₁ 0 ×ˢ Ioo 0 r₂) :=
      hu_smooth.comp (contDiff_waveGammaInv a).contDiffOn
        ((mapsTo_waveGammaInv_openGoursatCone ha).mono_left hopen_sub)
    have hd : IsCharDiffeoOn (waveGamma₁ a) (waveGamma₂ a) (waveGammaInv a)
        (openGoursatCone a) (Iio 0 ×ˢ Ioi 0) :=
      isCharDiffeoOn_wave ha (isOpen_openGoursatCone a) (isOpen_Iio.prod isOpen_Ioi)
        (mapsTo_waveGamma_openGoursatCone a) (mapsTo_waveGammaInv_openGoursatCone ha)
    have hv_pde : ∀ z ∈ Ioo l₁ 0 ×ˢ Ioo 0 r₂, partialX₁X₂ v z = W z := by
      intro z hz
      have hz' : z ∈ Iio 0 ×ˢ Ioi 0 := hopen_sub hz
      have hxz : waveGammaInv a z ∈ openGoursatCone a := mapsTo_waveGammaInv_openGoursatCone ha hz'
      have hcomp := hyperbolicOp_comp_eq (isCharacteristicOn_wave₁ a (openGoursatCone a))
        (isCharacteristicOn_wave₂ a (openGoursatCone a)) hd hu_smooth hxz
      rw [waveGamma_rightInv ha.ne' z, hyperbolicOp_wave_eq, hu_pde _ hxz, betaCoeff_wave,
        hyperbolicOp_wave_gamma₁, hyperbolicOp_wave_gamma₂, zero_mul, zero_mul, add_zero, add_zero]
        at hcomp
      have ha4 : (-4 * a ^ 2 : ℝ) ≠ 0 := by nlinarith [sq_pos_of_pos ha]
      have hmul : partialX₁X₂ v z = (-4 * a ^ 2)⁻¹ * f (waveGammaInv a z) := by
        calc partialX₁X₂ v z
            = (-4 * a ^ 2)⁻¹ * (-4 * a ^ 2 * partialX₁X₂ v z) := by
                rw [← mul_assoc, inv_mul_cancel₀ ha4, one_mul]
          _ = (-4 * a ^ 2)⁻¹ * f (waveGammaInv a z) := by rw [← hcomp]
      rw [hmul, show (-4 * a ^ 2 : ℝ) = -(4 * a ^ 2) by ring, inv_neg]
    have hrect := theorem_4_1_rect_boundary hl hr hv_cont hW_cont hv_smooth hv_pde
    have hv_l10 : v (l₁, 0) = φ₂ ((a * x.1 - x.2) / (2 * a)) := by
      have hpos : 0 < (a * x.1 - x.2) / (2 * a) := div_pos (by linarith [hx'.2.2]) (by linarith)
      have hpt : waveGammaInv a (l₁, 0) =
          ((a * x.1 - x.2) / (2 * a), -a * ((a * x.1 - x.2) / (2 * a))) := by
        simp only [waveGammaInv_apply, l₁]
        ext <;> field_simp [ha.ne'] <;> ring
      change u (waveGammaInv a (l₁, 0)) = _
      rw [hpt, hu_bc₂ _ hpos]
    have hv_0r2 : v (0, r₂) = φ₁ ((a * x.1 + x.2) / (2 * a)) := by
      have hpos : 0 < (a * x.1 + x.2) / (2 * a) := div_pos (by linarith [hx'.2.1]) (by linarith)
      have hpt : waveGammaInv a (0, r₂) =
          ((a * x.1 + x.2) / (2 * a), a * ((a * x.1 + x.2) / (2 * a))) := by
        simp only [waveGammaInv_apply, r₂]
        ext <;> field_simp [ha.ne'] <;> ring
      change u (waveGammaInv a (0, r₂)) = _
      rw [hpt, hu_bc₁ _ hpos]
    have hv_l1r2 : v (l₁, r₂) = u x := by
      have hpt : waveGammaInv a (l₁, r₂) = x := by
        simp only [l₁, r₂]
        exact waveGamma_leftInv ha.ne' x
      change u (waveGammaInv a (l₁, r₂)) = u x
      rw [hpt]
    have hv_00 : v (0, 0) = φ₁ 0 := by
      have hpt : waveGammaInv a (0, 0) = (0, 0) := by simp
      change u (waveGammaInv a (0, 0)) = φ₁ 0
      rw [hpt, hu0]
    have hint_eq : (∫ y₁ in l₁..0, ∫ y₂ in 0..r₂, W (y₁, y₂)) =
        (4 * a ^ 2)⁻¹ * ∫ y₁ in 0..l₁, ∫ y₂ in 0..r₂, f (waveGammaInv a (y₁, y₂)) := by
      have hswap : (∫ y₁ in l₁..0, ∫ y₂ in 0..r₂, W (y₁, y₂)) =
          -∫ y₁ in 0..l₁, ∫ y₂ in 0..r₂, W (y₁, y₂) := intervalIntegral.integral_symm 0 l₁
      rw [hswap]
      have hinner : ∀ y₁ : ℝ, (∫ y₂ in 0..r₂, W (y₁, y₂)) =
          -(4 * a ^ 2)⁻¹ * ∫ y₂ in 0..r₂, f (waveGammaInv a (y₁, y₂)) := fun y₁ ↦
        intervalIntegral.integral_const_mul (-(4 * a ^ 2)⁻¹) fun y₂ ↦ f (waveGammaInv a (y₁, y₂))
      simp_rw [hinner, intervalIntegral.integral_const_mul]
      ring
    rw [hv_l10, hv_0r2, hv_l1r2, hv_00, hint_eq] at hrect
    rw [waveGoursatSol_apply]
    linarith [hrect]
  have hsol_cont : ContinuousOn (waveGoursatSol a f φ₁ φ₂) (goursatCone a) := by
    have hIc : Convex ℝ (Iic (0 : ℝ)) := convex_Iic 0
    have hIi : (interior (Iic (0 : ℝ))).Nonempty := ⟨-1, by simp⟩
    have hJc : Convex ℝ (Ici (0 : ℝ)) := convex_Ici 0
    have hJi : (interior (Ici (0 : ℝ))).Nonempty := ⟨1, by simp⟩
    have hF_cont : ContinuousOn (fun z ↦ f (waveGammaInv a z)) (Iic 0 ×ˢ Ici 0) :=
      hf.comp (contDiff_waveGammaInv a).continuous.continuousOn (mapsTo_waveGammaInv_goursatCone ha)
    have hR_cont : ContinuousOn
        (fun y : ℝ × ℝ ↦ ∫ z₁ in (0 : ℝ)..y.1, ∫ z₂ in (0 : ℝ)..y.2, f (waveGammaInv a (z₁, z₂)))
        (Iic 0 ×ˢ Ici 0) :=
      (contDiffOn_one_rectIntegral hIc hIi hJc hJi
        (mem_Iic.mpr le_rfl) (mem_Ici.mpr le_rfl) hF_cont).continuousOn
    have hR_cone : ContinuousOn (fun x : ℝ × ℝ ↦
        ∫ y₁ in (0 : ℝ)..(x.2 - a * x.1),
          ∫ y₂ in (0 : ℝ)..(x.2 + a * x.1), f (waveGammaInv a (y₁, y₂))) (goursatCone a) :=
      hR_cont.comp ((contDiff_waveGamma a).continuous.continuousOn) (mapsTo_waveGamma_goursatCone a)
    have h1_cont : ContinuousOn (fun x : ℝ × ℝ ↦ φ₁ ((a * x.1 + x.2) / (2 * a)))
        (goursatCone a) := by
      refine hφ₁.comp (((continuous_const.mul continuous_fst).add continuous_snd).div_const
        (2 * a)).continuousOn fun x hx ↦ ?_
      rw [mem_goursatCone_iff] at hx
      rw [mem_Ici]
      exact div_nonneg (by linarith [hx.2.1]) (by linarith)
    have h2_cont : ContinuousOn (fun x : ℝ × ℝ ↦ φ₂ ((a * x.1 - x.2) / (2 * a)))
        (goursatCone a) := by
      refine hφ₂.comp (((continuous_const.mul continuous_fst).sub continuous_snd).div_const
        (2 * a)).continuousOn fun x hx ↦ ?_
      rw [mem_goursatCone_iff] at hx
      rw [mem_Ici]
      exact div_nonneg (by linarith [hx.2.2]) (by linarith)
    have heq : EqOn (waveGoursatSol a f φ₁ φ₂) (fun x : ℝ × ℝ ↦
        φ₁ ((a * x.1 + x.2) / (2 * a)) + φ₂ ((a * x.1 - x.2) / (2 * a)) - φ₁ 0 -
          (4 * a ^ 2)⁻¹ *
            ∫ y₁ in (0 : ℝ)..(x.2 - a * x.1),
              ∫ y₂ in (0 : ℝ)..(x.2 + a * x.1), f (waveGammaInv a (y₁, y₂))) (goursatCone a) :=
      fun x _ ↦ waveGoursatSol_apply a f φ₁ φ₂ x
    exact ((((h1_cont.add h2_cont).sub continuousOn_const).sub
      (continuousOn_const.mul hR_cone))).congr heq
  exact Set.EqOn.of_subset_closure h_open hu_cont hsol_cont
    (openGoursatCone_subset_goursatCone a) (goursatCone_subset_closure_openGoursatCone ha)

/-- Boundary values of `waveGoursatSol` along `x₂ = a x₁` and `x₂ = -a x₁` (`x₁ ≥ 0`). -/
theorem waveGoursatSol_boundary {a : ℝ} {f : ℝ × ℝ → ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (ha : 0 < a) (hφ0 : φ₁ 0 = φ₂ 0) {x₁ : ℝ} :
    waveGoursatSol a f φ₁ φ₂ (x₁, a * x₁) = φ₁ x₁ ∧
      waveGoursatSol a f φ₁ φ₂ (x₁, -a * x₁) = φ₂ x₁ := by
  constructor
  · simp only [waveGoursatSol_apply, sub_self, intervalIntegral.integral_same, mul_zero,
      sub_zero, zero_div]
    have h1 : (a * x₁ + a * x₁) / (2 * a) = x₁ := by
      rw [show a * x₁ + a * x₁ = 2 * a * x₁ by ring, mul_div_cancel_left₀ _ (by positivity)]
    rw [h1, ← hφ0]
    ring
  · have h0 : -a * x₁ + a * x₁ = 0 := by ring
    rw [waveGoursatSol_apply]
    dsimp only
    rw [h0]
    simp only [intervalIntegral.integral_same, intervalIntegral.integral_zero,
      mul_zero, sub_zero]
    have h1 : (a * x₁ + -a * x₁) / (2 * a) = 0 := by simp
    have h2 : (a * x₁ - -a * x₁) / (2 * a) = x₁ := by
      rw [show a * x₁ - -a * x₁ = 2 * a * x₁ by ring, mul_div_cancel_left₀ _ (by positivity)]
    rw [h1, h2, hφ0]
    ring

/-- **Section 5.1.2 (Eq. (5.2) classical `C²` solution)**:
for `0 < a`, `f ∈ C¹(goursatCone a)`, `φ₁, φ₂ ∈ C²([0, ∞))` with `φ₁(0) = φ₂(0)`, the explicit
function `u = waveGoursatSol a f φ₁ φ₂` belongs to `C²(goursatCone a)`, solves
`∂_{x₁}² u - a² ∂_{x₂}² u = f` on `openGoursatCone a`, and attains the characteristic boundary data
`u(x₁, a x₁) = φ₁(x₁)` and `u(x₁, -a x₁) = φ₂(x₁)` for all `x₁ ≥ 0`. -/
theorem waveGoursat_classical_solution {a : ℝ} {f : ℝ × ℝ → ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (ha : 0 < a)
    (hf : ContDiffOn ℝ 1 f (goursatCone a))
    (hφ₁ : ContDiffOn ℝ 2 φ₁ (Ici 0)) (hφ₂ : ContDiffOn ℝ 2 φ₂ (Ici 0))
    (hφ0 : φ₁ 0 = φ₂ 0) :
    ContDiffOn ℝ 2 (waveGoursatSol a f φ₁ φ₂) (goursatCone a) ∧
      (∀ x ∈ openGoursatCone a,
        partialX₁X₁ (waveGoursatSol a f φ₁ φ₂) x -
          a ^ 2 * partialX₂X₂ (waveGoursatSol a f φ₁ φ₂) x = f x) ∧
      (∀ x₁ ≥ 0,
        waveGoursatSol a f φ₁ φ₂ (x₁, a * x₁) = φ₁ x₁ ∧
          waveGoursatSol a f φ₁ φ₂ (x₁, -a * x₁) = φ₂ x₁) := by
  let F : ℝ × ℝ → ℝ := fun z ↦ f (waveGammaInv a z)
  let R : ℝ × ℝ → ℝ := fun y ↦ ∫ z₁ in (0 : ℝ)..y.1, ∫ z₂ in (0 : ℝ)..y.2, F (z₁, z₂)
  let v : ℝ × ℝ → ℝ := fun y ↦
    φ₁ (y.2 / (2 * a)) + φ₂ (-y.1 / (2 * a)) - φ₁ 0 - (4 * a ^ 2)⁻¹ * R y
  have hIc : Convex ℝ (Iic (0 : ℝ)) := convex_Iic 0
  have hIi : (interior (Iic (0 : ℝ))).Nonempty := ⟨-1, by simp⟩
  have hJc : Convex ℝ (Ici (0 : ℝ)) := convex_Ici 0
  have hJi : (interior (Ici (0 : ℝ))).Nonempty := ⟨1, by simp⟩
  have hF_c1 : ContDiffOn ℝ 1 F (Iic 0 ×ˢ Ici 0) :=
    hf.comp ((contDiff_waveGammaInv a).contDiffOn.of_le (by norm_num))
      (mapsTo_waveGammaInv_goursatCone ha)
  have hR_c2 : ContDiffOn ℝ 2 R (Iic 0 ×ˢ Ici 0) :=
    contDiffOn_two_rectIntegral hIc hIi hJc hJi
      (mem_Iic.mpr le_rfl) (mem_Ici.mpr le_rfl) hF_c1
  have hv_c2 : ContDiffOn ℝ 2 v (Iic 0 ×ˢ Ici 0) := by
    have h1 : ContDiffOn ℝ 2 (fun y : ℝ × ℝ ↦ φ₁ (y.2 / (2 * a))) (Iic 0 ×ˢ Ici 0) := by
      refine hφ₁.comp (contDiff_snd.div_const (2 * a)).contDiffOn fun y hy ↦ ?_
      exact div_nonneg (mem_Ici.mp hy.2) (by linarith)
    have h2 : ContDiffOn ℝ 2 (fun y : ℝ × ℝ ↦ φ₂ (-y.1 / (2 * a))) (Iic 0 ×ˢ Ici 0) := by
      refine hφ₂.comp (contDiff_fst.neg.div_const (2 * a)).contDiffOn fun y hy ↦ ?_
      have hy1 : y.1 ≤ 0 := mem_Iic.mp hy.1
      exact div_nonneg (by linarith) (by linarith)
    exact ((h1.add h2).sub contDiffOn_const).sub (contDiffOn_const.mul hR_c2)
  have hu_eq_v : ∀ x : ℝ × ℝ,
      waveGoursatSol a f φ₁ φ₂ x = v (waveGamma₁ a x, waveGamma₂ a x) := by
    intro x
    simp only [waveGoursatSol_apply, v, R, F, waveGamma₁_apply, waveGamma₂_apply]
    have h1 : (a * x.1 + x.2) / (2 * a) = (x.2 + a * x.1) / (2 * a) := by ring
    have h2 : (a * x.1 - x.2) / (2 * a) = -(x.2 - a * x.1) / (2 * a) := by ring
    rw [h1, h2]
  have hu_c2 : ContDiffOn ℝ 2 (waveGoursatSol a f φ₁ φ₂) (goursatCone a) := by
    have hcomp : ContDiffOn ℝ 2 (fun x : ℝ × ℝ ↦ v (waveGamma₁ a x, waveGamma₂ a x))
        (goursatCone a) :=
      hv_c2.comp (contDiff_waveGamma a).contDiffOn (mapsTo_waveGamma_goursatCone a)
    exact hcomp.congr fun x _ ↦ hu_eq_v x
  refine ⟨hu_c2, ?_, fun x₁ _ ↦ waveGoursatSol_boundary ha hφ0⟩
  have hopen_quad : IsOpen (Iio (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Iio.prod isOpen_Ioi
  have hquad_sub : Iio (0 : ℝ) ×ˢ Ioi (0 : ℝ) ⊆ Iic 0 ×ˢ Ici 0 :=
    Set.prod_mono Iio_subset_Iic_self Ioi_subset_Ici_self
  have hv_open_c2 : ContDiffOn ℝ 2 v (Iio 0 ×ˢ Ioi 0) := hv_c2.mono hquad_sub
  have hv_partial2 : ∀ z ∈ Iio (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      partialX₂ v z =
        deriv φ₁ (z.2 / (2 * a)) * (2 * a)⁻¹ -
          (4 * a ^ 2)⁻¹ * ∫ z₁ in (0 : ℝ)..z.1, F (z₁, z.2) := by
    intro z hz
    have hz1 : z.1 < 0 := mem_Iio.mp hz.1
    have hz2 : 0 < z.2 := mem_Ioi.mp hz.2
    have h_arg1 : z.2 / (2 * a) ∈ Ioi 0 := div_pos hz2 (by linarith)
    have h_arg2 : -z.1 / (2 * a) ∈ Ioi 0 := div_pos (by linarith) (by linarith)
    have hφ₁_at : ContDiffAt ℝ 2 φ₁ (z.2 / (2 * a)) :=
      (hφ₁.mono Ioi_subset_Ici_self).contDiffAt (isOpen_Ioi.mem_nhds h_arg1)
    have hφ₂_at : ContDiffAt ℝ 2 φ₂ (-z.1 / (2 * a)) :=
      (hφ₂.mono Ioi_subset_Ici_self).contDiffAt (isOpen_Ioi.mem_nhds h_arg2)
    have hd1 : HasFDerivAt (fun w : ℝ × ℝ ↦ φ₁ (w.2 / (2 * a)))
        ((deriv φ₁ (z.2 / (2 * a)) * (2 * a)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      have hlin : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 / (2 * a))
          ((2 * a)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
        have h' := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).mul_const (2 * a)⁻¹
        have hfun : (fun w : ℝ × ℝ ↦ w.2 / (2 * a)) = fun w ↦ w.2 * (2 * a)⁻¹ :=
          funext fun w ↦ div_eq_mul_inv w.2 (2 * a)
        rw [hfun]
        exact h'.congr_fderiv (by ext <;> simp)
      have hc := (hφ₁_at.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt z hlin
      exact hc.congr_fderiv (by ext <;> simp [mul_comm])
    have hd2 : HasFDerivAt (fun w : ℝ × ℝ ↦ φ₂ (-w.1 / (2 * a)))
        ((deriv φ₂ (-z.1 / (2 * a)) * (-(2 * a)⁻¹)) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
      have hlin : HasFDerivAt (fun w : ℝ × ℝ ↦ -w.1 / (2 * a))
          ((-(2 * a)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
        have h' := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fun_neg).mul_const (2 * a)⁻¹
        have hfun : (fun w : ℝ × ℝ ↦ -w.1 / (2 * a)) = fun w ↦ -w.1 * (2 * a)⁻¹ :=
          funext fun w ↦ div_eq_mul_inv (-w.1) (2 * a)
        rw [hfun]
        exact h'.congr_fderiv (by ext <;> simp)
      have hc := (hφ₂_at.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt z hlin
      exact hc.congr_fderiv (by ext <;> simp [mul_comm])
    have hdR_within := hasFDerivWithinAt_rectIntegral hIc hIi hJc hJi
      (mem_Iic.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr (le_refl (0 : ℝ))) hF_c1.continuousOn
      (hquad_sub hz)
    have hdR : HasFDerivAt R
        ((∫ z₂ in (0 : ℝ)..z.2, F (z.1, z₂)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (∫ z₁ in (0 : ℝ)..z.1, F (z₁, z.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
      hdR_within.hasFDerivAt (mem_interior_iff_mem_nhds.mp
        (interior_maximal hquad_sub hopen_quad hz))
    have hdv : HasFDerivAt v
        (((deriv φ₁ (z.2 / (2 * a)) * (2 * a)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (deriv φ₂ (-z.1 / (2 * a)) * (-(2 * a)⁻¹)) • ContinuousLinearMap.fst ℝ ℝ ℝ) -
          (4 * a ^ 2)⁻¹ • ((∫ z₂ in (0 : ℝ)..z.2, F (z.1, z₂)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (∫ z₁ in (0 : ℝ)..z.1, F (z₁, z.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
      (((hd1.fun_add hd2).fun_sub (hasFDerivAt_const _ _)).fun_sub
        (hdR.const_mul (4 * a ^ 2)⁻¹)).congr_fderiv (by ext <;> simp)
    rw [partialX₂_apply, hdv.fderiv]
    simp
  have hv_pde : ∀ y ∈ Iio (0 : ℝ) ×ˢ Ioi (0 : ℝ), partialX₁X₂ v y = -(4 * a ^ 2)⁻¹ * F y := by
    intro y hy
    have hy1 : y.1 < 0 := mem_Iio.mp hy.1
    have hy2 : 0 < y.2 := mem_Ioi.mp hy.2
    have hF_slice : ContinuousOn (fun t : ℝ ↦ F (t, y.2)) (Iic 0) :=
      hF_c1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht ↦ ⟨ht, hy2.le⟩
    have hint_within : HasDerivWithinAt (fun t : ℝ ↦ ∫ z₁ in (0 : ℝ)..t, F (z₁, y.2))
        (F (y.1, y.2)) (Iic 0) y.1 :=
      intervalIntegral_hasDerivWithinAt_of_convex hIc hIi (mem_Iic.mpr le_rfl) hy1.le hF_slice
    have hint_at : HasDerivAt (fun t : ℝ ↦ ∫ z₁ in (0 : ℝ)..t, F (z₁, y.2))
        (F (y.1, y.2)) y.1 :=
      hint_within.hasDerivAt (Iic_mem_nhds hy1)
    have hrhs_at : HasDerivAt (fun t : ℝ ↦
          deriv φ₁ (y.2 / (2 * a)) * (2 * a)⁻¹ -
            (4 * a ^ 2)⁻¹ * ∫ z₁ in (0 : ℝ)..t, F (z₁, y.2))
        (-(4 * a ^ 2)⁻¹ * F (y.1, y.2)) y.1 :=
      ((hasDerivAt_const y.1 (deriv φ₁ (y.2 / (2 * a)) * (2 * a)⁻¹)).fun_sub
        (hint_at.const_mul (4 * a ^ 2)⁻¹)).congr_deriv (by ring)
    have hev : (fun t : ℝ ↦ partialX₂ v (t, y.2)) =ᶠ[𝓝 y.1]
        fun t : ℝ ↦ deriv φ₁ (y.2 / (2 * a)) * (2 * a)⁻¹ -
          (4 * a ^ 2)⁻¹ * ∫ z₁ in (0 : ℝ)..t, F (z₁, y.2) := by
      filter_upwards [Iio_mem_nhds hy1] with t ht
      exact hv_partial2 (t, y.2) ⟨ht, hy2⟩
    have hv_p2_at : DifferentiableAt ℝ (partialX₂ v) y :=
      ((contDiffOn_partialX₂ hopen_quad hv_open_c2).contDiffAt
        (hopen_quad.mem_nhds hy)).differentiableAt one_ne_zero
    have hv12_at : HasDerivAt (fun t : ℝ ↦ partialX₂ v (t, y.2)) (partialX₁X₂ v y) y.1 := by
      simpa only [partialX₁X₂_apply, partialX₁_apply] using hasDerivAt_slice_x₁ hv_p2_at
    exact hv12_at.unique (hrhs_at.congr_of_eventuallyEq hev)
  have hd : IsCharDiffeoOn (waveGamma₁ a) (waveGamma₂ a) (waveGammaInv a)
      (openGoursatCone a) (Iio 0 ×ˢ Ioi 0) :=
    isCharDiffeoOn_wave ha (isOpen_openGoursatCone a) hopen_quad
      (mapsTo_waveGamma_openGoursatCone a) (mapsTo_waveGammaInv_openGoursatCone ha)
  have hu_open_c2 : ContDiffOn ℝ 2 (waveGoursatSol a f φ₁ φ₂) (openGoursatCone a) :=
    hu_c2.mono (openGoursatCone_subset_goursatCone a)
  intro x hx
  have hcomp := hyperbolicOp_comp_eq (isCharacteristicOn_wave₁ a (openGoursatCone a))
    (isCharacteristicOn_wave₂ a (openGoursatCone a)) hd hu_open_c2 hx
  have huv_eq : (waveGoursatSol a f φ₁ φ₂) ∘ waveGammaInv a = v := by
    ext y
    dsimp only [Function.comp_def]
    rw [hu_eq_v (waveGammaInv a y), waveGamma_rightInv ha.ne' y]
  have hy_in : (waveGamma₁ a x, waveGamma₂ a x) ∈ Iio (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
    mapsTo_waveGamma_openGoursatCone a hx
  rw [hyperbolicOp_wave_eq, betaCoeff_wave, hyperbolicOp_wave_gamma₁, hyperbolicOp_wave_gamma₂,
    zero_mul, zero_mul, add_zero, add_zero, huv_eq, hv_pde _ hy_in] at hcomp
  dsimp only [F] at hcomp
  rw [waveGamma_leftInv ha.ne' x] at hcomp
  rw [hcomp]
  have ha4 : (4 * a ^ 2 : ℝ) ≠ 0 := by nlinarith [sq_pos_of_pos ha]
  field_simp [ha4]

end GoursatProblem

end Papers.arxiv_2204_09408

end
