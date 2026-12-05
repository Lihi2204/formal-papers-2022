module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Aramini, Nicolò Brizio, Stefano
   Negro, Roberto Tateo, "Deforming the ODE/IM correspondence with
   $\mathrm{T}\bar{\mathrm{T}}$", arXiv:2212.13957 (v1), https://arxiv.org/abs/2212.13957, DOI:
   https://doi.org/10.1007/JHEP03(2023)084. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2212_13957.Defs

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# The Modified Classical Sinh-Gordon Model (Section 3.0–3.2)

Formalization of Sections 3.0–3.2 of Aramini–Brizio–Negro–Tateo (`arXiv:2212.13957v1`):
mShG EoM `(3.1)` `\eqref{MShG}`, potential `(3.2)` `\eqref{p(z)}`, polar coordinates `(3.3)`, cone
asymptotics and twist-exponent map `l = 2|k| - 1/2`, linear problem `(3.4)` `\eqref{linearprob}`,
Lax pair `(3.5)` `\eqref{laxpair}`, column ansatz `(3.6)` vs Schrödinger equations `(3.7)`
`\eqref{potential1}` and `(3.8)` `\eqref{eq:uu1}`, and coordinate change `dw = √p dz`
`(3.9)`–`(3.11)` (`\eqref{eqn: w(z)}`–`\eqref{eqn:EoMs}`). Stress-energy conservation and
classical charges `(3.12)`–`(3.17)` live in `Papers.arxiv_2212_13957.ClassicalCharges`.

## Main declarations

* `mShGEoMResidual`, `IsMShGSolution`, `polarCoord`, `coneExponentOfTwist`,
  `coneExponentOfTwist_mem_Icc`, `IsMShGConeConfig`, `exists_mShGConeConfig_witness`.
* `laxL1`, `laxL2`, `laxL1Plus`, `laxL2Plus`, `laxPair_curvature_eq`,
  `laxPair_zero_curvature_iff`, `laxPairPlus_curvature_eq`.
* `psiVec1`, `psiVec2`, `psiVec1_eq_iff_schrodinger`, `psiVec2_eq_iff_schrodingerBar`,
  `psiVec1_eq_laxL1Plus_iff_schrodinger`, `psiVec2_eq_laxL2Plus_iff_schrodingerBar`,
  `eq35_eq36_incompatible_with_eq37_sign`, `erratum_eq35_vs_eq37_counterexample`.
* `shGEoMResidual`, `IsShGSolution`, `shGEoMResidual_coordChange`,
  `shGEoMResidual_coordChange_eq_zero_iff`, `log_mShGPotential_mul_conj`,
  `shGEoMResidual_coordChange_log`, `shGEoMResidual_coordChange_log_eq_zero_iff`.

## Source correspondence & errata

`main.tex` (`arXiv:2212.13957v1`), Section 3.0–3.2, `(3.1)`–`(3.11)`.
Literal `(3.5)` (`\eqref{laxpair}`) + `(3.6)` give `+ e^{± 2ϑ} p`, whereas `(3.7)`
(`\eqref{potential1}`) prints `- e^{± 2ϑ} p`; see `eq35_eq36_incompatible_with_eq37_sign`,
`erratum_eq35_vs_eq37_counterexample`, and `laxL1Plus`/`laxL2Plus`.
-/

public section
noncomputable section

open Complex Matrix TauCeti Filter MeasureTheory Set
open scoped ComplexConjugate Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2212_13957

/-! ### Wirtinger calculus helpers -/

section Helpers

private lemma conj_mem_slitPlane_iff {z : ℂ} :
    conj z ∈ Complex.slitPlane ↔ z ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]

private lemma differentiableAt_deriv_of_nhds {f : ℂ → ℂ} {w : ℂ}
    (hf : ∀ᶠ u in 𝓝 w, DifferentiableAt ℂ f u) : DifferentiableAt ℂ (deriv f) w :=
  (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (hf.filter_mono nhdsWithin_le_nhds) hf.self_of_nhds.continuousAt).deriv.differentiableAt

private lemma delZ_conj_holomorphic {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    delZ (fun w ↦ conj (f w)) z = 0 := by
  have hc := conjCLE.hasFDerivAt.comp z (hf.hasFDerivAt.restrictScalars ℝ)
  simp [delZ_def, TauCeti.wirtingerDeriv_apply,
    show fderiv ℝ (fun w ↦ conj (f w)) z = _ from hc.fderiv]
  ring_nf; rw [I_sq]; ring

private lemma delZBar_conj_holomorphic {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    delZBar (fun w ↦ conj (f w)) z = conj (deriv f z) := by
  have hc := conjCLE.hasFDerivAt.comp z (hf.hasFDerivAt.restrictScalars ℝ)
  simp [delZBar_def, TauCeti.conjWirtingerDeriv_apply,
    show fderiv ℝ (fun w ↦ conj (f w)) z = _ from hc.fderiv]
  ring_nf; rw [I_sq]; ring

private lemma delZ_pi_apply {n : ℕ} {v : ℂ → Fin n → ℂ} {z : ℂ}
    (hv : ∀ i, DifferentiableAt ℝ (fun w ↦ v w i) z) (i : Fin n) :
    delZ v z i = delZ (fun w ↦ v w i) z := by
  simp [delZ_def, TauCeti.wirtingerDeriv_apply, fderiv_pi hv]

private lemma delZBar_pi_apply {n : ℕ} {v : ℂ → Fin n → ℂ} {z : ℂ}
    (hv : ∀ i, DifferentiableAt ℝ (fun w ↦ v w i) z) (i : Fin n) :
    delZBar v z i = delZBar (fun w ↦ v w i) z := by
  simp [delZBar_def, TauCeti.conjWirtingerDeriv_apply, fderiv_pi hv]

private lemma fderiv_matrix_apply {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun w ↦ M w i j) z) (v : ℂ) (i j : Fin 2) :
    (fderiv ℝ M z v) i j = fderiv ℝ (fun w ↦ M w i j) z v := by
  let lm : (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let e := lm.mkContinuous 1 fun f ↦ by
    rw [one_mul]; exact le_of_eq (Matrix.norm_def (Matrix.of f))
  have hfM : DifferentiableAt ℝ (fun w a b ↦ M w a b) z :=
    differentiableAt_pi.mpr fun a ↦ differentiableAt_pi.mpr fun b ↦ hM a b
  have hfd : fderiv ℝ M z = e.comp (fderiv ℝ (fun w a b ↦ M w a b) z) :=
    (e.hasFDerivAt.comp z hfM.hasFDerivAt).fderiv
  rw [hfd]; change (fderiv ℝ (fun w a b ↦ M w a b) z v) i j = _
  rw [fderiv_pi (fun a ↦ differentiableAt_pi.mpr fun b ↦ hM a b), ContinuousLinearMap.pi_apply,
    fderiv_pi (fun b ↦ hM i b), ContinuousLinearMap.pi_apply]

private lemma delZ_matrix_apply {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun w ↦ M w i j) z) (i j : Fin 2) :
    delZ M z i j = delZ (fun w ↦ M w i j) z := by
  simp only [delZ_def, TauCeti.wirtingerDeriv_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, mul_one]
  exact congrArg (_ * ·) (congrArg₂ (· - ·) (fderiv_matrix_apply hM 1 i j)
    (congrArg (I * ·) (fderiv_matrix_apply hM I i j)))

private lemma delZBar_matrix_apply {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun w ↦ M w i j) z) (i j : Fin 2) :
    delZBar M z i j = delZBar (fun w ↦ M w i j) z := by
  simp only [delZBar_def, TauCeti.conjWirtingerDeriv_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, mul_one]
  exact congrArg (_ * ·) (congrArg₂ (· + ·) (fderiv_matrix_apply hM 1 i j)
    (congrArg (I * ·) (fderiv_matrix_apply hM I i j)))

end Helpers

/-! ### Modified sinh-Gordon equation of motion and cone asymptotics `(3.1)`–`(3.3)` -/

section MShGEoM

/-- Residual of the modified sinh-Gordon EoM `\eqref{MShG}`. -/
def mShGEoMResidual (α s : ℝ) (η : ℂ → ℂ) (z : ℂ) : ℂ := delZ (fun w ↦ delZBar η w) z -
  Complex.exp (2 * η z) + mShGPotential α s z * mShGPotential α s (conj z) * Complex.exp (-2 * η z)

lemma mShGEoMResidual_def : mShGEoMResidual = fun α s η z ↦ delZ (fun w ↦ delZBar η w) z -
    Complex.exp (2 * η z) +
      mShGPotential α s z * mShGPotential α s (conj z) * Complex.exp (-2 * η z) := by rfl

@[simp] lemma mShGEoMResidual_apply (α s : ℝ) (η : ℂ → ℂ) (z : ℂ) : mShGEoMResidual α s η z =
    delZ (fun w ↦ delZBar η w) z - Complex.exp (2 * η z) +
      mShGPotential α s z * mShGPotential α s (conj z) * Complex.exp (-2 * η z) := by rfl

/-- A field `η` solves the modified sinh-Gordon equation on `U` when its residual vanishes. -/
def IsMShGSolution (α s : ℝ) (η : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, mShGEoMResidual α s η z = 0

lemma isMShGSolution_def :
    IsMShGSolution = fun α s η U ↦ ∀ z ∈ U, mShGEoMResidual α s η z = 0 := by rfl

@[simp] lemma isMShGSolution_iff (α s : ℝ) (η : ℂ → ℂ) (U : Set ℂ) :
    IsMShGSolution α s η U ↔ ∀ z ∈ U, mShGEoMResidual α s η z = 0 := by exact Iff.rfl

/-- Polar coordinates `z = ρ e^{i φ}` on `ℂ`. -/
def polarCoord (ρ φ : ℝ) : ℂ := (ρ : ℂ) * Complex.exp (I * (φ : ℂ))

lemma polarCoord_def :
    polarCoord = fun ρ φ : ℝ ↦ (ρ : ℂ) * Complex.exp (I * (φ : ℂ)) := by rfl

@[simp] lemma polarCoord_apply (ρ φ : ℝ) :
    polarCoord ρ φ = (ρ : ℂ) * Complex.exp (I * (φ : ℂ)) := by rfl

/-- Complex conjugation of polar coordinates `z = ρ e^{i φ}`. -/
lemma polarCoord_conj (ρ φ : ℝ) :
    conj (polarCoord ρ φ) = (ρ : ℂ) * Complex.exp (-I * (φ : ℂ)) := by
  rw [polarCoord_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal, neg_mul]

/-- For `ρ > 0` and `|φ| < π`, `polarCoord ρ φ` lies in `Complex.slitPlane`. -/
lemma polarCoord_mem_slitPlane {ρ φ : ℝ} (hρ : 0 < ρ) (hφ : |φ| < Real.pi) :
    polarCoord ρ φ ∈ Complex.slitPlane := by
  rw [polarCoord_apply, Complex.mem_slitPlane_iff, mul_comm I (φ : ℂ), Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  by_cases hcos : 0 < Real.cos φ; · exact Or.inl (mul_pos hρ hcos)
  · right; refine mul_ne_zero hρ.ne' fun hsin ↦ ?_
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hk0 : k = 0 := Int.abs_lt_one_iff.mp ((Int.cast_lt (R := ℝ)).mp (by
      push_cast; simpa [← hk, abs_mul, abs_of_pos Real.pi_pos,
        mul_lt_iff_lt_one_left Real.pi_pos] using hφ))
    rw [hk0, Int.cast_zero, zero_mul] at hk; exact hcos (by simp [← hk])

/-- Relation `l = 2 |k| - 1 / 2` between the cone exponent `l` and quasi-momentum twist `k`
(`main.tex:326`). -/
def coneExponentOfTwist (k : ℝ) : ℝ := 2 * |k| - 1 / 2

lemma coneExponentOfTwist_def :
    coneExponentOfTwist = fun k : ℝ ↦ 2 * |k| - 1 / 2 := by rfl

@[simp] lemma coneExponentOfTwist_apply (k : ℝ) :
    coneExponentOfTwist k = 2 * |k| - 1 / 2 := by rfl

/-- For `k ∈ [-1/2, 1/2]`, `coneExponentOfTwist k = 2 |k| - 1/2` lies in `[-1/2, 1/2]`. -/
lemma coneExponentOfTwist_mem_Icc {k : ℝ} (hk : k ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    coneExponentOfTwist k ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  have hk' : (-1 / 2 : ℝ) ≤ k ∧ k ≤ 1 / 2 := Set.mem_Icc.mp hk
  have habs : |k| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hk'.2⟩
  have hnn : 0 ≤ |k| := abs_nonneg k
  rw [Set.mem_Icc, coneExponentOfTwist_apply]
  exact ⟨by linarith, by linarith⟩

/-- Cone single-valuedness and `ρ → ∞`, `0⁺` asymptotics for modified sinh-Gordon solutions. -/
def IsMShGConeConfig (α l : ℝ) (η : ℝ → ℝ → ℂ) (punctures : Finset (ℝ × ℝ)) : Prop :=
  0 < α ∧ l ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧
    (∀ ρ φ : ℝ, 0 < ρ → (ρ, φ) ∉ punctures → (ρ, φ + Real.pi / α) ∉ punctures →
      Complex.exp (-η ρ (φ + Real.pi / α)) = Complex.exp (-η ρ φ)) ∧
    (∀ φ : ℝ, Tendsto (fun ρ : ℝ ↦ Complex.exp (-η ρ φ) / ((ρ : ℂ) ^ (-α : ℂ))) atTop (nhds 1)) ∧
    (∀ φ : ℝ, Tendsto (fun ρ : ℝ ↦ Complex.exp (-η ρ φ) / ((ρ : ℂ) ^ (-l : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))

lemma isMShGConeConfig_def : IsMShGConeConfig = fun α l η punctures ↦ 0 < α ∧
    l ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ (∀ ρ φ : ℝ, 0 < ρ → (ρ, φ) ∉ punctures →
      (ρ, φ + Real.pi / α) ∉ punctures → Complex.exp (-η ρ (φ + Real.pi / α)) =
        Complex.exp (-η ρ φ)) ∧ (∀ φ : ℝ, Tendsto (fun ρ : ℝ ↦
      Complex.exp (-η ρ φ) / ((ρ : ℂ) ^ (-α : ℂ))) atTop (nhds 1)) ∧ (∀ φ : ℝ,
      Tendsto (fun ρ : ℝ ↦ Complex.exp (-η ρ φ) / ((ρ : ℂ) ^ (-l : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) := by rfl

/-- Non-vacuity witness for `IsMShGConeConfig` (`α > 1`, `l ∈ [-1/2, 1/2]`). -/
theorem exists_mShGConeConfig_witness {α l : ℝ} (hα : 1 < α)
    (hl : l ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    ∃ η : ℝ → ℝ → ℂ, IsMShGConeConfig α l η ∅ := by
  let η : ℝ → ℝ → ℂ :=
    fun ρ _ ↦ (1 / 2 : ℂ) * Complex.log (((ρ ^ (2 * α) + ρ ^ (2 * l) : ℝ) : ℂ))
  have hratio : ∀ {ρ c d : ℝ}, 0 < ρ → ρ ^ (2 * α) + ρ ^ (2 * l) = ρ ^ (2 * d) + ρ ^ (2 * c) →
      Complex.exp (-η ρ 0) / ((ρ : ℂ) ^ (-c : ℂ)) =
        (((ρ ^ (2 * d - 2 * c) + 1) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := fun {ρ c d} hρ hsum ↦ by
    have hx : 0 < ρ ^ (2 * α) + ρ ^ (2 * l) := by positivity
    have hc0 : 0 < ρ ^ (2 * c) := Real.rpow_pos_of_pos hρ _
    have hexp : Complex.exp (-η ρ 0) =
        (((ρ ^ (2 * α) + ρ ^ (2 * l)) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [show -η ρ 0 = Complex.log (((ρ ^ (2 * α) + ρ ^ (2 * l) : ℝ) : ℂ)) *
            ((-1 / 2 : ℝ) : ℂ) by simp only [η]; push_cast; ring,
          ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
          ← Complex.ofReal_cpow hx.le]
    rw [hexp, show ((ρ : ℂ) ^ (-c : ℂ)) = ((ρ ^ (-c) : ℝ) : ℂ) by
        rw [← Complex.ofReal_neg c, Complex.ofReal_cpow hρ.le (-c)], ← Complex.ofReal_div]
    congr 1; rw [show ρ ^ (-c) = (ρ ^ (2 * c)) ^ (-1 / 2 : ℝ) by
      rw [← Real.rpow_mul hρ.le]; congr 1; ring,
      ← Real.div_rpow hx.le hc0.le, hsum, add_div, div_self hc0.ne', ← Real.rpow_sub hρ]
  have hof : ∀ {f : ℝ → ℝ} {F : Filter ℝ}, Tendsto f F (nhds 1) →
      Tendsto (fun ρ : ℝ ↦ ((f ρ ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) F (nhds 1) := fun h1 ↦ by
    have h2 := (Real.continuousAt_rpow_const 1 (-1 / 2)
      (Or.inl one_ne_zero)).tendsto.comp h1
    rw [Real.one_rpow] at h2
    simpa only [Function.comp_def, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp h2
  have hlα : l < α := lt_of_le_of_lt (Set.mem_Icc.mp hl).2 (by linarith)
  refine ⟨η, by linarith, hl, fun _ _ _ _ _ ↦ rfl, fun _ ↦ (hof (by simpa using
      (tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * l - 2 * α))).add tendsto_const_nhds)).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun ρ hρ ↦ (hratio hρ (add_comm _ _)).symm),
    fun _ ↦ ?_⟩
  have h0 : Tendsto (fun ρ : ℝ ↦ ρ ^ (2 * α - 2 * l)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    convert (Real.continuous_rpow_const
      (by linarith : 0 ≤ 2 * α - 2 * l)).continuousWithinAt.tendsto (s := Set.Ioi (0 : ℝ)) (x := 0)
    rw [Real.zero_rpow (by linarith : 2 * α - 2 * l ≠ 0)]
  exact (hof (by simpa using h0.add tendsto_const_nhds)).congr'
    (eventually_mem_nhdsWithin.mono fun ρ (hρ : 0 < ρ) ↦ (hratio hρ rfl).symm)

end MShGEoM

/-! ### Lax pair and zero-curvature equivalence `(3.4)`–`(3.5)` -/

section LaxPair

/-- First Lax matrix `L_1` from literal `\eqref{laxpair}`. -/
def laxL1 (η : ℂ → ℂ) (α s : ℝ) (ϑ z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(2 : ℂ)⁻¹ * delZ η z) • sigma3 + Complex.exp ϑ •
    (Complex.exp (η z) • sigmaPlus - (mShGPotential α s z * Complex.exp (-η z)) • sigmaMinus)

/-- Second Lax matrix `L_2` from literal `\eqref{laxpair}`. -/
def laxL2 (η : ℂ → ℂ) (α s : ℝ) (ϑ z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℂ)⁻¹ * delZBar η z) • sigma3 + Complex.exp (-ϑ) •
    (Complex.exp (η z) • sigmaMinus - (mShGPotential α s (conj z) * Complex.exp (-η z)) • sigmaPlus)

/-- Sign-flipped comparison Lax matrix `L_1^+` matching the minus sign in `\eqref{potential1}`. -/
def laxL1Plus (η : ℂ → ℂ) (α s : ℝ) (ϑ z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(2 : ℂ)⁻¹ * delZ η z) • sigma3 + Complex.exp ϑ •
    (Complex.exp (η z) • sigmaPlus + (mShGPotential α s z * Complex.exp (-η z)) • sigmaMinus)

/-- Sign-flipped comparison Lax matrix `L_2^+` matching the minus sign in `\eqref{potential1}`. -/
def laxL2Plus (η : ℂ → ℂ) (α s : ℝ) (ϑ z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℂ)⁻¹ * delZBar η z) • sigma3 + Complex.exp (-ϑ) •
    (Complex.exp (η z) • sigmaMinus + (mShGPotential α s (conj z) * Complex.exp (-η z)) • sigmaPlus)

lemma laxL1_def : laxL1 = fun η α s ϑ z ↦ (-(2 : ℂ)⁻¹ * delZ η z) • sigma3 + Complex.exp ϑ •
    (Complex.exp (η z) • sigmaPlus -
      (mShGPotential α s z * Complex.exp (-η z)) • sigmaMinus) := by rfl

lemma laxL2_def : laxL2 = fun η α s ϑ z ↦ ((2 : ℂ)⁻¹ * delZBar η z) • sigma3 + Complex.exp (-ϑ) •
    (Complex.exp (η z) • sigmaMinus -
      (mShGPotential α s (conj z) * Complex.exp (-η z)) • sigmaPlus) := by rfl

lemma laxL1Plus_def : laxL1Plus = fun η α s ϑ z ↦ (-(2 : ℂ)⁻¹ * delZ η z) • sigma3 +
    Complex.exp ϑ • (Complex.exp (η z) • sigmaPlus +
      (mShGPotential α s z * Complex.exp (-η z)) • sigmaMinus) := by rfl

lemma laxL2Plus_def : laxL2Plus = fun η α s ϑ z ↦ ((2 : ℂ)⁻¹ * delZBar η z) • sigma3 +
    Complex.exp (-ϑ) • (Complex.exp (η z) • sigmaMinus +
      (mShGPotential α s (conj z) * Complex.exp (-η z)) • sigmaPlus) := by rfl

private def laxL1With (c : ℂ) (η : ℂ → ℂ) (α s : ℝ) (ϑ z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(2 : ℂ)⁻¹ * delZ η z | 0, 1 => Complex.exp ϑ * Complex.exp (η z)
    | 1, 0 => c * Complex.exp ϑ * (mShGPotential α s z * Complex.exp (-η z))
    | 1, 1 => (2 : ℂ)⁻¹ * delZ η z

private def laxL2With (c : ℂ) (η : ℂ → ℂ) (α s : ℝ) (ϑ z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (2 : ℂ)⁻¹ * delZBar η z
    | 0, 1 => c * Complex.exp (-ϑ) * (mShGPotential α s (conj z) * Complex.exp (-η z))
    | 1, 0 => Complex.exp (-ϑ) * Complex.exp (η z) | 1, 1 => -(2 : ℂ)⁻¹ * delZBar η z

private lemma laxL1_eq_with : laxL1 = laxL1With (-1) := by
  ext η α s ϑ z i j; fin_cases i <;> fin_cases j <;> simp [laxL1_def, laxL1With]

private lemma laxL2_eq_with : laxL2 = laxL2With (-1) := by
  ext η α s ϑ z i j; fin_cases i <;> fin_cases j <;> simp [laxL2_def, laxL2With]

private lemma laxL1Plus_eq_with : laxL1Plus = laxL1With 1 := by
  ext η α s ϑ z i j; fin_cases i <;> fin_cases j <;> simp [laxL1Plus_def, laxL1With]

private lemma laxL2Plus_eq_with : laxL2Plus = laxL2With 1 := by
  ext η α s ϑ z i j; fin_cases i <;> fin_cases j <;> simp [laxL2Plus_def, laxL2With]

private lemma laxPairWith_curvature_eq {c : ℂ} (hc : c ^ 2 = 1) {η : ℂ → ℂ} {α s : ℝ} {ϑ z : ℂ}
    (hη : ContDiffAt ℝ 2 η z) (hz : z ∈ Complex.slitPlane) :
    delZBar (fun w ↦ laxL1With c η α s ϑ w) z - delZ (fun w ↦ laxL2With c η α s ϑ w) z +
      (laxL1With c η α s ϑ z * laxL2With c η α s ϑ z -
        laxL2With c η α s ϑ z * laxL1With c η α s ϑ z) = (-mShGEoMResidual α s η z) • sigma3 := by
  have hηd := hη.differentiableAt (by norm_num); have hdz := differentiableAt_delZ_of_contDiffAt hη
  have hdzb := differentiableAt_delZBar_of_contDiffAt hη
  have hp := (differentiableAt_mShGPotential α s hz).restrictScalars ℝ
  have hpcj : DifferentiableAt ℝ (fun w ↦ mShGPotential α s (conj w)) z :=
    ((differentiableAt_mShGPotential α s (conj_mem_slitPlane_iff.mpr hz)).restrictScalars ℝ).comp
      z conjCLE.differentiableAt
  have hne : DifferentiableAt ℝ (fun w ↦ Complex.exp (-η w)) z := hηd.neg.cexp
  have hL1d : ∀ i j, DifferentiableAt ℝ (fun w ↦ laxL1With c η α s ϑ w i j) z :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨hdz.const_mul _, hηd.cexp.const_mul _⟩,
      Fin.forall_fin_two.mpr ⟨(hp.mul hne).const_mul _, hdz.const_mul _⟩⟩
  have hL2d : ∀ i j, DifferentiableAt ℝ (fun w ↦ laxL2With c η α s ϑ w i j) z :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨hdzb.const_mul _, (hpcj.mul hne).const_mul _⟩,
      Fin.forall_fin_two.mpr ⟨hηd.cexp.const_mul _, hdzb.const_mul _⟩⟩
  have hpe : Complex.exp ϑ * Complex.exp (η z) * (Complex.exp (-ϑ) * Complex.exp (η z)) =
      Complex.exp (2 * η z) := by
    rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      one_mul, two_mul]
  have hpc : c * Complex.exp (-ϑ) * (mShGPotential α s (conj z) * Complex.exp (-η z)) *
      (c * Complex.exp ϑ * (mShGPotential α s z * Complex.exp (-η z))) =
      mShGPotential α s z * mShGPotential α s (conj z) * Complex.exp (-2 * η z) := by
    have hne' : Complex.exp ϑ * Complex.exp (-ϑ) * Complex.exp (-η z) ^ 2 =
        Complex.exp (-2 * η z) := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    linear_combination c ^ 2 * mShGPotential α s z * mShGPotential α s (conj z) * hne' +
      mShGPotential α s z * mShGPotential α s (conj z) * Complex.exp (-2 * η z) * hc
  rw [← Matrix.ext_iff]
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  all_goals
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, sigma3_apply, smul_eq_mul]
    rw [delZBar_matrix_apply hL1d, delZ_matrix_apply hL2d]
    simp only [laxL1With, laxL2With, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [delZBar_const_mul, delZ_const_mul, delZ_delZBar_comm hη, mShGEoMResidual_apply]
    linear_combination hpe - hpc
  · rw [delZBar_const_mul, delZBar_cexp hηd, delZ_const_mul, delZ_mul hpcj hne, delZ_cexp_neg hηd,
      delZ_comp_conj_complex (differentiableAt_mShGPotential α s (conj_mem_slitPlane_iff.mpr hz))]
    ring
  · rw [delZBar_const_mul, delZBar_mul hp hne, delZBar_cexp_neg hηd,
      delZBar_of_differentiableAt_complex (differentiableAt_mShGPotential α s hz),
      delZ_const_mul, delZ_cexp hηd]; ring
  · rw [delZBar_const_mul, delZ_const_mul, delZ_delZBar_comm hη, mShGEoMResidual_apply]
    linear_combination -hpe + hpc

/-- Zero-curvature identity for literal `\eqref{laxpair}`. -/
theorem laxPair_curvature_eq {η : ℂ → ℂ} {α s : ℝ} {ϑ z : ℂ}
    (hη : ContDiffAt ℝ 2 η z) (hz : z ∈ Complex.slitPlane) :
    delZBar (fun w ↦ laxL1 η α s ϑ w) z - delZ (fun w ↦ laxL2 η α s ϑ w) z +
      (laxL1 η α s ϑ z * laxL2 η α s ϑ z - laxL2 η α s ϑ z * laxL1 η α s ϑ z) =
        (-mShGEoMResidual α s η z) • sigma3 := by
  rw [laxL1_eq_with, laxL2_eq_with]; exact laxPairWith_curvature_eq (by norm_num) hη hz

/-- Zero-curvature equivalence `\eqref{laxpair}` ↔ `\eqref{MShG}` (independent of `ϑ`). -/
theorem laxPair_zero_curvature_iff {η : ℂ → ℂ} {α s : ℝ} {ϑ z : ℂ}
    (hη : ContDiffAt ℝ 2 η z) (hz : z ∈ Complex.slitPlane) :
    delZBar (fun w ↦ laxL1 η α s ϑ w) z - delZ (fun w ↦ laxL2 η α s ϑ w) z +
      (laxL1 η α s ϑ z * laxL2 η α s ϑ z - laxL2 η α s ϑ z * laxL1 η α s ϑ z) = 0 ↔
        mShGEoMResidual α s η z = 0 := by
  rw [laxPair_curvature_eq hη hz]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, neg_zero, zero_smul]⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  simp only [Matrix.smul_apply, sigma3_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul,
    mul_one, Matrix.zero_apply, neg_eq_zero] at h00; exact h00

/-- Zero-curvature holds identically for `laxL1Plus`, `laxL2Plus`. -/
theorem laxPairPlus_curvature_eq {η : ℂ → ℂ} {α s : ℝ} {ϑ z : ℂ}
    (hη : ContDiffAt ℝ 2 η z) (hz : z ∈ Complex.slitPlane) :
    delZBar (fun w ↦ laxL1Plus η α s ϑ w) z - delZ (fun w ↦ laxL2Plus η α s ϑ w) z +
      (laxL1Plus η α s ϑ z * laxL2Plus η α s ϑ z -
        laxL2Plus η α s ϑ z * laxL1Plus η α s ϑ z) = (-mShGEoMResidual α s η z) • sigma3 := by
  rw [laxL1Plus_eq_with, laxL2Plus_eq_with]; exact laxPairWith_curvature_eq (by norm_num) hη hz

end LaxPair

/-! ### Schrödinger equations `(3.6)`–`(3.8)` and `(3.5)` vs `(3.7)` sign discrepancy -/

section Schrodinger

/-- First auxiliary Lax column vector
`(e^{ϑ/2} e^{η/2} ψ, e^{-ϑ/2} e^{-η/2} (∂_z + ∂_z η) ψ)`. -/
def psiVec1 (η : ℂ → ℂ) (ϑ : ℂ) (ψ : ℂ → ℂ) (z : ℂ) : Fin 2 → ℂ :=
  ![Complex.exp (ϑ / 2) * Complex.exp (η z / 2) * ψ z,
    Complex.exp (-ϑ / 2) * Complex.exp (-η z / 2) * (delZ ψ z + delZ η z * ψ z)]

/-- Second auxiliary Lax column vector
`(e^{ϑ/2} e^{-η/2} (∂_{\bar z} + ∂_{\bar z} η)\bar ψ, e^{-ϑ/2} e^{η/2} \bar ψ)`. -/
def psiVec2 (η : ℂ → ℂ) (ϑ : ℂ) (ψBar : ℂ → ℂ) (z : ℂ) : Fin 2 → ℂ :=
  ![Complex.exp (ϑ / 2) * Complex.exp (-η z / 2) * (delZBar ψBar z + delZBar η z * ψBar z),
    Complex.exp (-ϑ / 2) * Complex.exp (η z / 2) * ψBar z]

lemma psiVec1_def : psiVec1 = fun η ϑ ψ z ↦ ![Complex.exp (ϑ / 2) * Complex.exp (η z / 2) * ψ z,
    Complex.exp (-ϑ / 2) * Complex.exp (-η z / 2) * (delZ ψ z + delZ η z * ψ z)] := by rfl

lemma psiVec2_def : psiVec2 = fun η ϑ ψBar z ↦
    ![Complex.exp (ϑ / 2) * Complex.exp (-η z / 2) * (delZBar ψBar z + delZBar η z * ψBar z),
      Complex.exp (-ϑ / 2) * Complex.exp (η z / 2) * ψBar z] := by rfl

@[simp] lemma psiVec1_zero (η : ℂ → ℂ) (ϑ : ℂ) (ψ : ℂ → ℂ) (z : ℂ) :
    psiVec1 η ϑ ψ z 0 = Complex.exp (ϑ / 2) * Complex.exp (η z / 2) * ψ z := by rfl

@[simp] lemma psiVec1_one (η : ℂ → ℂ) (ϑ : ℂ) (ψ : ℂ → ℂ) (z : ℂ) : psiVec1 η ϑ ψ z 1 =
    Complex.exp (-ϑ / 2) * Complex.exp (-η z / 2) * (delZ ψ z + delZ η z * ψ z) := by rfl

@[simp] lemma psiVec2_zero (η : ℂ → ℂ) (ϑ : ℂ) (ψBar : ℂ → ℂ) (z : ℂ) : psiVec2 η ϑ ψBar z 0 =
    Complex.exp (ϑ / 2) * Complex.exp (-η z / 2) *
      (delZBar ψBar z + delZBar η z * ψBar z) := by rfl

@[simp] lemma psiVec2_one (η : ℂ → ℂ) (ϑ : ℂ) (ψBar : ℂ → ℂ) (z : ℂ) :
    psiVec2 η ϑ ψBar z 1 = Complex.exp (-ϑ / 2) * Complex.exp (η z / 2) * ψBar z := by rfl

private lemma cexp_half_wirtinger {η : ℂ → ℂ} {z : ℂ} (hη : DifferentiableAt ℝ η z) :
    (DifferentiableAt ℝ (fun w ↦ Complex.exp (η w / 2)) z ∧
      delZ (fun w ↦ Complex.exp (η w / 2)) z = (2 : ℂ)⁻¹ * Complex.exp (η z / 2) * delZ η z ∧
      delZBar (fun w ↦ Complex.exp (η w / 2)) z =
        (2 : ℂ)⁻¹ * Complex.exp (η z / 2) * delZBar η z) ∧
    (DifferentiableAt ℝ (fun w ↦ Complex.exp (-η w / 2)) z ∧
      delZ (fun w ↦ Complex.exp (-η w / 2)) z = -(2 : ℂ)⁻¹ * Complex.exp (-η z / 2) * delZ η z ∧
      delZBar (fun w ↦ Complex.exp (-η w / 2)) z =
        -(2 : ℂ)⁻¹ * Complex.exp (-η z / 2) * delZBar η z) := by
  have hp : (fun w ↦ η w / 2) = fun w ↦ (2 : ℂ)⁻¹ * η w := funext fun _ ↦ by ring
  have hn : (fun w ↦ -η w / 2) = fun w ↦ -(2 : ℂ)⁻¹ * η w := funext fun _ ↦ by ring
  have hpd := hp ▸ hη.const_mul _; have hnd := hn ▸ hη.const_mul _
  refine ⟨⟨hpd.cexp, by rw [delZ_cexp hpd, hp, delZ_const_mul]; ring,
      by rw [delZBar_cexp hpd, hp, delZBar_const_mul]; ring⟩,
    ⟨hnd.cexp, by rw [delZ_cexp hnd, hn, delZ_const_mul]; ring,
      by rw [delZBar_cexp hnd, hn, delZBar_const_mul]; ring⟩⟩

private lemma psiVec1_eq_laxL1With_iff (c : ℂ) {η ψ : ℂ → ℂ} {α s : ℝ} {ϑ z : ℂ}
    (hη : ContDiffAt ℝ 2 η z) (hψ : ContDiffAt ℝ 2 ψ z) :
    delZ (psiVec1 η ϑ ψ) z = laxL1With c η α s ϑ z *ᵥ psiVec1 η ϑ ψ z ↔
      delZ (fun w ↦ delZ ψ w) z - schwarzianPot η z * ψ z -
        c * Complex.exp (2 * ϑ) * mShGPotential α s z * ψ z = 0 := by
  have hηd := hη.differentiableAt (by norm_num); have hψd := hψ.differentiableAt (by norm_num)
  have hdzη := differentiableAt_delZ_of_contDiffAt hη
  have hdzψ := differentiableAt_delZ_of_contDiffAt hψ
  obtain ⟨⟨hpd, hhalf_p, _⟩, ⟨hnd, hhalf_n, _⟩⟩ := cexp_half_wirtinger hηd
  have h1c := hpd.const_mul (Complex.exp (ϑ / 2)); have h2c := hnd.const_mul (Complex.exp (-ϑ / 2))
  have hv : ∀ i : Fin 2, DifferentiableAt ℝ (fun w ↦ psiVec1 η ϑ ψ w i) z :=
    Fin.forall_fin_two.mpr ⟨h1c.mul hψd, h2c.mul (hdzψ.add (hdzη.mul hψd))⟩
  have he1 : Complex.exp ϑ * Complex.exp (η z) * (Complex.exp (-ϑ / 2) * Complex.exp (-η z / 2)) =
      Complex.exp (ϑ / 2) * Complex.exp (η z / 2) := by
    rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.exp_add]; congr 2 <;> ring
  have he2 : Complex.exp ϑ * Complex.exp (-η z) * (Complex.exp (ϑ / 2) * Complex.exp (η z / 2)) =
      Complex.exp (-ϑ / 2) * Complex.exp (-η z / 2) * Complex.exp (2 * ϑ) := by
    rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.exp_add,
      show ϑ + ϑ / 2 = -ϑ / 2 + 2 * ϑ by ring, show -η z + η z / 2 = -η z / 2 by ring,
      Complex.exp_add]; ring
  rw [← sub_eq_zero, funext_iff, Fin.forall_fin_two]
  simp only [Pi.sub_apply, Pi.zero_apply, delZ_pi_apply hv, psiVec1_zero, psiVec1_one,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, laxL1With, Matrix.of_apply,
    schwarzianPot_def]
  rw [delZ_mul (f := fun w ↦ Complex.exp (ϑ / 2) * Complex.exp (η w / 2)) (g := ψ) h1c hψd,
    delZ_const_mul, hhalf_p,
    delZ_mul (f := fun w ↦ Complex.exp (-ϑ / 2) * Complex.exp (-η w / 2))
      (g := fun w ↦ delZ ψ w + delZ η w * ψ w) h2c (hdzψ.add (hdzη.mul hψd)), delZ_const_mul,
    hhalf_n, delZ_add (f := fun w ↦ delZ ψ w) (g := fun w ↦ delZ η w * ψ w) hdzψ (hdzη.mul hψd),
    delZ_mul hdzη hψd]
  refine ⟨fun ⟨_, hL1⟩ ↦ (mul_eq_zero.mp (show Complex.exp (-ϑ / 2) * Complex.exp (-η z / 2) *
      (delZ (fun w ↦ delZ ψ w) z - (delZ η z ^ 2 - delZ (fun w ↦ delZ η w) z) * ψ z -
        c * Complex.exp (2 * ϑ) * mShGPotential α s z * ψ z) = 0 by
      linear_combination hL1 + c * mShGPotential α s z * ψ z * he2)).resolve_left
      (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)),
    fun hR ↦ ⟨by linear_combination -he1 * (delZ ψ z + delZ η z * ψ z), by
      linear_combination Complex.exp (-ϑ / 2) * Complex.exp (-η z / 2) * hR -
        c * mShGPotential α s z * ψ z * he2⟩⟩

private lemma psiVec2_eq_laxL2With_iff (c : ℂ) {η ψBar : ℂ → ℂ} {α s : ℝ} {ϑ z : ℂ}
    (hη : ContDiffAt ℝ 2 η z) (hψ : ContDiffAt ℝ 2 ψBar z) :
    delZBar (psiVec2 η ϑ ψBar) z = laxL2With c η α s ϑ z *ᵥ psiVec2 η ϑ ψBar z ↔
      delZBar (fun w ↦ delZBar ψBar w) z - schwarzianPotBar η z * ψBar z -
        c * Complex.exp (-2 * ϑ) * mShGPotential α s (conj z) * ψBar z = 0 := by
  have hηd := hη.differentiableAt (by norm_num); have hψd := hψ.differentiableAt (by norm_num)
  have hdzη := differentiableAt_delZBar_of_contDiffAt hη
  have hdzψ := differentiableAt_delZBar_of_contDiffAt hψ
  obtain ⟨⟨hpd, _, hhalf_p⟩, ⟨hnd, _, hhalf_n⟩⟩ := cexp_half_wirtinger hηd
  have h1c := hnd.const_mul (Complex.exp (ϑ / 2)); have h2c := hpd.const_mul (Complex.exp (-ϑ / 2))
  have hv : ∀ i : Fin 2, DifferentiableAt ℝ (fun w ↦ psiVec2 η ϑ ψBar w i) z :=
    Fin.forall_fin_two.mpr ⟨h1c.mul (hdzψ.add (hdzη.mul hψd)), h2c.mul hψd⟩
  have he1 : Complex.exp (-ϑ) * Complex.exp (η z) * (Complex.exp (ϑ / 2) * Complex.exp (-η z / 2)) =
      Complex.exp (-ϑ / 2) * Complex.exp (η z / 2) := by
    rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.exp_add]; congr 2 <;> ring
  have he2 : Complex.exp (-ϑ) * Complex.exp (-η z) *
      (Complex.exp (-ϑ / 2) * Complex.exp (η z / 2)) =
      Complex.exp (ϑ / 2) * Complex.exp (-η z / 2) * Complex.exp (-2 * ϑ) := by
    rw [mul_mul_mul_comm, ← Complex.exp_add, ← Complex.exp_add,
      show -ϑ + -ϑ / 2 = ϑ / 2 + -2 * ϑ by ring, show -η z + η z / 2 = -η z / 2 by ring,
      Complex.exp_add]; ring
  rw [← sub_eq_zero, funext_iff, Fin.forall_fin_two]
  simp only [Pi.sub_apply, Pi.zero_apply, delZBar_pi_apply hv, psiVec2_zero, psiVec2_one,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, laxL2With, Matrix.of_apply,
    schwarzianPotBar_def]
  rw [delZBar_mul (f := fun w ↦ Complex.exp (ϑ / 2) * Complex.exp (-η w / 2))
      (g := fun w ↦ delZBar ψBar w + delZBar η w * ψBar w) h1c (hdzψ.add (hdzη.mul hψd)),
    delZBar_const_mul, hhalf_n, delZBar_add (f := fun w ↦ delZBar ψBar w)
      (g := fun w ↦ delZBar η w * ψBar w) hdzψ (hdzη.mul hψd), delZBar_mul hdzη hψd,
    delZBar_mul (f := fun w ↦ Complex.exp (-ϑ / 2) * Complex.exp (η w / 2)) (g := ψBar) h2c hψd,
    delZBar_const_mul, hhalf_p]
  refine ⟨fun ⟨hL0, _⟩ ↦ (mul_eq_zero.mp (show Complex.exp (ϑ / 2) * Complex.exp (-η z / 2) *
      (delZBar (fun w ↦ delZBar ψBar w) z - (delZBar η z ^ 2 - delZBar (fun w ↦ delZBar η w) z) *
        ψBar z - c * Complex.exp (-2 * ϑ) * mShGPotential α s (conj z) * ψBar z) = 0 by
      linear_combination hL0 + c * mShGPotential α s (conj z) * ψBar z * he2)).resolve_left
      (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)),
    fun hR ↦ ⟨by linear_combination Complex.exp (ϑ / 2) * Complex.exp (-η z / 2) * hR -
      c * mShGPotential α s (conj z) * ψBar z * he2,
      by linear_combination -he1 * (delZBar ψBar z + delZBar η z * ψBar z)⟩⟩

/-- Literal `\eqref{laxpair}` column-ansatz equivalence for `ψ` (yields `+ e^{2ϑ} p`). -/
theorem psiVec1_eq_iff_schrodinger {η ψ : ℂ → ℂ} {α s : ℝ} {ϑ z : ℂ}
    (hη : ContDiffAt ℝ 2 η z) (hψ : ContDiffAt ℝ 2 ψ z) :
    delZ (psiVec1 η ϑ ψ) z = laxL1 η α s ϑ z *ᵥ psiVec1 η ϑ ψ z ↔
      delZ (fun w ↦ delZ ψ w) z - schwarzianPot η z * ψ z +
        Complex.exp (2 * ϑ) * mShGPotential α s z * ψ z = 0 := by
  rw [laxL1_eq_with, psiVec1_eq_laxL1With_iff (-1) hη hψ]; simp [sub_eq_add_neg]

/-- Literal `\eqref{laxpair}` column-ansatz equivalence for `\bar ψ` (yields `+ e^{-2ϑ} \bar p`). -/
theorem psiVec2_eq_iff_schrodingerBar {η ψBar : ℂ → ℂ} {α s : ℝ} {ϑ z : ℂ}
    (hη : ContDiffAt ℝ 2 η z) (hψ : ContDiffAt ℝ 2 ψBar z) :
    delZBar (psiVec2 η ϑ ψBar) z = laxL2 η α s ϑ z *ᵥ psiVec2 η ϑ ψBar z ↔
      delZBar (fun w ↦ delZBar ψBar w) z - schwarzianPotBar η z * ψBar z +
        Complex.exp (-2 * ϑ) * mShGPotential α s (conj z) * ψBar z = 0 := by
  rw [laxL2_eq_with, psiVec2_eq_laxL2With_iff (-1) hη hψ]; simp [sub_eq_add_neg]

/-- Sign-corrected comparison: `laxL1Plus` reproduces `\eqref{potential1}` with `- e^{2ϑ} p ψ`. -/
theorem psiVec1_eq_laxL1Plus_iff_schrodinger {η ψ : ℂ → ℂ} {α s : ℝ} {ϑ z : ℂ}
    (hη : ContDiffAt ℝ 2 η z) (hψ : ContDiffAt ℝ 2 ψ z) :
    delZ (psiVec1 η ϑ ψ) z = laxL1Plus η α s ϑ z *ᵥ psiVec1 η ϑ ψ z ↔
      delZ (fun w ↦ delZ ψ w) z - schwarzianPot η z * ψ z -
        Complex.exp (2 * ϑ) * mShGPotential α s z * ψ z = 0 := by
  rw [laxL1Plus_eq_with, psiVec1_eq_laxL1With_iff 1 hη hψ]; simp

/-- Sign-corrected comparison: `laxL2Plus` reproduces `\eqref{potential1}` with
`- e^{-2ϑ} \bar p \bar ψ`. -/
theorem psiVec2_eq_laxL2Plus_iff_schrodingerBar {η ψBar : ℂ → ℂ} {α s : ℝ} {ϑ z : ℂ}
    (hη : ContDiffAt ℝ 2 η z) (hψ : ContDiffAt ℝ 2 ψBar z) :
    delZBar (psiVec2 η ϑ ψBar) z = laxL2Plus η α s ϑ z *ᵥ psiVec2 η ϑ ψBar z ↔
      delZBar (fun w ↦ delZBar ψBar w) z - schwarzianPotBar η z * ψBar z -
        Complex.exp (-2 * ϑ) * mShGPotential α s (conj z) * ψBar z = 0 := by
  rw [laxL2Plus_eq_with, psiVec2_eq_laxL2With_iff 1 hη hψ]; simp

/-- Universal incompatibility between literal `\eqref{laxpair}` and `\eqref{potential1}`. -/
theorem eq35_eq36_incompatible_with_eq37_sign {η ψ : ℂ → ℂ} {α s : ℝ} {ϑ z : ℂ}
    (hη : ContDiffAt ℝ 2 η z) (hψ : ContDiffAt ℝ 2 ψ z)
    (hp : mShGPotential α s z ≠ 0) (hψz : ψ z ≠ 0) :
    ¬ (delZ (psiVec1 η ϑ ψ) z = laxL1 η α s ϑ z *ᵥ psiVec1 η ϑ ψ z ∧
        delZ (fun w ↦ delZ ψ w) z - schwarzianPot η z * ψ z -
          Complex.exp (2 * ϑ) * mShGPotential α s z * ψ z = 0) := by
  rintro ⟨hlax, heq37⟩; rw [psiVec1_eq_iff_schrodinger hη hψ] at hlax
  have h2 : 2 * (Complex.exp (2 * ϑ) * mShGPotential α s z * ψ z) = 0 := by
    linear_combination hlax - heq37
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hp) hψz
    ((mul_eq_zero.mp h2).resolve_left (by norm_num))

/-- Standing-domain counterexample (`α = 2 > 1`, `s = 1 > 0`, `z₀ = 1/2`, exact mShG solution
`η` on `ball (1/2) (1/4)`, quadratic `ψ`) satisfying `\eqref{potential1}` and violating literal
`\eqref{laxpair}`. -/
theorem erratum_eq35_vs_eq37_counterexample :
    let α : ℝ := 2; let s : ℝ := 1; let z₀ : ℂ := 1 / 2; let U : Set ℂ := Metric.ball z₀ (1 / 4)
    let η : ℂ → ℂ := fun z ↦
      (1 / 4 : ℂ) * (Complex.log (1 - z ^ 4) + conj (Complex.log (1 - z ^ 4)))
    let ψ : ℂ → ℂ := fun w ↦
      1 + (1 / 2 : ℂ) * (schwarzianPot η z₀ + mShGPotential α s z₀) * (w - z₀) ^ 2
    (1 < α ∧ 0 < s ∧ z₀ ∈ Complex.slitPlane ∧ (1 : ℂ) - z₀ ∈ Complex.slitPlane) ∧
      ContDiffOn ℝ 2 η U ∧ IsMShGSolution α s η U ∧ ψ z₀ ≠ 0 ∧
      (delZ (fun w ↦ delZ ψ w) z₀ - schwarzianPot η z₀ * ψ z₀ -
        Complex.exp (2 * 0) * mShGPotential α s z₀ * ψ z₀ = 0) ∧
      delZ (psiVec1 η 0 ψ) z₀ ≠ laxL1 η α s 0 z₀ *ᵥ psiVec1 η 0 ψ z₀ := by
  dsimp only; set α : ℝ := 2; set s : ℝ := 1; set z₀ : ℂ := 1 / 2
  set U : Set ℂ := Metric.ball z₀ (1 / 4); set f : ℂ → ℂ := fun z ↦ Complex.log (1 - z ^ 4)
  set η : ℂ → ℂ := fun z ↦ (1 / 4 : ℂ) * (f z + conj (f z))
  set c : ℂ := (1 / 2 : ℂ) * (schwarzianPot η z₀ + mShGPotential α s z₀)
  set ψ : ℂ → ℂ := fun w ↦ 1 + c * (w - z₀) ^ 2
  have hslit : ∀ z ∈ U, 1 - z ^ 4 ∈ Complex.slitPlane := fun z hz ↦ by
    have hdz : ‖z - z₀‖ < 1 / 4 := by simpa [U, Metric.mem_ball, dist_eq_norm] using hz
    have hzn : ‖z‖ < 3 / 4 := by
      have : ‖z₀‖ = 1 / 2 := by simp [z₀]
      rw [show z = (z - z₀) + z₀ by ring]; exact (norm_add_le _ _).trans_lt (by linarith)
    have hz4 : ‖z ^ 4‖ < 1 := by
      rw [norm_pow]; exact (pow_lt_pow_left₀ hzn (norm_nonneg z) (by norm_num)).trans (by norm_num)
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
      rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm (z ^ 4)]))
  have hf_cd : ∀ z ∈ U, ContDiffAt ℂ 2 f z := fun z hz ↦ (Complex.contDiffAt_log (hslit z hz)).comp
    z ((contDiffAt_const (c := (1 : ℂ))).sub (contDiffAt_id.pow 4))
  have hη_cd : ContDiffOn ℝ 2 η U := fun z hz ↦ ((contDiffAt_const (c := (1 / 4 : ℂ))).mul
    (((hf_cd z hz).restrict_scalars ℝ).add (conjCLE.contDiff.contDiffAt.comp z
      ((hf_cd z hz).restrict_scalars ℝ)))).contDiffWithinAt
  have hη_sol : IsMShGSolution α s η U := fun z hz ↦ by
    have hdzb : (fun w ↦ delZBar η w) =ᶠ[𝓝 z] fun w ↦ (1 / 4 : ℂ) * conj (deriv f w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      have hfw := (hf_cd w hw).differentiableAt (by norm_num)
      change delZBar (fun v ↦ (1 / 4 : ℂ) * (f v + conj (f v))) w = _
      rw [delZBar_const_mul, delZBar_add (f := f) (g := fun v ↦ conj (f v))
          (hfw.restrictScalars ℝ) (conjCLE.differentiableAt.comp w (hfw.restrictScalars ℝ)),
        delZBar_of_differentiableAt_complex hfw, zero_add, delZBar_conj_holomorphic hfw]
    have hdd : delZ (fun w ↦ delZBar η w) z = 0 := by
      have hdf := differentiableAt_deriv_of_nhds (.mono (Metric.isOpen_ball.mem_nhds hz)
        fun w hw ↦ (hf_cd w hw).differentiableAt (by norm_num))
      rw [delZ_congr_nhds hdzb, delZ_const_mul, delZ_conj_holomorphic hdf, mul_zero]
    have h4 : Complex.exp (2 * η z) * Complex.exp (2 * η z) = (1 - z ^ 4) * conj (1 - z ^ 4) := by
      rw [← Complex.exp_add, show 2 * η z + 2 * η z = f z + conj (f z) by simp only [η]; ring,
        Complex.exp_add, Complex.exp_conj, show f z = Complex.log (1 - z ^ 4) from rfl,
        Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz))]
    have hp_mul : mShGPotential α s z * mShGPotential α s (conj z) =
        (1 - z ^ 4) * conj (1 - z ^ 4) := by
      simp only [mShGPotential_def, α, s]; push_cast
      simp_rw [show (2 : ℂ) * 2 = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      simp only [one_pow, map_sub, map_one, map_pow]; ring
    rw [mShGEoMResidual_apply, hdd, hp_mul, ← h4, mul_assoc, ← Complex.exp_add]; simp
  have hψ_eq : delZ (fun w ↦ delZ ψ w) z₀ - schwarzianPot η z₀ * ψ z₀ -
      Complex.exp (2 * 0) * mShGPotential α s z₀ * ψ z₀ = 0 := by
    have hdelψ : (fun w ↦ delZ ψ w) = fun w ↦ 2 * c * (w - z₀) := funext fun w ↦ by
      have hd : HasDerivAt ψ (2 * c * (w - z₀)) w := by
        convert ((((hasDerivAt_id' w).sub_const z₀).pow 2).const_mul c).const_add 1 using 1
        simp; ring
      rw [delZ_of_differentiableAt_complex hd.differentiableAt, hd.deriv]
    have hd2 : HasDerivAt (fun w ↦ 2 * c * (w - z₀)) (2 * c) z₀ := by
      simpa using ((hasDerivAt_id' z₀).sub_const z₀).const_mul (2 * c)
    rw [hdelψ, delZ_of_differentiableAt_complex hd2.differentiableAt, hd2.deriv]; simp [ψ, c]
  have hpz₀ : mShGPotential α s z₀ ≠ 0 := by
    simp only [mShGPotential_def, α, s, z₀]; push_cast
    simp_rw [show (2 : ℂ) * 2 = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; norm_num
  have hψ_cd : ContDiffAt ℝ 2 ψ z₀ := ((contDiffAt_const (𝕜 := ℂ)).add
    ((contDiffAt_const (𝕜 := ℂ)).mul (((contDiffAt_id (𝕜 := ℂ)).sub
      (contDiffAt_const (𝕜 := ℂ))).pow 2))).restrict_scalars ℝ
  have hψz₀ : ψ z₀ ≠ 0 := by simp [ψ]
  refine ⟨⟨by norm_num [α], by norm_num [s], Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num)),
      Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))⟩, hη_cd, hη_sol, hψz₀, hψ_eq,
    fun hlax ↦ eq35_eq36_incompatible_with_eq37_sign (hη_cd.contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))) hψ_cd hpz₀ hψz₀
      ⟨hlax, hψ_eq⟩⟩

end Schrodinger

/-! ### Coordinate change `dw = √p dz` to unmodified sinh-Gordon `(3.9)`–`(3.11)` -/

section CoordChange

/-- Residual of the unmodified sinh-Gordon equation `\eqref{eqn:EoMs}`. -/
def shGEoMResidual (ηHat : ℂ → ℂ) (w : ℂ) : ℂ :=
  delZ (fun u ↦ delZBar ηHat u) w - Complex.exp (2 * ηHat w) + Complex.exp (-2 * ηHat w)

lemma shGEoMResidual_def : shGEoMResidual = fun ηHat w ↦
    delZ (fun u ↦ delZBar ηHat u) w - Complex.exp (2 * ηHat w) + Complex.exp (-2 * ηHat w) := by rfl

@[simp] lemma shGEoMResidual_apply (ηHat : ℂ → ℂ) (w : ℂ) : shGEoMResidual ηHat w =
    delZ (fun u ↦ delZBar ηHat u) w - Complex.exp (2 * ηHat w) + Complex.exp (-2 * ηHat w) := by rfl

/-- A field `\hat η` solves the unmodified sinh-Gordon equation on `U`. -/
def IsShGSolution (ηHat : ℂ → ℂ) (U : Set ℂ) : Prop := ∀ w ∈ U, shGEoMResidual ηHat w = 0

lemma isShGSolution_def : IsShGSolution = fun ηHat U ↦ ∀ w ∈ U, shGEoMResidual ηHat w = 0 := by rfl

@[simp] lemma isShGSolution_iff (ηHat : ℂ → ℂ) (U : Set ℂ) :
    IsShGSolution ηHat U ↔ ∀ w ∈ U, shGEoMResidual ηHat w = 0 := by exact Iff.rfl

private lemma normSq_eq_exp_half_of_sq_eq_exp {a z : ℂ} (ha : a ^ 2 = Complex.exp (-z)) :
    Complex.exp (-(2 : ℂ)⁻¹ * (z + conj z)) = a * conj a := by
  have ha0 : a ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at ha; exact Complex.exp_ne_zero _ ha.symm
  have hpos_rhs : 0 < (a * conj a).re := by
    simpa [Complex.mul_conj] using Complex.normSq_pos.mpr ha0
  have him_rhs : (a * conj a).im = 0 := by rw [Complex.mul_conj, Complex.ofReal_im]
  have hreal_arg : -(2 : ℂ)⁻¹ * (z + conj z) = (-z.re : ℝ) := by
    rw [Complex.add_conj]; push_cast; ring
  have hpos_lhs : 0 < (Complex.exp (-(2 : ℂ)⁻¹ * (z + conj z))).re := by
    rw [hreal_arg, ← Complex.ofReal_exp, Complex.ofReal_re]; exact Real.exp_pos _
  have him_lhs : (Complex.exp (-(2 : ℂ)⁻¹ * (z + conj z))).im = 0 := by
    rw [hreal_arg, ← Complex.ofReal_exp, Complex.ofReal_im]
  have hsq : (Complex.exp (-(2 : ℂ)⁻¹ * (z + conj z))) ^ 2 = (a * conj a) ^ 2 := by
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (-(2 : ℂ)⁻¹ * (z + conj z)) = -z + -conj z
        by push_cast; ring, Complex.exp_add, show Complex.exp (-conj z) = conj (Complex.exp (-z))
        by rw [← Complex.exp_conj, map_neg], ← ha, map_pow, mul_pow]
  have hre := congrArg Complex.re hsq
  rw [sq, sq, Complex.mul_re, Complex.mul_re, him_lhs, him_rhs, mul_zero, sub_zero] at hre
  exact Complex.ext (by nlinarith) (him_lhs.trans him_rhs.symm)

/-- Under local holomorphic `g : w ↦ z(w)` with `(g')^2 = 1/p(g(w), s)` and `exp(logP) = p(g,s)`,
`\hat η(w) = η(g(w)) - (1/4)(logP(w) + conj(logP(w)))` scales residuals by `|g'(w)|^2`. -/
theorem shGEoMResidual_coordChange {α s : ℝ} {η g logP : ℂ → ℂ} {w : ℂ}
    (hg : ∀ᶠ u in 𝓝 w, DifferentiableAt ℂ g u) (hlogP : ∀ᶠ u in 𝓝 w, DifferentiableAt ℂ logP u)
    (hs : 0 ≤ s) (hg_slit : g w ∈ Complex.slitPlane)
    (hp : Complex.exp (logP w) = mShGPotential α s (g w))
    (hdg : deriv g w ^ 2 = Complex.exp (-logP w)) (hη : ContDiffAt ℝ 2 η (g w)) :
    let ηHat : ℂ → ℂ := fun u ↦ η (g u) - (4 : ℂ)⁻¹ * (logP u + conj (logP u))
    shGEoMResidual ηHat w = (deriv g w * conj (deriv g w)) * mShGEoMResidual α s η (g w) := by
  dsimp only; let ηHat : ℂ → ℂ := fun u ↦ η (g u) - (4 : ℂ)⁻¹ * (logP u + conj (logP u))
  have hη_nhds : ∀ᶠ z' in 𝓝 (g w), DifferentiableAt ℝ η z' :=
    ((hη.of_le (by norm_num) : ContDiffAt ℝ 1 η (g w)).eventually (by norm_num)).mono
      fun _ h ↦ h.differentiableAt (by norm_num)
  have hdzb_nhds : (fun u ↦ delZBar ηHat u) =ᶠ[𝓝 w]
      fun u ↦ conj (deriv g u) * delZBar η (g u) - (4 : ℂ)⁻¹ * conj (deriv logP u) := by
    filter_upwards [hg, hlogP, hg.self_of_nhds.continuousAt.eventually hη_nhds] with u hgu hlu hηu
    have h2c := conjCLE.differentiableAt.comp u (hlu.restrictScalars ℝ)
    change delZBar (fun v ↦ η (g v) - (4 : ℂ)⁻¹ * (logP v + conj (logP v))) u = _
    rw [delZBar_sub (f := fun v ↦ η (g v)) (g := fun v ↦ (4 : ℂ)⁻¹ * (logP v + conj (logP v)))
        (hηu.comp u (hgu.restrictScalars ℝ)) (((hlu.restrictScalars ℝ).add h2c).const_mul _),
      delZBar_comp_holomorphic hηu hgu, smul_eq_mul, delZBar_const_mul,
      delZBar_add (f := logP) (g := fun v ↦ conj (logP v)) (hlu.restrictScalars ℝ) h2c,
      delZBar_of_differentiableAt_complex hlu, zero_add, delZBar_conj_holomorphic hlu]
  have hdg_d := differentiableAt_deriv_of_nhds hg
  have hdl_d := differentiableAt_deriv_of_nhds hlogP
  have hdzbη := differentiableAt_delZBar_of_contDiffAt hη
  have hdg_c := conjCLE.differentiableAt.comp w (hdg_d.restrictScalars ℝ)
  have hdzb_c := hdzbη.comp w (hg.self_of_nhds.restrictScalars ℝ)
  have hdl_c := conjCLE.differentiableAt.comp w (hdl_d.restrictScalars ℝ)
  have hsecond : delZ (fun u ↦ delZBar ηHat u) w =
      (deriv g w * conj (deriv g w)) * delZ (fun z' ↦ delZBar η z') (g w) := by
    rw [delZ_congr_nhds hdzb_nhds, delZ_sub (f := fun u ↦ conj (deriv g u) * delZBar η (g u))
        (g := fun u ↦ (4 : ℂ)⁻¹ * conj (deriv logP u)) (hdg_c.mul hdzb_c) (hdl_c.const_mul _),
      delZ_mul (f := fun u ↦ conj (deriv g u)) (g := fun u ↦ delZBar η (g u)) hdg_c hdzb_c,
      delZ_const_mul, delZ_conj_holomorphic hdl_d, delZ_conj_holomorphic hdg_d,
      delZ_comp_holomorphic hdzbη hg.self_of_nhds, smul_eq_mul]; ring
  have hR := normSq_eq_exp_half_of_sq_eq_exp hdg
  have hexp_pos : Complex.exp (2 * ηHat w) =
      (deriv g w * conj (deriv g w)) * Complex.exp (2 * η (g w)) := by
    rw [show 2 * ηHat w = 2 * η (g w) + -(2 : ℂ)⁻¹ * (logP w + conj (logP w)) by
      simp only [ηHat]; ring, Complex.exp_add, hR]; ring
  have hexp_neg : Complex.exp (-2 * ηHat w) = (deriv g w * conj (deriv g w)) *
      (mShGPotential α s (g w) * mShGPotential α s (conj (g w)) * Complex.exp (-2 * η (g w))) := by
    have hconj_p : mShGPotential α s (conj (g w)) = Complex.exp (conj (logP w)) := by
      rw [mShGPotential_conj α hs hg_slit, ← hp, ← Complex.exp_conj]
    rw [show -2 * ηHat w = -2 * η (g w) + (-(2 : ℂ)⁻¹ * (logP w + conj (logP w)) +
        (logP w + conj (logP w))) by simp only [ηHat]; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_add, hR, hconj_p, hp]; ring
  rw [shGEoMResidual_apply, hsecond, hexp_pos, hexp_neg, mShGEoMResidual_apply]; ring

/-- Equivalence of unmodified and modified sinh-Gordon solutions under `dw = √p dz`. -/
theorem shGEoMResidual_coordChange_eq_zero_iff {α s : ℝ} {η g logP : ℂ → ℂ} {w : ℂ}
    (hg : ∀ᶠ u in 𝓝 w, DifferentiableAt ℂ g u) (hlogP : ∀ᶠ u in 𝓝 w, DifferentiableAt ℂ logP u)
    (hs : 0 ≤ s) (hg_slit : g w ∈ Complex.slitPlane)
    (hp : Complex.exp (logP w) = mShGPotential α s (g w))
    (hdg : deriv g w ^ 2 = Complex.exp (-logP w)) (hη : ContDiffAt ℝ 2 η (g w)) :
    let ηHat : ℂ → ℂ := fun u ↦ η (g u) - (4 : ℂ)⁻¹ * (logP u + conj (logP u))
    shGEoMResidual ηHat w = 0 ↔ mShGEoMResidual α s η (g w) = 0 := by
  dsimp only; rw [shGEoMResidual_coordChange hg hlogP hs hg_slit hp hdg hη, mul_eq_zero]
  have hdg0 : deriv g w ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hdg; exact Complex.exp_ne_zero _ hdg.symm
  simp [hdg0, show conj (deriv g w) ≠ 0 from fun h ↦ hdg0 (by simpa using congrArg conj h)]

/-- For `0 ≤ s` and `z ∈ Complex.slitPlane`, if `exp c = p(z, s)`, then
`log(p(z, s) p(\bar z, s)) = c + \bar c`. -/
theorem log_mShGPotential_mul_conj {α s : ℝ} {z c : ℂ} (hs : 0 ≤ s)
    (hz : z ∈ Complex.slitPlane) (hc : Complex.exp c = mShGPotential α s z) :
    Complex.log (mShGPotential α s z * mShGPotential α s (conj z)) = c + conj c := by
  rw [mShGPotential_conj α hs hz, ← hc, ← Complex.exp_conj, ← Complex.exp_add]
  exact Complex.log_exp (by simp [neg_lt_zero.mpr Real.pi_pos]) (by simp [Real.pi_pos.le])

private lemma shGEoMResidual_congr_nhds {η₁ η₂ : ℂ → ℂ} {w : ℂ} (h : η₁ =ᶠ[𝓝 w] η₂) :
    shGEoMResidual η₁ w = shGEoMResidual η₂ w := by
  have hzb : (fun u ↦ delZBar η₁ u) =ᶠ[𝓝 w] fun u ↦ delZBar η₂ u :=
    h.eventuallyEq_nhds.mono fun _ hu ↦ delZBar_congr_nhds hu
  rw [shGEoMResidual_apply, shGEoMResidual_apply, delZ_congr_nhds hzb, h.eq_of_nhds]

/-- Coordinate-change residual identity `\eqref{eqn:hat(eta)}` using the canonical logarithm
`log(p(g(u), s) p(\bar{g(u)}, s))` directly. -/
theorem shGEoMResidual_coordChange_log {α s : ℝ} {η g : ℂ → ℂ} {w : ℂ}
    (hg : ∀ᶠ u in 𝓝 w, DifferentiableAt ℂ g u) (hs : 0 ≤ s)
    (hg_slit : g w ∈ Complex.slitPlane) (hp0 : mShGPotential α s (g w) ≠ 0)
    (hdg : deriv g w ^ 2 = (mShGPotential α s (g w))⁻¹) (hη : ContDiffAt ℝ 2 η (g w)) :
    let ηHat : ℂ → ℂ := fun u ↦ η (g u) -
      (4 : ℂ)⁻¹ * Complex.log (mShGPotential α s (g u) * mShGPotential α s (conj (g u)))
    shGEoMResidual ηHat w = (deriv g w * conj (deriv g w)) * mShGEoMResidual α s η (g w) := by
  dsimp only; set p₀ : ℂ := mShGPotential α s (g w)
  set logP : ℂ → ℂ := fun u ↦ Complex.log p₀ + Complex.log (mShGPotential α s (g u) / p₀)
  have hslit_nhds : ∀ᶠ u in 𝓝 w, g u ∈ Complex.slitPlane :=
    hg.self_of_nhds.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hg_slit)
  have hq_slit : ∀ᶠ u in 𝓝 w, mShGPotential α s (g u) / p₀ ∈ Complex.slitPlane :=
    (((differentiableAt_mShGPotential α s hg_slit).continuousAt.comp
      hg.self_of_nhds.continuousAt).div_const p₀).eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp [p₀, div_self hp0]))
  have hlogP : ∀ᶠ u in 𝓝 w, DifferentiableAt ℂ logP u := by
    filter_upwards [hg, hslit_nhds, hq_slit] with u hgu hsu hqu
    exact ((Complex.differentiableAt_log hqu).comp u
      (((differentiableAt_mShGPotential α s hsu).comp u hgu).div_const p₀)).const_add _
  have hp_nhds : ∀ᶠ u in 𝓝 w, Complex.exp (logP u) = mShGPotential α s (g u) := by
    filter_upwards [hq_slit] with u hqu
    simp only [logP, Complex.exp_add, Complex.exp_log hp0,
      Complex.exp_log (Complex.slitPlane_ne_zero hqu), mul_div_cancel₀ _ hp0]
  have hcongr : (fun u ↦ η (g u) -
      (4 : ℂ)⁻¹ * Complex.log (mShGPotential α s (g u) * mShGPotential α s (conj (g u)))) =ᶠ[𝓝 w]
      fun u ↦ η (g u) - (4 : ℂ)⁻¹ * (logP u + conj (logP u)) := by
    filter_upwards [hslit_nhds, hp_nhds] with u hsu hpu
    rw [log_mShGPotential_mul_conj hs hsu hpu]
  rw [shGEoMResidual_congr_nhds hcongr]
  exact shGEoMResidual_coordChange hg hlogP hs hg_slit hp_nhds.self_of_nhds
    (by rw [Complex.exp_neg, hp_nhds.self_of_nhds, hdg]) hη

/-- Equivalence of unmodified and modified sinh-Gordon solutions under `dw = √p dz` via the
canonical logarithm `\eqref{eqn:hat(eta)}`. -/
theorem shGEoMResidual_coordChange_log_eq_zero_iff {α s : ℝ} {η g : ℂ → ℂ} {w : ℂ}
    (hg : ∀ᶠ u in 𝓝 w, DifferentiableAt ℂ g u) (hs : 0 ≤ s)
    (hg_slit : g w ∈ Complex.slitPlane) (hp0 : mShGPotential α s (g w) ≠ 0)
    (hdg : deriv g w ^ 2 = (mShGPotential α s (g w))⁻¹) (hη : ContDiffAt ℝ 2 η (g w)) :
    let ηHat : ℂ → ℂ := fun u ↦ η (g u) -
      (4 : ℂ)⁻¹ * Complex.log (mShGPotential α s (g u) * mShGPotential α s (conj (g u)))
    shGEoMResidual ηHat w = 0 ↔ mShGEoMResidual α s η (g w) = 0 := by
  dsimp only; rw [shGEoMResidual_coordChange_log hg hs hg_slit hp0 hdg hη, mul_eq_zero]
  have hdg0 : deriv g w ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hdg; exact inv_ne_zero hp0 hdg.symm
  simp [hdg0, show conj (deriv g w) ≠ 0 from fun h ↦ hdg0 (by simpa using congrArg conj h)]

end CoordChange

end Papers.arxiv_2212_13957
