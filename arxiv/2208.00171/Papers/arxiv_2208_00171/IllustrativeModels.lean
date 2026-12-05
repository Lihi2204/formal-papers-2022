module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Klein-Gordon particles in
   G\"odel-type Som-Raychaudhuri cosmic string spacetime and the phenomenon of spacetime
   associated degeneracies", arXiv:2208.00171 (v1), https://arxiv.org/abs/2208.00171, DOI:
   https://doi.org/10.1088/1402-4896/aca72b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LaguerreSturmLiouville
public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.Defs
public import Papers.arxiv_2208_00171.PSLET
public import Papers.arxiv_2208_00171.SomRaychaudhuriHeun
public import Papers.arxiv_2208_00171.TrivialGodelOscillator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Illustrative Klein–Gordon Models via PSLET and Exact Laguerre Reductions

Formalizes Sections 5.1, 5.2, and 5.3 of Omar Mustafa, *"Klein-Gordon particles in Gödel-type
Som-Raychaudhuri cosmic string spacetime and the phenomenon of spacetime associated degeneracies"*
(`arXiv:2208.00171v1`, `Phys. Scr. 98 (2023) 015302`) using standard Lean axioms:

1. **Section 5.1 (KG-oscillator I via 1D PSLET, Eqs. `(1D PSLET)`–`(En Oscillator)`)**:
   exact PSLET solvability `E₁ = E₂ = E₃ = 0` at `D = 1` for parity `ℓ ∈ {0, 1}` and matching
   against the relativistic eigenvalues `E_±` from `TrivialGodelOscillator.lean`.
2. **Section 5.2 (Quasi-free KG-oscillator in SR spacetime, Eqs. `(KG eq3)`–`(HO3)`)**:
   `V = eA_φ = S = 0` reduction, `D = 2` PSLET exactness, full 4-branch equivalence `(HO1) ↔ (HO3)`,
   `L²((0, ∞))` Laguerre Sturm–Liouville eigenstates solving 4D `kgCovariantOp`, and STAD symmetry.
3. **Section 5.3 (KG-Coulombic particle at `Ω = 0`, Eqs. `(KG-Coulomb eq)`–`(Exact KG Coulomb
   energies)`)**: scalar Coulomb reduction, counterexample and sharp repair for `r₀`,
   `D = 2` PSLET Coulomb exactness, attractive (`m β₂ < 0`) `L²((0, ∞))` Laguerre eigenstates for
   4D `kgCovariantOp`, repulsive (`m β₂ ≥ 0`) nonexistence via `ODE.hardy_ineq_halfline`, and the
   `(Heun7)` collapse mismatch.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Polynomial Set Topology

namespace Papers.arxiv_2208_00171

/-! ### 0. Shared Separation and Complexification Helpers -/

private lemma srSeparatedWavefunction_diff_of_contDiffOn {E ℓ k_z : ℝ} {R_re : ℝ → ℝ}
    (hR_cd : ContDiffOn ℝ 2 R_re (Ioi 0)) :
    let R : ℝ → ℂ := fun r ↦ (R_re r : ℂ)
    let Ψ := srSeparatedWavefunction E ℓ k_z R
    (∀ r ∈ Ioi (0 : ℝ), DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r ∧
        deriv (deriv R) r = ((deriv (deriv R_re) r : ℝ) : ℂ)) ∧
      (∀ x : Fin 4 → ℝ, 0 < x 1 → ∀ μ ν : Fin 4,
        DifferentiableAt ℝ (fun s : ℝ ↦ Ψ (Function.update x μ s)) (x μ) ∧
          DifferentiableAt ℝ (fun s : ℝ ↦ partialDeriv4 ν Ψ (Function.update x μ s)) (x μ)) := by
  intro R Ψ
  have hR_at : ∀ r ∈ Ioi (0 : ℝ), ContDiffAt ℝ 2 R_re r := fun r hr ↦
    hR_cd.contDiffAt (isOpen_Ioi.mem_nhds hr)
  have hR_c : ∀ r ∈ Ioi (0 : ℝ), ContDiffAt ℝ 2 R r := fun r hr ↦
    Complex.ofRealCLM.contDiff.contDiffAt.comp r (hR_at r hr)
  have hR_pair : ∀ r ∈ Ioi (0 : ℝ), DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r ∧
      deriv (deriv R) r = ((deriv (deriv R_re) r : ℝ) : ℂ) := by
    intro r hr
    have hcd := hR_c r hr
    have hd1 : DifferentiableAt ℝ R r := hcd.differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (deriv R) r := by
      have hev : deriv R =ᶠ[𝓝 r] fun t ↦ fderiv ℝ R t (1 : ℝ) :=
        Eventually.of_forall fun _ ↦ fderiv_apply_one_eq_deriv.symm
      exact (((hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const (1 : ℝ))).congr_of_eventuallyEq hev
    have hev_d : deriv R =ᶠ[𝓝 r] fun t ↦ ((deriv R_re t : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
      have hdt : DifferentiableAt ℝ R_re t := (hR_at t ht).differentiableAt (by norm_num)
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hdt.hasDerivAt).deriv
    have hd2_re : DifferentiableAt ℝ (deriv R_re) r := by
      have hev : deriv R_re =ᶠ[𝓝 r] fun t ↦ fderiv ℝ R_re t (1 : ℝ) :=
        Eventually.of_forall fun _ ↦ fderiv_apply_one_eq_deriv.symm
      exact (((((hR_at r hr).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).clm_apply (differentiableAt_const (1 : ℝ)))).congr_of_eventuallyEq hev
    refine ⟨hd1, hd2, ?_⟩
    rw [hev_d.deriv_eq]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hd2_re.hasDerivAt).deriv
  refine ⟨hR_pair, fun x hx1 μ ν ↦ ?_⟩
  have hΨ_cd : ContDiffAt ℝ 2 Ψ x := by
    have hcoord (i : Fin 4) : ContDiffAt ℝ 2 (fun y : Fin 4 → ℝ ↦ y i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff.contDiffAt
    have hph : ContDiffAt ℝ 2 (fun y : Fin 4 → ℝ ↦
        Complex.exp (Complex.I * ((ℓ * y 2 + k_z * y 3 - E * y 0 : ℝ) : ℂ))) x := by
      have harg : ContDiffAt ℝ 2 (fun y : Fin 4 → ℝ ↦ ℓ * y 2 + k_z * y 3 - E * y 0) x :=
        ((contDiffAt_const.mul (hcoord 2)).add (contDiffAt_const.mul (hcoord 3))).sub
          (contDiffAt_const.mul (hcoord 0))
      exact Complex.contDiff_exp.contDiffAt.comp x
        (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x harg))
    have hnum : ContDiffAt ℝ 2 (fun y : Fin 4 → ℝ ↦ R (y 1)) x :=
      (hR_c (x 1) hx1).comp x (hcoord 1)
    have hsq : ContDiffAt ℝ 2 (fun y : Fin 4 → ℝ ↦ ((Real.sqrt (y 1) : ℝ) : ℂ)) x := by
      have hs : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.sqrt t) (x 1) :=
        ((contDiffAt_id).sqrt hx1.ne')
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp (x 1) hs).comp x (hcoord 1)
    have hden_ne : ((Real.sqrt (x 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx1).ne'
    have hfun : Ψ = fun y : Fin 4 → ℝ ↦
        Complex.exp (Complex.I * ((ℓ * y 2 + k_z * y 3 - E * y 0 : ℝ) : ℂ)) *
          (R (y 1) * (((Real.sqrt (y 1) : ℝ) : ℂ))⁻¹) := by
      ext y
      dsimp only [Ψ]
      rw [srSeparatedWavefunction_def, div_eq_mul_inv]
    rw [hfun]
    exact hph.mul (hnum.mul (hsq.inv hden_ne))
  have hupd (p : Fin 4 → ℝ) (σ : Fin 4) :
      HasDerivAt (fun s : ℝ ↦ Function.update p σ s) (Pi.single σ (1 : ℝ)) (p σ) := by
    rw [hasDerivAt_pi]
    intro i
    by_cases hi : i = σ
    · subst hi
      simpa [Function.update_self] using (hasDerivAt_id (p i)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ Function.update_self i s p)
    · simpa [Function.update_of_ne hi, Pi.single_eq_of_ne hi] using
        (hasDerivAt_const (p σ) (p i)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ Function.update_of_ne hi s p)
  have h1 : DifferentiableAt ℝ (fun s : ℝ ↦ Ψ (Function.update x μ s)) (x μ) :=
    (Function.update_eq_self μ x ▸ hΨ_cd.differentiableAt (by norm_num)).comp (x μ)
      (hupd x μ).differentiableAt
  have hev_p : partialDeriv4 ν Ψ =ᶠ[𝓝 x] fun q ↦ fderiv ℝ Ψ q (Pi.single ν (1 : ℝ)) := by
    refine ((hΨ_cd.eventually (by norm_num)).mono fun q hq ↦ ?_)
    have hq_d := Function.update_eq_self ν q ▸ hq.differentiableAt (by norm_num)
    have hc := hq_d.hasFDerivAt.comp_hasDerivAt (q ν) (hupd q ν)
    simpa [partialDeriv4_def, Function.comp_def] using hc.deriv
  have h2_q : DifferentiableAt ℝ (fun q ↦ fderiv ℝ Ψ q (Pi.single ν (1 : ℝ))) x :=
    ((hΨ_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  have h2 : DifferentiableAt ℝ (fun s : ℝ ↦ partialDeriv4 ν Ψ (Function.update x μ s)) (x μ) := by
    have ht := (hupd x μ).continuousAt.tendsto
    rw [Function.update_eq_self] at ht
    have hev_s : (fun s : ℝ ↦ partialDeriv4 ν Ψ (Function.update x μ s)) =ᶠ[𝓝 (x μ)]
        fun s : ℝ ↦ fderiv ℝ Ψ (Function.update x μ s) (Pi.single ν (1 : ℝ)) :=
      ht.eventually hev_p
    exact ((Function.update_eq_self μ x ▸ h2_q).comp (x μ)
      (hupd x μ).differentiableAt).congr_of_eventuallyEq hev_s
  exact ⟨h1, h2⟩

/-! ### 1. Section 5.1: KG-Oscillator I via 1D PSLET (`Eqs. (1D PSLET)`–`(En Oscillator)`) -/

/-- Exact 1D PSLET solvability for KG-oscillator I (`main.tex:774-827`): for `D = 1` and
parity `ℓ ∈ {0, 1}`, the centrifugal core `ℓ_D (ℓ_D + 1)` vanishes, `β = -2k - 3/2`,
`lbar = 2k + ℓ + 1/2`, `u₀ = √(lbar / |γ̃|)`, `E₁ = E₂ = E₃ = 0`, and
`E₀ = 2 |γ̃| (2k + ℓ + 1/2) = 2 |γ̃| (n + 1/2)`. -/
theorem pslet1D_oscillator_exact {γ : ℝ} (hγ : γ ≠ 0) (k : ℕ) {ℓ : ℝ} (hℓ : ℓ = 0 ∨ ℓ = 1) :
    let γtilde : ℝ := 1 / γ
    let β : ℝ := -2 * (k : ℝ) - 3 / 2
    let lbar : ℝ := psletEllBar 1 ℓ β
    let c : ℝ := γtilde ^ 2
    let V : ℝ → ℝ := fun r ↦ c * r ^ 2
    let Q : ℝ := lbar ^ 2
    let r₀ : ℝ := (lbar ^ 2 / c) ^ (1 / 4 : ℝ)
    let e₁ := psletE 4 1 (psletEps1 β); let e₂ := psletE 4 2 (psletEps2 β)
    let e₃ := psletE 4 3 (psletEps3 r₀ Q (iteratedDeriv 3 V r₀))
    let e₄ := psletE 4 4 (psletEps4 r₀ Q (iteratedDeriv 4 V r₀))
    let d₁ := psletD 4 1 (psletDelta1 β); let d₂ := psletD 4 2 (psletDelta2 β)
    let d₃ := psletD 4 3 (psletDelta3 β); let d₄ := psletD 4 4 (psletDelta4 β)
    let d₅ := psletD 4 5 (psletDelta5 r₀ Q (iteratedDeriv 5 V r₀))
    let d₆ := psletD 4 6 (psletDelta6 r₀ Q (iteratedDeriv 6 V r₀))
    let α₁ := psletAlpha1 k 4 e₁ e₂ e₃ e₄
    let α₂ := psletAlpha2 k 4 e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆
    psletEllD 1 ℓ * (psletEllD 1 ℓ + 1) = 0 ∧
      (lbar = 2 * (k : ℝ) + ℓ + 1 / 2 ∧ 0 < lbar) ∧
      r₀ = Real.sqrt (lbar / |γtilde|) ∧
      psletEnergy1 Q r₀ 4 β k = 0 ∧
      psletEnergy2 Q r₀ β α₁ = 0 ∧
      psletEnergy3 Q r₀ α₂ = 0 ∧
      psletTotalEnergy lbar r₀ (V r₀) β α₁ α₂ = 2 * |γtilde| * (2 * (k : ℝ) + ℓ + 1 / 2) ∧
      psletTotalEnergy lbar r₀ (V r₀) β α₁ α₂ =
        2 * |γtilde| * (((2 * k + if ℓ = 0 then 0 else 1 : ℕ) : ℝ) + 1 / 2) := by
  dsimp only
  set γtilde : ℝ := 1 / γ
  set β : ℝ := -2 * (k : ℝ) - 3 / 2
  set lbar : ℝ := psletEllBar 1 ℓ β
  set c : ℝ := γtilde ^ 2
  have hγt : γtilde ≠ 0 := one_div_ne_zero hγ
  have hc : 0 < c := sq_pos_of_ne_zero hγt
  have hlbar : lbar = 2 * (k : ℝ) + ℓ + 1 / 2 := by
    dsimp [lbar, β]
    rw [psletEllBar_def, psletEllD_one]
    ring
  have hlbar_pos : 0 < lbar := by
    rw [hlbar]
    rcases hℓ with rfl | rfl <;> positivity
  obtain ⟨_, _, _, hE1, hE2, hE3, hEtot⟩ := psletHO_exact hc hlbar_pos k
  have hr0_eq : (lbar ^ 2 / c) ^ (1 / 4 : ℝ) = Real.sqrt (lbar / |γtilde|) := by
    rw [show lbar ^ 2 / c = (lbar / |γtilde|) ^ 2 by rw [div_pow, sq_abs],
      ← Real.rpow_natCast (lbar / |γtilde|) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hsqrtc : Real.sqrt c = |γtilde| := Real.sqrt_sq_eq_abs γtilde
  have hEtot' : 2 * Real.sqrt c * lbar = 2 * |γtilde| * (2 * (k : ℝ) + ℓ + 1 / 2) := by
    rw [hsqrtc, hlbar]
  have hnat : 2 * (k : ℝ) + ℓ + 1 / 2 =
      ((2 * k + if ℓ = 0 then 0 else 1 : ℕ) : ℝ) + 1 / 2 := by
    rcases hℓ with rfl | rfl
    · simp
    · simp [one_ne_zero]
  refine ⟨psletEllD_one_parity hℓ, ⟨hlbar, hlbar_pos⟩, hr0_eq, hE1, hE2, hE3,
    hEtot.trans hEtot', ?_⟩
  rw [hEtot.trans hEtot', hnat]

/-- Matching of 1D PSLET oscillator eigenvalues `Eq. (En Oscillator)` with the exact relativistic
energies `E_±` of KG-oscillator I (`Eqs. (Sec2a1)`–`(Sec2a2)`). -/
theorem pslet1D_oscillator_matches_kg_energies {α : ℝ} (hα : 0 < α) (m k_z : ℝ) (k : ℕ)
    {ℓ : ℝ} (hℓ : ℓ = 0 ∨ ℓ = 1) {E : ℝ} (hE : E ≠ 0) :
    let n : ℕ := 2 * k + if ℓ = 0 then 0 else 1
    let γ : ℝ := α * E
    let γtilde : ℝ := 1 / γ
    (m ^ 2 + k_z ^ 2 - E ^ 2) / γ ^ 2 = -(2 * |γtilde| * ((n : ℝ) + 1 / 2)) ↔
      E = trivialGodelOscIEnergyPos α m k_z n ∨ E = trivialGodelOscIEnergyNeg α m k_z n := by
  dsimp only
  have hdiv : (m ^ 2 + k_z ^ 2 - E ^ 2) / (α * E) ^ 2 =
      (m ^ 2 + k_z ^ 2 - E ^ 2) / (α ^ 2 * E ^ 2) := by
    rw [mul_pow]
  have hrhs : -(2 * |1 / (α * E)| * (((2 * k + if ℓ = 0 then 0 else 1 : ℕ) : ℝ) + 1 / 2)) =
      -(1 / |α * E|) * (2 * ((2 * k + if ℓ = 0 then 0 else 1 : ℕ) : ℝ) + 1) := by
    rw [abs_div, abs_one]
    ring
  rw [hdiv, hrhs]
  rcases hℓ with rfl | rfl
  · simp only [ite_true, add_zero]
    exact trivialGodelOscIEnergy_quantization_iff hα m k_z (2 * k) hE
  · simp only [one_ne_zero, ite_false]
    exact trivialGodelOscIEnergy_quantization_iff hα m k_z (2 * k + 1) hE

/-! ### 2. Section 5.2: Quasi-Free KG-Oscillator in SR Spacetime (`Eqs. (KG eq3)`–`(HO3)`) -/

/-- Positive-helicity quantum number `ǹ_+ = 2k + |ℓ / α| + ℓ / α + 1` (`Eq. (HO2)`). -/
def quasiFreeNPlus (α ℓ : ℝ) (k : ℕ) : ℝ :=
  2 * (k : ℝ) + |ℓ / α| + ℓ / α + 1

theorem quasiFreeNPlus_def (α ℓ : ℝ) (k : ℕ) :
    quasiFreeNPlus α ℓ k = 2 * (k : ℝ) + |ℓ / α| + ℓ / α + 1 :=
  quasiFreeNPlus.eq_1 α ℓ k

/-- Negative-helicity quantum number `ǹ_- = 2k + |ℓ / α| - ℓ / α + 1` (`Eq. (HO2)`). -/
def quasiFreeNMinus (α ℓ : ℝ) (k : ℕ) : ℝ :=
  2 * (k : ℝ) + |ℓ / α| - ℓ / α + 1

theorem quasiFreeNMinus_def (α ℓ : ℝ) (k : ℕ) :
    quasiFreeNMinus α ℓ k = 2 * (k : ℝ) + |ℓ / α| - ℓ / α + 1 :=
  quasiFreeNMinus.eq_1 α ℓ k

/-- All four energy branches `E_{k,ℓ,±}^{(±)}` of `Eq. (HO3)`: `bOmega = true` selects `Ω > 0`
(`(+)`) and `false` selects `Ω < 0` (`(-)`), while `bPos = true`/`false` selects positive/negative
energy. -/
def quasiFreeEnergy (α Ω m ℓ k_z : ℝ) (k : ℕ) (bOmega bPos : Bool) : ℝ :=
  if bOmega then
    if bPos then
      |Ω| * quasiFreeNPlus α ℓ k + Real.sqrt (Ω ^ 2 * quasiFreeNPlus α ℓ k ^ 2 + k_z ^ 2 + m ^ 2)
    else
      -|Ω| * quasiFreeNMinus α ℓ k - Real.sqrt (Ω ^ 2 * quasiFreeNMinus α ℓ k ^ 2 + k_z ^ 2 + m ^ 2)
  else
    if bPos then
      |Ω| * quasiFreeNMinus α ℓ k + Real.sqrt (Ω ^ 2 * quasiFreeNMinus α ℓ k ^ 2 + k_z ^ 2 + m ^ 2)
    else
      -|Ω| * quasiFreeNPlus α ℓ k - Real.sqrt (Ω ^ 2 * quasiFreeNPlus α ℓ k ^ 2 + k_z ^ 2 + m ^ 2)

theorem quasiFreeEnergy_def (α Ω m ℓ k_z : ℝ) (k : ℕ) (bOmega bPos : Bool) :
    quasiFreeEnergy α Ω m ℓ k_z k bOmega bPos =
      if bOmega then
        if bPos then
          |Ω| * quasiFreeNPlus α ℓ k +
            Real.sqrt (Ω ^ 2 * quasiFreeNPlus α ℓ k ^ 2 + k_z ^ 2 + m ^ 2)
        else
          -|Ω| * quasiFreeNMinus α ℓ k -
            Real.sqrt (Ω ^ 2 * quasiFreeNMinus α ℓ k ^ 2 + k_z ^ 2 + m ^ 2)
      else
        if bPos then
          |Ω| * quasiFreeNMinus α ℓ k +
            Real.sqrt (Ω ^ 2 * quasiFreeNMinus α ℓ k ^ 2 + k_z ^ 2 + m ^ 2)
        else
          -|Ω| * quasiFreeNPlus α ℓ k -
            Real.sqrt (Ω ^ 2 * quasiFreeNPlus α ℓ k ^ 2 + k_z ^ 2 + m ^ 2) :=
  quasiFreeEnergy.eq_1 α Ω m ℓ k_z k bOmega bPos

@[simp]
theorem quasiFreeEnergy_true_true (α Ω m ℓ k_z : ℝ) (k : ℕ) :
    quasiFreeEnergy α Ω m ℓ k_z k true true =
      |Ω| * quasiFreeNPlus α ℓ k +
        Real.sqrt (Ω ^ 2 * quasiFreeNPlus α ℓ k ^ 2 + k_z ^ 2 + m ^ 2) := by
  rw [quasiFreeEnergy_def]; rfl

@[simp]
theorem quasiFreeEnergy_true_false (α Ω m ℓ k_z : ℝ) (k : ℕ) :
    quasiFreeEnergy α Ω m ℓ k_z k true false =
      -|Ω| * quasiFreeNMinus α ℓ k -
        Real.sqrt (Ω ^ 2 * quasiFreeNMinus α ℓ k ^ 2 + k_z ^ 2 + m ^ 2) := by
  rw [quasiFreeEnergy_def]; rfl

@[simp]
theorem quasiFreeEnergy_false_true (α Ω m ℓ k_z : ℝ) (k : ℕ) :
    quasiFreeEnergy α Ω m ℓ k_z k false true =
      |Ω| * quasiFreeNMinus α ℓ k +
        Real.sqrt (Ω ^ 2 * quasiFreeNMinus α ℓ k ^ 2 + k_z ^ 2 + m ^ 2) := by
  rw [quasiFreeEnergy_def]; rfl

@[simp]
theorem quasiFreeEnergy_false_false (α Ω m ℓ k_z : ℝ) (k : ℕ) :
    quasiFreeEnergy α Ω m ℓ k_z k false false =
      -|Ω| * quasiFreeNPlus α ℓ k -
        Real.sqrt (Ω ^ 2 * quasiFreeNPlus α ℓ k ^ 2 + k_z ^ 2 + m ^ 2) := by
  rw [quasiFreeEnergy_def]; rfl

theorem quasiFreeNPlus_ge_one (α ℓ : ℝ) (k : ℕ) : 1 ≤ quasiFreeNPlus α ℓ k := by
  rw [quasiFreeNPlus_def]
  linarith [neg_abs_le (ℓ / α), Nat.cast_nonneg (α := ℝ) k]

theorem quasiFreeNMinus_ge_one (α ℓ : ℝ) (k : ℕ) : 1 ≤ quasiFreeNMinus α ℓ k := by
  rw [quasiFreeNMinus_def]
  linarith [le_abs_self (ℓ / α), Nat.cast_nonneg (α := ℝ) k]

theorem quasiFreeEnergy_pos {α Ω m ℓ k_z : ℝ} (hΩ : Ω ≠ 0) (k : ℕ) (bOmega : Bool) :
    0 < quasiFreeEnergy α Ω m ℓ k_z k bOmega true := by
  have hΩ_pos : 0 < |Ω| := abs_pos.mpr hΩ
  cases bOmega
  · rw [quasiFreeEnergy_false_true]
    have hn := quasiFreeNMinus_ge_one α ℓ k
    have hs : 0 ≤ Real.sqrt (Ω ^ 2 * quasiFreeNMinus α ℓ k ^ 2 + k_z ^ 2 + m ^ 2) :=
      Real.sqrt_nonneg _
    nlinarith
  · rw [quasiFreeEnergy_true_true]
    have hn := quasiFreeNPlus_ge_one α ℓ k
    have hs : 0 ≤ Real.sqrt (Ω ^ 2 * quasiFreeNPlus α ℓ k ^ 2 + k_z ^ 2 + m ^ 2) :=
      Real.sqrt_nonneg _
    nlinarith

theorem quasiFreeEnergy_neg {α Ω m ℓ k_z : ℝ} (hΩ : Ω ≠ 0) (k : ℕ) (bOmega : Bool) :
    quasiFreeEnergy α Ω m ℓ k_z k bOmega false < 0 := by
  have hΩ_pos : 0 < |Ω| := abs_pos.mpr hΩ
  cases bOmega
  · rw [quasiFreeEnergy_false_false]
    have hn := quasiFreeNPlus_ge_one α ℓ k
    have hs : 0 ≤ Real.sqrt (Ω ^ 2 * quasiFreeNPlus α ℓ k ^ 2 + k_z ^ 2 + m ^ 2) :=
      Real.sqrt_nonneg _
    nlinarith
  · rw [quasiFreeEnergy_true_false]
    have hn := quasiFreeNMinus_ge_one α ℓ k
    have hs : 0 ≤ Real.sqrt (Ω ^ 2 * quasiFreeNMinus α ℓ k ^ 2 + k_z ^ 2 + m ^ 2) :=
      Real.sqrt_nonneg _
    nlinarith

/-- Specialization of `pdmKG1Residual` at `V = 0`, `eA_φ = 0`, `S = 0` to `Eq. (KG eq3)`. -/
theorem quasiFree_kg_eq3_eq {α : ℝ} (hα : α ≠ 0) (Ω m E ℓ k_z : ℝ) (R : ℝ → ℂ) {r : ℝ}
    (hr : r ≠ 0) :
    pdmKG1Residual α Ω (fun _ ↦ 0) (fun _ ↦ 0) m (fun _ ↦ 0) E ℓ k_z R r =
      deriv (deriv R) r -
        ((((((ℓ / α) ^ 2 - 1 / 4) / r ^ 2 + Ω ^ 2 * E ^ 2 * r ^ 2 -
          (E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + m ^ 2))) : ℝ) : ℂ)) * R r := by
  rw [pdmKG1Residual_zero_potential_eq hα Ω m (fun _ ↦ 0) E ℓ k_z R hr]
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  congr 2; push_cast; ring

/-- Exact `D = 2` PSLET solvability for the quasi-free KG-oscillator (`Eq. (quasi-free HO
energies)`, `main.tex:850-882`). -/
theorem quasiFree_pslet_exact {Ω E : ℝ} (hΩE : Ω * E ≠ 0) (α ℓ : ℝ) (k : ℕ) :
    let β : ℝ := -2 * (k : ℝ) - 3 / 2
    let lbar : ℝ := psletEllBar 2 |ℓ / α| β
    let c : ℝ := Ω ^ 2 * E ^ 2
    let V : ℝ → ℝ := fun r ↦ c * r ^ 2
    let Q : ℝ := lbar ^ 2
    let r₀ : ℝ := (lbar ^ 2 / c) ^ (1 / 4 : ℝ)
    let e₁ := psletE 4 1 (psletEps1 β); let e₂ := psletE 4 2 (psletEps2 β)
    let e₃ := psletE 4 3 (psletEps3 r₀ Q (iteratedDeriv 3 V r₀))
    let e₄ := psletE 4 4 (psletEps4 r₀ Q (iteratedDeriv 4 V r₀))
    let d₁ := psletD 4 1 (psletDelta1 β); let d₂ := psletD 4 2 (psletDelta2 β)
    let d₃ := psletD 4 3 (psletDelta3 β); let d₄ := psletD 4 4 (psletDelta4 β)
    let d₅ := psletD 4 5 (psletDelta5 r₀ Q (iteratedDeriv 5 V r₀))
    let d₆ := psletD 4 6 (psletDelta6 r₀ Q (iteratedDeriv 6 V r₀))
    let α₁ := psletAlpha1 k 4 e₁ e₂ e₃ e₄
    let α₂ := psletAlpha2 k 4 e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆
    psletEllD 2 |ℓ / α| = |ℓ / α| - 1 / 2 ∧
      (lbar = 2 * (k : ℝ) + |ℓ / α| + 1 ∧ 0 < lbar) ∧
      r₀ = Real.sqrt (lbar / |Ω * E|) ∧
      psletEnergy1 Q r₀ 4 β k = 0 ∧
      psletEnergy2 Q r₀ β α₁ = 0 ∧
      psletEnergy3 Q r₀ α₂ = 0 ∧
      psletTotalEnergy lbar r₀ (V r₀) β α₁ α₂ = 2 * |Ω * E| * (2 * (k : ℝ) + |ℓ / α| + 1) := by
  dsimp only
  set β : ℝ := -2 * (k : ℝ) - 3 / 2
  set lbar : ℝ := psletEllBar 2 |ℓ / α| β
  set c : ℝ := Ω ^ 2 * E ^ 2
  have hc_eq : c = (Ω * E) ^ 2 := by dsimp [c]; ring
  have hc : 0 < c := hc_eq ▸ sq_pos_of_ne_zero hΩE
  have h2 := psletEllD_two_abs (ℓ / α)
  have hlbar : lbar = 2 * (k : ℝ) + |ℓ / α| + 1 := by
    dsimp [lbar, β]
    rw [psletEllBar_def, h2.1]
    ring
  have hlbar_pos : 0 < lbar := by rw [hlbar]; positivity
  obtain ⟨_, _, _, hE1, hE2, hE3, hEtot⟩ := psletHO_exact hc hlbar_pos k
  have hr0_eq : (lbar ^ 2 / c) ^ (1 / 4 : ℝ) = Real.sqrt (lbar / |Ω * E|) := by
    rw [show lbar ^ 2 / c = (lbar / |Ω * E|) ^ 2 by rw [hc_eq, div_pow, sq_abs],
      ← Real.rpow_natCast (lbar / |Ω * E|) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hsqrtc : Real.sqrt c = |Ω * E| := by rw [hc_eq, Real.sqrt_sq_eq_abs]
  refine ⟨h2.1, ⟨hlbar, hlbar_pos⟩, hr0_eq, hE1, hE2, hE3, ?_⟩
  rw [hEtot, hsqrtc, hlbar]

private lemma quad_root_signed_iff {E A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ((0 < E ∧ E ^ 2 - 2 * A * E - B = 0) ↔ E = A + Real.sqrt (A ^ 2 + B)) ∧
      ((E < 0 ∧ E ^ 2 + 2 * A * E - B = 0) ↔ E = -A - Real.sqrt (A ^ 2 + B)) := by
  set S : ℝ := Real.sqrt (A ^ 2 + B)
  have hS_sq : S ^ 2 = A ^ 2 + B := Real.sq_sqrt (by positivity)
  have hAS : A ≤ S := Real.le_sqrt_of_sq_le (by linarith)
  constructor
  · constructor
    · rintro ⟨hEp, hq⟩
      have hsq : (E - A) ^ 2 = S ^ 2 := by rw [hS_sq]; linear_combination hq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · linarith
      · exact absurd (by linarith : E ≤ 0) hEp.not_ge
    · intro h
      rw [h]
      refine ⟨by positivity, ?_⟩
      linear_combination hS_sq
  · constructor
    · rintro ⟨hEn, hq⟩
      have hsq : (E + A) ^ 2 = S ^ 2 := by rw [hS_sq]; linear_combination hq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact absurd (by linarith : 0 ≤ E) (not_le_of_gt hEn)
      · linarith
    · intro h
      rw [h]
      refine ⟨by linarith [Real.sqrt_nonneg (A ^ 2 + B)], ?_⟩
      linear_combination hS_sq

private lemma quasiFree_ho1_iff_ho3_pos {Ω E : ℝ} (hΩ : 0 < Ω) (hE : E ≠ 0) (α m ℓ k_z : ℝ)
    (k : ℕ) :
    E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + m ^ 2) =
        2 * |Ω * E| * (2 * (k : ℝ) + |ℓ / α| + 1) ↔
      E = quasiFreeEnergy α Ω m ℓ k_z k true true ∨
        E = quasiFreeEnergy α Ω m ℓ k_z k true false := by
  have hnp_pos : 0 < quasiFreeNPlus α ℓ k :=
    lt_of_lt_of_le zero_lt_one (quasiFreeNPlus_ge_one α ℓ k)
  have hnm_pos : 0 < quasiFreeNMinus α ℓ k :=
    lt_of_lt_of_le zero_lt_one (quasiFreeNMinus_ge_one α ℓ k)
  have hnp_eq : quasiFreeNPlus α ℓ k = 2 * (k : ℝ) + |ℓ / α| + 1 + ℓ / α := by
    rw [quasiFreeNPlus_def]; ring
  have hnm_eq : quasiFreeNMinus α ℓ k = 2 * (k : ℝ) + |ℓ / α| + 1 - ℓ / α := by
    rw [quasiFreeNMinus_def]; ring
  have hB : 0 ≤ k_z ^ 2 + m ^ 2 := by positivity
  have hqp := (quad_root_signed_iff (E := E) (mul_pos hΩ hnp_pos) hB).1
  have hqm := (quad_root_signed_iff (E := E) (mul_pos hΩ hnm_pos) hB).2
  have hrad (n : ℝ) : (Ω * n) ^ 2 + (k_z ^ 2 + m ^ 2) = Ω ^ 2 * n ^ 2 + k_z ^ 2 + m ^ 2 := by
    ring
  rw [hrad] at hqp hqm
  simp only [quasiFreeEnergy_true_true, quasiFreeEnergy_true_false, abs_of_pos hΩ]
  rw [show -Ω * quasiFreeNMinus α ℓ k = -(Ω * quasiFreeNMinus α ℓ k) by ring]
  constructor
  · intro h
    rcases lt_or_gt_of_ne hE with hEneg | hEpos
    · right
      refine hqm.mp ⟨hEneg, ?_⟩
      rw [abs_of_neg (mul_neg_of_pos_of_neg hΩ hEneg)] at h
      rw [hnm_eq]
      linear_combination h
    · left
      refine hqp.mp ⟨hEpos, ?_⟩
      rw [abs_of_pos (mul_pos hΩ hEpos)] at h
      rw [hnp_eq]
      linear_combination h
  · rintro (h | h)
    · obtain ⟨hEpos, hq⟩ := hqp.mpr h
      rw [abs_of_pos (mul_pos hΩ hEpos)]
      rw [hnp_eq] at hq
      linear_combination hq
    · obtain ⟨hEneg, hq⟩ := hqm.mpr h
      rw [abs_of_neg (mul_neg_of_pos_of_neg hΩ hEneg)]
      rw [hnm_eq] at hq
      linear_combination hq

/-- Exact equivalence between the quasi-free quantization condition `(HO1)` and the four
closed-form vorticity/sign energy branches `(HO3)` (`Ω ≠ 0`, `E ≠ 0`). -/
theorem quasiFree_ho1_iff_ho3 {Ω E : ℝ} (hΩ : Ω ≠ 0) (hE : E ≠ 0) (α m ℓ k_z : ℝ) (k : ℕ) :
    E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + m ^ 2) =
        2 * |Ω * E| * (2 * (k : ℝ) + |ℓ / α| + 1) ↔
      (0 ≤ Ω → E = quasiFreeEnergy α Ω m ℓ k_z k true true ∨
        E = quasiFreeEnergy α Ω m ℓ k_z k true false) ∧
      (Ω ≤ 0 → E = quasiFreeEnergy α Ω m ℓ k_z k false true ∨
        E = quasiFreeEnergy α Ω m ℓ k_z k false false) := by
  rcases lt_or_gt_of_ne hΩ with hΩneg | hΩpos
  · simp only [hΩneg.not_ge, false_implies, true_and, hΩneg.le, forall_const]
    have hpos := quasiFree_ho1_iff_ho3_pos (neg_pos.mpr hΩneg) hE α m (-ℓ) k_z k
    have hp : quasiFreeNPlus α (-ℓ) k = quasiFreeNMinus α ℓ k := by
      rw [quasiFreeNPlus_def, quasiFreeNMinus_def, neg_div, abs_neg]; ring
    have hm : quasiFreeNMinus α (-ℓ) k = quasiFreeNPlus α ℓ k := by
      rw [quasiFreeNMinus_def, quasiFreeNPlus_def, neg_div, abs_neg]; ring
    have he1 : quasiFreeEnergy α (-Ω) m (-ℓ) k_z k true true =
        quasiFreeEnergy α Ω m ℓ k_z k false true := by
      rw [quasiFreeEnergy_true_true, quasiFreeEnergy_false_true, hp, abs_neg, neg_sq]
    have he2 : quasiFreeEnergy α (-Ω) m (-ℓ) k_z k true false =
        quasiFreeEnergy α Ω m ℓ k_z k false false := by
      rw [quasiFreeEnergy_true_false, quasiFreeEnergy_false_false, hm, abs_neg, neg_sq]
    rw [show 2 * (-ℓ / α) * (-Ω) = 2 * (ℓ / α) * Ω by ring,
      show |-Ω * E| = |Ω * E| by rw [neg_mul, abs_neg],
      show |-ℓ / α| = |ℓ / α| by rw [neg_div, abs_neg], he1, he2] at hpos
    exact hpos
  · simp only [hΩpos.not_ge, false_implies, and_true, hΩpos.le, forall_const]
    exact quasiFree_ho1_iff_ho3_pos hΩpos hE α m ℓ k_z k


/-- Analytic properties of the quasi-free radial eigenfunctions
`ODE.laguerreSturmFunction (|Ω * E|) (|ℓ / α|) k`: smoothness on `(0, ∞)`, `L²((0, ∞))`
orthonormality, boundary decay at `0⁺` and `∞`, and exact radial Sturm–Liouville ODE. -/
theorem quasiFree_radial_eigenfunction_props {Ω E : ℝ} (hΩ : Ω ≠ 0) (hE : E ≠ 0) (α ℓ : ℝ)
    (k : ℕ) :
    let β : ℝ := |Ω * E|
    let ξ : ℝ := |ℓ / α|
    ContDiffOn ℝ ⊤ (ODE.laguerreSturmFunction β ξ k) (Ioi 0) ∧
      (∀ j : ℕ, IntegrableOn
        (fun r ↦ ODE.laguerreSturmFunction β ξ j r * ODE.laguerreSturmFunction β ξ k r)
        (Ioi 0)) ∧
      (∀ j : ℕ, ∫ r in Ioi (0 : ℝ),
        ODE.laguerreSturmFunction β ξ j r * ODE.laguerreSturmFunction β ξ k r =
          if j = k then 1 else 0) ∧
      Tendsto (ODE.laguerreSturmFunction β ξ k) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (ODE.laguerreSturmFunction β ξ k) atTop (𝓝 0) ∧
      ∀ r ∈ Ioi (0 : ℝ),
        -deriv (deriv (ODE.laguerreSturmFunction β ξ k)) r +
          (Ω ^ 2 * E ^ 2 * r ^ 2 + ((ℓ / α) ^ 2 - 1 / 4) / r ^ 2) *
            ODE.laguerreSturmFunction β ξ k r =
          2 * |Ω * E| * (2 * (k : ℝ) + |ℓ / α| + 1) * ODE.laguerreSturmFunction β ξ k r := by
  have hβ : 0 < |Ω * E| := abs_pos.mpr (mul_ne_zero hΩ hE)
  have hξ_neg1 : -1 < |ℓ / α| := by linarith [abs_nonneg (ℓ / α)]
  have hξ_half : -1 / 2 < |ℓ / α| := by linarith [abs_nonneg (ℓ / α)]
  refine ⟨ODE.contDiffOn_laguerreSturmFunction _ _ k,
    fun j ↦ ODE.integrableOn_laguerreSturmFunction_mul hβ hξ_neg1 j k,
    fun j ↦ ODE.integral_laguerreSturmFunction_mul hβ hξ_neg1 j k,
    ODE.tendsto_laguerreSturmFunction_zero_right _ hξ_half k,
    ODE.tendsto_laguerreSturmFunction_atTop hβ _ k, fun r hr ↦ ?_⟩
  have hode := ODE.laguerreSturmFunction_ode (|Ω * E|) (|ℓ / α|) k hr
  rw [sq_abs (Ω * E), mul_pow, sq_abs (ℓ / α),
    show 2 * (k : ℝ) + 1 + |ℓ / α| = 2 * (k : ℝ) + |ℓ / α| + 1 by ring] at hode
  exact hode

/-- Radial `(PDM-KG1)` residual vanishes for `ODE.laguerreSturmFunction (|Ω * E|) (|ℓ / α|) k`
at every quasi-free eigenvalue `E = quasiFreeEnergy α Ω m ℓ k_z k (decide (0 < Ω)) bPos`. -/
theorem quasiFree_radial_solves_kg_eq3 {α Ω : ℝ} (hα : α ≠ 0) (hΩ : Ω ≠ 0) (m ℓ k_z : ℝ)
    (k : ℕ) (bPos : Bool) {r : ℝ} (hr : 0 < r) :
    let E : ℝ := quasiFreeEnergy α Ω m ℓ k_z k (decide (0 < Ω)) bPos
    let R : ℝ → ℂ := fun t ↦ (ODE.laguerreSturmFunction (|Ω * E|) (|ℓ / α|) k t : ℂ)
    pdmKG1Residual α Ω (fun _ ↦ 0) (fun _ ↦ 0) m (fun _ ↦ 0) E ℓ k_z R r = 0 := by
  intro E R
  have hE : E ≠ 0 := by
    dsimp only [E]
    cases bPos
    · exact (quasiFreeEnergy_neg hΩ k (decide (0 < Ω))).ne
    · exact (quasiFreeEnergy_pos hΩ k (decide (0 < Ω))).ne'
  have hho3 : (0 ≤ Ω → E = quasiFreeEnergy α Ω m ℓ k_z k true true ∨
      E = quasiFreeEnergy α Ω m ℓ k_z k true false) ∧
      (Ω ≤ 0 → E = quasiFreeEnergy α Ω m ℓ k_z k false true ∨
        E = quasiFreeEnergy α Ω m ℓ k_z k false false) := by
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hpos : 0 < Ω := lt_of_le_of_ne h0 hΩ.symm
      dsimp only [E]
      rw [decide_eq_true hpos]
      cases bPos <;> simp
    · have hneg : Ω < 0 := lt_of_le_of_ne h0 hΩ
      dsimp only [E]
      rw [decide_eq_false hneg.not_gt]
      cases bPos <;> simp
  have hho1 := (quasiFree_ho1_iff_ho3 hΩ hE α m ℓ k_z k).mpr hho3
  have hcd := ODE.contDiffOn_laguerreSturmFunction (|Ω * E|) (|ℓ / α|) k
  obtain ⟨hR_diff, _⟩ := srSeparatedWavefunction_diff_of_contDiffOn (E := E) (ℓ := ℓ)
    (k_z := k_z) (hcd.of_le (by norm_num))
  have hode := (quasiFree_radial_eigenfunction_props hΩ hE α ℓ k).2.2.2.2.2 r hr
  rw [quasiFree_kg_eq3_eq hα Ω m E ℓ k_z R hr.ne', (hR_diff r hr).2.2, hho1]
  have hzero : deriv (deriv (ODE.laguerreSturmFunction (|Ω * E|) (|ℓ / α|) k)) r -
      (((ℓ / α) ^ 2 - 1 / 4) / r ^ 2 + Ω ^ 2 * E ^ 2 * r ^ 2 -
        2 * |Ω * E| * (2 * (k : ℝ) + |ℓ / α| + 1)) *
        ODE.laguerreSturmFunction (|Ω * E|) (|ℓ / α|) k r = 0 := by
    linear_combination -hode
  dsimp only [R]
  simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_zero] using
    congrArg Complex.ofReal hzero

/-- Complete 4D covariant Klein–Gordon eigenstates (`Eq. (EM-KG eq)`) for the quasi-free
KG-oscillator in Som-Raychaudhuri spacetime (`0 < x 1`, `α ≠ 0`, `Ω ≠ 0`). -/
theorem quasiFree_kg_eigenstate {α Ω : ℝ} (hα : α ≠ 0) (hΩ : Ω ≠ 0) (m ℓ k_z : ℝ) (k : ℕ)
    (bPos : Bool) {x : Fin 4 → ℝ} (hx1 : 0 < x 1) :
    let E := quasiFreeEnergy α Ω m ℓ k_z k (decide (0 < Ω)) bPos
    let R : ℝ → ℂ := fun r ↦ (ODE.laguerreSturmFunction (|Ω * E|) (|ℓ / α|) k r : ℂ)
    kgCovariantOp α Ω (fun _ ↦ 0) (fun _ ↦ 0) m (fun _ ↦ 0)
      (srSeparatedWavefunction E ℓ k_z R) x = 0 := by
  intro E R
  have hcd := ODE.contDiffOn_laguerreSturmFunction (|Ω * E|) (|ℓ / α|) k
  obtain ⟨hR_diff, hΨ_diff⟩ := srSeparatedWavefunction_diff_of_contDiffOn (E := E) (ℓ := ℓ)
    (k_z := k_z) (hcd.of_le (by norm_num))
  rw [kgCovariantOp_eq_generalPDMKGOp hα m (fun _ ↦ 0) hx1 (hΨ_diff x hx1),
    generalPDMKGOp_srSeparatedWavefunction_eq_zero_iff hα _ _ m _ E ℓ k_z hx1
      (fun r hr ↦ ⟨(hR_diff r hr).1, (hR_diff r hr).2.1⟩)]
  exact quasiFree_radial_solves_kg_eq3 hα hΩ m ℓ k_z k bPos hx1

/-- Spacetime-type associated degeneracy (STAD) symmetry (`main.tex:940-947`): reversing
azimuthal quantum number `ℓ ↦ -ℓ` swaps `ǹ_+ ↔ ǹ_-` and maps positive-vorticity eigenvalues
`E^{(+)}_{k, -ℓ, ±}` to negative-vorticity eigenvalues `E^{(-)}_{k, ℓ, ±}`. -/
theorem quasiFree_stad_symmetry (α Ω m ℓ k_z : ℝ) (k : ℕ) (bPos : Bool) :
    quasiFreeNPlus α (-ℓ) k = quasiFreeNMinus α ℓ k ∧
      quasiFreeNMinus α (-ℓ) k = quasiFreeNPlus α ℓ k ∧
      quasiFreeEnergy α Ω m (-ℓ) k_z k true bPos =
        quasiFreeEnergy α Ω m ℓ k_z k false bPos := by
  have hp : quasiFreeNPlus α (-ℓ) k = quasiFreeNMinus α ℓ k := by
    rw [quasiFreeNPlus_def, quasiFreeNMinus_def, neg_div, abs_neg]; ring
  have hm : quasiFreeNMinus α (-ℓ) k = quasiFreeNPlus α ℓ k := by
    rw [quasiFreeNMinus_def, quasiFreeNPlus_def, neg_div, abs_neg]; ring
  refine ⟨hp, hm, ?_⟩
  cases bPos
  · rw [quasiFreeEnergy_true_false, quasiFreeEnergy_false_false, hm]
  · rw [quasiFreeEnergy_true_true, quasiFreeEnergy_false_true, hp]

/-! ### 3. Section 5.3: KG-Coulombic Particle at `Ω = 0` (`Eqs. (KG-Coulomb eq)`–`(Heun7)`) -/

/-- Effective angular-momentum index `|L| = √((ℓ / α)² + β₂²)` (`Eq. (KG-Coulomb eq
parameters)`). -/
def kgCoulombLAbs (α β₂ ℓ : ℝ) : ℝ :=
  Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2)

theorem kgCoulombLAbs_def (α β₂ ℓ : ℝ) :
    kgCoulombLAbs α β₂ ℓ = Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) :=
  kgCoulombLAbs.eq_1 α β₂ ℓ

/-- Exact KG-Coulomb eigenvalues `E_{k,ℓ} = ±√(k_z² + m² - m² β₂² / (k + |L| + 1/2)²)`
(`Eq. (Exact KG Coulomb energies)`). -/
def kgCoulombEnergy (α m β₂ ℓ k_z : ℝ) (k : ℕ) (bPos : Bool) : ℝ :=
  (if bPos then 1 else -1) *
    Real.sqrt (k_z ^ 2 + m ^ 2 - m ^ 2 * β₂ ^ 2 / ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2)

theorem kgCoulombEnergy_def (α m β₂ ℓ k_z : ℝ) (k : ℕ) (bPos : Bool) :
    kgCoulombEnergy α m β₂ ℓ k_z k bPos =
      (if bPos then 1 else -1) *
        Real.sqrt (k_z ^ 2 + m ^ 2 -
          m ^ 2 * β₂ ^ 2 / ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2) :=
  kgCoulombEnergy.eq_1 α m β₂ ℓ k_z k bPos

/-- Normalized radial Laguerre Coulomb wavefunction `R(r) = √r · φ_k^{(2|L|)}(κ_eff r)` with
`κ_eff = -2 m β₂ / (k + |L| + 1/2)`. -/
def kgCoulombRadial (α m β₂ ℓ : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  r ^ (1 / 2 : ℝ) *
    Real.laguerreFun (2 * kgCoulombLAbs α β₂ ℓ) k
      ((-2 * m * β₂ / ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2)) * r)

theorem kgCoulombRadial_def (α m β₂ ℓ : ℝ) (k : ℕ) (r : ℝ) :
    kgCoulombRadial α m β₂ ℓ k r =
      r ^ (1 / 2 : ℝ) *
        Real.laguerreFun (2 * kgCoulombLAbs α β₂ ℓ) k
          ((-2 * m * β₂ / ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2)) * r) :=
  kgCoulombRadial.eq_1 α m β₂ ℓ k r

private lemma kgCoulombLAbs_nonneg (α β₂ ℓ : ℝ) : 0 ≤ kgCoulombLAbs α β₂ ℓ := by
  rw [kgCoulombLAbs_def]; exact Real.sqrt_nonneg _

private lemma abs_le_kgCoulombLAbs (α β₂ ℓ : ℝ) : |β₂| ≤ kgCoulombLAbs α β₂ ℓ := by
  rw [kgCoulombLAbs_def, ← Real.sqrt_sq_eq_abs β₂]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ℓ / α)])

private lemma kgCoulombEnergy_radicand_nonneg (α m β₂ ℓ k_z : ℝ) (k : ℕ) :
    0 ≤ k_z ^ 2 + m ^ 2 - m ^ 2 * β₂ ^ 2 / ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2 := by
  have hL : |β₂| < (k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2 := by
    linarith [abs_le_kgCoulombLAbs α β₂ ℓ, Nat.cast_nonneg (α := ℝ) k]
  have hsq : β₂ ^ 2 < ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2 := by
    rw [← sq_abs β₂]
    exact pow_lt_pow_left₀ hL (abs_nonneg β₂) two_ne_zero
  have hden : 0 < ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2 :=
    sq_pos_of_pos (by linarith [kgCoulombLAbs_nonneg α β₂ ℓ, Nat.cast_nonneg (α := ℝ) k])
  have hfrac : m ^ 2 * β₂ ^ 2 / ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2 ≤ m ^ 2 := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (sq_nonneg m) ((div_le_one hden).mpr hsq.le)
  linarith [sq_nonneg k_z]

/-- Strict positivity of the KG-Coulomb energy radicand whenever `m ≠ 0`. -/
theorem kgCoulombEnergy_radicand_pos (α : ℝ) {m : ℝ} (hm : m ≠ 0) (β₂ ℓ k_z : ℝ) (k : ℕ) :
    0 < k_z ^ 2 + m ^ 2 - m ^ 2 * β₂ ^ 2 / ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2 := by
  have hL : |β₂| < (k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2 := by
    linarith [abs_le_kgCoulombLAbs α β₂ ℓ, Nat.cast_nonneg (α := ℝ) k]
  have hsq : β₂ ^ 2 < ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2 := by
    rw [← sq_abs β₂]
    exact pow_lt_pow_left₀ hL (abs_nonneg β₂) two_ne_zero
  have hden : 0 < ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2 :=
    sq_pos_of_pos (by linarith [kgCoulombLAbs_nonneg α β₂ ℓ, Nat.cast_nonneg (α := ℝ) k])
  have hfrac : m ^ 2 * β₂ ^ 2 / ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2 < m ^ 2 := by
    rw [mul_div_assoc]
    exact mul_lt_of_lt_one_right (sq_pos_of_ne_zero hm) ((div_lt_one hden).mpr hsq)
  linarith [sq_nonneg k_z]

theorem kgCoulombEnergy_pos (α : ℝ) {m : ℝ} (hm : m ≠ 0) (β₂ ℓ k_z : ℝ) (k : ℕ) :
    0 < kgCoulombEnergy α m β₂ ℓ k_z k true := by
  rw [kgCoulombEnergy_def]
  simp only [↓reduceIte, one_mul]
  exact Real.sqrt_pos.mpr (kgCoulombEnergy_radicand_pos α hm β₂ ℓ k_z k)

theorem kgCoulombEnergy_neg (α : ℝ) {m : ℝ} (hm : m ≠ 0) (β₂ ℓ k_z : ℝ) (k : ℕ) :
    kgCoulombEnergy α m β₂ ℓ k_z k false < 0 := by
  rw [kgCoulombEnergy_def]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hs := Real.sqrt_pos.mpr (kgCoulombEnergy_radicand_pos α hm β₂ ℓ k_z k)
  linarith

/-- Specialization of `pdmKG1Residual` at `Ω = 0`, `V = 0`, `eA_φ = 0`, `S(r) = β₂ / r` to
`Eq. (KG-Coulomb eq)`. -/
theorem kgCoulomb_pde_eq {α : ℝ} (hα : α ≠ 0) (m β₂ E ℓ k_z : ℝ) (R : ℝ → ℂ) {r : ℝ}
    (hr : r ≠ 0) :
    pdmKG1Residual α 0 (fun _ ↦ 0) (fun _ ↦ 0) m (fun t ↦ β₂ / t) E ℓ k_z R r =
      deriv (deriv R) r -
        (((((kgCoulombLAbs α β₂ ℓ ^ 2 - 1 / 4) / r ^ 2 + 2 * m * β₂ / r -
          (E ^ 2 - (k_z ^ 2 + m ^ 2))) : ℝ) : ℂ)) * R r := by
  rw [pdmKG1Residual_zero_potential_eq hα 0 m (fun t ↦ β₂ / t) E ℓ k_z R hr,
    kgCoulombLAbs_def, Real.sq_sqrt (by positivity)]
  congr 2; push_cast; field_simp [hr]; ring

/-- **Stationary-radius sign counterexample (`main.tex:980`)**: the literal paper sign
`r₀ = 2 ℓ̆² / β̃₂` is negative for the attractive Coulomb potential (`m = 1, β₂ = -1, lbar = 1`),
whereas the sharp repair `r₀ = -2 ℓ̆² / (2 m β₂)` is positive and satisfies the PSLET
stationarity relation. -/
theorem kgCoulomb_r0_paper_counterexample :
    let m : ℝ := 1
    let β₂ : ℝ := -1
    let lbar : ℝ := 1
    let βtilde₂ : ℝ := 2 * m * β₂
    let r₀_paper : ℝ := 2 * lbar ^ 2 / βtilde₂
    let r₀_sharp : ℝ := -2 * lbar ^ 2 / βtilde₂
    let V : ℝ → ℝ := fun r ↦ βtilde₂ / r
    r₀_paper = -1 ∧ r₀_paper < 0 ∧
      r₀_sharp = 1 ∧ 0 < r₀_sharp ∧
      r₀_paper ^ 3 * deriv V r₀_paper / (2 * lbar ^ 2) = -1 ∧
      r₀_sharp ^ 3 * deriv V r₀_sharp / (2 * lbar ^ 2) = 1 := by
  dsimp only
  have hder : ∀ r : ℝ, r ≠ 0 → deriv (fun t : ℝ ↦ (2 * 1 * (-1 : ℝ)) / t) r = 2 / r ^ 2 :=
    fun r hr ↦ by
      have h : HasDerivAt (fun t : ℝ ↦ (2 * 1 * (-1 : ℝ)) / t)
          ((0 * id r - (2 * 1 * (-1 : ℝ)) * 1) / id r ^ 2) r :=
        (hasDerivAt_const r (2 * 1 * (-1 : ℝ))).div (hasDerivAt_id r) hr
      rw [h.deriv]; simp only [id_eq]; ring
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [show (2 * 1 ^ 2 / (2 * 1 * (-1 : ℝ))) = -1 by norm_num, hder (-1) (by norm_num)]
    norm_num
  · rw [show (-2 * 1 ^ 2 / (2 * 1 * (-1 : ℝ))) = 1 by norm_num, hder 1 one_ne_zero]
    norm_num

/-- Exact `D = 2` PSLET solvability for the KG-Coulombic particle (`m β₂ < 0`,
`Eqs. (Exact KG-Coulomb energy)`–`(Exact KG Coulomb energies)`). -/
theorem kgCoulomb_pslet_exact {α m β₂ : ℝ} (hmβ : m * β₂ < 0) (ℓ k_z : ℝ) (k : ℕ) (E : ℝ) :
    let κ : ℝ := -2 * m * β₂
    let β : ℝ := -(k : ℝ) - 1
    let lbar : ℝ := psletEllBar 2 (kgCoulombLAbs α β₂ ℓ) β
    let V : ℝ → ℝ := fun r ↦ -κ / r
    let Q : ℝ := lbar ^ 2
    let r₀ : ℝ := -2 * lbar ^ 2 / (2 * m * β₂)
    let e₁ := psletE 2 1 (psletEps1 β); let e₂ := psletE 2 2 (psletEps2 β)
    let e₃ := psletE 2 3 (psletEps3 r₀ Q (iteratedDeriv 3 V r₀))
    let e₄ := psletE 2 4 (psletEps4 r₀ Q (iteratedDeriv 4 V r₀))
    let d₁ := psletD 2 1 (psletDelta1 β); let d₂ := psletD 2 2 (psletDelta2 β)
    let d₃ := psletD 2 3 (psletDelta3 β); let d₄ := psletD 2 4 (psletDelta4 β)
    let d₅ := psletD 2 5 (psletDelta5 r₀ Q (iteratedDeriv 5 V r₀))
    let d₆ := psletD 2 6 (psletDelta6 r₀ Q (iteratedDeriv 6 V r₀))
    let α₁ := psletAlpha1 k 2 e₁ e₂ e₃ e₄
    let α₂ := psletAlpha2 k 2 e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆
    0 < κ ∧
      (lbar = (k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2 ∧ 0 < lbar) ∧
      0 < r₀ ∧ r₀ = 2 * lbar ^ 2 / κ ∧
      psletEnergy1 Q r₀ 2 β k = 0 ∧
      psletEnergy2 Q r₀ β α₁ = 0 ∧
      psletEnergy3 Q r₀ α₂ = 0 ∧
      psletTotalEnergy lbar r₀ (V r₀) β α₁ α₂ =
        -(m ^ 2 * β₂ ^ 2 / ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2) ∧
      (E ^ 2 - (k_z ^ 2 + m ^ 2) = psletTotalEnergy lbar r₀ (V r₀) β α₁ α₂ ↔
        E = kgCoulombEnergy α m β₂ ℓ k_z k true ∨
          E = kgCoulombEnergy α m β₂ ℓ k_z k false) := by
  dsimp only
  set κ : ℝ := -2 * m * β₂
  set β : ℝ := -(k : ℝ) - 1
  set lbar : ℝ := psletEllBar 2 (kgCoulombLAbs α β₂ ℓ) β
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hlbar : lbar = (k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2 := by
    dsimp [lbar, β]
    rw [psletEllBar_def, psletEllD_def]
    ring
  have hlbar_pos : 0 < lbar := by
    rw [hlbar]; linarith [kgCoulombLAbs_nonneg α β₂ ℓ, Nat.cast_nonneg (α := ℝ) k]
  have hr₀_eq : -2 * lbar ^ 2 / (2 * m * β₂) = 2 * lbar ^ 2 / κ := by
    dsimp [κ]; ring
  obtain ⟨hr₀_pos, _, _, hE1, hE2, hE3, hEtot⟩ := psletCoulomb2D_exact hκ hlbar_pos k
  rw [← hr₀_eq] at hr₀_pos hE1 hE2 hE3 hEtot
  have hEtot' : -κ ^ 2 / (4 * lbar ^ 2) =
      -(m ^ 2 * β₂ ^ 2 / ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2) := by
    rw [← hlbar]; dsimp [κ]; ring
  refine ⟨hκ, ⟨hlbar, hlbar_pos⟩, hr₀_pos, hr₀_eq, hE1, hE2, hE3, hEtot.trans hEtot', ?_⟩
  rw [hEtot.trans hEtot', kgCoulombEnergy_def, kgCoulombEnergy_def]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  set R := k_z ^ 2 + m ^ 2 - m ^ 2 * β₂ ^ 2 / ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2
  have hR : 0 ≤ R := kgCoulombEnergy_radicand_nonneg α m β₂ ℓ k_z k
  rw [show E ^ 2 - (k_z ^ 2 + m ^ 2) = -(m ^ 2 * β₂ ^ 2 /
      ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2) ↔ E ^ 2 = (Real.sqrt R) ^ 2 by
    rw [Real.sq_sqrt hR]; dsimp [R]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    sq_eq_sq_iff_eq_or_eq_neg, neg_one_mul]

private lemma kgCoulombRadial_c_pos {m β₂ : ℝ} (hmβ : m * β₂ < 0) (α ℓ : ℝ) (k : ℕ) :
    0 < -2 * m * β₂ / ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) := by
  have hnum : 0 < -2 * m * β₂ := by linarith
  have hden : 0 < (k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2 := by
    linarith [kgCoulombLAbs_nonneg α β₂ ℓ, Nat.cast_nonneg (α := ℝ) k]
  exact div_pos hnum hden

private lemma kgCoulombRadial_eq_unitLaguerrePoly {α m β₂ : ℝ} (hmβ : m * β₂ < 0) (ℓ : ℝ)
    (k : ℕ) {r : ℝ} (hr : 0 < r) :
    let L := kgCoulombLAbs α β₂ ℓ
    let c := -2 * m * β₂ / ((k : ℝ) + L + 1 / 2)
    kgCoulombRadial α m β₂ ℓ k r =
      (Polynomial.unitLaguerrePoly (2 * L) k).eval (c * r) * c ^ L * r ^ (L + 1 / 2) *
        Real.exp (-c * r / 2) := by
  intro L c
  have hc : 0 < c := kgCoulombRadial_c_pos hmβ α ℓ k
  rw [kgCoulombRadial_def, Real.laguerreFun_def,
    show 2 * L / 2 = L by ring, Real.mul_rpow hc.le hr.le,
    show -(c * r) / 2 = -c * r / 2 by ring]
  have hpow : r ^ (1 / 2 : ℝ) * r ^ L = r ^ (L + 1 / 2) := by
    rw [← Real.rpow_add hr, add_comm]
  linear_combination (Polynomial.unitLaguerrePoly (2 * L) k).eval (c * r) *
    c ^ L * Real.exp (-c * r / 2) * hpow

/-- Smoothness (`C^∞`) of the attractive (`m β₂ < 0`) Coulomb radial eigenfunction on `(0, ∞)`. -/
theorem contDiffOn_kgCoulombRadial {α m β₂ : ℝ} (hmβ : m * β₂ < 0) (ℓ : ℝ) (k : ℕ) :
    ContDiffOn ℝ ⊤ (kgCoulombRadial α m β₂ ℓ k) (Set.Ioi 0) := by
  set L := kgCoulombLAbs α β₂ ℓ
  set c := -2 * m * β₂ / ((k : ℝ) + L + 1 / 2)
  let P := Polynomial.unitLaguerrePoly (2 * L) k
  have hP : ContDiff ℝ ⊤ (fun t : ℝ ↦ P.eval t) := by
    have hsum : (fun t : ℝ ↦ P.eval t) =
        fun t : ℝ ↦ ∑ i ∈ range (P.natDegree + 1), P.coeff i * t ^ i := by
      ext t; exact P.eval_eq_sum_range t
    rw [hsum]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
  have h1 : ContDiffOn ℝ ⊤ (fun r : ℝ ↦ P.eval (c * r) * c ^ L) (Set.Ioi (0 : ℝ)) :=
    ((hP.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).contDiffOn
  have h2 : ContDiffOn ℝ ⊤ (fun r : ℝ ↦ r ^ (L + 1 / 2)) (Set.Ioi (0 : ℝ)) :=
    contDiffOn_id.rpow_const_of_ne fun _ hx ↦ hx.out.ne'
  have h3 : ContDiffOn ℝ ⊤ (fun r : ℝ ↦ Real.exp (-c * r / 2)) (Set.Ioi (0 : ℝ)) :=
    (ContDiff.exp ((contDiff_const.mul contDiff_id).div_const 2)).contDiffOn
  exact ((h1.mul h2).mul h3).congr fun r hr ↦ kgCoulombRadial_eq_unitLaguerrePoly hmβ ℓ k hr

private lemma kgCoulombRadial_sq_eq_weight {α m β₂ : ℝ} (hmβ : m * β₂ < 0) (ℓ : ℝ) (k : ℕ)
    {r : ℝ} (hr : 0 < r) :
    let L := kgCoulombLAbs α β₂ ℓ
    let c := -2 * m * β₂ / ((k : ℝ) + L + 1 / 2)
    kgCoulombRadial α m β₂ ℓ k r ^ 2 = (1 / c ^ 2) * (c • ((c * r) *
      ((Polynomial.unitLaguerrePoly (2 * L) k).eval (c * r) ^ 2 *
        laguerreWeight (2 * L) (c * r)))) := by
  intro L c
  have hc : 0 < c := kgCoulombRadial_c_pos hmβ α ℓ k
  rw [kgCoulombRadial_def, mul_pow, ← Real.rpow_natCast (r ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul hr.le, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
    Real.laguerreFun_eq_eval_mul_sqrt_laguerreWeight _ _ (mul_pos hc hr), mul_pow,
    Real.sq_sqrt (laguerreWeight_nonneg (2 * L) (mul_pos hc hr).le), smul_eq_mul]
  change _ = (1 / c ^ 2) * (c * ((c * r) *
    ((Polynomial.unitLaguerrePoly (2 * L) k).eval (c * r) ^ 2 *
      laguerreWeight (2 * L) (c * r))))
  field_simp [hc.ne']; ring

/-- Square-integrability of the attractive (`m β₂ < 0`) Coulomb radial eigenfunction on
`(0, ∞)`. -/
theorem integrableOn_sq_kgCoulombRadial {α m β₂ : ℝ} (hmβ : m * β₂ < 0) (ℓ : ℝ) (k : ℕ) :
    IntegrableOn (fun r ↦ kgCoulombRadial α m β₂ ℓ k r ^ 2) (Set.Ioi 0) := by
  set L := kgCoulombLAbs α β₂ ℓ
  set c := -2 * m * β₂ / ((k : ℝ) + L + 1 / 2)
  have hc : 0 < c := kgCoulombRadial_c_pos hmβ α ℓ k
  have h2L : -1 < 2 * L := by linarith [kgCoulombLAbs_nonneg α β₂ ℓ]
  have him : (fun r : ℝ ↦ c * r) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext t
    refine ⟨fun ⟨r, hr, h⟩ ↦ h ▸ mul_pos hc hr, fun ht ↦ ⟨t / c, div_pos ht hc, ?_⟩⟩
    dsimp; field_simp [hc.ne']
  have hd : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ c * x) c (Set.Ioi 0) r :=
    fun r _ ↦ (by simpa using (hasDerivAt_id' r).const_mul c : HasDerivAt _ c r).hasDerivWithinAt
  have hm : MonotoneOn (fun x : ℝ ↦ c * x) (Set.Ioi 0) := fun _ _ _ _ hxy ↦
    mul_le_mul_of_nonneg_left hxy hc.le
  have hint : IntegrableOn (fun t : ℝ ↦ t * ((Polynomial.unitLaguerrePoly (2 * L) k).eval t ^ 2 *
      laguerreWeight (2 * L) t)) (Set.Ioi 0) :=
    (Polynomial.integrableOn_poly_mul_laguerreWeight h2L
      (X * (Polynomial.unitLaguerrePoly (2 * L) k) ^ 2)).congr_fun
        (fun t _ ↦ by
          rw [laguerreWeight_def]; simp only [eval_mul, eval_X, eval_pow]; ring)
        measurableSet_Ioi
  exact ((integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi hd hm
    (fun t ↦ t * ((Polynomial.unitLaguerrePoly (2 * L) k).eval t ^ 2 *
      laguerreWeight (2 * L) t))).mp (by rwa [him]) |>.smul (1 / c ^ 2)).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
      (kgCoulombRadial_sq_eq_weight hmβ ℓ k hr).symm)

/-- Strict positivity of the `L²((0, ∞))` norm squared of `kgCoulombRadial` (`m β₂ < 0`). -/
theorem integral_sq_kgCoulombRadial_pos {α m β₂ : ℝ} (hmβ : m * β₂ < 0) (ℓ : ℝ) (k : ℕ) :
    0 < ∫ r in Set.Ioi (0 : ℝ), kgCoulombRadial α m β₂ ℓ k r ^ 2 := by
  set L := kgCoulombLAbs α β₂ ℓ
  set c := -2 * m * β₂ / ((k : ℝ) + L + 1 / 2)
  have hc : 0 < c := kgCoulombRadial_c_pos hmβ α ℓ k
  have h2L : -1 < 2 * L := by linarith [kgCoulombLAbs_nonneg α β₂ ℓ]
  have hne : ∃ t₀ ∈ Set.Ioi (0 : ℝ), (Polynomial.unitLaguerrePoly (2 * L) k).eval t₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact Polynomial.unitLaguerrePoly_ne_zero h2L k
      (Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioi_infinite 0).mono h))
  obtain ⟨t₀, ht₀, hP0⟩ := hne
  set r₀ : ℝ := t₀ / c
  have hr₀ : 0 < r₀ := div_pos ht₀ hc
  have hR0 : kgCoulombRadial α m β₂ ℓ k r₀ ≠ 0 := by
    rw [kgCoulombRadial_eq_unitLaguerrePoly hmβ ℓ k hr₀,
      show c * r₀ = t₀ by dsimp [r₀]; field_simp [hc.ne']]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hP0 (Real.rpow_pos_of_pos hc _).ne')
      (Real.rpow_pos_of_pos hr₀ _).ne') (Real.exp_ne_zero _)
  have hint := integrableOn_sq_kgCoulombRadial (α := α) hmβ ℓ k
  have hcont : ContinuousOn (fun r ↦ kgCoulombRadial α m β₂ ℓ k r ^ 2) (Set.Ioi 0) :=
    ((contDiffOn_kgCoulombRadial (α := α) hmβ ℓ k).continuousOn).pow 2
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hint]
  have hopen_sub : {r ∈ Set.Ioi (0 : ℝ) | 0 < kgCoulombRadial α m β₂ ℓ k r ^ 2} ⊆
      Function.support (fun r ↦ kgCoulombRadial α m β₂ ℓ k r ^ 2) ∩ Set.Ioi 0 :=
    fun r ⟨hr, hp⟩ ↦ ⟨hp.ne', hr⟩
  have hopen : IsOpen {r ∈ Set.Ioi (0 : ℝ) | 0 < kgCoulombRadial α m β₂ ℓ k r ^ 2} :=
    hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
  exact lt_of_lt_of_le (hopen.measure_pos volume ⟨r₀, hr₀, sq_pos_of_ne_zero hR0⟩)
    (measure_mono hopen_sub)

/-- Origin boundary decay `kgCoulombRadial → 0` as `r → 0⁺` (`m β₂ < 0`). -/
theorem tendsto_kgCoulombRadial_zero_right {α m β₂ : ℝ} (hmβ : m * β₂ < 0) (ℓ : ℝ) (k : ℕ) :
    Tendsto (kgCoulombRadial α m β₂ ℓ k) (𝓝[>] 0) (𝓝 0) := by
  set L := kgCoulombLAbs α β₂ ℓ
  set c := -2 * m * β₂ / ((k : ℝ) + L + 1 / 2)
  have h2L : 0 ≤ 2 * L := by linarith [kgCoulombLAbs_nonneg α β₂ ℓ]
  have hc : 0 < c := kgCoulombRadial_c_pos hmβ α ℓ k
  have hfun : kgCoulombRadial α m β₂ ℓ k = fun r ↦
      r ^ (1 / 2 : ℝ) * Real.laguerreFun (2 * L) k (c * r) :=
    funext (kgCoulombRadial_def α m β₂ ℓ k)
  rw [hfun]
  have h1 : Tendsto (fun r : ℝ ↦ r ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hca : ContinuousAt (fun r : ℝ ↦ r ^ (1 / 2 : ℝ)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      hca.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun r : ℝ ↦ Real.laguerreFun (2 * L) k (c * r)) (𝓝[>] 0)
      (𝓝 (Real.laguerreFun (2 * L) k 0)) := by
    have hlin : Tendsto (fun r : ℝ ↦ c * r) (𝓝[>] 0) (𝓝[Set.Ici (0 : ℝ)] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hca : ContinuousAt (fun r : ℝ ↦ c * r) 0 := continuousAt_const.mul continuousAt_id
        simpa using hca.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact (mul_pos hc hr).le
    exact (Real.continuousOn_laguerreFun_Ici h2L k 0 (Set.mem_Ici.mpr le_rfl)).tendsto.comp hlin
  simpa using h1.mul h2

/-- Infinity boundary decay `kgCoulombRadial → 0` as `r → +∞` (`m β₂ < 0`). -/
theorem tendsto_kgCoulombRadial_atTop {α m β₂ : ℝ} (hmβ : m * β₂ < 0) (ℓ : ℝ) (k : ℕ) :
    Tendsto (kgCoulombRadial α m β₂ ℓ k) atTop (𝓝 0) := by
  set L := kgCoulombLAbs α β₂ ℓ
  set c := -2 * m * β₂ / ((k : ℝ) + L + 1 / 2)
  have hc : 0 < c := kgCoulombRadial_c_pos hmβ α ℓ k
  let P := Polynomial.unitLaguerrePoly (2 * L) k
  have hdeg : P.natDegree < k + 1 := by
    rw [Polynomial.natDegree_unitLaguerrePoly (by linarith [kgCoulombLAbs_nonneg α β₂ ℓ])]
    exact Nat.lt_succ_self k
  have heq : kgCoulombRadial α m β₂ ℓ k =ᶠ[atTop] fun r : ℝ ↦ ∑ j ∈ range (k + 1),
      (P.coeff j * c ^ (L + j)) * (r ^ (L + 1 / 2 + j) * Real.exp (-(c / 2) * r)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [kgCoulombRadial_eq_unitLaguerrePoly hmβ ℓ k hr, P.eval_eq_sum_range' hdeg,
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hr1 : r ^ (L + 1 / 2 + (j : ℝ)) = r ^ (L + 1 / 2) * r ^ j := by
      rw [Real.rpow_add hr, Real.rpow_natCast]
    have hc1 : c ^ (L + (j : ℝ)) = c ^ L * c ^ j := by
      rw [Real.rpow_add hc, Real.rpow_natCast]
    rw [mul_pow, hr1, hc1, show -c * r / 2 = -(c / 2) * r by ring]
    dsimp [c, L]; ring
  refine Tendsto.congr' heq.symm ?_
  rw [show (0 : ℝ) = ∑ _j ∈ range (k + 1), (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (L + 1 / 2 + (j : ℝ)) (c / 2) (by positivity)).const_mul (P.coeff j * c ^ (L + j))

/-- Exact radial Coulomb ODE (`Eq. (KG-Coulomb eq)`) solved by `kgCoulombRadial` for `m β₂ < 0`
and `E = kgCoulombEnergy α m β₂ ℓ k_z k bPos`. -/
theorem kgCoulombRadial_solves_ode {α m β₂ : ℝ} (hmβ : m * β₂ < 0) (ℓ k_z : ℝ) (k : ℕ)
    (bPos : Bool) {r : ℝ} (hr : 0 < r) :
    let E := kgCoulombEnergy α m β₂ ℓ k_z k bPos
    let R := kgCoulombRadial α m β₂ ℓ k
    deriv (deriv R) r - ((kgCoulombLAbs α β₂ ℓ ^ 2 - 1 / 4) / r ^ 2 + 2 * m * β₂ / r -
      (E ^ 2 - (k_z ^ 2 + m ^ 2))) * R r = 0 := by
  intro E R
  set L := kgCoulombLAbs α β₂ ℓ
  set lbar := (k : ℝ) + L + 1 / 2
  set c := -2 * m * β₂ / lbar
  have hL_nn : 0 ≤ L := kgCoulombLAbs_nonneg α β₂ ℓ
  have hlbar : 0 < lbar := by dsimp [lbar]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc : 0 < c := kgCoulombRadial_c_pos hmβ α ℓ k
  let φ' : ℝ → ℝ := fun x ↦ (2 * L / (2 * x) - 1 / 2) * Real.laguerreFun (2 * L) k x +
    (Polynomial.unitLaguerrePoly (2 * L) k).derivative.eval x * x ^ (2 * L / 2) *
      Real.exp (-x / 2)
  have harg (s : ℝ) : HasDerivAt (fun t : ℝ ↦ c * t) c s := by
    simpa using (hasDerivAt_id' s).const_mul c
  have hhalf (t : ℝ) (ht : 0 < t) : t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) / t := by
    rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub ht, Real.rpow_one]
  have hd1 (s : ℝ) (hs : 0 < s) : HasDerivAt R (s ^ (-(1 / 2 : ℝ)) *
      ((1 / 2) * Real.laguerreFun (2 * L) k (c * s) + (c * s) * φ' (c * s))) s := by
    have hRfun : R = fun t ↦ t ^ (1 / 2 : ℝ) * Real.laguerreFun (2 * L) k (c * t) :=
      funext (kgCoulombRadial_def α m β₂ ℓ k)
    rw [hRfun]
    refine ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hs.ne')).mul
      ((Real.hasDerivAt_laguerreFun (2 * L) k (mul_pos hc hs)).comp s (harg s))).congr_deriv ?_
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, hhalf s hs]
    dsimp [φ']; field_simp [hc.ne', hs.ne']
  have hd2 := ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hr.ne')).mul
    ((((Real.hasDerivAt_laguerreFun (2 * L) k (mul_pos hc hr)).comp r (harg r)).const_mul
      (1 / 2)).fun_add ((Real.laguerreFun_sturmLiouville_ode (2 * L) k
        (mul_pos hc hr)).comp r (harg r)))).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun s hs ↦ (hd1 s hs).deriv)
  have hE_sq : E ^ 2 - (k_z ^ 2 + m ^ 2) = -(m ^ 2 * β₂ ^ 2 / lbar ^ 2) := by
    dsimp [E]
    rw [kgCoulombEnergy_def, mul_pow, show (if bPos then (1 : ℝ) else -1) ^ 2 = 1 by
      cases bPos <;> norm_num, one_mul,
      Real.sq_sqrt (kgCoulombEnergy_radicand_nonneg α m β₂ ℓ k_z k)]
    dsimp [L, lbar]; ring
  have hnu : (4 * (k : ℝ) + 2 * (2 * L) + 2) / 4 = lbar := by dsimp [lbar]; ring
  have hc_mul : c * lbar = -2 * m * β₂ := by dsimp [c]; field_simp [hlbar.ne']
  have hm2 : 2 * m * β₂ = -(c * lbar) := by linarith
  have hm2sq : m ^ 2 * β₂ ^ 2 = c ^ 2 * lbar ^ 2 / 4 := by
    rw [show m ^ 2 * β₂ ^ 2 = (2 * m * β₂) ^ 2 / 4 by ring, hm2]; ring
  rw [hd2.deriv, show r ^ (-(1 / 2 : ℝ) - 1) = r ^ (1 / 2 : ℝ) / r ^ 2 by
    rw [show -(1 / 2 : ℝ) - 1 = 1 / 2 - 2 by norm_num, Real.rpow_sub hr]; norm_cast,
    hhalf r hr, hE_sq, show R r = r ^ (1 / 2 : ℝ) * Real.laguerreFun (2 * L) k (c * r) from
      kgCoulombRadial_def α m β₂ ℓ k r]
  change _ - ((L ^ 2 - 1 / 4) / r ^ 2 + 2 * m * β₂ / r - -(m ^ 2 * β₂ ^ 2 / lbar ^ 2)) *
      (r ^ (1 / 2 : ℝ) * Real.laguerreFun (2 * L) k (c * r)) = 0
  rw [show (4 * (k : ℝ) + 2 * (2 * L) + 2) / 4 = lbar from hnu, hm2, hm2sq]
  dsimp only [φ', Function.comp_def]
  rw [show 2 * L / 2 = L by ring]
  field_simp [hc.ne', hr.ne', hlbar.ne']
  ring

/-- Complete 4D covariant Klein–Gordon bound eigenstates (`Eq. (EM-KG eq)`) for the attractive
KG-Coulombic particle (`Ω = 0`, `S(r) = β₂ / r`, `m β₂ < 0`, `0 < x 1`). -/
theorem kgCoulombRadial_kg_eigenstate {α m β₂ : ℝ} (hα : α ≠ 0) (hmβ : m * β₂ < 0)
    (ℓ k_z : ℝ) (k : ℕ) (bPos : Bool) {x : Fin 4 → ℝ} (hx1 : 0 < x 1) :
    let E := kgCoulombEnergy α m β₂ ℓ k_z k bPos
    let R : ℝ → ℂ := fun r ↦ (kgCoulombRadial α m β₂ ℓ k r : ℂ)
    kgCovariantOp α 0 (fun _ ↦ 0) (fun _ ↦ 0) m (fun r ↦ β₂ / r)
      (srSeparatedWavefunction E ℓ k_z R) x = 0 := by
  intro E R
  have hcd := contDiffOn_kgCoulombRadial hmβ ℓ k (α := α)
  obtain ⟨hR_diff, hΨ_diff⟩ := srSeparatedWavefunction_diff_of_contDiffOn (E := E) (ℓ := ℓ)
    (k_z := k_z) (hcd.of_le (by norm_num))
  rw [kgCovariantOp_eq_generalPDMKGOp hα m (fun r ↦ β₂ / r) hx1 (hΨ_diff x hx1),
    generalPDMKGOp_srSeparatedWavefunction_eq_zero_iff hα _ _ m _ E ℓ k_z hx1
      (fun r hr ↦ ⟨(hR_diff r hr).1, (hR_diff r hr).2.1⟩),
    kgCoulomb_pde_eq hα m β₂ E ℓ k_z R hx1.ne', (hR_diff (x 1) hx1).2.2]
  dsimp only [R]
  simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_zero] using
    congrArg Complex.ofReal (kgCoulombRadial_solves_ode hmβ ℓ k_z k bPos hx1 (α := α))

/-- **Repulsive / non-attractive Coulomb nonexistence via Hardy's inequality**: if `0 ≤ m β₂`,
`E² < k_z² + m²`, and `R` is a `C²` compactly supported solution of the radial KG-Coulomb ODE on
`(0, ∞)` with `tsupport R ⊆ (0, ∞)`, then `R ≡ 0`. -/
theorem kgCoulomb_repulsive_no_compact_bound_state {α m β₂ ℓ k_z E : ℝ} (hmβ : 0 ≤ m * β₂)
    (hE : E ^ 2 < k_z ^ 2 + m ^ 2) {R : ℝ → ℝ} (hR_diff : ContDiff ℝ 2 R)
    (hR_cpt : HasCompactSupport R) (hR_supp : tsupport R ⊆ Ioi (0 : ℝ))
    (hODE : ∀ r > 0, deriv (deriv R) r - ((kgCoulombLAbs α β₂ ℓ ^ 2 - 1 / 4) / r ^ 2 +
      2 * m * β₂ / r - (E ^ 2 - (k_z ^ 2 + m ^ 2))) * R r = 0) :
    ∀ r : ℝ, R r = 0 := by
  have hR_c1 : ContDiff ℝ 1 R := hR_diff.of_le (by norm_num)
  have hR_c : Continuous R := hR_diff.continuous
  have hR'_c : Continuous (deriv R) := hR_c1.continuous_deriv_one
  have hR'_c1 : ContDiff ℝ 1 (deriv R) := (contDiff_succ_iff_deriv.mp hR_diff).2.2
  have hR''_c : Continuous (deriv (deriv R)) := hR'_c1.continuous_deriv_one
  obtain ⟨a, b, ha0, hab, hsub_Ioo⟩ : ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport R ⊆ Ioo a b := by
    rcases (tsupport R).eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, 2, zero_lt_one, one_lt_two, by simp [hemp]⟩
    · obtain ⟨x_min, hxmin_mem, hxmin⟩ := hR_cpt.exists_isMinOn hne continuousOn_id
      obtain ⟨x_max, hxmax_mem, hxmax⟩ := hR_cpt.exists_isMaxOn hne continuousOn_id
      have hx_min_pos : 0 < x_min := hR_supp hxmin_mem
      have hle : x_min ≤ x_max := hxmin hxmax_mem
      refine ⟨x_min / 2, x_max + 1, half_pos hx_min_pos, by linarith, fun x hx ↦ ?_⟩
      have h1 : x_min ≤ x := hxmin hx
      have h2 : x ≤ x_max := hxmax hx
      exact ⟨by linarith, by linarith⟩
  have hIcc_Ioi : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_of_lt_of_le ha0 hx.1
  have hR_zero : ∀ r, r ∉ Ioo a b → R r = 0 := fun _ hr ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hr (hsub_Ioo h)
  have hR'_zero : ∀ r, r ∉ Ioo a b → deriv R r = 0 := fun _ hr ↦ by
    by_contra hne
    exact hr (hsub_Ioo (tsupport_deriv_subset (subset_tsupport _ (Function.mem_support.mpr hne))))
  have hset_eq : ∀ F : ℝ → ℝ, (∀ r ∉ Ioo a b, F r = 0) →
      ∫ r in Ioi (0 : ℝ), F r = ∫ r in a..b, F r := fun F hF ↦ by
    rw [intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun r (hr : r ∈ Ioo a b) ↦ lt_trans ha0 hr.1) fun r hr ↦ hF r hr.2
  have hhardy := ODE.hardy_ineq_halfline hR_c1 hR_cpt hR_supp
  rw [hset_eq _ (fun r hr ↦ by simp [hR_zero r hr]),
    hset_eq _ (fun r hr ↦ by simp [hR'_zero r hr])] at hhardy
  have hd_ibp : ∀ r ∈ uIcc a b, HasDerivAt (fun t ↦ R t * deriv R t)
      (deriv R r ^ 2 + R r * deriv (deriv R) r) r := fun r _ ↦ by
    have h1 : HasDerivAt R (deriv R r) r := (hR_diff.differentiable (by norm_num) r).hasDerivAt
    have h2 : HasDerivAt (deriv R) (deriv (deriv R) r) r :=
      (hR'_c1.differentiable one_ne_zero r).hasDerivAt
    refine (h1.mul h2).congr_deriv ?_; ring
  have hint_ibp : IntervalIntegrable (fun r ↦ deriv R r ^ 2 + R r * deriv (deriv R) r)
      volume a b :=
    ((hR'_c.pow 2).add (hR_c.mul hR''_c)).intervalIntegrable a b
  have hibp : ∫ r in a..b, (deriv R r ^ 2 + R r * deriv (deriv R) r) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ibp hint_ibp,
      hR_zero a (fun h ↦ lt_irrefl a h.1), hR_zero b (fun h ↦ lt_irrefl b h.2)]
    simp
  have hint_deriv : IntervalIntegrable (fun r ↦ deriv R r ^ 2) volume a b :=
    (hR'_c.pow 2).intervalIntegrable a b
  have hint_hardy : IntervalIntegrable (fun r ↦ (1 / 4 : ℝ) * (R r ^ 2 / r ^ 2)) volume a b :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hab.le]
      exact continuousOn_const.mul ((hR_c.pow 2).continuousOn.div (by fun_prop) fun r hr ↦
        pow_ne_zero 2 (hIcc_Ioi hr).ne'))
  have hint_R2 : IntervalIntegrable (fun r ↦ (k_z ^ 2 + m ^ 2 - E ^ 2) * R r ^ 2) volume a b :=
    (continuous_const.mul (hR_c.pow 2)).intervalIntegrable a b
  have hint_diff : IntervalIntegrable (fun r ↦ (1 / 4 : ℝ) * (R r ^ 2 / r ^ 2) - deriv R r ^ 2)
      volume a b :=
    hint_hardy.sub hint_deriv
  have hsum_le : ∫ r in a..b, (k_z ^ 2 + m ^ 2 - E ^ 2) * R r ^ 2 ≤
      ∫ r in a..b, ((deriv R r ^ 2 + R r * deriv (deriv R) r) +
        ((1 / 4 : ℝ) * (R r ^ 2 / r ^ 2) - deriv R r ^ 2)) := by
    refine intervalIntegral.integral_mono_on hab.le hint_R2 (hint_ibp.add hint_diff) fun r hr ↦ ?_
    have hr_pos : 0 < r := hIcc_Ioi hr
    have hode_r := congrArg (R r * ·) (hODE r hr_pos)
    simp only [mul_zero] at hode_r
    have hL2 : 0 ≤ kgCoulombLAbs α β₂ ℓ ^ 2 / r ^ 2 * R r ^ 2 := by positivity
    have hmβ_r : 0 ≤ 2 * m * β₂ / r * R r ^ 2 := by
      have : 0 ≤ 2 * (m * β₂) / r * R r ^ 2 := by positivity
      simpa [mul_assoc] using this
    have hpos1 : (k_z ^ 2 + m ^ 2 - E ^ 2) * R r ^ 2 ≤
        (k_z ^ 2 + m ^ 2 - E ^ 2) * R r ^ 2 +
          (kgCoulombLAbs α β₂ ℓ ^ 2 / r ^ 2 * R r ^ 2 + 2 * m * β₂ / r * R r ^ 2) := by
      linarith
    have hpos2 : (k_z ^ 2 + m ^ 2 - E ^ 2) * R r ^ 2 +
        (kgCoulombLAbs α β₂ ℓ ^ 2 / r ^ 2 * R r ^ 2 + 2 * m * β₂ / r * R r ^ 2) =
        R r * deriv (deriv R) r + (1 / 4 : ℝ) * (R r ^ 2 / r ^ 2) := by
      linear_combination -hode_r
    have hpos3 : R r * deriv (deriv R) r + (1 / 4 : ℝ) * (R r ^ 2 / r ^ 2) =
        (deriv R r ^ 2 + R r * deriv (deriv R) r) +
          ((1 / 4 : ℝ) * (R r ^ 2 / r ^ 2) - deriv R r ^ 2) := by ring
    exact hpos1.trans (hpos2.trans hpos3).le
  rw [intervalIntegral.integral_add hint_ibp hint_diff, hibp, zero_add,
    intervalIntegral.integral_sub hint_hardy hint_deriv,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hsum_le
  have hint_sq_le : ∫ r in a..b, R r ^ 2 ≤ 0 := by
    have hE_pos : 0 < k_z ^ 2 + m ^ 2 - E ^ 2 := sub_pos.mpr hE
    nlinarith
  have hint_sq_zero : ∫ r in Ioc a b, R r ^ 2 = 0 := by
    have hge : 0 ≤ ∫ r in a..b, R r ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    rw [← intervalIntegral.integral_of_le hab.le]
    linarith
  intro r₀
  by_contra hr₀
  have hr₀_Ioo : r₀ ∈ Ioo a b := by
    by_contra hnot
    exact hr₀ (hR_zero r₀ hnot)
  have hint_on : IntegrableOn (fun r ↦ R r ^ 2) (Ioc a b) :=
    ((hR_c.pow 2).intervalIntegrable a b).1
  have hpos : 0 < ∫ r in Ioc a b, R r ^ 2 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_on]
    have hopen : IsOpen {r ∈ Ioo a b | 0 < R r ^ 2} :=
      isOpen_Ioo.inter (isOpen_lt continuous_const (hR_c.pow 2))
    have hsub : {r ∈ Ioo a b | 0 < R r ^ 2} ⊆ Function.support (fun r ↦ R r ^ 2) ∩ Ioc a b :=
      fun r ⟨hr, hp⟩ ↦ ⟨hp.ne', ⟨hr.1, hr.2.le⟩⟩
    exact lt_of_lt_of_le (hopen.measure_pos volume ⟨r₀, hr₀_Ioo, sq_pos_of_ne_zero hr₀⟩)
      (measure_mono hsub)
  linarith

/-- Mismatch between the desingularized `(Heun7)` collapse condition (plus the punctured `Ω → 0`
limit of the literal `(Heun6)` quantization difference at `a = 0`) and the exact KG-Coulomb
spectrum `kgCoulombEnergy` whenever `α ≠ 0`, `m ≠ 0`, and `β₂ ≠ 0` (`main.tex:996-1000`). -/
theorem kgCoulomb_heun7_mismatch {α : ℝ} (_hα : α ≠ 0) {m β₂ : ℝ} (hm : m ≠ 0) (hβ : β₂ ≠ 0)
    (ℓ k_z : ℝ) (k n_r : ℕ) (bPos : Bool) :
    let E := kgCoulombEnergy α m β₂ ℓ k_z k bPos
    ((heunLambda α 0 m 0 β₂ ℓ k_z E =
        2 * heunOmegaTilde 0 E 0 * (2 * (n_r : ℝ) + heunLAbs α ℓ β₂ + 1)) ↔
        E ^ 2 - (k_z ^ 2 + m ^ 2) = 0) ∧
      Tendsto (fun w : ℝ ↦
        (E ^ 2 - 2 * (ℓ / α) * w * E - (k_z ^ 2 + m ^ 2)) -
          2 * |w * E| * Real.sqrt (1 + (0 : ℝ) ^ 2 / (w ^ 2 * E ^ 2)) *
            (2 * (n_r : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + β₂ ^ 2) + 1))
        (𝓝[≠] 0) (𝓝 (E ^ 2 - (k_z ^ 2 + m ^ 2))) ∧
      E ^ 2 - (k_z ^ 2 + m ^ 2) =
        -(m ^ 2 * β₂ ^ 2 / ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2) ∧
      E ^ 2 - (k_z ^ 2 + m ^ 2) ≠ 0 := by
  intro E
  have hE_ne : E ≠ 0 := by
    dsimp only [E]
    cases bPos
    · exact (kgCoulombEnergy_neg α hm β₂ ℓ k_z k).ne
    · exact (kgCoulombEnergy_pos α hm β₂ ℓ k_z k).ne'
  obtain ⟨hcol, _, _, hlim⟩ := heun6_collapse_at_zero_a_zero_Omega _hα m β₂ ℓ k_z E n_r
  have hE2 : E ^ 2 - (k_z ^ 2 + m ^ 2) =
      -(m ^ 2 * β₂ ^ 2 / ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2) := by
    dsimp [E]
    rw [kgCoulombEnergy_def, mul_pow, show (if bPos then (1 : ℝ) else -1) ^ 2 = 1 by
      cases bPos <;> norm_num, one_mul,
      Real.sq_sqrt (kgCoulombEnergy_radicand_nonneg α m β₂ ℓ k_z k)]
    ring
  have hden : ((k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2) ^ 2 ≠ 0 := by
    have : 0 < (k : ℝ) + kgCoulombLAbs α β₂ ℓ + 1 / 2 := by
      linarith [kgCoulombLAbs_nonneg α β₂ ℓ, Nat.cast_nonneg (α := ℝ) k]
    exact pow_ne_zero 2 this.ne'
  have hne : E ^ 2 - (k_z ^ 2 + m ^ 2) ≠ 0 := by
    rw [hE2]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hm) (pow_ne_zero 2 hβ)) hden)
  exact ⟨hcol, hlim hE_ne, hE2, hne⟩

end Papers.arxiv_2208_00171

end
