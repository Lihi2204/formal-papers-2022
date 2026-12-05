module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "On the
   Thermodynamics of the q-Particles", arXiv:2209.05884 (v1), https://arxiv.org/abs/2209.05884v1,
   DOI: https://doi.org/10.3390/e24020159. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05884.Defs
public import PaperLib.Analysis.SpecialFunctions.PolylogIntegral
public import PaperLib.Analysis.SpecialFunctions.RealPolylog
public import PaperLib.Analysis.UnboundedOperator.EuclideanLaplacian

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Free Gas of Quons in $\mathbb{R}^3$

Formalizes Section 5 (`\label{continuu}`, `main.tex:757-843`) of Fabio Ciolli and Francesco Fidaleo,
*On the Thermodynamics of the q-Particles*, `arXiv:2209.05884v1`:

* The 3D free Schrödinger Hamiltonian on $L^2(\mathbb{R}^3)$ (`MeasureTheory.freeHamiltonian` and
  its mass-scaled version $H = -\Delta / (2m)$), proving self-adjointness, spectrum $[0, \infty)$,
  and purely absolutely continuous spectral decomposition (`purePointSubspace = ⊥`,
  `absolutelyContinuousSubspace = ⊤`).
* The Fermi--Dirac functions `fermiDiracFunc` ($f_\nu(w) = -\mathrm{Li}_\nu^{BE}(-w)$) and
  Bose--Einstein functions `boseEinsteinFunc` ($g_\nu(w) = \mathrm{Li}_\nu(w)$), their improper
  integral representations, positivity, $\zeta$-boundary values, and small-fugacity asymptotics.
* The continuum pressure (`\eqref{PcontFERMI}`, `\eqref{PcontBOSE}`), particle density
  (`\eqref{1/vcontFERMI}`, `\eqref{1/vcontBOSE}`), equations of state (`\eqref{eosFERMI}` and the
  zero-condensate Bose equation), classical ideal-gas recovery $PV / (k_B T) \to N$ as $z \to 0^+$,
  and Bose--Einstein condensation critical density `\eqref{denscrit}`.

## Main declarations

* `isSelfAdjoint_freeGas3DHamiltonian`, `freeGas3DHamiltonian_spectrum`,
  `freeGas3DHamiltonian_purePointSubspace_eq_bot`,
  `freeGas3DHamiltonian_absolutelyContinuousSubspace_eq_top`, `freeSchrodinger3D`: free 3D
  Hamiltonian spectrum and pure absolute continuity (`main.tex:762-763`).
* `fermiDiracFunc`, `fermiDiracFunc_eq_integral`, `fermiDiracFunc_eq_neg_polylog`,
  `fermiDiracFunc_pos`, `tendsto_fermiDiracFunc_div_nhdsGT_zero`: Fermi--Dirac functions $f_\nu$.
* `boseEinsteinFunc`, `boseEinsteinFunc_eq_integral`, `boseEinsteinFunc_pos`,
  `boseEinsteinFunc_one_eq_zeta`, `tendsto_boseEinsteinFunc_nhdsLT_one`,
  `tendsto_boseEinsteinFunc_div_nhdsGT_zero`: Bose--Einstein functions $g_\nu$.
* `thermalWavelength`, `thermalWavelengthPaper`, `eq_PcontFERMI_paper_wavelength_false`,
  `eq_1_vcontFERMI_paper_wavelength_false`: sharp wavelength $\lambda = h / \sqrt{2\pi m k_B T}$
  and disproofs of the paper's $\lambda_{\mathrm{paper}} = \sqrt{2\pi h^2 / (m k_B T)}$ equalities.
* `fermiContinuumDensity_eq`, `fermiContinuumPressure_eq`, `fermi_eos`,
  `tendsto_fermi_eos_ratio_nhdsGT_zero`: Fermi-like quon continuum equations.
* `boseContinuumDensity_eq`, `boseContinuumPressure_eq`, `bose_eos_zero_condensate`,
  `tendsto_bose_eos_ratio_nhdsGT_zero`, `criticalDensity`,
  `tendsto_boseContinuumDensity_critical`, `criticalDensity_eq_inv_q_mul_bose`: Bose-like quon
  continuum equations and condensation critical density.

## Source correspondence

Corresponds to Section 5 (`\label{continuu}`, `main.tex:757-843`) of `arXiv:2209.05884v1`:
* `main.tex:762-763`: `freeGas3DHamiltonian_spectrum`, `freeSchrodinger3D_spectrum`.
* `main.tex:780-806` (`\eqref{PcontFERMI}`, `\eqref{1/vcontFERMI}`, `\eqref{eosFERMI}`):
  `fermiContinuumPressure_eq`, `fermiContinuumDensity_eq`, `fermi_eos`,
  `tendsto_fermi_eos_ratio_nhdsGT_zero`, `eq_PcontFERMI_paper_wavelength_false`,
  `eq_1_vcontFERMI_paper_wavelength_false`.
* `main.tex:809-841` (`\eqref{PcontBOSE}`, `\eqref{1/vcontBOSE}`, `\eqref{denscrit}`):
  `boseContinuumPressure_eq`, `boseContinuumDensity_eq`, `bose_eos_zero_condensate`,
  `tendsto_bose_eos_ratio_nhdsGT_zero`, `criticalDensity`,
  `tendsto_boseContinuumDensity_critical`, `criticalDensity_eq_inv_q_mul_bose`.

## Formalization Notes

* **Erratum #3 (`main.tex:789`, thermal wavelength factor $(2\pi)$)**: `main.tex:789` defines
  $\lambda = \sqrt{2\pi h^2 / (m k_B T)}$ (`thermalWavelengthPaper`), whereas `\eqref{PcontFERMI}`,
  `\eqref{1/vcontFERMI}`, `\eqref{PcontBOSE}`, `\eqref{1/vcontBOSE}` use $\int d^3\mathbf{p} / h^3$,
  which requires $\lambda = \sqrt{h^2 / (2\pi m k_B T)}$ (`thermalWavelength`). Because
  $\lambda_{\mathrm{paper}} = 2\pi \lambda$, the literal equalities in `\eqref{PcontFERMI}` and
  `\eqref{1/vcontFERMI}` (and likewise `\eqref{PcontBOSE}` and `\eqref{1/vcontBOSE}`) fail by a
  factor of $(2\pi)^3$ at every physical parameter point (`eq_PcontFERMI_paper_wavelength_false`,
  `eq_1_vcontFERMI_paper_wavelength_false`). Replacing $\lambda_{\mathrm{paper}}$ with
  `thermalWavelength` restores all continuum equations and critical density formulas.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2209_05884

/-! ### 1. Free 3D Hamiltonian and Purely Absolutely Continuous Spectrum (`main.tex:762-763`) -/

section FreeHamiltonian3D

/-- The 3D free Hamiltonian `MeasureTheory.freeHamiltonian (EuclideanSpace ℝ (Fin 3))` is
self-adjoint. -/
theorem isSelfAdjoint_freeGas3DHamiltonian :
    IsSelfAdjoint (MeasureTheory.freeHamiltonian (EuclideanSpace ℝ (Fin 3))) :=
  MeasureTheory.isSelfAdjoint_freeHamiltonian

/-- The spectrum of `MeasureTheory.freeHamiltonian (EuclideanSpace ℝ (Fin 3))` equals
`[0, +∞)`. -/
theorem freeGas3DHamiltonian_spectrum :
    (MeasureTheory.freeHamiltonian (EuclideanSpace ℝ (Fin 3))).spectrum =
      Complex.ofReal '' Set.Ici (0 : ℝ) :=
  MeasureTheory.spectrum_freeHamiltonian

/-- The 3D free Hamiltonian has trivial pure-point subspace (no eigenvalues). -/
theorem freeGas3DHamiltonian_purePointSubspace_eq_bot :
    ((MeasureTheory.freeHamiltonian (EuclideanSpace ℝ (Fin 3))).realSpectralPVM
      isSelfAdjoint_freeGas3DHamiltonian).purePointSubspace = ⊥ :=
  MeasureTheory.purePointSubspace_freeHamiltonian_eq_bot

/-- The 3D free Hamiltonian has purely absolutely continuous spectrum (`σ = σ_ac = [0, +∞)`). -/
theorem freeGas3DHamiltonian_absolutelyContinuousSubspace_eq_top :
    ((MeasureTheory.freeHamiltonian (EuclideanSpace ℝ (Fin 3))).realSpectralPVM
      isSelfAdjoint_freeGas3DHamiltonian).absolutelyContinuousSubspace = ⊤ :=
  MeasureTheory.absolutelyContinuousSubspace_freeHamiltonian_eq_top

/-- The mass-scaled 3D free Schrödinger Hamiltonian `H = -Δ / (2 * m)` acting on
`L²(EuclideanSpace ℝ (Fin 3))`, realized in Fourier space via `mulRealLp`. -/
def freeSchrodinger3D (m : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  LinearPMap.unitaryConj (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 3)) ℂ).symm
    (mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (fun ξ ↦ -(TauCeti.laplacianSymbol ξ) / (2 * m)))

/-- Definitional unfolding of `freeSchrodinger3D`. -/
theorem freeSchrodinger3D_def (m : ℝ) :
    freeSchrodinger3D m =
      LinearPMap.unitaryConj (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 3)) ℂ).symm
        (mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin 3)))
          (fun ξ ↦ -(TauCeti.laplacianSymbol ξ) / (2 * m))) := by
  rfl

private lemma freeSchrodinger3D_symbol_continuous (m : ℝ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ -(TauCeti.laplacianSymbol ξ) / (2 * m)) :=
  TauCeti.laplacianSymbol.continuous.neg.div_const (2 * m)

/-- `freeSchrodinger3D m` is self-adjoint for every `m : ℝ`. -/
theorem isSelfAdjoint_freeSchrodinger3D (m : ℝ) :
    IsSelfAdjoint (freeSchrodinger3D m) := by
  rw [freeSchrodinger3D_def]
  exact LinearPMap.isSelfAdjoint_unitaryConj
    (isSelfAdjoint_mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (fun ξ ↦ -(TauCeti.laplacianSymbol ξ) / (2 * m))
      (freeSchrodinger3D_symbol_continuous m).measurable.aemeasurable)

private lemma image_freeSchrodinger3D_symbol {m : ℝ} (hm : 0 < m) :
    (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ -(TauCeti.laplacianSymbol ξ) / (2 * m)) '' Set.univ =
      Set.Ici (0 : ℝ) := by
  ext r
  constructor
  · rintro ⟨ξ, -, rfl⟩
    dsimp only
    rw [Set.mem_Ici, TauCeti.laplacianSymbol_apply, neg_neg]
    positivity
  · intro hr
    rw [Set.mem_Ici] at hr
    have h2m : 0 < 2 * m := by positivity
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let t : ℝ := Real.sqrt (2 * m * r) / (2 * Real.pi * ‖v‖)
    have ht_nn : 0 ≤ t := by positivity
    refine ⟨t • v, Set.mem_univ _, ?_⟩
    dsimp only
    rw [TauCeti.laplacianSymbol_apply, neg_neg, norm_smul, Real.norm_of_nonneg ht_nn,
      show t * ‖v‖ = Real.sqrt (2 * m * r) / (2 * Real.pi) by
        dsimp only [t]; field_simp [hv_pos.ne'],
      div_pow, Real.sq_sqrt (by positivity)]
    have hpi : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, h2m.ne']
    ring

private lemma isResolventAt_unitaryConj_aux' {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') {A : H →ₗ.[ℂ] H} {z : ℂ} {R : H →L[ℂ] H}
    (hR : LinearPMap.IsResolventAt A z R) :
    LinearPMap.IsResolventAt (LinearPMap.unitaryConj U A) z
      (U.toLinearIsometry.toContinuousLinearMap ∘L R ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap) := by
  have hmem (y : H') : U.symm (U (R (U.symm y))) ∈ A.domain := by
    rw [U.symm_apply_apply]; exact hR.mem_domain (U.symm y)
  refine ⟨fun y ↦ LinearPMap.mem_unitaryConj_domain_iff.mpr (hmem y), fun y ↦ ?_, fun x ↦ ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearPMap.unitaryConj_apply]
    have hsub : (⟨U.symm (U (R (U.symm y))), hmem y⟩ : A.domain) =
        ⟨R (U.symm y), hR.mem_domain (U.symm y)⟩ := Subtype.ext (U.symm_apply_apply _)
    rw [hsub, ← U.map_smul, ← U.map_sub, hR.smul_sub_apply, U.apply_symm_apply]
  · simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearPMap.unitaryConj_apply]
    rw [U.symm.map_sub, U.symm.map_smul, U.symm_apply_apply]
    set y : A.domain := ⟨U.symm (x : H'), LinearPMap.mem_unitaryConj_domain_iff.mp x.2⟩
    change U (R (z • (y : H) - A y)) = (x : H')
    rw [hR.apply_smul_sub y, U.apply_symm_apply]

private lemma spectrum_unitaryConj_eq' {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') (A : H →ₗ.[ℂ] H) :
    (LinearPMap.unitaryConj U A).spectrum = A.spectrum := by
  ext z
  simp only [LinearPMap.mem_spectrum_iff, not_iff_not, LinearPMap.mem_resolventSet_iff]
  refine ⟨fun ⟨_, hR⟩ ↦ ?_, fun ⟨_, hR⟩ ↦ ⟨_, isResolventAt_unitaryConj_aux' U hR⟩⟩
  have hid : LinearPMap.unitaryConj U.symm (LinearPMap.unitaryConj U A) = A :=
    LinearPMap.ext (by ext x; simp) fun x _ _ ↦ by simp
  exact ⟨_, hid ▸ isResolventAt_unitaryConj_aux' U.symm hR⟩

/-- For `0 < m`, `freeSchrodinger3D m` has spectrum `[0, +∞)`. -/
theorem freeSchrodinger3D_spectrum {m : ℝ} (hm : 0 < m) :
    (freeSchrodinger3D m).spectrum = Complex.ofReal '' Set.Ici (0 : ℝ) := by
  rw [freeSchrodinger3D_def, spectrum_unitaryConj_eq',
    spectrum_mulRealLp_eq_ofReal_essentialRange (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (fun ξ ↦ -(TauCeti.laplacianSymbol ξ) / (2 * m))
      (freeSchrodinger3D_symbol_continuous m).measurable.aemeasurable,
    essentialRange_eq_closure_image_of_continuousOn
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) isOpen_univ (by simp)
      (fun U hU _ hUne ↦ (hU.measure_pos volume hUne).ne')
      (freeSchrodinger3D_symbol_continuous m).continuousOn,
    image_freeSchrodinger3D_symbol hm, isClosed_Ici.closure_eq]

private lemma map_volume_freeSchrodinger3D_symbol_absolutelyContinuous {m : ℝ} (hm : 0 < m) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).map
        (fun ξ ↦ -(TauCeti.laplacianSymbol ξ) / (2 * m)) ≪ volume := by
  have h2m : 0 < 2 * m := by positivity
  have hcomp : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ -(TauCeti.laplacianSymbol ξ) / (2 * m)) =
      (fun r : ℝ ↦ (2 * m)⁻¹ * r) ∘ (-⇑TauCeti.laplacianSymbol) := by
    ext ξ; simp [div_eq_inv_mul]
  rw [hcomp, ← Measure.map_map (measurable_const_mul (2 * m)⁻¹)
    TauCeti.laplacianSymbol.continuous.neg.measurable]
  refine Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_
  rw [Measure.map_apply (measurable_const_mul (2 * m)⁻¹) hB]
  refine map_volume_neg_laplacianSymbol_absolutelyContinuous
    (E := EuclideanSpace ℝ (Fin 3)) ?_
  rw [Real.volume_preimage_mul_left (inv_ne_zero h2m.ne') B, hB0, mul_zero]

private lemma realSpectralPVM_freeSchrodinger3D (m : ℝ) :
    (freeSchrodinger3D m).realSpectralPVM (isSelfAdjoint_freeSchrodinger3D m) =
      (mulRealLpPVM (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        (fun ξ ↦ -(TauCeti.laplacianSymbol ξ) / (2 * m))
        (freeSchrodinger3D_symbol_continuous m).measurable).unitaryConj
        (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 3)) ℂ).symm := by
  have hsa := isSelfAdjoint_mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (fun ξ ↦ -(TauCeti.laplacianSymbol ξ) / (2 * m))
    (freeSchrodinger3D_symbol_continuous m).measurable.aemeasurable
  have hcongr : (freeSchrodinger3D m).realSpectralPVM (isSelfAdjoint_freeSchrodinger3D m) =
      (LinearPMap.unitaryConj (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 3)) ℂ).symm
        (mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin 3)))
          (fun ξ ↦ -(TauCeti.laplacianSymbol ξ) / (2 * m)))).realSpectralPVM
        (LinearPMap.isSelfAdjoint_unitaryConj hsa) := by
    simp only [freeSchrodinger3D_def]
  rw [hcongr, LinearPMap.realSpectralPVM_unitaryConj _ hsa, realSpectralPVM_mulRealLp]

/-- For `0 < m`, `freeSchrodinger3D m` has trivial pure-point subspace. -/
theorem freeSchrodinger3D_purePointSubspace_eq_bot {m : ℝ} (hm : 0 < m) :
    ((freeSchrodinger3D m).realSpectralPVM
      (isSelfAdjoint_freeSchrodinger3D m)).purePointSubspace = ⊥ := by
  rw [realSpectralPVM_freeSchrodinger3D m,
    TauCeti.ProjValMeasure.purePointSubspace_unitaryConj_eq_bot_iff]
  exact purePointSubspace_mulRealLpPVM_eq_bot (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (fun ξ ↦ -(TauCeti.laplacianSymbol ξ) / (2 * m))
    (freeSchrodinger3D_symbol_continuous m).measurable
    (map_volume_freeSchrodinger3D_symbol_absolutelyContinuous hm)

/-- For `0 < m`, `freeSchrodinger3D m` has purely absolutely continuous spectrum. -/
theorem freeSchrodinger3D_absolutelyContinuousSubspace_eq_top {m : ℝ} (hm : 0 < m) :
    ((freeSchrodinger3D m).realSpectralPVM
      (isSelfAdjoint_freeSchrodinger3D m)).absolutelyContinuousSubspace = ⊤ := by
  rw [realSpectralPVM_freeSchrodinger3D m,
    TauCeti.ProjValMeasure.absolutelyContinuousSubspace_unitaryConj_eq_top_iff]
  exact absolutelyContinuousSubspace_mulRealLpPVM_eq_top
    (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (fun ξ ↦ -(TauCeti.laplacianSymbol ξ) / (2 * m))
    (freeSchrodinger3D_symbol_continuous m).measurable
    (map_volume_freeSchrodinger3D_symbol_absolutelyContinuous hm)

end FreeHamiltonian3D

/-! ### 2. Half-Integer Gamma Values, Fermi--Dirac $f_\nu$, and Bose--Einstein $g_\nu$ -/

section SpecialFunctions

/-- Exact value `Real.Gamma (3 / 2) = √π / 2`. -/
theorem gamma_three_halves : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

/-- Exact value `Real.Gamma (5 / 2) = 3 * √π / 4`. -/
theorem gamma_five_halves : Real.Gamma (5 / 2 : ℝ) = 3 * Real.sqrt Real.pi / 4 := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_three_halves]
  ring

/-- Fermi--Dirac integral function `f_ν(w) = -Real.boseEinsteinIntegral ν (-w)`, defined and
positive for all `ν > 0` and `w > 0`. -/
def fermiDiracFunc (ν w : ℝ) : ℝ :=
  -Real.boseEinsteinIntegral ν (-w)

/-- Definitional unfolding of `fermiDiracFunc`. -/
theorem fermiDiracFunc_def (ν w : ℝ) :
    fermiDiracFunc ν w = -Real.boseEinsteinIntegral ν (-w) := by
  rfl

/-- `fermiDiracFunc ν` vanishes at `0`. -/
@[simp, grind =]
theorem fermiDiracFunc_zero (ν : ℝ) : fermiDiracFunc ν 0 = 0 := by
  simp [fermiDiracFunc_def]

/-- Integral representation of `fermiDiracFunc ν w` for `0 < ν` and `0 < w`:
`f_ν(w) = Γ(ν)⁻¹ * ∫ t in Ioi 0, t ^ (ν - 1) / (exp t / w + 1)`. -/
theorem fermiDiracFunc_eq_integral {ν w : ℝ} (hν : 0 < ν) (hw : 0 < w) :
    fermiDiracFunc ν w =
      (Real.Gamma ν)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (ν - 1) / (Real.exp t / w + 1) := by
  rw [fermiDiracFunc_def, Real.boseEinsteinIntegral_of_neg hν (neg_neg_iff_pos.mpr hw),
    neg_neg, neg_neg]

/-- Relation `fermiDiracFunc ν w = -Real.polylog ν (-w)` on `0 ≤ w < 1` for `0 < ν`. -/
theorem fermiDiracFunc_eq_neg_polylog {ν w : ℝ} (hν : 0 < ν) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    fermiDiracFunc ν w = -Real.polylog ν (-w) := by
  have hz : |-w| < 1 := by rwa [abs_neg, abs_of_nonneg hw0]
  have hC : ((Real.polylog ν (-w) : ℝ) : ℂ) = (Real.boseEinsteinIntegral ν (-w) : ℂ) := by
    rw [Real.ofReal_polylog ν hz,
      Complex.polylog_eq_boseEinsteinIntegral (by simpa using hν)
        (by simpa [Complex.norm_real] using hz),
      Complex.boseEinsteinIntegral_ofReal hν (by linarith)]
  rw [fermiDiracFunc_def, Complex.ofReal_injective hC]

/-- Strict positivity of `fermiDiracFunc ν w` for `0 < ν` and `0 < w`. -/
theorem fermiDiracFunc_pos {ν w : ℝ} (hν : 0 < ν) (hw : 0 < w) :
    0 < fermiDiracFunc ν w := by
  rw [fermiDiracFunc_def, neg_pos]
  exact Real.boseEinsteinIntegral_neg_of_neg hν (neg_neg_iff_pos.mpr hw)

/-- Small-fugacity asymptotic `fermiDiracFunc ν w / w → 1` as `w → 0⁺` for `0 < ν`. -/
theorem tendsto_fermiDiracFunc_div_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun w : ℝ ↦ fermiDiracFunc ν w / w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hneg : Tendsto (fun w : ℝ ↦ -w) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_neg (G := ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
      exact neg_ne_zero.mpr hw.ne'
  have hcomp := (Real.tendsto_polylog_div_self_nhdsNE_zero ν).comp hneg
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with w hw
  dsimp only [Function.comp_apply]
  rw [fermiDiracFunc_eq_neg_polylog hν hw.1.le hw.2]
  ring

/-- Bose--Einstein integral function `g_ν(w) = Real.polylog ν w`. -/
def boseEinsteinFunc (ν w : ℝ) : ℝ :=
  Real.polylog ν w

/-- Definitional unfolding of `boseEinsteinFunc`. -/
theorem boseEinsteinFunc_def (ν w : ℝ) : boseEinsteinFunc ν w = Real.polylog ν w := by
  rfl

/-- `boseEinsteinFunc ν` vanishes at `0`. -/
@[simp, grind =]
theorem boseEinsteinFunc_zero (ν : ℝ) : boseEinsteinFunc ν 0 = 0 := by
  simp [boseEinsteinFunc_def]

/-- Integral representation of `boseEinsteinFunc ν w` for `0 < ν` and `w ∈ (0, 1)`. -/
theorem boseEinsteinFunc_eq_integral {ν w : ℝ} (hν : 0 < ν) (hw : w ∈ Set.Ioo 0 1) :
    boseEinsteinFunc ν w =
      (Real.Gamma ν)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (ν - 1) / (Real.exp t / w - 1) :=
  Real.polylog_eq_inv_Gamma_mul_setIntegral_Ioi hν hw

/-- Strict positivity of `boseEinsteinFunc ν w` for `w ∈ (0, 1)`. -/
theorem boseEinsteinFunc_pos (ν : ℝ) {w : ℝ} (hw : w ∈ Set.Ioo 0 1) :
    0 < boseEinsteinFunc ν w :=
  Real.polylog_pos ν hw

/-- Boundary value at `w = 1`: `g_ν(1) = Re ζ(ν)` for `1 < ν`. -/
theorem boseEinsteinFunc_one_eq_zeta {ν : ℝ} (hν : 1 < ν) :
    boseEinsteinFunc ν 1 = (riemannZeta (ν : ℂ)).re :=
  Real.polylog_one_right_eq_re_riemannZeta hν

/-- Left-hand limit `g_ν(w) → Re ζ(ν)` as `w → 1⁻` for `1 < ν`. -/
theorem tendsto_boseEinsteinFunc_nhdsLT_one {ν : ℝ} (hν : 1 < ν) :
    Tendsto (boseEinsteinFunc ν) (nhdsWithin 1 (Set.Iio 1))
      (nhds ((riemannZeta (ν : ℂ)).re)) :=
  Real.tendsto_polylog_nhdsLT_one_of_one_lt hν

/-- Small-fugacity asymptotic `boseEinsteinFunc ν w / w → 1` as `w → 0⁺`. -/
theorem tendsto_boseEinsteinFunc_div_nhdsGT_zero (ν : ℝ) :
    Tendsto (fun w : ℝ ↦ boseEinsteinFunc ν w / w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  (Real.tendsto_polylog_div_self_nhdsNE_zero ν).mono_left
    (nhdsWithin_mono 0 fun _ hw ↦ (Set.mem_Ioi.mp hw).ne')

end SpecialFunctions

/-! ### 3. Thermal Wavelength, Substitution, Integration by Parts, and Disproof -/

section ThermalWavelengthAndIntegrals

/-- Correct de Broglie thermal wavelength `λ = √(h² / (2 π m k_B T))` consistent with the
continuum phase-space measure `d³p / h³`. -/
def thermalWavelength (h m kB T : ℝ) : ℝ :=
  Real.sqrt (h ^ 2 / (2 * Real.pi * m * kB * T))

/-- Definitional unfolding of `thermalWavelength`. -/
theorem thermalWavelength_def (h m kB T : ℝ) :
    thermalWavelength h m kB T = Real.sqrt (h ^ 2 / (2 * Real.pi * m * kB * T)) := by
  rfl

/-- Strict positivity of `thermalWavelength h m kB T` for positive physical parameters. -/
theorem thermalWavelength_pos {h m kB T : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) :
    0 < thermalWavelength h m kB T := by
  rw [thermalWavelength_def]
  exact Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hh) (by positivity [Real.pi_pos]))

/-- Literal thermal wavelength written in `main.tex:789`: `√(2 π h² / (m k_B T))`, missing a
`2 π` inside the denominator (off by a factor of `2 π`). -/
def thermalWavelengthPaper (h m kB T : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * h ^ 2 / (m * kB * T))

/-- Definitional unfolding of `thermalWavelengthPaper`. -/
theorem thermalWavelengthPaper_def (h m kB T : ℝ) :
    thermalWavelengthPaper h m kB T = Real.sqrt (2 * Real.pi * h ^ 2 / (m * kB * T)) := by
  rfl

/-- Strict positivity of `thermalWavelengthPaper h m kB T` for positive physical parameters. -/
theorem thermalWavelengthPaper_pos {h m kB T : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) :
    0 < thermalWavelengthPaper h m kB T := by
  rw [thermalWavelengthPaper_def]
  exact Real.sqrt_pos.mpr (div_pos (by positivity [Real.pi_pos]) (by positivity))

/-- Exact ratio between the paper's thermal wavelength and the true thermal wavelength:
`thermalWavelengthPaper h m kB T = 2 * π * thermalWavelength h m kB T`. -/
theorem thermalWavelengthPaper_eq_two_pi_mul {h m kB T : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) :
    thermalWavelengthPaper h m kB T = 2 * Real.pi * thermalWavelength h m kB T := by
  rw [thermalWavelengthPaper_def, thermalWavelength_def,
    show 2 * Real.pi * Real.sqrt (h ^ 2 / (2 * Real.pi * m * kB * T)) =
      Real.sqrt ((2 * Real.pi) ^ 2) * Real.sqrt (h ^ 2 / (2 * Real.pi * m * kB * T)) by
      rw [Real.sqrt_sq (by positivity)],
    ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp [Real.pi_pos.ne', hm.ne', hkB.ne', hT.ne']

private lemma integral_p_sq_comp_mul_Ioi {c : ℝ} (hc : 0 < c) (φ : ℝ → ℝ) :
    (∫ p in Set.Ioi (0 : ℝ), p ^ 2 * φ (c * p ^ 2)) =
      (1 / 2 : ℝ) * c ^ (-(3 / 2 : ℝ)) * ∫ t in Set.Ioi (0 : ℝ), t ^ (1 / 2 : ℝ) * φ t := by
  have hpow :
      (∫ p in Set.Ioi (0 : ℝ), p ^ 2 * φ (c * p ^ 2)) =
        ∫ u in Set.Ioi (0 : ℝ), (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) * φ (c * u) := by
    have hstep := MeasureTheory.integral_comp_rpow_Ioi_of_pos
      (g := fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) * φ (c * u)) (p := 2) zero_lt_two
    rw [← hstep]
    refine setIntegral_congr_fun measurableSet_Ioi fun p hp ↦ ?_
    have hp0 : 0 < p := Set.mem_Ioi.mp hp
    simp only [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
    rw [show (p ^ 2) ^ (1 / 2 : ℝ) = p by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hp0.le]]
    ring
  have hmul := MeasureTheory.integral_comp_mul_left_Ioi
    (g := fun t : ℝ ↦ c ^ (-(1 / 2 : ℝ)) * (t ^ (1 / 2 : ℝ) * φ t)) 0 hc
  rw [mul_zero] at hmul
  have hcongr : (∫ u in Set.Ioi (0 : ℝ), (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) * φ (c * u)) =
      (1 / 2 : ℝ) *
        ∫ u in Set.Ioi (0 : ℝ), c ^ (-(1 / 2 : ℝ)) * ((c * u) ^ (1 / 2 : ℝ) * φ (c * u)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [Real.mul_rpow hc.le (Set.mem_Ioi.mp hu).le, Real.rpow_neg hc.le]
    field_simp [(Real.rpow_pos_of_pos hc _).ne']
  rw [hpow, hcongr, hmul, smul_eq_mul, integral_const_mul]
  have hrpow_eq : c⁻¹ * c ^ (-(1 / 2 : ℝ)) = c ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hc]
    congr 1
    norm_num
  rw [← mul_assoc, ← mul_assoc, mul_assoc (1 / 2 : ℝ), hrpow_eq]

private lemma prefactor_mul_inv_rpow {h m kB T : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) :
    (4 * Real.pi / h ^ 3) * ((1 / 2 : ℝ) * (((kB * T)⁻¹ / (2 * m)) ^ (-(3 / 2 : ℝ)))) =
      (thermalWavelength h m kB T ^ 3)⁻¹ * (Real.Gamma (3 / 2 : ℝ))⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : 0 < (kB * T)⁻¹ / (2 * m) := by positivity
  have hlam3 : (thermalWavelength h m kB T ^ 3)⁻¹ =
      ((2 * Real.pi * m * kB * T) / h ^ 2) ^ (3 / 2 : ℝ) := by
    rw [thermalWavelength_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    congr 1
    norm_num
  have hc_pow : (((kB * T)⁻¹ / (2 * m)) ^ (-(3 / 2 : ℝ))) = (2 * m * kB * T) ^ (3 / 2 : ℝ) := by
    rw [Real.rpow_neg hc.le, ← Real.inv_rpow hc.le, inv_div, div_inv_eq_mul]
    congr 1
    ring
  have hpi_pow : Real.pi ^ (3 / 2 : ℝ) / Real.sqrt Real.pi = Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hpi]
    norm_num
  have hh_pow : (h ^ 2) ^ (3 / 2 : ℝ) = h ^ 3 := by
    rw [← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le,
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hlam3, hc_pow, gamma_three_halves,
    show 2 * Real.pi * m * kB * T = Real.pi * (2 * m * kB * T) by ring,
    Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow hpi.le (by positivity), hh_pow]
  calc (4 * Real.pi / h ^ 3) * ((1 / 2 : ℝ) * (2 * m * kB * T) ^ (3 / 2 : ℝ))
      = 2 * (Real.pi ^ (3 / 2 : ℝ) / Real.sqrt Real.pi) / h ^ 3 *
          (2 * m * kB * T) ^ (3 / 2 : ℝ) := by rw [hpi_pow]; ring
    _ = (Real.pi ^ (3 / 2 : ℝ) * (2 * m * kB * T) ^ (3 / 2 : ℝ) / h ^ 3) *
          (Real.sqrt Real.pi / 2)⁻¹ := by rw [inv_div]; ring

private lemma continuum_prefactor_integral_p_sq {h m kB T : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) (φ : ℝ → ℝ) :
    (4 * Real.pi / h ^ 3) *
        ∫ p in Set.Ioi (0 : ℝ), p ^ 2 * φ ((kB * T)⁻¹ * p ^ 2 / (2 * m)) =
      (thermalWavelength h m kB T ^ 3)⁻¹ *
        ((Real.Gamma (3 / 2 : ℝ))⁻¹ *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (1 / 2 : ℝ) * φ t) := by
  let c : ℝ := (kB * T)⁻¹ / (2 * m)
  have hc : 0 < c := by positivity
  have hcongr :
      (∫ p in Set.Ioi (0 : ℝ), p ^ 2 * φ ((kB * T)⁻¹ * p ^ 2 / (2 * m))) =
        ∫ p in Set.Ioi (0 : ℝ), p ^ 2 * φ (c * p ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ by
      rw [show (kB * T)⁻¹ * p ^ 2 / (2 * m) = c * p ^ 2 by dsimp only [c]; ring]
  rw [hcongr, integral_p_sq_comp_mul_Ioi hc φ, ← mul_assoc,
    prefactor_mul_inv_rpow hh hm hkB hT, mul_assoc]

private lemma integrableOn_rpow_half_mul_exp_neg :
    IntegrableOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * Real.exp (-t)) (Set.Ioi (0 : ℝ)) := by
  simpa [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, one_mul] using
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (3 / 2 : ℝ)) (r := 1)
      (by norm_num) zero_lt_one

private lemma integrableOn_fermi_kernel {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) / (Real.exp t / w + 1)) (Set.Ioi (0 : ℝ)) := by
  have hint := (Real.integrableOn_boseEinsteinKernel (α := α) (x := -w) hα (by linarith)).neg
  refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.neg_apply]
  have hden1 : Real.exp t - (-w) ≠ 0 := by linarith [Real.exp_pos t]
  have hden2 : Real.exp t / w + 1 ≠ 0 := by positivity
  field_simp [hw.ne', hden1, hden2]
  ring

private lemma integrableOn_fermi_log_kernel {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * Real.log (1 + w * Real.exp (-t)))
      (Set.Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * Real.log (1 + w * Real.exp (-t)))
      (Set.Ioi (0 : ℝ)) := by
    refine (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (Set.mem_Ioi.mp ht).ne').mul ?_
    refine ContinuousOn.log (by fun_prop) fun t _ ↦ ?_
    have : 0 < w * Real.exp (-t) := mul_pos hw (Real.exp_pos _)
    linarith
  refine (integrableOn_rpow_half_mul_exp_neg.const_mul w).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := Set.mem_Ioi.mp ht
  have hexp : 0 < w * Real.exp (-t) := mul_pos hw (Real.exp_pos _)
  have hlog_nn : 0 ≤ Real.log (1 + w * Real.exp (-t)) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + w * Real.exp (-t)) ≤ w * Real.exp (-t) := by
    simpa [add_sub_cancel_left] using
      Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + w * Real.exp (-t))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) hlog_nn)]
  exact (mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg ht0.le _)).trans_eq (by ring)

private lemma integral_Ioi_rpow_half_mul_log_one_add {w : ℝ} (hw : 0 < w) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (1 / 2 : ℝ) * Real.log (1 + w * Real.exp (-t))) =
      (2 / 3 : ℝ) * ∫ t in Set.Ioi (0 : ℝ), t ^ (3 / 2 : ℝ) / (Real.exp t / w + 1) := by
  let F : ℝ → ℝ := fun t ↦ (2 / 3 : ℝ) * t ^ (3 / 2 : ℝ) * Real.log (1 + w * Real.exp (-t))
  let F' : ℝ → ℝ := fun t ↦
    t ^ (1 / 2 : ℝ) * Real.log (1 + w * Real.exp (-t)) -
      (2 / 3 : ℝ) * (t ^ (3 / 2 : ℝ) / (Real.exp t / w + 1))
  have hcont0 : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have hrpow : Continuous (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    have hlog : Continuous (fun t : ℝ ↦ Real.log (1 + w * Real.exp (-t))) := by
      refine Continuous.log (by fun_prop) fun t ↦ ?_
      have : 0 < w * Real.exp (-t) := mul_pos hw (Real.exp_pos _)
      linarith
    exact ((continuous_const.mul hrpow).mul hlog).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have h1 : HasDerivAt (fun x : ℝ ↦ (2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) (t ^ (1 / 2 : ℝ)) t := by
      refine ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := (3 / 2 : ℝ))).const_mul
        (2 / 3 : ℝ)).congr_deriv ?_
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
      ring
    have hexp : HasDerivAt (fun x : ℝ ↦ 1 + w * Real.exp (-x)) (-w * Real.exp (-t)) t := by
      have hne := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).const_mul w
      exact ((hasDerivAt_const t (1 : ℝ)).fun_add hne).congr_deriv (by ring)
    have hpos_arg : 0 < 1 + w * Real.exp (-t) := by
      have : 0 < w * Real.exp (-t) := mul_pos hw (Real.exp_pos _)
      linarith
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + w * Real.exp (-x)))
        (-(Real.exp t / w + 1)⁻¹) t := by
      refine (hexp.log hpos_arg.ne').congr_deriv ?_
      rw [Real.exp_neg]
      have het : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      have hd1 : 1 + w * (Real.exp t)⁻¹ ≠ 0 := by simpa [Real.exp_neg] using hpos_arg.ne'
      have hd2 : Real.exp t / w + 1 ≠ 0 := by positivity
      field_simp [hw.ne', het, hd1, hd2]
    exact (h1.mul h2).congr_deriv (by dsimp only [F']; ring)
  have hrhs : IntegrableOn (fun t : ℝ ↦ t ^ (3 / 2 : ℝ) / (Real.exp t / w + 1))
      (Set.Ioi (0 : ℝ)) := by
    simpa [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] using
      integrableOn_fermi_kernel (α := (5 / 2 : ℝ)) (by norm_num) hw
  have hF'int : IntegrableOn F' (Set.Ioi (0 : ℝ)) :=
    (integrableOn_fermi_log_kernel hw).sub (hrhs.const_mul (2 / 3 : ℝ))
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hdom : Tendsto (fun t : ℝ ↦ (2 / 3 : ℝ) * w * (t ^ (3 / 2 : ℝ) * Real.exp (-t)))
        atTop (𝓝 0) := by
      simpa [neg_mul, one_mul, mul_zero] using
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2 : ℝ) 1 zero_lt_one).const_mul
          ((2 / 3 : ℝ) * w))
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have : 0 < w * Real.exp (-t) := mul_pos hw (Real.exp_pos _)
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ht _))
        (Real.log_nonneg (by linarith))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hexp : 0 < w * Real.exp (-t) := mul_pos hw (Real.exp_pos _)
      have hlog_le : Real.log (1 + w * Real.exp (-t)) ≤ w * Real.exp (-t) := by
        simpa [add_sub_cancel_left] using
          Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + w * Real.exp (-t))
      exact (mul_le_mul_of_nonneg_left hlog_le
        (mul_nonneg (by norm_num) (Real.rpow_nonneg ht _))).trans_eq (by ring)
  have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hF'int hlim
  have hF0 : F 0 = 0 := by simp [F, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  rw [hF0, sub_zero] at hFTC
  have hsub := integral_sub (integrableOn_fermi_log_kernel hw) (hrhs.const_mul (2 / 3 : ℝ))
  change (∫ t in Set.Ioi (0 : ℝ), F' t) = _ at hFTC
  rw [hFTC] at hsub
  rw [← integral_const_mul]
  exact sub_eq_zero.mp hsub.symm

private lemma neg_log_one_sub_bounds {w t : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (ht : 0 ≤ t) :
    0 < 1 - w * Real.exp (-t) ∧ 0 ≤ -Real.log (1 - w * Real.exp (-t)) ∧
      -Real.log (1 - w * Real.exp (-t)) ≤ (w / (1 - w)) * Real.exp (-t) := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpos : 0 < 1 - w * Real.exp (-t) := by nlinarith
  have hle_one : 1 - w * Real.exp (-t) ≤ 1 := by
    have : 0 < w * Real.exp (-t) := mul_pos hw0 (Real.exp_pos _)
    linarith
  have hnn : 0 ≤ -Real.log (1 - w * Real.exp (-t)) :=
    neg_nonneg.mpr (Real.log_nonpos hpos.le hle_one)
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have heq : (1 - w * Real.exp (-t))⁻¹ - 1 = w * Real.exp (-t) / (1 - w * Real.exp (-t)) := by
    field_simp [hpos.ne']
    ring
  rw [heq] at hinv
  have hden_ge : 1 - w ≤ 1 - w * Real.exp (-t) := by nlinarith
  have hdiv : w * Real.exp (-t) / (1 - w * Real.exp (-t)) ≤ w * Real.exp (-t) / (1 - w) :=
    div_le_div_of_nonneg_left (by positivity) h1w hden_ge
  exact ⟨hpos, hnn, hinv.trans (hdiv.trans_eq (by ring))⟩

private lemma integrableOn_bose_log_kernel {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * (-Real.log (1 - w * Real.exp (-t))))
      (Set.Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * (-Real.log (1 - w * Real.exp (-t)))) (Set.Ioi (0 : ℝ)) := by
    refine (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (Set.mem_Ioi.mp ht).ne').mul ?_
    exact ContinuousOn.neg (ContinuousOn.log (by fun_prop) fun t ht ↦
      (neg_log_one_sub_bounds hw0 hw1 (Set.mem_Ioi.mp ht).le).1.ne')
  refine (integrableOn_rpow_half_mul_exp_neg.const_mul (w / (1 - w))).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := Set.mem_Ioi.mp ht
  obtain ⟨_, hnn, hle⟩ := neg_log_one_sub_bounds hw0 hw1 ht0.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) hnn)]
  exact (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht0.le _)).trans_eq (by ring)

private lemma integral_Ioi_rpow_half_mul_neg_log_one_sub {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (1 / 2 : ℝ) * (-Real.log (1 - w * Real.exp (-t)))) =
      (2 / 3 : ℝ) * ∫ t in Set.Ioi (0 : ℝ), t ^ (3 / 2 : ℝ) / (Real.exp t / w - 1) := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  let F : ℝ → ℝ := fun t ↦ (2 / 3 : ℝ) * t ^ (3 / 2 : ℝ) * (-Real.log (1 - w * Real.exp (-t)))
  let F' : ℝ → ℝ := fun t ↦
    t ^ (1 / 2 : ℝ) * (-Real.log (1 - w * Real.exp (-t))) -
      (2 / 3 : ℝ) * (t ^ (3 / 2 : ℝ) / (Real.exp t / w - 1))
  have hcont0 : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have hrpow : Continuous (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    have hlog : ContinuousAt (fun t : ℝ ↦ -Real.log (1 - w * Real.exp (-t))) 0 := by
      refine (Real.continuousAt_log ?_).neg.comp (by fun_prop)
      simpa using h1w.ne'
    exact ((continuous_const.mul hrpow).continuousAt.mul hlog).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have h1 : HasDerivAt (fun x : ℝ ↦ (2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) (t ^ (1 / 2 : ℝ)) t := by
      refine ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := (3 / 2 : ℝ))).const_mul
        (2 / 3 : ℝ)).congr_deriv ?_
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
      ring
    have hexp : HasDerivAt (fun x : ℝ ↦ 1 - w * Real.exp (-x)) (w * Real.exp (-t)) t := by
      have hne := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).const_mul w
      exact ((hasDerivAt_const t (1 : ℝ)).fun_sub hne).congr_deriv (by ring)
    have hpos : 0 < 1 - w * Real.exp (-t) := (neg_log_one_sub_bounds hw0 hw1 ht0.le).1
    have hden_pos : 0 < Real.exp t / w - 1 := by
      have hgt : 1 < Real.exp t / w :=
        (one_lt_div hw0).mpr (hw1.trans (Real.one_lt_exp_iff.mpr ht0))
      linarith
    have h2 : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - w * Real.exp (-x)))
        (-(Real.exp t / w - 1)⁻¹) t := by
      refine (hexp.log hpos.ne').neg.congr_deriv ?_
      rw [Real.exp_neg]
      have het : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      have hd1 : 1 - w * (Real.exp t)⁻¹ ≠ 0 := by simpa [Real.exp_neg] using hpos.ne'
      field_simp [hw0.ne', het, hd1, hden_pos.ne']
    exact (h1.mul h2).congr_deriv (by dsimp only [F']; ring)
  have hrhs_int : IntegrableOn (fun t : ℝ ↦ t ^ (3 / 2 : ℝ) / (Real.exp t / w - 1))
      (Set.Ioi (0 : ℝ)) := by
    simpa [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] using
      Real.integrableOn_boseEinsteinPolylogKernel (s := (5 / 2 : ℝ)) (by norm_num) ⟨hw0, hw1⟩
  have hF'int : IntegrableOn F' (Set.Ioi (0 : ℝ)) :=
    (integrableOn_bose_log_kernel hw0 hw1).sub (hrhs_int.const_mul (2 / 3 : ℝ))
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hdom : Tendsto
        (fun t : ℝ ↦ (2 / 3 : ℝ) * (w / (1 - w)) * (t ^ (3 / 2 : ℝ) * Real.exp (-t)))
        atTop (𝓝 0) := by
      simpa [neg_mul, one_mul, mul_zero] using
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2 : ℝ) 1 zero_lt_one).const_mul
          ((2 / 3 : ℝ) * (w / (1 - w))))
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ht _))
        (neg_log_one_sub_bounds hw0 hw1 ht).2.1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (mul_le_mul_of_nonneg_left (neg_log_one_sub_bounds hw0 hw1 ht).2.2
        (mul_nonneg (by norm_num) (Real.rpow_nonneg ht _))).trans_eq (by ring)
  have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hF'int hlim
  have hF0 : F 0 = 0 := by simp [F, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  rw [hF0, sub_zero] at hFTC
  have hsub := integral_sub (integrableOn_bose_log_kernel hw0 hw1) (hrhs_int.const_mul (2 / 3 : ℝ))
  change (∫ t in Set.Ioi (0 : ℝ), F' t) = _ at hFTC
  rw [hFTC] at hsub
  rw [← integral_const_mul]
  exact sub_eq_zero.mp hsub.symm

end ThermalWavelengthAndIntegrals

/-! ### 4. Fermi-Like Quon Continuum Equations and Thermal Wavelength Disproof -/

section FermiContinuum

/-- Algebraic bridge between the continuum Fermi-like integrand and `occNumSingle`. -/
theorem fermiIntegrand_eq_occNumSingle {q β z ε : ℝ} (hq : q < 0) (hz : 0 < z) :
    (1 / |q|) / ((z * |q|)⁻¹ * Real.exp (β * ε) + 1) = occNumSingle q β z 1 ε := by
  have hmul : |q| * ((z * |q|)⁻¹ * Real.exp (β * ε) + 1) = z⁻¹ * Real.exp (β * ε) - q := by
    rw [abs_of_neg hq]
    field_simp [hq.ne, hz.ne']
    ring
  rw [occNumSingle_def, Nat.cast_one, ← hmul, one_div, div_eq_mul_inv, div_eq_mul_inv,
    one_mul, ← mul_inv, mul_comm |q|]

/-- Continuum particle density for Fermi-like quons (`\eqref{1/vcontFERMI}`, `main.tex:796-797`):
`(1 / |q|) * (4 π / h³) * ∫₀^∞ p² ((z |q|)⁻¹ e^{β p² / (2m)} + 1)⁻¹ dp` equals
`(1 / |q|) * λ⁻³ * f_{3/2}(z |q|)` with `λ = thermalWavelength h m kB T`. -/
theorem fermiContinuumDensity_eq {h m kB T q z : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) (hq : q < 0) (hz : 0 < z) :
    (1 / |q|) * (4 * Real.pi / h ^ 3) *
        ∫ p in Set.Ioi (0 : ℝ),
          p ^ 2 / ((z * |q|)⁻¹ * Real.exp ((kB * T)⁻¹ * p ^ 2 / (2 * m)) + 1) =
      (1 / |q|) * (thermalWavelength h m kB T ^ 3)⁻¹ * fermiDiracFunc (3 / 2) (z * |q|) := by
  have hw : 0 < z * |q| := mul_pos hz (abs_pos.mpr hq.ne)
  have hcongr :
      (∫ p in Set.Ioi (0 : ℝ),
          p ^ 2 / ((z * |q|)⁻¹ * Real.exp ((kB * T)⁻¹ * p ^ 2 / (2 * m)) + 1)) =
        ∫ p in Set.Ioi (0 : ℝ),
          p ^ 2 * (Real.exp ((kB * T)⁻¹ * p ^ 2 / (2 * m)) / (z * |q|) + 1)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ by
      rw [div_eq_mul_inv, div_eq_inv_mul (Real.exp _)]
  rw [hcongr, mul_assoc, continuum_prefactor_integral_p_sq hh hm hkB hT
      (fun t ↦ (Real.exp t / (z * |q|) + 1)⁻¹),
    fermiDiracFunc_eq_integral (by norm_num) hw, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
    ← mul_assoc]
  rfl

/-- Continuum pressure equation for Fermi-like quons (`\eqref{PcontFERMI}`, `main.tex:784-787`):
`(1 / |q|) * (4 π / h³) * ∫₀^∞ p² ln(1 + z |q| e^{-β p² / (2m)}) dp` equals
`(1 / |q|) * λ⁻³ * f_{5/2}(z |q|)` with `λ = thermalWavelength h m kB T`. -/
theorem fermiContinuumPressure_eq {h m kB T q z : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) (hq : q < 0) (hz : 0 < z) :
    (1 / |q|) * (4 * Real.pi / h ^ 3) *
        ∫ p in Set.Ioi (0 : ℝ),
          p ^ 2 * Real.log (1 + z * |q| * Real.exp (-((kB * T)⁻¹) * p ^ 2 / (2 * m))) =
      (1 / |q|) * (thermalWavelength h m kB T ^ 3)⁻¹ * fermiDiracFunc (5 / 2) (z * |q|) := by
  have hw : 0 < z * |q| := mul_pos hz (abs_pos.mpr hq.ne)
  have hcongr :
      (∫ p in Set.Ioi (0 : ℝ),
          p ^ 2 * Real.log (1 + z * |q| * Real.exp (-((kB * T)⁻¹) * p ^ 2 / (2 * m)))) =
        ∫ p in Set.Ioi (0 : ℝ),
          p ^ 2 * Real.log (1 + z * |q| * Real.exp (-((kB * T)⁻¹ * p ^ 2 / (2 * m)))) :=
    setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ by
      rw [show -((kB * T)⁻¹) * p ^ 2 / (2 * m) = -((kB * T)⁻¹ * p ^ 2 / (2 * m)) by ring]
  rw [hcongr, mul_assoc, continuum_prefactor_integral_p_sq hh hm hkB hT
      (fun t ↦ Real.log (1 + z * |q| * Real.exp (-t))),
    integral_Ioi_rpow_half_mul_log_one_add hw, fermiDiracFunc_eq_integral (by norm_num) hw,
    show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]
  have hgam : (Real.Gamma (3 / 2 : ℝ))⁻¹ * (2 / 3 : ℝ) = (Real.Gamma (5 / 2 : ℝ))⁻¹ := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)).ne']
  rw [← mul_assoc (Real.Gamma (3 / 2 : ℝ))⁻¹, hgam]
  ring

private lemma ne_paper_wavelength_of_eq {h m kB T q lhs val : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) (hq : q < 0) (hval : 0 < val)
    (heq : lhs = (1 / |q|) * (thermalWavelength h m kB T ^ 3)⁻¹ * val) :
    lhs ≠ (1 / |q|) * (thermalWavelengthPaper h m kB T ^ 3)⁻¹ * val := by
  rw [heq, thermalWavelengthPaper_eq_two_pi_mul hh hm hkB hT]
  set R : ℝ := (1 / |q|) * ((2 * Real.pi * thermalWavelength h m kB T) ^ 3)⁻¹ * val
  have hq_abs : 0 < |q| := abs_pos.mpr hq.ne
  have hlam : 0 < thermalWavelength h m kB T := thermalWavelength_pos hh hm hkB hT
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hLHS : (1 / |q|) * (thermalWavelength h m kB T ^ 3)⁻¹ * val = (2 * Real.pi) ^ 3 * R := by
    dsimp only [R]; rw [mul_pow]; field_simp [hpi.ne', hlam.ne']
  have hgt : 1 < (2 * Real.pi) ^ 3 :=
    one_lt_pow₀ (by linarith [Real.pi_gt_three]) (by norm_num)
  rw [hLHS]
  exact (lt_mul_left hR_pos hgt).ne'

/-- Disproof of the literal `\eqref{PcontFERMI}` identity with the paper's thermal wavelength
`thermalWavelengthPaper h m kB T = √(2 π h² / (m k_B T))` (`main.tex:789`): the left-hand side
equals `(2 π)³` times the strictly positive right-hand side. -/
theorem eq_PcontFERMI_paper_wavelength_false {h m kB T q z : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) (hq : q < 0) (hz : 0 < z) :
    (1 / |q|) * (4 * Real.pi / h ^ 3) *
        ∫ p in Set.Ioi (0 : ℝ),
          p ^ 2 * Real.log (1 + z * |q| * Real.exp (-((kB * T)⁻¹) * p ^ 2 / (2 * m))) ≠
      (1 / |q|) * (thermalWavelengthPaper h m kB T ^ 3)⁻¹ *
        fermiDiracFunc (5 / 2) (z * |q|) :=
  ne_paper_wavelength_of_eq hh hm hkB hT hq
    (fermiDiracFunc_pos (by norm_num) (mul_pos hz (abs_pos.mpr hq.ne)))
    (fermiContinuumPressure_eq hh hm hkB hT hq hz)

/-- Universal negation of `\eqref{PcontFERMI}` with `thermalWavelengthPaper`, witnessed at
`(h, m, kB, T, q, z) = (1, 1, 1, 1, -1, 1 / 2)`. -/
theorem not_forall_PcontFERMI_paper_wavelength :
    ¬ ∀ h m kB T q z : ℝ, 0 < h → 0 < m → 0 < kB → 0 < T → q ∈ Set.Ico (-1) 0 → 0 < z →
      (1 / |q|) * (4 * Real.pi / h ^ 3) *
          ∫ p in Set.Ioi (0 : ℝ),
            p ^ 2 * Real.log (1 + z * |q| * Real.exp (-((kB * T)⁻¹) * p ^ 2 / (2 * m))) =
        (1 / |q|) * (thermalWavelengthPaper h m kB T ^ 3)⁻¹ *
          fermiDiracFunc (5 / 2) (z * |q|) := by
  intro hall
  exact eq_PcontFERMI_paper_wavelength_false zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)
    (hall 1 1 1 1 (-1) (1 / 2) zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      ⟨le_rfl, by norm_num⟩ (by norm_num))

/-- Disproof of the literal `\eqref{1/vcontFERMI}` identity with `thermalWavelengthPaper`: the
left-hand side equals `(2 π)³` times the strictly positive right-hand side. -/
theorem eq_1_vcontFERMI_paper_wavelength_false {h m kB T q z : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) (hq : q < 0) (hz : 0 < z) :
    (1 / |q|) * (4 * Real.pi / h ^ 3) *
        ∫ p in Set.Ioi (0 : ℝ),
          p ^ 2 / ((z * |q|)⁻¹ * Real.exp ((kB * T)⁻¹ * p ^ 2 / (2 * m)) + 1) ≠
      (1 / |q|) * (thermalWavelengthPaper h m kB T ^ 3)⁻¹ *
        fermiDiracFunc (3 / 2) (z * |q|) :=
  ne_paper_wavelength_of_eq hh hm hkB hT hq
    (fermiDiracFunc_pos (by norm_num) (mul_pos hz (abs_pos.mpr hq.ne)))
    (fermiContinuumDensity_eq hh hm hkB hT hq hz)

/-- Universal negation of `\eqref{1/vcontFERMI}` with `thermalWavelengthPaper`, witnessed at
`(h, m, kB, T, q, z) = (1, 1, 1, 1, -1, 1 / 2)`. -/
theorem not_forall_1_vcontFERMI_paper_wavelength :
    ¬ ∀ h m kB T q z : ℝ, 0 < h → 0 < m → 0 < kB → 0 < T → q ∈ Set.Ico (-1) 0 → 0 < z →
      (1 / |q|) * (4 * Real.pi / h ^ 3) *
          ∫ p in Set.Ioi (0 : ℝ),
            p ^ 2 / ((z * |q|)⁻¹ * Real.exp ((kB * T)⁻¹ * p ^ 2 / (2 * m)) + 1) =
        (1 / |q|) * (thermalWavelengthPaper h m kB T ^ 3)⁻¹ *
          fermiDiracFunc (3 / 2) (z * |q|) := by
  intro hall
  exact eq_1_vcontFERMI_paper_wavelength_false zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)
    (hall 1 1 1 1 (-1) (1 / 2) zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      ⟨le_rfl, by norm_num⟩ (by norm_num))

/-- Equation of state of a free gas of Fermi-like quons (`\eqref{eosFERMI}`, `main.tex:803`):
`P V / (k_B T) = N * (f_{5/2}(z |q|) / f_{3/2}(z |q|))`. -/
theorem fermi_eos {h m kB T q z P N V : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) (hq : q < 0) (hz : 0 < z)
    (hV : 0 < V)
    (hP : P / (kB * T) = (1 / |q|) * (4 * Real.pi / h ^ 3) *
      ∫ p in Set.Ioi (0 : ℝ),
        p ^ 2 * Real.log (1 + z * |q| * Real.exp (-((kB * T)⁻¹) * p ^ 2 / (2 * m))))
    (hN : N / V = (1 / |q|) * (4 * Real.pi / h ^ 3) *
      ∫ p in Set.Ioi (0 : ℝ),
        p ^ 2 / ((z * |q|)⁻¹ * Real.exp ((kB * T)⁻¹ * p ^ 2 / (2 * m)) + 1)) :
    P * V / (kB * T) =
      N * (fermiDiracFunc (5 / 2) (z * |q|) / fermiDiracFunc (3 / 2) (z * |q|)) := by
  rw [fermiContinuumPressure_eq hh hm hkB hT hq hz] at hP
  rw [fermiContinuumDensity_eq hh hm hkB hT hq hz] at hN
  have hfd3 : 0 < fermiDiracFunc (3 / 2) (z * |q|) :=
    fermiDiracFunc_pos (by norm_num) (mul_pos hz (abs_pos.mpr hq.ne))
  have hNV : N = V * ((1 / |q|) * (thermalWavelength h m kB T ^ 3)⁻¹ *
      fermiDiracFunc (3 / 2) (z * |q|)) := by
    rw [← hN]
    field_simp [hV.ne']
  rw [show P * V / (kB * T) = V * (P / (kB * T)) by ring, hP, hNV]
  calc V * ((1 / |q|) * (thermalWavelength h m kB T ^ 3)⁻¹ * fermiDiracFunc (5 / 2) (z * |q|))
      = V * ((1 / |q|) * (thermalWavelength h m kB T ^ 3)⁻¹ *
          (fermiDiracFunc (3 / 2) (z * |q|) *
            (fermiDiracFunc (5 / 2) (z * |q|) / fermiDiracFunc (3 / 2) (z * |q|)))) := by
        rw [mul_div_cancel₀ _ hfd3.ne']
    _ = _ := by ring

/-- Classical Boltzmann ideal-gas recovery (`main.tex:806`):
`f_{5/2}(z |q|) / f_{3/2}(z |q|) → 1` as `z → 0⁺`. -/
theorem tendsto_fermi_eos_ratio_nhdsGT_zero {q : ℝ} (hq : q ≠ 0) :
    Tendsto
      (fun z : ℝ ↦ fermiDiracFunc (5 / 2) (z * |q|) / fermiDiracFunc (3 / 2) (z * |q|))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hq_abs : 0 < |q| := abs_pos.mpr hq
  have hmul : Tendsto (fun z : ℝ ↦ z * |q|) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_mul_const |q|).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      exact mul_pos hz hq_abs
  have h5 := (tendsto_fermiDiracFunc_div_nhdsGT_zero (by norm_num : (0 : ℝ) < 5 / 2)).comp hmul
  have h3 := (tendsto_fermiDiracFunc_div_nhdsGT_zero (by norm_num : (0 : ℝ) < 3 / 2)).comp hmul
  have hdiv := h5.div h3 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  exact div_div_div_cancel_right₀ (mul_pos hz hq_abs).ne' _ _

end FermiContinuum

/-! ### 5. Bose-Like Quon Continuum Equations and Critical Density (`main.tex:809-841`) -/

section BoseContinuum

/-- Algebraic bridge between the continuum Bose-like integrand and `occNumSingle`. -/
theorem boseIntegrand_eq_occNumSingle {q β z ε : ℝ} (hq : 0 < q) (hz : 0 < z) :
    (1 / q) / ((z * q)⁻¹ * Real.exp (β * ε) - 1) = occNumSingle q β z 1 ε := by
  rw [occNumSingle_def, Nat.cast_one]
  field_simp [hq.ne', hz.ne']

/-- Algebraic bridge between the separated ground-state term `z q / (1 - z q)` and `occNumSingle`
at `ε = 0`. -/
theorem boseGroundTerm_eq_occNumSingle {q β z : ℝ} (hq : 0 < q) (hz : 0 < z) :
    (1 / q) * (z * q / (1 - z * q)) = occNumSingle q β z 1 0 := by
  rw [occNumSingle_def, Nat.cast_one, mul_zero, Real.exp_zero, mul_one]
  field_simp [hq.ne', hz.ne']

private lemma boseContinuumDensity_integral_eq {h m kB T q z : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T)
    (hq : 0 < q) (hz0 : 0 < z) (hz1 : z < q⁻¹) :
    (4 * Real.pi / h ^ 3) *
        (∫ p in Set.Ioi (0 : ℝ),
          p ^ 2 / ((z * q)⁻¹ * Real.exp ((kB * T)⁻¹ * p ^ 2 / (2 * m)) - 1)) =
      (thermalWavelength h m kB T ^ 3)⁻¹ * boseEinsteinFunc (3 / 2) (z * q) := by
  have hw1 : z * q < 1 := (mul_lt_mul_of_pos_right hz1 hq).trans_eq (inv_mul_cancel₀ hq.ne')
  have hw : z * q ∈ Set.Ioo (0 : ℝ) 1 := ⟨mul_pos hz0 hq, hw1⟩
  have hcongr :
      (∫ p in Set.Ioi (0 : ℝ),
          p ^ 2 / ((z * q)⁻¹ * Real.exp ((kB * T)⁻¹ * p ^ 2 / (2 * m)) - 1)) =
        ∫ p in Set.Ioi (0 : ℝ),
          p ^ 2 * (Real.exp ((kB * T)⁻¹ * p ^ 2 / (2 * m)) / (z * q) - 1)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ by
      rw [div_eq_mul_inv, div_eq_inv_mul (Real.exp _)]
  rw [hcongr, continuum_prefactor_integral_p_sq hh hm hkB hT
      (fun t ↦ (Real.exp t / (z * q) - 1)⁻¹),
    boseEinsteinFunc_eq_integral (by norm_num) hw, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  rfl

/-- Continuum particle density for Bose-like quons (`\eqref{1/vcontBOSE}`, `main.tex:819-822`) with
condensate weight `a ≥ 0` and volume `V`, using `thermalWavelength h m kB T`. -/
theorem boseContinuumDensity_eq {h m kB T q z a V : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T)
    (hq : 0 < q) (hz0 : 0 < z) (hz1 : z < q⁻¹) :
    (1 / q) * ((4 * Real.pi / h ^ 3) *
        (∫ p in Set.Ioi (0 : ℝ),
          p ^ 2 / ((z * q)⁻¹ * Real.exp ((kB * T)⁻¹ * p ^ 2 / (2 * m)) - 1)) +
        (a / V) * (z * q / (1 - z * q))) =
      (1 / q) * ((thermalWavelength h m kB T ^ 3)⁻¹ * boseEinsteinFunc (3 / 2) (z * q) +
        (a / V) * (z * q / (1 - z * q))) := by
  rw [boseContinuumDensity_integral_eq hh hm hkB hT hq hz0 hz1]

private lemma boseContinuumPressure_integral_eq {h m kB T q z : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T)
    (hq : 0 < q) (hz0 : 0 < z) (hz1 : z < q⁻¹) :
    -((4 * Real.pi / h ^ 3) *
        ∫ p in Set.Ioi (0 : ℝ),
          p ^ 2 * Real.log (1 - z * q * Real.exp (-((kB * T)⁻¹) * p ^ 2 / (2 * m)))) =
      (thermalWavelength h m kB T ^ 3)⁻¹ * boseEinsteinFunc (5 / 2) (z * q) := by
  have hw1 : z * q < 1 := (mul_lt_mul_of_pos_right hz1 hq).trans_eq (inv_mul_cancel₀ hq.ne')
  have hw0 : 0 < z * q := mul_pos hz0 hq
  have hw : z * q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw0, hw1⟩
  have hneg :
      -(∫ p in Set.Ioi (0 : ℝ),
          p ^ 2 * Real.log (1 - z * q * Real.exp (-((kB * T)⁻¹) * p ^ 2 / (2 * m)))) =
        ∫ p in Set.Ioi (0 : ℝ),
          p ^ 2 * (-Real.log (1 - z * q * Real.exp (-((kB * T)⁻¹ * p ^ 2 / (2 * m))))) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ ?_
    rw [show -((kB * T)⁻¹) * p ^ 2 / (2 * m) = -((kB * T)⁻¹ * p ^ 2 / (2 * m)) by ring]
    ring
  rw [← mul_neg, hneg, continuum_prefactor_integral_p_sq hh hm hkB hT
      (fun t ↦ -Real.log (1 - z * q * Real.exp (-t))),
    integral_Ioi_rpow_half_mul_neg_log_one_sub hw0 hw1,
    boseEinsteinFunc_eq_integral (by norm_num) hw, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]
  have hgam : (Real.Gamma (3 / 2 : ℝ))⁻¹ * (2 / 3 : ℝ) = (Real.Gamma (5 / 2 : ℝ))⁻¹ := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)).ne']
  rw [← mul_assoc (Real.Gamma (3 / 2 : ℝ))⁻¹, hgam]

/-- Continuum pressure equation for Bose-like quons (`\eqref{PcontBOSE}`, `main.tex:812-816`) with
condensate weight `a ≥ 0` and volume `V`, using `thermalWavelength h m kB T`. -/
theorem boseContinuumPressure_eq {h m kB T q z a V : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T)
    (hq : 0 < q) (hz0 : 0 < z) (hz1 : z < q⁻¹) :
    -(1 / q) * ((4 * Real.pi / h ^ 3) *
        (∫ p in Set.Ioi (0 : ℝ),
          p ^ 2 * Real.log (1 - z * q * Real.exp (-((kB * T)⁻¹) * p ^ 2 / (2 * m)))) +
        (a / V) * Real.log (1 - z * q)) =
      (1 / q) * ((thermalWavelength h m kB T ^ 3)⁻¹ * boseEinsteinFunc (5 / 2) (z * q) -
        (a / V) * Real.log (1 - z * q)) := by
  have hI := boseContinuumPressure_integral_eq hh hm hkB hT hq hz0 hz1
  calc -(1 / q) * ((4 * Real.pi / h ^ 3) *
          (∫ p in Set.Ioi (0 : ℝ),
            p ^ 2 * Real.log (1 - z * q * Real.exp (-((kB * T)⁻¹) * p ^ 2 / (2 * m)))) +
          (a / V) * Real.log (1 - z * q))
      = (1 / q) * (-((4 * Real.pi / h ^ 3) *
          ∫ p in Set.Ioi (0 : ℝ),
            p ^ 2 * Real.log (1 - z * q * Real.exp (-((kB * T)⁻¹) * p ^ 2 / (2 * m)))) -
          (a / V) * Real.log (1 - z * q)) := by ring
    _ = _ := by rw [hI]

/-- Equation of state of a free gas of Bose-like quons without condensate (`a = 0`,
`main.tex:829-833`): `P V / (k_B T) = N * (g_{5/2}(z q) / g_{3/2}(z q))`. -/
theorem bose_eos_zero_condensate {h m kB T q z a P N V : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T)
    (hq : 0 < q) (hz0 : 0 < z) (hz1 : z < q⁻¹) (hV : 0 < V) (ha : a = 0)
    (hP : P / (kB * T) = -(1 / q) * ((4 * Real.pi / h ^ 3) *
      (∫ p in Set.Ioi (0 : ℝ),
        p ^ 2 * Real.log (1 - z * q * Real.exp (-((kB * T)⁻¹) * p ^ 2 / (2 * m)))) +
      (a / V) * Real.log (1 - z * q)))
    (hN : N / V = (1 / q) * ((4 * Real.pi / h ^ 3) *
      (∫ p in Set.Ioi (0 : ℝ),
        p ^ 2 / ((z * q)⁻¹ * Real.exp ((kB * T)⁻¹ * p ^ 2 / (2 * m)) - 1)) +
      (a / V) * (z * q / (1 - z * q)))) :
    P * V / (kB * T) =
      N * (boseEinsteinFunc (5 / 2) (z * q) / boseEinsteinFunc (3 / 2) (z * q)) := by
  rw [boseContinuumPressure_eq hh hm hkB hT hq hz0 hz1, ha, zero_div, zero_mul, sub_zero] at hP
  rw [boseContinuumDensity_eq hh hm hkB hT hq hz0 hz1, ha, zero_div, zero_mul, add_zero] at hN
  have hw1 : z * q < 1 := (mul_lt_mul_of_pos_right hz1 hq).trans_eq (inv_mul_cancel₀ hq.ne')
  have hg3 : 0 < boseEinsteinFunc (3 / 2) (z * q) :=
    boseEinsteinFunc_pos (3 / 2) ⟨mul_pos hz0 hq, hw1⟩
  have hNV : N = V * ((1 / q) * ((thermalWavelength h m kB T ^ 3)⁻¹ *
      boseEinsteinFunc (3 / 2) (z * q))) := by
    rw [← hN]
    field_simp [hV.ne']
  rw [show P * V / (kB * T) = V * (P / (kB * T)) by ring, hP, hNV]
  calc V * ((1 / q) * ((thermalWavelength h m kB T ^ 3)⁻¹ * boseEinsteinFunc (5 / 2) (z * q)))
      = V * ((1 / q) * ((thermalWavelength h m kB T ^ 3)⁻¹ *
          (boseEinsteinFunc (3 / 2) (z * q) *
            (boseEinsteinFunc (5 / 2) (z * q) / boseEinsteinFunc (3 / 2) (z * q))))) := by
        rw [mul_div_cancel₀ _ hg3.ne']
    _ = _ := by ring

/-- Classical Boltzmann ideal-gas recovery for Bose-like quons (`main.tex:834`):
`g_{5/2}(z q) / g_{3/2}(z q) → 1` as `z → 0⁺`. -/
theorem tendsto_bose_eos_ratio_nhdsGT_zero {q : ℝ} (hq : 0 < q) :
    Tendsto
      (fun z : ℝ ↦ boseEinsteinFunc (5 / 2) (z * q) / boseEinsteinFunc (3 / 2) (z * q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hmul : Tendsto (fun z : ℝ ↦ z * q) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_mul_const q).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      exact mul_pos hz hq
  have h5 := (tendsto_boseEinsteinFunc_div_nhdsGT_zero (5 / 2)).comp hmul
  have h3 := (tendsto_boseEinsteinFunc_div_nhdsGT_zero (3 / 2)).comp hmul
  have hdiv := h5.div h3 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  exact div_div_div_cancel_right₀ (mul_pos hz hq).ne' _ _

/-- Critical density `ρ_c(q) = (q λ³)⁻¹ Re ζ(3/2)` for Bose--Einstein condensation of Bose-like
quons (`\eqref{denscrit}`, `main.tex:839`). -/
def criticalDensity (h m kB T q : ℝ) : ℝ :=
  (q * thermalWavelength h m kB T ^ 3)⁻¹ * (riemannZeta ((3 / 2 : ℝ) : ℂ)).re

/-- Definitional unfolding of `criticalDensity`. -/
theorem criticalDensity_def (h m kB T q : ℝ) :
    criticalDensity h m kB T q =
      (q * thermalWavelength h m kB T ^ 3)⁻¹ * (riemannZeta ((3 / 2 : ℝ) : ℂ)).re := by
  rfl

/-- Relation `ρ_c(q) = (q λ³)⁻¹ g_{3/2}(1)` (`\eqref{denscrit}`, `main.tex:839`). -/
theorem criticalDensity_eq_bose_one (h m kB T q : ℝ) :
    criticalDensity h m kB T q =
      (q * thermalWavelength h m kB T ^ 3)⁻¹ * boseEinsteinFunc (3 / 2) 1 := by
  rw [criticalDensity_def, boseEinsteinFunc_one_eq_zeta (by norm_num : (1 : ℝ) < 3 / 2)]

/-- Strict positivity of `criticalDensity h m kB T q` for `0 < h, m, kB, T, q`. -/
theorem criticalDensity_pos {h m kB T q : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) (hq : 0 < q) :
    0 < criticalDensity h m kB T q := by
  have hlam : 0 < thermalWavelength h m kB T := thermalWavelength_pos hh hm hkB hT
  have hzeta : 0 < (riemannZeta ((3 / 2 : ℝ) : ℂ)).re := by
    rw [← Real.polylog_one_right_eq_re_riemannZeta (by norm_num : (1 : ℝ) < 3 / 2),
      ← Real.polylog_zero (3 / 2)]
    exact Real.strictMonoOn_polylog_Icc (by norm_num : (1 : ℝ) < 3 / 2)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  rw [criticalDensity_def]
  positivity

/-- Critical density limit (`\eqref{denscrit}`, `main.tex:839`): as `z → (1 / q)⁻`,
`(q * λ³)⁻¹ * g_{3/2}(z * q) → criticalDensity h m kB T q`. -/
theorem tendsto_boseContinuumDensity_critical (h m kB T : ℝ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun z : ℝ ↦ (q * thermalWavelength h m kB T ^ 3)⁻¹ * boseEinsteinFunc (3 / 2) (z * q))
      (nhdsWithin q⁻¹ (Set.Iio q⁻¹)) (nhds (criticalDensity h m kB T q)) := by
  have hmul : Tendsto (fun z : ℝ ↦ z * q) (nhdsWithin q⁻¹ (Set.Iio q⁻¹))
      (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun z : ℝ ↦ z * q) := continuous_id.mul continuous_const
      simpa [inv_mul_cancel₀ hq.ne'] using (hc.tendsto q⁻¹).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z < q⁻¹)
      exact (mul_lt_mul_of_pos_right hz hq).trans_eq (inv_mul_cancel₀ hq.ne')
  have hg := (tendsto_boseEinsteinFunc_nhdsLT_one (by norm_num : (1 : ℝ) < 3 / 2)).comp hmul
  rw [criticalDensity_def]
  exact hg.const_mul (q * thermalWavelength h m kB T ^ 3)⁻¹

/-- Integral-form critical density limit (`\eqref{denscrit}` combined with `\eqref{1/vcontBOSE}`
at `a = 0`): as `z → (1 / q)⁻`, the continuum density integral approaches
`criticalDensity h m kB T q`. -/
theorem tendsto_boseContinuumDensity_integral_critical {h m kB T q : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hkB : 0 < kB) (hT : 0 < T) (hq : 0 < q) :
    Tendsto
      (fun z : ℝ ↦
        (1 / q) * ((4 * Real.pi / h ^ 3) *
          ∫ p in Set.Ioi (0 : ℝ),
            p ^ 2 / ((z * q)⁻¹ * Real.exp ((kB * T)⁻¹ * p ^ 2 / (2 * m)) - 1)))
      (nhdsWithin q⁻¹ (Set.Iio q⁻¹)) (nhds (criticalDensity h m kB T q)) := by
  refine (tendsto_boseContinuumDensity_critical h m kB T hq).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (inv_pos.mpr hq)] with z hz
  rw [boseContinuumDensity_integral_eq hh hm hkB hT hq hz.1 hz.2, one_div, mul_inv,
    ← mul_assoc, mul_comm q⁻¹]

/-- Scaling relation `ρ_c(q) = q⁻¹ * ρ_c(1)` (`\eqref{denscrit}`, `main.tex:839`). -/
theorem criticalDensity_eq_inv_q_mul_bose (h m kB T q : ℝ) :
    criticalDensity h m kB T q = q⁻¹ * criticalDensity h m kB T 1 := by
  rw [criticalDensity_def, criticalDensity_def, one_mul, mul_inv]
  ring

end BoseContinuum

end Papers.arxiv_2209_05884

end

