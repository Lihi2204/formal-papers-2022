module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Governing Equations and Thermally Perfect Gas Thermodynamics

Formalizes Section 2 (, excluding Section 2.1 chemical reaction
rates) of Eric J. Ching, Ryan F. Johnson, and Andrew D. Kercher, *"Positivity-preserving and
entropy-bounded discontinuous Galerkin method for the chemically reacting, compressible Euler
equations. Part I: The one-dimensional case"* (`arXiv:2211.16254`, *J. Comput. Phys.* 505 (2024)
112881) under standard Lean axioms.

## Main declarations

* `ThermallyPerfectMixture`: multicomponent thermally perfect gas mixture parameters with NASA
  polynomial specific heats $c_{p,i}(T) = \sum_{k=0}^{n_p} a_{ik} T^k$, positive molecular weights
  $W_i > 0$, positive universal gas constant $R^0 > 0$, and positive isochoric heat capacities
  $c_{v,i}(T) > 0$.
* `speciesGasConst`, `speciesCp`, `speciesCv`, `internalEnergyCoeff`, `speciesEnthalpy`,
  `speciesInternalEnergy`, `speciesStandardEntropy`: species thermodynamic functions, with
  integral representations (`speciesEnthalpy_eq_integral`, `speciesStandardEntropy_eq_integral`).
* `stateMomentum`, `stateTotalEnergy`, `stateConc`, `partialDensity`, `density`, `massFraction`,
  `moleFraction`, `velocity`, `kineticEnergyDensity`, `internalEnergyDensity`,
  `shiftedInternalEnergyDensity`: conservative state vector
  $y = (\rho v_1, \dots, \rho v_d, \rho e_t, C_1, \dots, C_{n_s})^T \in \mathbb{R}^{d + n_s + 1}$.
* `temperature`, `temperature_pos_of_admissible`, `sensibleEnergyAtTemp_temperature`, `pressure`,
  `speciesEntropy`, `speciesEntropy_eq_cv_integral`, `specificEntropy`, `volumetricEntropy`,
  `mathEntropy`, `convectiveFlux`, `entropyFlux`, `state_sum_eq`, `state_dotProduct_eq`:
  equation of state $P = R^0 T \sum_i C_i$, temperature inversion, and entropy/entropy-flux pair
  $(U, \mathcal{F}^s) = (-\rho s, -\rho s v)$.

## Source correspondence

* `manuscript_pt1.tex`:
  - Eq.: `stateMomentum`, `stateTotalEnergy`,
    `stateConc`, `mkState`.
  - Eq.: `convectiveFlux`.
  - Eq.: `speciesCp`.
  - Eq.: `pressure`.
  - Eq.: `internalEnergyCoeff`, `speciesInternalEnergy`,
    `speciesInternalEnergy_eq_poly`.
  - Section 2 species entropy (line 520): `speciesEntropy_eq_cv_integral`.

## Formalization Notes

None (Section 2 minor notation note: line 577 prints $s_i'$ for $s_i^o$ defined on line 512).
-/

@[expose] public section

open Filter Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2211_16254

/-! ### 1. Thermally Perfect Gas Mixture Parameters and Species Thermodynamics -/

section MixtureModel

/-- Parameters of a multicomponent thermally perfect gas mixture with $n_s$ species and degree-$n_p$
NASA specific-heat polynomials $c_{p,i}(T) = \sum_{k=0}^{n_p} a_{ik} T^k$. -/
structure ThermallyPerfectMixture (n_s : ℕ) where
  /-- Universal gas constant $R^0 > 0$. -/
  R0 : ℝ
  /-- Reference temperature $T_{\mathrm{ref}} > 0$. -/
  Tref : ℝ
  /-- Reference pressure $P_{\mathrm{ref}} > 0$. -/
  Pref : ℝ
  /-- Species molecular weights $W_i > 0$. -/
  W : Fin n_s → ℝ
  /-- Reference formation enthalpies $h_{\mathrm{ref},i}$. -/
  href : Fin n_s → ℝ
  /-- Reference standard-state entropies $s_{\mathrm{ref},i}^o$. -/
  sref : Fin n_s → ℝ
  /-- Degree $n_p$ of specific-heat polynomials. -/
  np : ℕ
  /-- NASA polynomial coefficients $a_{ik}$ for $c_{p,i}(T) = \sum_{k=0}^{n_p} a_{ik} T^k$. -/
  cpCoeff : Fin n_s → Fin (np + 1) → ℝ
  /-- Positivity of the universal gas constant. -/
  hR0 : 0 < R0
  /-- Positivity of the reference temperature. -/
  hTref : 0 < Tref
  /-- Positivity of the reference pressure. -/
  hPref : 0 < Pref
  /-- Positivity of all species molecular weights. -/
  hW : ∀ i : Fin n_s, 0 < W i
  /-- Uniform lower positivity bound on each species' isochoric heat capacity for $T \ge 0$. -/
  hCv : ∀ i : Fin n_s, ∃ c > 0, ∀ T : ℝ, 0 ≤ T →
    c ≤ (∑ k : Fin (np + 1), cpCoeff i k * T ^ (k : ℕ)) - R0 / W i

variable {n_s : ℕ} (mix : ThermallyPerfectMixture n_s)

/-- Reference concentration $C_{\mathrm{ref}} = P_{\mathrm{ref}} / (R^0 T_{\mathrm{ref}})$. -/
noncomputable def refConc : ℝ := mix.Pref / (mix.R0 * mix.Tref)

theorem refConc_def : refConc mix = mix.Pref / (mix.R0 * mix.Tref) := rfl

theorem refConc_pos : 0 < refConc mix :=
  div_pos mix.hPref (mul_pos mix.hR0 mix.hTref)

/-- Species gas constant $R_i = R^0 / W_i$. -/
noncomputable def speciesGasConst (i : Fin n_s) : ℝ := mix.R0 / mix.W i

theorem speciesGasConst_def (i : Fin n_s) : speciesGasConst mix i = mix.R0 / mix.W i := rfl

theorem speciesGasConst_pos (i : Fin n_s) : 0 < speciesGasConst mix i :=
  div_pos mix.hR0 (mix.hW i)

@[simp]
theorem weight_mul_speciesGasConst (i : Fin n_s) :
    mix.W i * speciesGasConst mix i = mix.R0 :=
  mul_div_cancel₀ mix.R0 (mix.hW i).ne'

/-- Mass-specific heat at constant pressure $c_{p,i}(T) = \sum_{k=0}^{n_p} a_{ik} T^k$
(Equation `eq:specific_heat_polynomial`). -/
def speciesCp (i : Fin n_s) (T : ℝ) : ℝ :=
  ∑ k : Fin (mix.np + 1), mix.cpCoeff i k * T ^ (k : ℕ)

theorem speciesCp_def (i : Fin n_s) (T : ℝ) :
    speciesCp mix i T = ∑ k : Fin (mix.np + 1), mix.cpCoeff i k * T ^ (k : ℕ) := rfl

/-- Mass-specific heat at constant volume $c_{v,i}(T) = c_{p,i}(T) - R_i$. -/
noncomputable def speciesCv (i : Fin n_s) (T : ℝ) : ℝ :=
  speciesCp mix i T - speciesGasConst mix i

theorem speciesCv_def (i : Fin n_s) (T : ℝ) :
    speciesCv mix i T = speciesCp mix i T - speciesGasConst mix i := rfl

theorem speciesCv_pos (i : Fin n_s) {T : ℝ} (hT : 0 ≤ T) : 0 < speciesCv mix i T := by
  obtain ⟨c, hc0, hc⟩ := mix.hCv i
  exact hc0.trans_le (hc T hT)

/-- Internal energy polynomial coefficients $b_{ik}$ for $k = 0, \dots, n_p + 1$
(Equation `eq:internal-energy-polynomial`). -/
noncomputable def internalEnergyCoeff (i : Fin n_s) (k : ℕ) : ℝ :=
  if k = 0 then
    mix.href i - ∑ j : Fin (mix.np + 1),
      mix.cpCoeff i j / ((j : ℕ) + 1 : ℝ) * mix.Tref ^ ((j : ℕ) + 1)
  else if h : k ≤ mix.np + 1 then
    if k = 1 then
      mix.cpCoeff i ⟨0, Nat.succ_pos _⟩ - speciesGasConst mix i
    else
      mix.cpCoeff i ⟨k - 1, by omega⟩ / (k : ℝ)
  else 0

theorem internalEnergyCoeff_zero (i : Fin n_s) :
    internalEnergyCoeff mix i 0 =
      mix.href i - ∑ j : Fin (mix.np + 1),
        mix.cpCoeff i j / ((j : ℕ) + 1 : ℝ) * mix.Tref ^ ((j : ℕ) + 1) := by
  simp [internalEnergyCoeff]

theorem internalEnergyCoeff_one (i : Fin n_s) :
    internalEnergyCoeff mix i 1 =
      mix.cpCoeff i ⟨0, Nat.succ_pos _⟩ - speciesGasConst mix i := by
  simp [internalEnergyCoeff]

theorem internalEnergyCoeff_of_two_le {i : Fin n_s} {k : ℕ} (hk2 : 2 ≤ k)
    (hkle : k ≤ mix.np + 1) :
    internalEnergyCoeff mix i k = mix.cpCoeff i ⟨k - 1, by omega⟩ / (k : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  simp [internalEnergyCoeff, hk0, hkle, hk1]

/-- Mass-specific enthalpy $h_i(T) = h_{\mathrm{ref},i} + \sum_{k=0}^{n_p} \frac{a_{ik}}{k+1}
(T^{k+1} - T_{\mathrm{ref}}^{k+1})$. -/
noncomputable def speciesEnthalpy (i : Fin n_s) (T : ℝ) : ℝ :=
  internalEnergyCoeff mix i 0 +
    ∑ k : Fin (mix.np + 1), mix.cpCoeff i k / ((k : ℕ) + 1 : ℝ) * T ^ ((k : ℕ) + 1)

theorem speciesEnthalpy_def (i : Fin n_s) (T : ℝ) :
    speciesEnthalpy mix i T = internalEnergyCoeff mix i 0 +
      ∑ k : Fin (mix.np + 1), mix.cpCoeff i k / ((k : ℕ) + 1 : ℝ) * T ^ ((k : ℕ) + 1) := rfl

@[simp]
theorem speciesEnthalpy_Tref (i : Fin n_s) :
    speciesEnthalpy mix i mix.Tref = mix.href i := by
  rw [speciesEnthalpy_def, internalEnergyCoeff_zero]
  ring

/-- Mass-specific internal energy $u_i(T) = h_i(T) - R_i T$
(Equation `eq:internal-energy-polynomial`). -/
noncomputable def speciesInternalEnergy (i : Fin n_s) (T : ℝ) : ℝ :=
  speciesEnthalpy mix i T - speciesGasConst mix i * T

theorem speciesInternalEnergy_def (i : Fin n_s) (T : ℝ) :
    speciesInternalEnergy mix i T = speciesEnthalpy mix i T - speciesGasConst mix i * T := rfl

/-- Polynomial expansion $u_i(T) = \sum_{k=0}^{n_p+1} b_{ik} T^k$
(Equation `eq:internal-energy-polynomial`). -/
theorem speciesInternalEnergy_eq_poly (i : Fin n_s) (T : ℝ) :
    speciesInternalEnergy mix i T =
      ∑ k ∈ Finset.range (mix.np + 2), internalEnergyCoeff mix i k * T ^ k := by
  rw [speciesInternalEnergy_def, speciesEnthalpy_def, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, internalEnergyCoeff_zero]
  rw [Finset.sum_range_succ']
  have hfin :
      (∑ k : Fin (mix.np + 1), mix.cpCoeff i k / ((k : ℕ) + 1 : ℝ) * T ^ ((k : ℕ) + 1)) =
      mix.cpCoeff i ⟨0, Nat.succ_pos _⟩ / 1 * T ^ 1 +
        ∑ x ∈ Finset.range mix.np,
          (if hx : x < mix.np then
            mix.cpCoeff i ⟨x + 1, Nat.succ_lt_succ hx⟩ / ((x + 1 : ℕ) + 1 : ℝ) * T ^ (x + 2)
          else 0) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, Fin.val_succ]
    congr 1
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hlt : x < mix.np := Finset.mem_range.mp hx
    simp only [hlt, ↓reduceDIte, Nat.cast_add, add_assoc]
    rfl
  rw [hfin, internalEnergyCoeff_one]
  have htail :
      (∑ x ∈ Finset.range mix.np, internalEnergyCoeff mix i (x + 2) * T ^ (x + 2)) =
      ∑ x ∈ Finset.range mix.np,
        (if hx : x < mix.np then
          mix.cpCoeff i ⟨x + 1, Nat.succ_lt_succ hx⟩ / ((x + 1 : ℕ) + 1 : ℝ) * T ^ (x + 2)
        else 0) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hlt : x < mix.np := Finset.mem_range.mp hx
    have hlt1 : x + 1 < mix.np + 1 := Nat.succ_lt_succ hlt
    have hle : x + 2 ≤ mix.np + 1 := Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1
    rw [internalEnergyCoeff_of_two_le mix (Nat.le_add_left 2 x) hle]
    simp only [hlt, ↓reduceDIte]
    have hidx : (⟨x + 2 - 1, hlt1⟩ : Fin (mix.np + 1)) = ⟨x + 1, hlt1⟩ := rfl
    rw [hidx]
    push_cast
    ring
  rw [htail]
  ring

/-- Derivative of $h_i(T)$ equals $c_{p,i}(T)$. -/
theorem hasDerivAt_speciesEnthalpy (i : Fin n_s) (T : ℝ) :
    HasDerivAt (speciesEnthalpy mix i) (speciesCp mix i T) T := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ internalEnergyCoeff mix i 0) 0 T := hasDerivAt_const T _
  have hsum : HasDerivAt
      (fun t ↦ ∑ k : Fin (mix.np + 1), mix.cpCoeff i k / ((k : ℕ) + 1 : ℝ) * t ^ ((k : ℕ) + 1))
      (∑ k : Fin (mix.np + 1), mix.cpCoeff i k * T ^ (k : ℕ)) T := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ ((k : ℕ) + 1))
        ((((k : ℕ) + 1 : ℕ) : ℝ) * T ^ (k : ℕ)) T := by
      simpa using hasDerivAt_pow ((k : ℕ) + 1) T
    convert hp.const_mul (mix.cpCoeff i k / ((k : ℕ) + 1 : ℝ)) using 1
    have hne : ((k : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  convert h0.add hsum using 1
  · ext t; simp [speciesEnthalpy_def]
  · rw [speciesCp_def, zero_add]

/-- Derivative of $u_i(T)$ equals $c_{v,i}(T)$. -/
theorem hasDerivAt_speciesInternalEnergy (i : Fin n_s) (T : ℝ) :
    HasDerivAt (speciesInternalEnergy mix i) (speciesCv mix i T) T := by
  have h1 := hasDerivAt_speciesEnthalpy mix i T
  have h2 : HasDerivAt (fun t : ℝ ↦ speciesGasConst mix i * t) (speciesGasConst mix i * 1) T :=
    (hasDerivAt_id T).const_mul (speciesGasConst mix i)
  convert h1.sub h2 using 1
  · ext t; simp [speciesInternalEnergy_def]
  · rw [speciesCv_def, mul_one]

/-- Integral representation $h_i(T) = h_{\mathrm{ref},i} +
\int_{T_{\mathrm{ref}}}^T c_{p,i}(\tau)\,d\tau$. -/
theorem speciesEnthalpy_eq_integral (i : Fin n_s) (T : ℝ) :
    speciesEnthalpy mix i T = mix.href i + ∫ τ in mix.Tref..T, speciesCp mix i τ := by
  have hcont : Continuous (speciesCp mix i) := by
    unfold speciesCp
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := mix.Tref) (b := T)
    (fun t _ ↦ hasDerivAt_speciesEnthalpy mix i t) (hcont.intervalIntegrable mix.Tref T)
  rw [hftc, speciesEnthalpy_Tref]
  ring

/-- Standard-state atmospheric-pressure species entropy
$s_i^o(T) = s_{\mathrm{ref},i}^o + a_{i0} \log(T / T_{\mathrm{ref}}) +
\sum_{k=1}^{n_p} \frac{a_{ik}}{k} (T^k - T_{\mathrm{ref}}^k)$. -/
noncomputable def speciesStandardEntropy (i : Fin n_s) (T : ℝ) : ℝ :=
  mix.sref i +
    mix.cpCoeff i ⟨0, Nat.succ_pos _⟩ * Real.log (T / mix.Tref) +
    ∑ k ∈ Finset.Ico 1 (mix.np + 1),
      if h : k < mix.np + 1 then
        mix.cpCoeff i ⟨k, h⟩ / (k : ℝ) * (T ^ k - mix.Tref ^ k)
      else 0

theorem speciesStandardEntropy_def (i : Fin n_s) (T : ℝ) :
    speciesStandardEntropy mix i T =
      mix.sref i +
        mix.cpCoeff i ⟨0, Nat.succ_pos _⟩ * Real.log (T / mix.Tref) +
        ∑ k ∈ Finset.Ico 1 (mix.np + 1),
          if h : k < mix.np + 1 then
            mix.cpCoeff i ⟨k, h⟩ / (k : ℝ) * (T ^ k - mix.Tref ^ k)
          else 0 := rfl

@[simp]
theorem speciesStandardEntropy_Tref (i : Fin n_s) :
    speciesStandardEntropy mix i mix.Tref = mix.sref i := by
  rw [speciesStandardEntropy_def, div_self mix.hTref.ne', Real.log_one, mul_zero, add_zero]
  suffices h0 : (∑ k ∈ Finset.Ico 1 (mix.np + 1),
      if h : k < mix.np + 1 then
        mix.cpCoeff i ⟨k, h⟩ / (k : ℝ) * (mix.Tref ^ k - mix.Tref ^ k)
      else 0) = 0 by linarith
  exact Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> ring

/-- Derivative of $s_i^o(T)$ equals $c_{p,i}(T) / T$ for $T > 0$. -/
theorem hasDerivAt_speciesStandardEntropy (i : Fin n_s) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (speciesStandardEntropy mix i) (speciesCp mix i T / T) T := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ mix.sref i) 0 T := hasDerivAt_const T _
  have hlog : HasDerivAt (fun t : ℝ ↦ mix.cpCoeff i ⟨0, Nat.succ_pos _⟩ * Real.log (t / mix.Tref))
      (mix.cpCoeff i ⟨0, Nat.succ_pos _⟩ * (T⁻¹)) T := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / mix.Tref) (1 / mix.Tref) T :=
      (hasDerivAt_id T).div_const mix.Tref
    have hcomp := (Real.hasDerivAt_log (div_pos hT mix.hTref).ne').comp T hdiv
    convert hcomp.const_mul (mix.cpCoeff i ⟨0, Nat.succ_pos _⟩) using 1
    · rfl
    · field_simp [hT.ne', mix.hTref.ne']
  have htail : HasDerivAt
      (fun t : ℝ ↦ ∑ k ∈ Finset.Ico 1 (mix.np + 1),
        if h : k < mix.np + 1 then
          mix.cpCoeff i ⟨k, h⟩ / (k : ℝ) * (t ^ k - mix.Tref ^ k)
        else 0)
      (∑ k ∈ Finset.Ico 1 (mix.np + 1),
        if h : k < mix.np + 1 then mix.cpCoeff i ⟨k, h⟩ * T ^ (k - 1) else 0) T := by
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    simp only [Finset.mem_Ico] at hk
    have hlt : k < mix.np + 1 := hk.2
    simp only [hlt, ↓reduceDIte]
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ k - mix.Tref ^ k) ((k : ℝ) * T ^ (k - 1)) T :=
      (hasDerivAt_pow k T).sub_const _
    convert hp.const_mul (mix.cpCoeff i ⟨k, hlt⟩ / (k : ℝ)) using 1
    have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hkne]
  have htot := (h0.add hlog).add htail
  convert htot using 1
  · ext t; simp [speciesStandardEntropy_def]
  · rw [speciesCp_def, Fin.sum_univ_succ, add_div, zero_add, Finset.sum_div]
    simp only [Fin.val_zero, pow_zero, mul_one]
    congr 1
    have hrange : Finset.Ico 1 (mix.np + 1) = (Finset.range mix.np).image (· + 1) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hrange, Finset.sum_image (fun a _ b _ h ↦ by omega), Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m < mix.np := Finset.mem_range.mp hm
    have hlt : m + 1 < mix.np + 1 := by omega
    simp only [hmn, hlt, ↓reduceDIte, Nat.add_sub_cancel, Fin.val_succ]
    rw [pow_succ, mul_div_assoc, mul_div_cancel_right₀ _ hT.ne']
    rfl

/-- Integral representation $s_i^o(T) = s_{\mathrm{ref},i}^o +
\int_{T_{\mathrm{ref}}}^T \frac{c_{p,i}(\tau)}{\tau}\,d\tau$ for $T > 0$. -/
theorem speciesStandardEntropy_eq_integral (i : Fin n_s) {T : ℝ} (hT : 0 < T) :
    speciesStandardEntropy mix i T =
      mix.sref i + ∫ τ in mix.Tref..T, speciesCp mix i τ / τ := by
  have hcont : ContinuousOn (fun τ : ℝ ↦ speciesCp mix i τ / τ) (Set.uIcc mix.Tref T) := by
    refine ContinuousOn.div ?_ continuousOn_id fun τ hτ ↦ ?_
    · unfold speciesCp; fun_prop
    · rw [Set.mem_uIcc] at hτ
      rcases hτ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (mix.hTref.trans_le h1).ne'
      · exact (hT.trans_le h1).ne'
  have hdiff : ∀ τ ∈ Set.uIcc mix.Tref T,
      HasDerivAt (speciesStandardEntropy mix i) (speciesCp mix i τ / τ) τ := by
    intro τ hτ
    rw [Set.mem_uIcc] at hτ
    have hτpos : 0 < τ := by
      rcases hτ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact mix.hTref.trans_le h1
      · exact hT.trans_le h1
    exact hasDerivAt_speciesStandardEntropy mix i hτpos
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hcont.intervalIntegrable
  rw [hftc, speciesStandardEntropy_Tref]
  ring

end MixtureModel

/-! ### 2. Conservative State Vector, Temperature Inversion, EOS, and Entropy -/

section StateAndThermodynamics

variable {d n_s : ℕ} (mix : ThermallyPerfectMixture n_s)

/-- Conservative state vector $y \in \mathbb{R}^{d + n_s + 1}$
(Equation `eq:reacting-navier-stokes-state`). -/
abbrev State (d n_s : ℕ) := Fin (d + n_s + 1) → ℝ

/-- Momentum component $(\rho v)_k$ ($k \in \mathrm{Fin}\,d$) of a conservative state $y$. -/
def stateMomentum (y : State d n_s) (k : Fin d) : ℝ :=
  y ⟨(k : ℕ), by omega⟩

theorem stateMomentum_apply (y : State d n_s) (k : Fin d) :
    stateMomentum y k = y ⟨(k : ℕ), by omega⟩ := rfl

/-- Volumetric total energy component $\rho e_t$ of a conservative state $y$. -/
def stateTotalEnergy (y : State d n_s) : ℝ :=
  y ⟨d, by omega⟩

theorem stateTotalEnergy_apply (y : State d n_s) :
    stateTotalEnergy y = y ⟨d, by omega⟩ := rfl

/-- Species molar concentration component $C_i$ ($i \in \mathrm{Fin}\,n_s$) of $y$. -/
def stateConc (y : State d n_s) (i : Fin n_s) : ℝ :=
  y ⟨d + 1 + (i : ℕ), by omega⟩

theorem stateConc_apply (y : State d n_s) (i : Fin n_s) :
    stateConc y i = y ⟨d + 1 + (i : ℕ), by omega⟩ := rfl

/-- Constructs a conservative state $y = (\rho v, \rho e_t, C)^T$ from momentum, total energy,
and species concentrations. -/
def mkState (mom : Fin d → ℝ) (etot : ℝ) (conc : Fin n_s → ℝ) : State d n_s :=
  fun idx ↦
    if h1 : (idx : ℕ) < d then mom ⟨(idx : ℕ), h1⟩
    else if h2 : (idx : ℕ) = d then etot
    else conc ⟨(idx : ℕ) - (d + 1), by have hlt : (idx : ℕ) < d + n_s + 1 := idx.isLt; omega⟩

@[simp]
theorem stateMomentum_mkState (mom : Fin d → ℝ) (etot : ℝ) (conc : Fin n_s → ℝ) (k : Fin d) :
    stateMomentum (mkState mom etot conc) k = mom k := by
  simp [stateMomentum, mkState]

@[simp]
theorem stateTotalEnergy_mkState (mom : Fin d → ℝ) (etot : ℝ) (conc : Fin n_s → ℝ) :
    stateTotalEnergy (mkState mom etot conc) = etot := by
  simp [stateTotalEnergy, mkState]

@[simp]
theorem stateConc_mkState (mom : Fin d → ℝ) (etot : ℝ) (conc : Fin n_s → ℝ) (i : Fin n_s) :
    stateConc (mkState mom etot conc) i = conc i := by
  have h1 : ¬ (d + 1 + (i : ℕ) < d) := by omega
  have h2 : d + 1 + (i : ℕ) ≠ d := by omega
  simp [stateConc, mkState, h1, h2]

/-- Extensionality for conservative states in terms of momentum, total energy, and species
concentrations. -/
theorem state_ext {y₁ y₂ : State d n_s}
    (hm : ∀ k, stateMomentum y₁ k = stateMomentum y₂ k)
    (he : stateTotalEnergy y₁ = stateTotalEnergy y₂)
    (hc : ∀ i, stateConc y₁ i = stateConc y₂ i) : y₁ = y₂ := by
  ext idx
  have := idx.2
  by_cases h1 : (idx : ℕ) < d
  · exact hm ⟨(idx : ℕ), h1⟩
  · by_cases h2 : (idx : ℕ) = d
    · have hidx : idx = ⟨d, by omega⟩ := Fin.ext h2
      rw [hidx]; exact he
    · have hidx : idx = ⟨d + 1 + ((idx : ℕ) - (d + 1)), by omega⟩ := by
        ext; dsimp; omega
      rw [hidx]; exact hc ⟨(idx : ℕ) - (d + 1), by omega⟩

/-- Partial density $\rho_i = W_i C_i$ of species $i$. -/
def partialDensity (y : State d n_s) (i : Fin n_s) : ℝ :=
  mix.W i * stateConc y i

theorem partialDensity_apply (y : State d n_s) (i : Fin n_s) :
    partialDensity mix y i = mix.W i * stateConc y i := rfl

/-- Mixture mass density $\rho = \sum_{i=1}^{n_s} \rho_i = \sum_{i=1}^{n_s} W_i C_i$. -/
def density (y : State d n_s) : ℝ :=
  ∑ i : Fin n_s, partialDensity mix y i

theorem density_apply (y : State d n_s) :
    density mix y = ∑ i : Fin n_s, mix.W i * stateConc y i := rfl

theorem density_nonneg {y : State d n_s} (hC : ∀ i, 0 ≤ stateConc y i) :
    0 ≤ density mix y :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (mix.hW i).le (hC i)

theorem density_pos_of_exists_pos {y : State d n_s} (hC : ∀ i, 0 ≤ stateConc y i)
    (hpos : ∃ i, 0 < stateConc y i) : 0 < density mix y := by
  obtain ⟨i₀, hi₀⟩ := hpos
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (mix.hW i).le (hC i))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (mix.hW i₀) hi₀⟩

/-- Linearity of `density` in $y$. -/
theorem density_add (y₁ y₂ : State d n_s) :
    density mix (y₁ + y₂) = density mix y₁ + density mix y₂ := by
  simp [density_apply, stateConc_apply, mul_add, Finset.sum_add_distrib]

theorem density_smul (a : ℝ) (y : State d n_s) :
    density mix (a • y) = a * density mix y := by
  simp only [density_apply, stateConc_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Mass fraction $Y_i = \rho_i / \rho$. -/
noncomputable def massFraction (y : State d n_s) (i : Fin n_s) : ℝ :=
  partialDensity mix y i / density mix y

theorem massFraction_apply (y : State d n_s) (i : Fin n_s) :
    massFraction mix y i = partialDensity mix y i / density mix y := rfl

/-- Mole fraction $X_i = C_i / \sum_{j=1}^{n_s} C_j$. -/
noncomputable def moleFraction (y : State d n_s) (i : Fin n_s) : ℝ :=
  stateConc y i / ∑ j : Fin n_s, stateConc y j

theorem moleFraction_apply (y : State d n_s) (i : Fin n_s) :
    moleFraction y i = stateConc y i / ∑ j : Fin n_s, stateConc y j := rfl

/-- Velocity component $v_k = (\rho v)_k / \rho$. -/
noncomputable def velocity (y : State d n_s) (k : Fin d) : ℝ :=
  stateMomentum y k / density mix y

theorem velocity_apply (y : State d n_s) (k : Fin d) :
    velocity mix y k = stateMomentum y k / density mix y := rfl

/-- Kinetic energy per unit volume $\frac{1}{2} \rho |v|^2 =
\frac{1}{2\rho} \sum_{k=1}^d (\rho v_k)^2$. -/
noncomputable def kineticEnergyDensity (y : State d n_s) : ℝ :=
  (∑ k : Fin d, (stateMomentum y k) ^ 2) / (2 * density mix y)

theorem kineticEnergyDensity_def (y : State d n_s) :
    kineticEnergyDensity mix y = (∑ k : Fin d, (stateMomentum y k) ^ 2) / (2 * density mix y) :=
  rfl

/-- Internal energy per unit volume
$\rho u = \rho e_t - \frac{1}{2\rho} \sum_{k=1}^d (\rho v_k)^2$. -/
noncomputable def internalEnergyDensity (y : State d n_s) : ℝ :=
  stateTotalEnergy y - kineticEnergyDensity mix y

theorem internalEnergyDensity_def (y : State d n_s) :
    internalEnergyDensity mix y = stateTotalEnergy y - kineticEnergyDensity mix y := rfl

/-- Shifted internal energy per unit volume $\rho u^* = \rho u - \sum_{i=1}^{n_s} \rho_i b_{i0}$
(Equations `eq:shifted-internal-energy` and `eq:shifted-internal-energy-per-unit-volume`). -/
noncomputable def shiftedInternalEnergyDensity (y : State d n_s) : ℝ :=
  internalEnergyDensity mix y -
    ∑ i : Fin n_s, partialDensity mix y i * internalEnergyCoeff mix i 0

theorem shiftedInternalEnergyDensity_def (y : State d n_s) :
    shiftedInternalEnergyDensity mix y =
      stateTotalEnergy y - (∑ k : Fin d, (stateMomentum y k) ^ 2) / (2 * density mix y) -
        ∑ i : Fin n_s, mix.W i * stateConc y i * internalEnergyCoeff mix i 0 := rfl

theorem shiftedInternalEnergyDensity_eq_internalEnergy (y : State d n_s) :
    shiftedInternalEnergyDensity mix y =
      internalEnergyDensity mix y -
        ∑ i : Fin n_s, partialDensity mix y i * internalEnergyCoeff mix i 0 := rfl

/-- Sensible internal energy per unit volume at temperature $T$:
$\sum_{i=1}^{n_s} \rho_i (u_i(T) - b_{i0})$. -/
noncomputable def sensibleEnergyAtTemp (y : State d n_s) (T : ℝ) : ℝ :=
  ∑ i : Fin n_s, partialDensity mix y i *
    (speciesInternalEnergy mix i T - internalEnergyCoeff mix i 0)

theorem sensibleEnergyAtTemp_def (y : State d n_s) (T : ℝ) :
    sensibleEnergyAtTemp mix y T =
      ∑ i : Fin n_s, partialDensity mix y i *
        (speciesInternalEnergy mix i T - internalEnergyCoeff mix i 0) := rfl

theorem sensibleEnergyAtTemp_zero (y : State d n_s) :
    sensibleEnergyAtTemp mix y 0 = 0 := by
  simp only [sensibleEnergyAtTemp_def, speciesInternalEnergy_eq_poly]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.sum_range_succ']
  simp

theorem continuous_sensibleEnergyAtTemp_right (y : State d n_s) :
    Continuous (sensibleEnergyAtTemp mix y) := by
  unfold sensibleEnergyAtTemp speciesInternalEnergy speciesEnthalpy
  fun_prop

theorem strictMonoOn_sensibleEnergyAtTemp {y : State d n_s}
    (hC : ∀ i, 0 ≤ stateConc y i) (hρ : 0 < density mix y) :
    StrictMonoOn (sensibleEnergyAtTemp mix y) (Ici (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_sensibleEnergyAtTemp_right mix y).continuousOn ?_
  intro T hT
  rw [interior_Ici] at hT
  have hd : HasDerivAt (sensibleEnergyAtTemp mix y)
      (∑ i : Fin n_s, partialDensity mix y i * speciesCv mix i T) T := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hasDerivAt_speciesInternalEnergy mix i T).sub_const _).const_mul _
  rw [hd.deriv]
  have hpos_i : ∃ i, 0 < partialDensity mix y i := by
    by_contra hall
    push Not at hall
    have hle : density mix y ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith
  obtain ⟨i₀, hi₀⟩ := hpos_i
  exact Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (mul_nonneg (mix.hW i).le (hC i)) (speciesCv_pos mix i hT.le).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (speciesCv_pos mix i₀ hT.le)⟩

theorem existsUnique_temp_of_shiftedInternalEnergyDensity {y : State d n_s}
    (hC : ∀ i, 0 ≤ stateConc y i) (hρ : 0 < density mix y)
    (hustar : 0 < shiftedInternalEnergyDensity mix y) :
    ∃! T : ℝ, 0 < T ∧ sensibleEnergyAtTemp mix y T = shiftedInternalEnergyDensity mix y := by
  have hpos_i : ∃ i, 0 < partialDensity mix y i := by
    by_contra hall
    push Not at hall
    have hle : density mix y ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith
  obtain ⟨i₀, hi₀⟩ := hpos_i
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := mix.hCv i₀
  set E := shiftedInternalEnergyDensity mix y
  set Tmax := E / (partialDensity mix y i₀ * c₀) + 1
  have hTmax_pos : 0 < Tmax := by positivity
  have hcont : ContinuousOn (sensibleEnergyAtTemp mix y) (Icc 0 Tmax) :=
    (continuous_sensibleEnergyAtTemp_right mix y).continuousOn
  have h0 : sensibleEnergyAtTemp mix y 0 ≤ E := by
    rw [sensibleEnergyAtTemp_zero]; exact hustar.le
  have hTmax_ge : E ≤ sensibleEnergyAtTemp mix y Tmax := by
    have hterm_i : ∀ i : Fin n_s, 0 ≤ partialDensity mix y i *
        (speciesInternalEnergy mix i Tmax - internalEnergyCoeff mix i 0) := by
      intro i
      have hdiff_ge : 0 ≤ speciesInternalEnergy mix i Tmax - internalEnergyCoeff mix i 0 := by
        have hcv_cont : Continuous (speciesCv mix i) := by unfold speciesCv speciesCp; fun_prop
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Tmax)
          (fun t _ ↦ hasDerivAt_speciesInternalEnergy mix i t) (hcv_cont.intervalIntegrable 0 Tmax)
        have h0val : speciesInternalEnergy mix i 0 = internalEnergyCoeff mix i 0 := by
          rw [speciesInternalEnergy_eq_poly, Finset.sum_range_succ']; simp
        rw [← h0val, ← hftc]
        exact intervalIntegral.integral_nonneg hTmax_pos.le
          fun t ht ↦ (speciesCv_pos mix i ht.1).le
      exact mul_nonneg (mul_nonneg (mix.hW i).le (hC i)) hdiff_ge
    have hi₀_ge : partialDensity mix y i₀ * (c₀ * Tmax) ≤
        partialDensity mix y i₀ *
          (speciesInternalEnergy mix i₀ Tmax - internalEnergyCoeff mix i₀ 0) := by
      refine mul_le_mul_of_nonneg_left ?_ hi₀.le
      have hcv_cont : Continuous (speciesCv mix i₀) := by unfold speciesCv speciesCp; fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Tmax)
        (fun t _ ↦ hasDerivAt_speciesInternalEnergy mix i₀ t) (hcv_cont.intervalIntegrable 0 Tmax)
      have h0val : speciesInternalEnergy mix i₀ 0 = internalEnergyCoeff mix i₀ 0 := by
        rw [speciesInternalEnergy_eq_poly, Finset.sum_range_succ']; simp
      rw [← h0val, ← hftc]
      have hconst_int : ∫ _ in (0 : ℝ)..Tmax, c₀ = c₀ * Tmax := by
        simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hconst_int]
      exact intervalIntegral.integral_mono_on hTmax_pos.le
        intervalIntegrable_const (hcv_cont.intervalIntegrable 0 Tmax)
        fun t ht ↦ hc₀ t ht.1
    have hsum_ge := Finset.single_le_sum (fun i _ ↦ hterm_i i) (Finset.mem_univ i₀)
    have hprod : E < partialDensity mix y i₀ * (c₀ * Tmax) := by
      dsimp only [Tmax]
      have hne : partialDensity mix y i₀ * c₀ ≠ 0 := (mul_pos hi₀ hc₀_pos).ne'
      calc E < E + partialDensity mix y i₀ * c₀ := by linarith [mul_pos hi₀ hc₀_pos]
        _ = partialDensity mix y i₀ * (c₀ * (E / (partialDensity mix y i₀ * c₀) + 1)) := by
            field_simp [hne]
    rw [sensibleEnergyAtTemp_def]
    linarith [hsum_ge, hi₀_ge, hprod]
  obtain ⟨T, hTmem, hTeq⟩ := intermediate_value_Icc hTmax_pos.le hcont ⟨h0, hTmax_ge⟩
  have hTpos : 0 < T := by
    rcases eq_or_lt_of_le hTmem.1 with rfl | hpos
    · rw [sensibleEnergyAtTemp_zero] at hTeq; linarith
    · exact hpos
  refine ⟨T, ⟨hTpos, hTeq⟩, ?_⟩
  rintro T' ⟨hT'pos, hT'eq⟩
  exact (strictMonoOn_sensibleEnergyAtTemp mix hC hρ).injOn
    hT'pos.le hTpos.le (hT'eq.trans hTeq.symm)

/-- Mixture temperature $T(y) > 0$ uniquely solving
$\sum_{i=1}^{n_s} \rho_i (u_i(T) - b_{i0}) = \rho u^*(y)$ when $C_i \ge 0$, $\rho > 0$, and
$\rho u^*(y) > 0$, and totalized to `0` outside the admissible domain. -/
noncomputable def temperature (y : State d n_s) : ℝ :=
  by
    classical
    exact if h : (∀ i, 0 ≤ stateConc y i) ∧ 0 < density mix y ∧
        0 < shiftedInternalEnergyDensity mix y then
      Classical.choose (existsUnique_temp_of_shiftedInternalEnergyDensity mix h.1 h.2.1 h.2.2)
    else 0

theorem temperature_pos_of_admissible {y : State d n_s}
    (hC : ∀ i, 0 ≤ stateConc y i) (hρ : 0 < density mix y)
    (hustar : 0 < shiftedInternalEnergyDensity mix y) :
    0 < temperature mix y := by
  unfold temperature
  split_ifs with h
  · exact (Classical.choose_spec
      (existsUnique_temp_of_shiftedInternalEnergyDensity mix h.1 h.2.1 h.2.2)).1.1
  · exact absurd ⟨hC, hρ, hustar⟩ h

theorem sensibleEnergyAtTemp_temperature {y : State d n_s}
    (hC : ∀ i, 0 ≤ stateConc y i) (hρ : 0 < density mix y)
    (hustar : 0 < shiftedInternalEnergyDensity mix y) :
    sensibleEnergyAtTemp mix y (temperature mix y) = shiftedInternalEnergyDensity mix y := by
  unfold temperature
  split_ifs with h
  · exact (Classical.choose_spec
      (existsUnique_temp_of_shiftedInternalEnergyDensity mix h.1 h.2.1 h.2.2)).1.2
  · exact absurd ⟨hC, hρ, hustar⟩ h

theorem internalEnergyDensity_eq_sum {y : State d n_s}
    (hC : ∀ i, 0 ≤ stateConc y i) (hρ : 0 < density mix y)
    (hustar : 0 < shiftedInternalEnergyDensity mix y) :
    internalEnergyDensity mix y =
      ∑ i : Fin n_s, partialDensity mix y i * speciesInternalEnergy mix i (temperature mix y) := by
  have h := sensibleEnergyAtTemp_temperature mix hC hρ hustar
  rw [sensibleEnergyAtTemp_def, shiftedInternalEnergyDensity_eq_internalEnergy] at h
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  linarith

theorem temperature_eq_of_sensibleEnergy {y : State d n_s} {T : ℝ}
    (hC : ∀ i, 0 ≤ stateConc y i) (hρ : 0 < density mix y)
    (hustar : 0 < shiftedInternalEnergyDensity mix y) (hT : 0 < T)
    (heq : sensibleEnergyAtTemp mix y T = shiftedInternalEnergyDensity mix y) :
    temperature mix y = T := by
  unfold temperature
  split_ifs with h
  · exact ((Classical.choose_spec
      (existsUnique_temp_of_shiftedInternalEnergyDensity mix h.1 h.2.1 h.2.2)).2 T ⟨hT, heq⟩).symm
  · exact absurd ⟨hC, hρ, hustar⟩ h

/-- Mixture pressure $P = R^0 T \sum_{i=1}^{n_s} C_i$ (Equation `eq:EOS`). -/
noncomputable def pressure (y : State d n_s) : ℝ :=
  mix.R0 * temperature mix y * ∑ i : Fin n_s, stateConc y i

theorem pressure_def (y : State d n_s) :
    pressure mix y = mix.R0 * temperature mix y * ∑ i : Fin n_s, stateConc y i := rfl

theorem pressure_pos_of_admissible {y : State d n_s}
    (hC : ∀ i, 0 ≤ stateConc y i) (hρ : 0 < density mix y)
    (hustar : 0 < shiftedInternalEnergyDensity mix y) :
    0 < pressure mix y := by
  have hCsum : 0 < ∑ i : Fin n_s, stateConc y i := by
    by_contra hle
    push Not at hle
    have hCi0 : ∀ i, stateConc y i = 0 := fun i ↦
      le_antisymm ((Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ i)).trans hle) (hC i)
    have hρ0 : density mix y = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [partialDensity, hCi0]
    linarith
  rw [pressure_def]
  exact mul_pos (mul_pos mix.hR0 (temperature_pos_of_admissible mix hC hρ hustar)) hCsum

/-- Mass-specific entropy of species $i$:
$s_i = s_i^o(T) - R_i \log\frac{C_i R^0 T}{P_{\mathrm{ref}}}$. -/
noncomputable def speciesEntropy (y : State d n_s) (i : Fin n_s) : ℝ :=
  speciesStandardEntropy mix i (temperature mix y) -
    speciesGasConst mix i * Real.log (stateConc y i * mix.R0 * temperature mix y / mix.Pref)

theorem speciesEntropy_apply (y : State d n_s) (i : Fin n_s) :
    speciesEntropy mix y i =
      speciesStandardEntropy mix i (temperature mix y) -
        speciesGasConst mix i * Real.log (stateConc y i * mix.R0 * temperature mix y / mix.Pref) :=
  rfl

/-- Constant-volume integral representation of species entropy (Section 2):
$s_i = s_{\mathrm{ref},i}^o + \int_{T_{\mathrm{ref}}}^T \frac{c_{v,i}(\tau)}{\tau}\,d\tau -
R_i \log\frac{C_i}{C_{\mathrm{ref}}}$ for $C_i > 0$ and $T > 0$. -/
theorem speciesEntropy_eq_cv_integral {y : State d n_s} (i : Fin n_s)
    (hCi : 0 < stateConc y i) (hT : 0 < temperature mix y) :
    speciesEntropy mix y i =
      mix.sref i + (∫ τ in mix.Tref..(temperature mix y), speciesCv mix i τ / τ) -
        speciesGasConst mix i * Real.log (stateConc y i / refConc mix) := by
  set T := temperature mix y
  have hint_cp : ContinuousOn (fun τ : ℝ ↦ speciesCp mix i τ / τ) (Set.uIcc mix.Tref T) := by
    refine ContinuousOn.div ?_ continuousOn_id fun τ hτ ↦ ?_
    · rw [show speciesCp mix i = fun t ↦ ∑ k : Fin (mix.np + 1), mix.cpCoeff i k * t ^ (k : ℕ) from
        funext (speciesCp_def mix i)]
      fun_prop
    · rw [Set.mem_uIcc] at hτ
      rcases hτ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (mix.hTref.trans_le h1).ne'
      · exact (hT.trans_le h1).ne'
  have hint_ri :
      ContinuousOn (fun τ : ℝ ↦ speciesGasConst mix i / τ) (Set.uIcc mix.Tref T) := by
    refine ContinuousOn.div continuousOn_const continuousOn_id fun τ hτ ↦ ?_
    rw [Set.mem_uIcc] at hτ
    rcases hτ with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (mix.hTref.trans_le h1).ne'
    · exact (hT.trans_le h1).ne'
  have hcv_split :
      (∫ τ in mix.Tref..T, speciesCv mix i τ / τ) =
        (∫ τ in mix.Tref..T, speciesCp mix i τ / τ) -
          (∫ τ in mix.Tref..T, speciesGasConst mix i / τ) := by
    have hfun : (fun τ : ℝ ↦ speciesCv mix i τ / τ) =
        fun τ : ℝ ↦ speciesCp mix i τ / τ - speciesGasConst mix i / τ := by
      ext τ; rw [speciesCv_def, sub_div]
    rw [hfun]
    exact intervalIntegral.integral_sub hint_cp.intervalIntegrable hint_ri.intervalIntegrable
  have hlog_T :
      (∫ τ in mix.Tref..T, speciesGasConst mix i / τ) =
        speciesGasConst mix i * Real.log (T / mix.Tref) := by
    have hderiv : ∀ τ ∈ Set.uIcc mix.Tref T,
        HasDerivAt (fun t : ℝ ↦ speciesGasConst mix i * Real.log t)
          (speciesGasConst mix i / τ) τ := fun τ hτ ↦ by
      rw [Set.mem_uIcc] at hτ
      have hτpos : 0 < τ := by
        rcases hτ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact mix.hTref.trans_le h1
        · exact hT.trans_le h1
      convert (Real.hasDerivAt_log hτpos.ne').const_mul (speciesGasConst mix i) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ri.intervalIntegrable,
      Real.log_div hT.ne' mix.hTref.ne']
    ring
  have hlog_C :
      Real.log (stateConc y i * mix.R0 * T / mix.Pref) =
        Real.log (stateConc y i / refConc mix) + Real.log (T / mix.Tref) := by
    rw [refConc_def]
    have hR0T : 0 < mix.R0 * T := mul_pos mix.hR0 hT
    have hCref : 0 < mix.Pref / (mix.R0 * mix.Tref) := refConc_pos mix
    rw [Real.log_div (mul_pos (mul_pos hCi mix.hR0) hT).ne' mix.hPref.ne',
      Real.log_mul (mul_pos hCi mix.hR0).ne' hT.ne',
      Real.log_mul hCi.ne' mix.hR0.ne',
      Real.log_div hCi.ne' hCref.ne',
      Real.log_div mix.hPref.ne' (mul_pos mix.hR0 mix.hTref).ne',
      Real.log_mul mix.hR0.ne' mix.hTref.ne',
      Real.log_div hT.ne' mix.hTref.ne']
    ring
  rw [speciesEntropy_apply, speciesStandardEntropy_eq_integral mix i hT, hcv_split, hlog_T, hlog_C]
  ring

/-- Volumetric thermodynamic entropy $\rho s = \sum_{i=1}^{n_s} \rho_i s_i$ (well-defined even
when $C_i = 0$ via $0 \log 0 = 0$). -/
noncomputable def volumetricEntropy (y : State d n_s) : ℝ :=
  ∑ i : Fin n_s, partialDensity mix y i * speciesEntropy mix y i

theorem volumetricEntropy_def (y : State d n_s) :
    volumetricEntropy mix y = ∑ i : Fin n_s, partialDensity mix y i * speciesEntropy mix y i :=
  rfl

/-- Mass-specific thermodynamic entropy $s(y) = (\rho s(y)) / \rho$. -/
noncomputable def specificEntropy (y : State d n_s) : ℝ :=
  volumetricEntropy mix y / density mix y

theorem specificEntropy_def (y : State d n_s) :
    specificEntropy mix y = volumetricEntropy mix y / density mix y := rfl

theorem volumetricEntropy_eq_density_mul_specificEntropy {y : State d n_s}
    (hρ : density mix y ≠ 0) :
    volumetricEntropy mix y = density mix y * specificEntropy mix y := by
  rw [specificEntropy_def, mul_div_cancel₀ _ hρ]

/-- Mathematical entropy $U(y) = -\rho s(y)$. -/
noncomputable def mathEntropy (y : State d n_s) : ℝ :=
  -volumetricEntropy mix y

theorem mathEntropy_def (y : State d n_s) :
    mathEntropy mix y = -volumetricEntropy mix y := rfl

/-- Spatial convective flux component $\mathcal{F}_k^c(y)$
(Equation `eq:reacting-navier-stokes-spatial-convective-flux-component`). -/
noncomputable def convectiveFlux (k : Fin d) (y : State d n_s) : State d n_s :=
  mkState
    (fun l ↦ density mix y * velocity mix y k * velocity mix y l +
      if l = k then pressure mix y else 0)
    (velocity mix y k * (stateTotalEnergy y + pressure mix y))
    (fun i ↦ velocity mix y k * stateConc y i)

theorem convectiveFlux_def (k : Fin d) (y : State d n_s) :
    convectiveFlux mix k y =
      mkState
        (fun l ↦ density mix y * velocity mix y k * velocity mix y l +
          if l = k then pressure mix y else 0)
        (velocity mix y k * (stateTotalEnergy y + pressure mix y))
        (fun i ↦ velocity mix y k * stateConc y i) := rfl

@[simp]
theorem stateMomentum_convectiveFlux (k l : Fin d) (y : State d n_s) :
    stateMomentum (convectiveFlux mix k y) l =
      density mix y * velocity mix y k * velocity mix y l +
        if l = k then pressure mix y else 0 := by
  rw [convectiveFlux_def, stateMomentum_mkState]

@[simp]
theorem stateTotalEnergy_convectiveFlux (k : Fin d) (y : State d n_s) :
    stateTotalEnergy (convectiveFlux mix k y) =
      velocity mix y k * (stateTotalEnergy y + pressure mix y) := by
  rw [convectiveFlux_def, stateTotalEnergy_mkState]

@[simp]
theorem stateConc_convectiveFlux (k : Fin d) (y : State d n_s) (i : Fin n_s) :
    stateConc (convectiveFlux mix k y) i = velocity mix y k * stateConc y i := by
  rw [convectiveFlux_def, stateConc_mkState]

/-- Spatial mathematical entropy flux component $\mathcal{F}_k^s(y) = -\rho s(y) v_k$. -/
noncomputable def entropyFlux (k : Fin d) (y : State d n_s) : ℝ :=
  mathEntropy mix y * velocity mix y k

theorem entropyFlux_def (k : Fin d) (y : State d n_s) :
    entropyFlux mix k y = mathEntropy mix y * velocity mix y k := rfl

/-- Decomposition of sums over `Fin (d + n_s + 1)` into momentum, total energy, and species
concentration components. -/
theorem state_sum_eq (f : Fin (d + n_s + 1) → ℝ) :
    (∑ idx : Fin (d + n_s + 1), f idx) =
      (∑ k : Fin d, f ⟨(k : ℕ), by omega⟩) + f ⟨d, by omega⟩ +
        ∑ i : Fin n_s, f ⟨d + 1 + (i : ℕ), by omega⟩ := by
  let e : Fin ((d + 1) + n_s) ≃ Fin (d + n_s + 1) := finCongr (by omega)
  have hcast :
      (∑ idx : Fin (d + n_s + 1), f idx) = ∑ idx : Fin ((d + 1) + n_s), f (e idx) :=
    (Fintype.sum_equiv e (fun idx ↦ f (e idx)) f fun _ ↦ rfl).symm
  rw [hcast, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  rfl

/-- Decomposition of the Euclidean dot product on `State d n_s` into momentum, total energy,
and species concentration inner products. -/
theorem state_dotProduct_eq (a b : State d n_s) :
    a ⬝ᵥ b =
      (∑ k : Fin d, stateMomentum a k * stateMomentum b k) +
        stateTotalEnergy a * stateTotalEnergy b +
        (∑ i : Fin n_s, stateConc a i * stateConc b i) := by
  simp only [dotProduct]
  rw [state_sum_eq]
  rfl

end StateAndThermodynamics

end Papers.arxiv_2211_16254
