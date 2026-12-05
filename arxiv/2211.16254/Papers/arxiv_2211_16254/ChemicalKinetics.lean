module

public import Papers.arxiv_2211_16254.Thermodynamics

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Chemical Reaction Rates and Mechanism Parameterizations

Formalizes Section 2.1 of Eric J. Ching, Ryan F.
Johnson, and Andrew D. Kercher, *"Positivity-preserving and entropy-bounded discontinuous Galerkin
method for the chemically reacting, compressible Euler equations. Part I: The one-dimensional case"*
(`arXiv:2211.16254`, *J. Comput. Phys.* 505 (2024) 112881) under standard Lean axioms.

## Main declarations

* `ReactionMechanism`, `netStoich`, `IsMassConservingMechanism`: general reversible chemical
  mechanism supporting temperature- and concentration-dependent reaction prefactors $\alpha_j(T, C)
  > 0$.
* `speciesGibbs`, `reducedChemPotential`, `unscaledChemPotential`, `reactionStdGibbsChange`,
  `equilibriumConst`, `equilibriumConst_eq_exp_chemPotential`: chemical potentials and
  equivalence of the two equilibrium-constant representations.
* `reverseRateConst`, `symmetricRateConst`, `rateOfProgress`, `rateOfProgress_eq_symmetric`,
  `speciesProductionRate`, `chemicalSource`, `chemicalSource_mass_conservation`: symmetric
  rate-of-progress reformulation and reaction mass conservation $\sum_i W_i \omega_i = 0$.
* `arrheniusKf`, `arrheniusMechanism`, `threeBodyPrefactor`, `threeBodyMechanism`,
  `reducedPressure`, `lindemannFalloffFactor`, `troeFalloffFactor`, `falloffPrefactor`,
  `falloffMechanism`, `bimolecularPrefactor`, `chemicallyActivatedMechanism`: Section 2.1.1–2.1.4
  concrete forward rate and prefactor models (Arrhenius, three-body, Lindemann/Troe fall-off, and
  chemically activated bimolecular reactions).

## Source correspondence

* `manuscript_pt1.tex`:
  - Eqs.,,,,: `ReactionMechanism`, `chemicalSource`,
    `chemicalSource_mass_conservation`, `rateOfProgress`, `equilibriumConst`,
    `equilibriumConst_eq_exp_chemPotential`.
  - Sections 2.1.1–2.1.4 (, Eq. ):
    `arrheniusMechanism`, `threeBodyMechanism`, `falloffMechanism`,
    `chemicallyActivatedMechanism`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2211_16254

/-! ### 1. General Chemical Reaction Mechanism and Rate of Progress -/

section ChemicalKinetics

variable {d n_s : ℕ} (mix : ThermallyPerfectMixture n_s)

/-- Reversible chemical reaction mechanism with $n_r$ reactions, forward/reverse stoichiometric
coefficients $\nu_{ij}^f, \nu_{ij}^r$, positive forward rate constants $k_j^f(T) > 0$, and
positive prefactors $\alpha_j(T, C) > 0$ covering Arrhenius, three-body, fall-off, and chemically
activated bimolecular kinetics (Sections 2.1.1–2.1.4). -/
structure ReactionMechanism (n_s : ℕ) where
  /-- Number of chemical reactions $n_r$. -/
  nr : ℕ
  /-- Forward stoichiometric coefficients $\nu_{ij}^f$. -/
  nuF : Fin n_s → Fin nr → ℕ
  /-- Reverse stoichiometric coefficients $\nu_{ij}^r$. -/
  nuR : Fin n_s → Fin nr → ℕ
  /-- Forward base rate constant $k_j^f(T) > 0$ for $T > 0$. -/
  kf : Fin nr → ℝ → ℝ
  /-- Positive prefactor $\alpha_j(T, C) > 0$ (third-body efficiency, fall-off factor, etc.). -/
  prefactor : Fin nr → ℝ → (Fin n_s → ℝ) → ℝ
  /-- Positivity of forward rate constants for $T > 0$. -/
  hkf : ∀ j : Fin nr, ∀ T : ℝ, 0 < T → 0 < kf j T
  /-- Positivity of reaction prefactors for $T > 0$ and $C_i \ge 0$ with $\sum_i C_i > 0$. -/
  hprefactor : ∀ j : Fin nr, ∀ T : ℝ, ∀ C : Fin n_s → ℝ,
    0 < T → (∀ i, 0 ≤ C i) → (∃ i, 0 < C i) → 0 < prefactor j T C

/-- Net stoichiometric coefficient $\nu_{ij} = \nu_{ij}^r - \nu_{ij}^f$. -/
def netStoich (mech : ReactionMechanism n_s) (i : Fin n_s) (j : Fin mech.nr) : ℝ :=
  (mech.nuR i j : ℝ) - (mech.nuF i j : ℝ)

theorem netStoich_apply (mech : ReactionMechanism n_s) (i : Fin n_s) (j : Fin mech.nr) :
    netStoich mech i j = (mech.nuR i j : ℝ) - (mech.nuF i j : ℝ) := rfl

/-- Mass conservation predicate $\sum_{i=1}^{n_s} W_i \nu_{ij} = 0$ for every reaction $j$. -/
def IsMassConservingMechanism (mech : ReactionMechanism n_s) : Prop :=
  ∀ j : Fin mech.nr, ∑ i : Fin n_s, mix.W i * netStoich mech i j = 0

@[simp]
theorem isMassConservingMechanism_iff (mech : ReactionMechanism n_s) :
    IsMassConservingMechanism mix mech ↔
      ∀ j : Fin mech.nr, ∑ i : Fin n_s, mix.W i * netStoich mech i j = 0 :=
  Iff.rfl

/-- Species Gibbs free energy $g_i = h_i(T) - T s_i$. -/
noncomputable def speciesGibbs (y : State d n_s) (i : Fin n_s) : ℝ :=
  speciesEnthalpy mix i (temperature mix y) - temperature mix y * speciesEntropy mix y i

theorem speciesGibbs_apply (y : State d n_s) (i : Fin n_s) :
    speciesGibbs mix y i =
      speciesEnthalpy mix i (temperature mix y) - temperature mix y * speciesEntropy mix y i :=
  rfl

/-- Reduced chemical potential $\mu_i = g_i / (R^0 T)$ (Section 2.1). -/
noncomputable def reducedChemPotential (y : State d n_s) (i : Fin n_s) : ℝ :=
  speciesGibbs mix y i / (mix.R0 * temperature mix y)

theorem reducedChemPotential_apply (y : State d n_s) (i : Fin n_s) :
    reducedChemPotential mix y i = speciesGibbs mix y i / (mix.R0 * temperature mix y) := rfl

/-- Unscaled chemical potential $\mu_i^u = \mu_i - \frac{1}{W_i} \log C_i$. -/
noncomputable def unscaledChemPotential (y : State d n_s) (i : Fin n_s) : ℝ :=
  reducedChemPotential mix y i - Real.log (stateConc y i) / mix.W i

theorem unscaledChemPotential_apply (y : State d n_s) (i : Fin n_s) :
    unscaledChemPotential mix y i =
      reducedChemPotential mix y i - Real.log (stateConc y i) / mix.W i := rfl

/-- Standard-state Gibbs free energy change $\Delta G_j' = \sum_i \nu_{ij} W_i h_i(T) -
T \sum_i \nu_{ij} W_i s_i^o(T)$ (Section 2.1). -/
noncomputable def reactionStdGibbsChange (mech : ReactionMechanism n_s)
    (T : ℝ) (j : Fin mech.nr) : ℝ :=
  ∑ i : Fin n_s, netStoich mech i j * mix.W i *
    (speciesEnthalpy mix i T - T * speciesStandardEntropy mix i T)

theorem reactionStdGibbsChange_def (mech : ReactionMechanism n_s)
    (T : ℝ) (j : Fin mech.nr) :
    reactionStdGibbsChange mix mech T j =
      ∑ i : Fin n_s, netStoich mech i j * mix.W i *
        (speciesEnthalpy mix i T - T * speciesStandardEntropy mix i T) := rfl

/-- Equilibrium constant $K_j^e(T) = \exp(-\Delta G_j' / (R^0 T))
(P_{\mathrm{ref}} / (R^0 T))^{\sum_i \nu_{ij}}$ (Equation `eq:equilibrium-constant-1`). -/
noncomputable def equilibriumConst (mech : ReactionMechanism n_s)
    (T : ℝ) (j : Fin mech.nr) : ℝ :=
  Real.exp (-reactionStdGibbsChange mix mech T j / (mix.R0 * T)) *
    (mix.Pref / (mix.R0 * T)) ^ (∑ i : Fin n_s, netStoich mech i j)

theorem equilibriumConst_def (mech : ReactionMechanism n_s) (T : ℝ) (j : Fin mech.nr) :
    equilibriumConst mix mech T j =
      Real.exp (-reactionStdGibbsChange mix mech T j / (mix.R0 * T)) *
        (mix.Pref / (mix.R0 * T)) ^ (∑ i : Fin n_s, netStoich mech i j) := rfl

theorem equilibriumConst_pos (mech : ReactionMechanism n_s) {T : ℝ} (hT : 0 < T)
    (j : Fin mech.nr) : 0 < equilibriumConst mix mech T j := by
  rw [equilibriumConst_def]
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (div_pos mix.hPref (mul_pos mix.hR0 hT)) _)

/-- Equivalence between Equations `eq:equilibrium-constant-1` and `eq:equilibrium-constant-2`:
$K_j^e(T) = \exp(-\sum_{i=1}^{n_s} \nu_{ij} W_i \mu_i^u)$ when $C_i > 0$ and $T > 0$. -/
theorem equilibriumConst_eq_exp_chemPotential (mech : ReactionMechanism n_s)
    {y : State d n_s} (hC : ∀ i, 0 < stateConc y i) (hT : 0 < temperature mix y)
    (j : Fin mech.nr) :
    equilibriumConst mix mech (temperature mix y) j =
      Real.exp (-∑ i : Fin n_s, netStoich mech i j * mix.W i * unscaledChemPotential mix y i) := by
  set T := temperature mix y
  have hRT : 0 < mix.R0 * T := mul_pos mix.hR0 hT
  have hPrefRT : 0 < mix.Pref / (mix.R0 * T) := div_pos mix.hPref hRT
  rw [equilibriumConst_def, Real.rpow_def_of_pos hPrefRT, ← Real.exp_add]
  congr 1
  have hterm : ∀ i : Fin n_s,
      netStoich mech i j * mix.W i * unscaledChemPotential mix y i =
        netStoich mech i j * mix.W i *
          (speciesEnthalpy mix i T - T * speciesStandardEntropy mix i T) / (mix.R0 * T) -
        netStoich mech i j * Real.log (mix.Pref / (mix.R0 * T)) := by
    intro i
    have hWi : mix.W i ≠ 0 := (mix.hW i).ne'
    have hCi : 0 < stateConc y i := hC i
    have hlog1 : Real.log (stateConc y i * mix.R0 * T / mix.Pref) =
        Real.log (stateConc y i) - Real.log (mix.Pref / (mix.R0 * T)) := by
      rw [Real.log_div (mul_pos (mul_pos hCi mix.hR0) hT).ne' mix.hPref.ne',
        Real.log_mul (mul_pos hCi mix.hR0).ne' hT.ne',
        Real.log_mul hCi.ne' mix.hR0.ne',
        Real.log_div mix.hPref.ne' hRT.ne',
        Real.log_mul mix.hR0.ne' hT.ne']
      ring
    rw [unscaledChemPotential_apply, reducedChemPotential_apply, speciesGibbs_apply,
      speciesEntropy_apply, hlog1]
    have hWgas : mix.W i * speciesGasConst mix i = mix.R0 := weight_mul_speciesGasConst mix i
    calc netStoich mech i j * mix.W i *
          ((speciesEnthalpy mix i T -
              T * (speciesStandardEntropy mix i T -
                speciesGasConst mix i * (Real.log (stateConc y i) -
                  Real.log (mix.Pref / (mix.R0 * T))))) / (mix.R0 * T) -
            Real.log (stateConc y i) / mix.W i)
        = netStoich mech i j *
            ((mix.W i * speciesEnthalpy mix i T -
                T * (mix.W i * speciesStandardEntropy mix i T -
                  (mix.W i * speciesGasConst mix i) * (Real.log (stateConc y i) -
                    Real.log (mix.Pref / (mix.R0 * T))))) / (mix.R0 * T) -
              Real.log (stateConc y i)) := by
            field_simp [hWi, hRT.ne']
      _ = netStoich mech i j * mix.W i *
            (speciesEnthalpy mix i T - T * speciesStandardEntropy mix i T) / (mix.R0 * T) -
          netStoich mech i j * Real.log (mix.Pref / (mix.R0 * T)) := by
            rw [hWgas]
            field_simp [hRT.ne', mix.hR0.ne']
            ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, neg_sub]
  rw [reactionStdGibbsChange_def]
  ring

/-- Reverse rate constant $k_j^r(T) = k_j^f(T) / K_j^e(T)$. -/
noncomputable def reverseRateConst (mech : ReactionMechanism n_s) (T : ℝ) (j : Fin mech.nr) : ℝ :=
  mech.kf j T / equilibriumConst mix mech T j

theorem reverseRateConst_def (mech : ReactionMechanism n_s) (T : ℝ) (j : Fin mech.nr) :
    reverseRateConst mix mech T j = mech.kf j T / equilibriumConst mix mech T j := rfl

/-- Symmetric reaction constant $K_j^s = k_j^f(T) \exp(-(\mathcal{W} \nu_j^f)^T \mu^u) > 0$
(Section 3.2). -/
noncomputable def symmetricRateConst (mech : ReactionMechanism n_s)
    (y : State d n_s) (j : Fin mech.nr) : ℝ :=
  mech.kf j (temperature mix y) *
    Real.exp (-∑ i : Fin n_s, (mech.nuF i j : ℝ) * mix.W i * unscaledChemPotential mix y i)

theorem symmetricRateConst_def (mech : ReactionMechanism n_s)
    (y : State d n_s) (j : Fin mech.nr) :
    symmetricRateConst mix mech y j =
      mech.kf j (temperature mix y) *
        Real.exp (-∑ i : Fin n_s, (mech.nuF i j : ℝ) * mix.W i * unscaledChemPotential mix y i) :=
  rfl

theorem symmetricRateConst_pos (mech : ReactionMechanism n_s)
    {y : State d n_s} (hT : 0 < temperature mix y) (j : Fin mech.nr) :
    0 < symmetricRateConst mix mech y j := by
  rw [symmetricRateConst_def]
  exact mul_pos (mech.hkf j _ hT) (Real.exp_pos _)

/-- Rate of progress $q_j(y) = \alpha_j(T, C) (k_j^f \prod_i C_i^{\nu_{ij}^f} -
k_j^r \prod_i C_i^{\nu_{ij}^r})$ (Equation `eq:chemical-reaction-rate-of-progress` and
Sections 2.1.1–2.1.4). -/
noncomputable def rateOfProgress (mech : ReactionMechanism n_s)
    (y : State d n_s) (j : Fin mech.nr) : ℝ :=
  mech.prefactor j (temperature mix y) (stateConc y) *
    (mech.kf j (temperature mix y) * ∏ i : Fin n_s, stateConc y i ^ mech.nuF i j -
      reverseRateConst mix mech (temperature mix y) j *
        ∏ i : Fin n_s, stateConc y i ^ mech.nuR i j)

theorem rateOfProgress_def (mech : ReactionMechanism n_s)
    (y : State d n_s) (j : Fin mech.nr) :
    rateOfProgress mix mech y j =
      mech.prefactor j (temperature mix y) (stateConc y) *
        (mech.kf j (temperature mix y) * ∏ i : Fin n_s, stateConc y i ^ mech.nuF i j -
          reverseRateConst mix mech (temperature mix y) j *
            ∏ i : Fin n_s, stateConc y i ^ mech.nuR i j) := rfl

/-- Symmetric chemical potential form of $q_j(y)$ (Section 3.2):
$q_j(y) = \alpha_j(T, C) K_j^s [\exp((\mathcal{W}\nu_j^f)^T \mu) -
\exp((\mathcal{W}\nu_j^r)^T \mu)]$. -/
theorem rateOfProgress_eq_symmetric (mech : ReactionMechanism n_s)
    {y : State d n_s} (hC : ∀ i, 0 < stateConc y i) (hT : 0 < temperature mix y)
    (j : Fin mech.nr) :
    rateOfProgress mix mech y j =
      mech.prefactor j (temperature mix y) (stateConc y) * symmetricRateConst mix mech y j *
        (Real.exp (∑ i : Fin n_s, (mech.nuF i j : ℝ) * mix.W i * reducedChemPotential mix y i) -
          Real.exp (∑ i : Fin n_s,
            (mech.nuR i j : ℝ) * mix.W i * reducedChemPotential mix y i)) := by
  have hprodF : (∏ i : Fin n_s, stateConc y i ^ mech.nuF i j) =
      Real.exp (∑ i : Fin n_s, (mech.nuF i j : ℝ) * Real.log (stateConc y i)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Real.exp_mul, Real.exp_log (hC i), Real.rpow_natCast]
  have hprodR : (∏ i : Fin n_s, stateConc y i ^ mech.nuR i j) =
      Real.exp (∑ i : Fin n_s, (mech.nuR i j : ℝ) * Real.log (stateConc y i)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Real.exp_mul, Real.exp_log (hC i), Real.rpow_natCast]
  have hKf : mech.kf j (temperature mix y) * (∏ i : Fin n_s, stateConc y i ^ mech.nuF i j) =
      symmetricRateConst mix mech y j *
        Real.exp (∑ i : Fin n_s,
          (mech.nuF i j : ℝ) * mix.W i * reducedChemPotential mix y i) := by
    rw [hprodF, symmetricRateConst_def, mul_assoc, ← Real.exp_add]
    congr 2
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hWi : mix.W i ≠ 0 := (mix.hW i).ne'
    rw [unscaledChemPotential_apply]
    field_simp [hWi]; ring
  have hKr : reverseRateConst mix mech (temperature mix y) j *
      (∏ i : Fin n_s, stateConc y i ^ mech.nuR i j) =
      symmetricRateConst mix mech y j *
        Real.exp (∑ i : Fin n_s,
          (mech.nuR i j : ℝ) * mix.W i * reducedChemPotential mix y i) := by
    rw [reverseRateConst_def, equilibriumConst_eq_exp_chemPotential mix mech hC hT j, hprodR,
      symmetricRateConst_def, div_eq_mul_inv, ← Real.exp_neg, mul_assoc, mul_assoc,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    simp only [neg_neg]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hWi : mix.W i ≠ 0 := (mix.hW i).ne'
    rw [netStoich_apply, unscaledChemPotential_apply]
    field_simp [hWi]; ring
  rw [rateOfProgress_def, hKf, hKr]
  ring

/-- Species production rate $\omega_i = \sum_{j=1}^{n_r} \nu_{ij} q_j$. -/
noncomputable def speciesProductionRate (mech : ReactionMechanism n_s)
    (y : State d n_s) (i : Fin n_s) : ℝ :=
  ∑ j : Fin mech.nr, netStoich mech i j * rateOfProgress mix mech y j

theorem speciesProductionRate_apply (mech : ReactionMechanism n_s)
    (y : State d n_s) (i : Fin n_s) :
    speciesProductionRate mix mech y i =
      ∑ j : Fin mech.nr, netStoich mech i j * rateOfProgress mix mech y j := rfl

/-- Chemical source vector $\mathcal{S}(y) = (0, \dots, 0, 0, \omega_1, \dots, \omega_{n_s})^T$
(Equation `eq:reacting-navier-stokes-source-term`). -/
noncomputable def chemicalSource (mech : ReactionMechanism n_s) (y : State d n_s) : State d n_s :=
  mkState (fun _ ↦ 0) 0 (speciesProductionRate mix mech y)

theorem chemicalSource_def (mech : ReactionMechanism n_s) (y : State d n_s) :
    chemicalSource mix mech y = mkState (fun _ ↦ 0) 0 (speciesProductionRate mix mech y) := rfl

@[simp]
theorem stateMomentum_chemicalSource (mech : ReactionMechanism n_s)
    (y : State d n_s) (k : Fin d) :
    stateMomentum (chemicalSource mix mech y) k = 0 := by
  rw [chemicalSource_def, stateMomentum_mkState]

@[simp]
theorem stateTotalEnergy_chemicalSource (mech : ReactionMechanism n_s) (y : State d n_s) :
    stateTotalEnergy (chemicalSource mix mech y) = 0 := by
  rw [chemicalSource_def, stateTotalEnergy_mkState]

@[simp]
theorem stateConc_chemicalSource (mech : ReactionMechanism n_s) (y : State d n_s) (i : Fin n_s) :
    stateConc (chemicalSource mix mech y) i = speciesProductionRate mix mech y i := by
  rw [chemicalSource_def, stateConc_mkState]

/-- Conservation of mass in chemical reactions: $\sum_{i=1}^{n_s} W_i \omega_i = 0$
(Equation `eq:chemical-reaction-mass-conservation`). -/
theorem chemicalSource_mass_conservation (mech : ReactionMechanism n_s)
    (hmass : IsMassConservingMechanism mix mech) (y : State d n_s) :
    ∑ i : Fin n_s, mix.W i * speciesProductionRate mix mech y i = 0 := by
  simp only [speciesProductionRate_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h1 : (∑ i : Fin n_s, mix.W i * (netStoich mech i j * rateOfProgress mix mech y j)) =
      (∑ i : Fin n_s, mix.W i * netStoich mech i j) * rateOfProgress mix mech y j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, hmass j, zero_mul]

end ChemicalKinetics

/-! ### 2. Concrete Reaction Rate Models (Sections 2.1.1–2.1.4) -/

section ReactionRateModels

variable {n_s : ℕ}

/-- Arrhenius forward rate constant $k_f(T) = A T^b \exp(-E / (R^0 T))$ (Section 2.1.1). -/
noncomputable def arrheniusKf (R0 A b E T : ℝ) : ℝ :=
  A * T ^ b * Real.exp (-E / (R0 * T))

theorem arrheniusKf_def (R0 A b E T : ℝ) :
    arrheniusKf R0 A b E T = A * T ^ b * Real.exp (-E / (R0 * T)) := rfl

theorem arrheniusKf_pos {R0 A b E T : ℝ} (hA : 0 < A) (hT : 0 < T) :
    0 < arrheniusKf R0 A b E T := by
  rw [arrheniusKf_def]
  exact mul_pos (mul_pos hA (Real.rpow_pos_of_pos hT b)) (Real.exp_pos _)

/-- Three-body collision prefactor $\alpha(C) = \sum_{i=1}^{n_s} \alpha_i C_i$ (Section 2.1.2). -/
def threeBodyPrefactor (eff : Fin n_s → ℝ) (C : Fin n_s → ℝ) : ℝ :=
  ∑ i : Fin n_s, eff i * C i

theorem threeBodyPrefactor_def (eff : Fin n_s → ℝ) (C : Fin n_s → ℝ) :
    threeBodyPrefactor eff C = ∑ i : Fin n_s, eff i * C i := rfl

theorem threeBodyPrefactor_pos {eff C : Fin n_s → ℝ} (heff : ∀ i, 0 < eff i)
    (hC : ∀ i, 0 ≤ C i) (hpos : ∃ i, 0 < C i) :
    0 < threeBodyPrefactor eff C := by
  obtain ⟨i₀, hi₀⟩ := hpos
  rw [threeBodyPrefactor_def]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (heff i).le (hC i))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (heff i₀) hi₀⟩

/-- Reduced pressure $P_r = \frac{k_0(T)}{k_\infty(T)} \sum_{i=1}^{n_s} \alpha_i C_i$
(Section 2.1.3, `subsec:fall-off-reactions`). -/
noncomputable def reducedPressure (k0 kInf : ℝ → ℝ) (eff : Fin n_s → ℝ) (T : ℝ)
    (C : Fin n_s → ℝ) : ℝ :=
  (k0 T / kInf T) * threeBodyPrefactor eff C

theorem reducedPressure_def (k0 kInf : ℝ → ℝ) (eff : Fin n_s → ℝ) (T : ℝ)
    (C : Fin n_s → ℝ) :
    reducedPressure k0 kInf eff T C = (k0 T / kInf T) * threeBodyPrefactor eff C := rfl

theorem reducedPressure_pos {k0 kInf : ℝ → ℝ} {eff : Fin n_s → ℝ} {T : ℝ} {C : Fin n_s → ℝ}
    (hk0 : 0 < k0 T) (hkInf : 0 < kInf T) (heff : ∀ i, 0 < eff i)
    (hC : ∀ i, 0 ≤ C i) (hpos : ∃ i, 0 < C i) :
    0 < reducedPressure k0 kInf eff T C := by
  rw [reducedPressure_def]
  exact mul_pos (div_pos hk0 hkInf) (threeBodyPrefactor_pos heff hC hpos)

/-- Lindemann fall-off factor $F = 1$ (Section 2.1.3). -/
def lindemannFalloffFactor : ℝ := 1

/-- Troe fall-off factor $F$ defined by
$\log F = \frac{\log F_{\mathrm{cent}}}{1 + [(\log P_r + c_1)/(c_2 - c_3 (\log P_r + c_1))]^2}$
for $F_{\mathrm{cent}} > 0$ (Section 2.1.3). -/
noncomputable def troeFalloffFactor (Fcent c1 c2 c3 Pr : ℝ) : ℝ :=
  Real.exp (Real.log Fcent / (1 + ((Real.log Pr + c1) / (c2 - c3 * (Real.log Pr + c1))) ^ 2))

theorem troeFalloffFactor_def (Fcent c1 c2 c3 Pr : ℝ) :
    troeFalloffFactor Fcent c1 c2 c3 Pr =
      Real.exp (Real.log Fcent /
        (1 + ((Real.log Pr + c1) / (c2 - c3 * (Real.log Pr + c1))) ^ 2)) := rfl

theorem troeFalloffFactor_pos (Fcent c1 c2 c3 Pr : ℝ) :
    0 < troeFalloffFactor Fcent c1 c2 c3 Pr :=
  Real.exp_pos _

/-- Pressure fall-off prefactor $\frac{P_r}{1 + P_r} F$ for Equation `eq:falloff-reaction`
(Section 2.1.3). -/
noncomputable def falloffPrefactor (Pr F : ℝ) : ℝ :=
  (Pr / (1 + Pr)) * F

theorem falloffPrefactor_def (Pr F : ℝ) :
    falloffPrefactor Pr F = (Pr / (1 + Pr)) * F := rfl

theorem falloffPrefactor_pos {Pr F : ℝ} (hPr : 0 < Pr) (hF : 0 < F) :
    0 < falloffPrefactor Pr F := by
  rw [falloffPrefactor_def]
  exact mul_pos (div_pos hPr (by linarith)) hF

/-- Chemically activated bimolecular reaction prefactor $\frac{1}{1 + P_r} F$
(Section 2.1.4). -/
noncomputable def bimolecularPrefactor (Pr F : ℝ) : ℝ :=
  (1 / (1 + Pr)) * F

theorem bimolecularPrefactor_def (Pr F : ℝ) :
    bimolecularPrefactor Pr F = (1 / (1 + Pr)) * F := rfl

theorem bimolecularPrefactor_pos {Pr F : ℝ} (hPr : 0 < Pr) (hF : 0 < F) :
    0 < bimolecularPrefactor Pr F := by
  rw [bimolecularPrefactor_def]
  exact mul_pos (div_pos one_pos (by linarith)) hF

/-- Constructs a multi-reaction Arrhenius `ReactionMechanism` (Section 2.1.1). -/
noncomputable def arrheniusMechanism (R0 : ℝ) (nr : ℕ) (nuF nuR : Fin n_s → Fin nr → ℕ)
    (A b E : Fin nr → ℝ) (hA : ∀ j, 0 < A j) : ReactionMechanism n_s where
  nr := nr
  nuF := nuF
  nuR := nuR
  kf j T := arrheniusKf R0 (A j) (b j) (E j) T
  prefactor _ _ _ := 1
  hkf j _ hT := arrheniusKf_pos (hA j) hT
  hprefactor _ _ _ _ _ _ := one_pos

/-- Constructs a three-body Arrhenius `ReactionMechanism` with positive efficiencies
$\alpha_{ij} > 0$ (Section 2.1.2). -/
noncomputable def threeBodyMechanism (R0 : ℝ) (nr : ℕ) (nuF nuR : Fin n_s → Fin nr → ℕ)
    (A b E : Fin nr → ℝ) (eff : Fin nr → Fin n_s → ℝ)
    (hA : ∀ j, 0 < A j) (heff : ∀ j i, 0 < eff j i) : ReactionMechanism n_s where
  nr := nr
  nuF := nuF
  nuR := nuR
  kf j T := arrheniusKf R0 (A j) (b j) (E j) T
  prefactor j _ C := threeBodyPrefactor (eff j) C
  hkf j _ hT := arrheniusKf_pos (hA j) hT
  hprefactor j _ _ _ hC hpos := threeBodyPrefactor_pos (heff j) hC hpos

/-- Constructs a pressure-dependent unimolecular/recombination fall-off `ReactionMechanism`
with Lindemann ($F = 1$) or Troe blending function (Equation `eq:falloff-reaction`, Section 2.1.3).
Here `kf = k_∞(T)` and `prefactor = (P_r / (1 + P_r)) * F(T, P_r)`. -/
noncomputable def falloffMechanism (R0 : ℝ) (nr : ℕ) (nuF nuR : Fin n_s → Fin nr → ℕ)
    (A0 b0 E0 AInf bInf EInf : Fin nr → ℝ) (eff : Fin nr → Fin n_s → ℝ)
    (blendF : Fin nr → ℝ → ℝ → ℝ)
    (hA0 : ∀ j, 0 < A0 j) (hAInf : ∀ j, 0 < AInf j)
    (heff : ∀ j i, 0 < eff j i) (hF : ∀ j T Pr, 0 < T → 0 < Pr → 0 < blendF j T Pr) :
    ReactionMechanism n_s where
  nr := nr
  nuF := nuF
  nuR := nuR
  kf j T := arrheniusKf R0 (AInf j) (bInf j) (EInf j) T
  prefactor j T C :=
    let Pr := reducedPressure (arrheniusKf R0 (A0 j) (b0 j) (E0 j))
      (arrheniusKf R0 (AInf j) (bInf j) (EInf j)) (eff j) T C
    falloffPrefactor Pr (blendF j T Pr)
  hkf j _ hT := arrheniusKf_pos (hAInf j) hT
  hprefactor j T C hT hC hpos := by
    have hPr : 0 < reducedPressure (arrheniusKf R0 (A0 j) (b0 j) (E0 j))
        (arrheniusKf R0 (AInf j) (bInf j) (EInf j)) (eff j) T C :=
      reducedPressure_pos (arrheniusKf_pos (hA0 j) hT) (arrheniusKf_pos (hAInf j) hT)
        (heff j) hC hpos
    exact falloffPrefactor_pos hPr (hF j T _ hT hPr)

/-- Constructs a chemically activated bimolecular `ReactionMechanism` (Section 2.1.4), with
`kf = k_0(T)` and `prefactor = (1 / (1 + P_r)) * F(T, P_r)`. -/
noncomputable def chemicallyActivatedMechanism (R0 : ℝ) (nr : ℕ)
    (nuF nuR : Fin n_s → Fin nr → ℕ)
    (A0 b0 E0 AInf bInf EInf : Fin nr → ℝ) (eff : Fin nr → Fin n_s → ℝ)
    (blendF : Fin nr → ℝ → ℝ → ℝ)
    (hA0 : ∀ j, 0 < A0 j) (hAInf : ∀ j, 0 < AInf j)
    (heff : ∀ j i, 0 < eff j i) (hF : ∀ j T Pr, 0 < T → 0 < Pr → 0 < blendF j T Pr) :
    ReactionMechanism n_s where
  nr := nr
  nuF := nuF
  nuR := nuR
  kf j T := arrheniusKf R0 (A0 j) (b0 j) (E0 j) T
  prefactor j T C :=
    let Pr := reducedPressure (arrheniusKf R0 (A0 j) (b0 j) (E0 j))
      (arrheniusKf R0 (AInf j) (bInf j) (EInf j)) (eff j) T C
    bimolecularPrefactor Pr (blendF j T Pr)
  hkf j _ hT := arrheniusKf_pos (hA0 j) hT
  hprefactor j T C hT hC hpos := by
    have hPr : 0 < reducedPressure (arrheniusKf R0 (A0 j) (b0 j) (E0 j))
        (arrheniusKf R0 (AInf j) (bInf j) (EInf j)) (eff j) T C :=
      reducedPressure_pos (arrheniusKf_pos (hA0 j) hT) (arrheniusKf_pos (hAInf j) hT)
        (heff j) hC hpos
    exact bimolecularPrefactor_pos hPr (hF j T _ hT hPr)

end ReactionRateModels

end Papers.arxiv_2211_16254
