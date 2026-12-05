module

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2211_16254.Thermodynamics
public import Papers.arxiv_2211_16254.ChemicalKinetics
public import Papers.arxiv_2211_16254.ShiftedEnergyConcavity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Function

/-!
# Admissible Domains, Entropy Variables, and Entropy Potentials

Formalizes the admissible state domains, standard entropy variables
$\mathsf{v}(y) = (\partial U / \partial y)^T$, entropy and entropy-flux potentials
$(\mathcal{U}, \mathcal{F}^p)$ (Section 4, line 797), and nonpositivity of chemical entropy
production $\mathcal{S}(y) \cdot \mathsf{v}(y) \le 0$ (Section 4.2 and Section 6.3.2) of
Eric J. Ching, Ryan F. Johnson, and Andrew D. Kercher, *"Positivity-preserving and entropy-bounded
discontinuous Galerkin method for the chemically reacting, compressible Euler equations. Part I: The
one-dimensional case"* (`arXiv:2211.16254`, *J. Comput. Phys.* 505 (2024) 112881) under standard
Lean axioms.

## Main declarations

* `IsAdmissibleState`, `convex_isAdmissibleState`, `IsStrictAdmissibleState`,
  `convex_isStrictAdmissibleState`: boundary-inclusive ($C_i \ge 0, \rho > 0, \rho u^* > 0$) and
  strict interior ($C_i > 0, \rho > 0, \rho u^* > 0$) thermodynamic state domains and their
  convexity.
* `entropyVars`, `entropyPotential`, `entropyPotential_eq`, `entropyFluxPotential`,
  `entropyFluxPotential_eq`: standard entropy variables $\mathsf{v}(y)$ for $U = -\rho s$,
  entropy potential $\mathcal{U}(y) = R^0 \sum_i C_i$, and entropy flux potential
  $\mathcal{F}_k^p(y) = R^0 v_k \sum_i C_i$.
* `chemicalSource_dot_entropyVars_nonpos`: nonpositivity of mathematical entropy production due to
  chemical reactions for $U = -\rho s$.

## Source correspondence

* `manuscript_pt1.tex`:
  - Section 4 (, line 797), Section 4.2 (lines 955–962),
    and Section 6.3.1 (line 2111): `entropyVars`, `entropyPotential`, `entropyFluxPotential`.
  - Section 4.2,
    Eq.:
    `chemicalSource_dot_entropyVars_nonpos`.
  - Section 6.3.1 (line 2111): `entropyPotential_eq`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2211_16254

/-! ### 1. Admissible State Domains and Convexity -/

section AdmissibleDomains

variable {d n_s : ℕ} (mix : ThermallyPerfectMixture n_s)

/-- Boundary-inclusive physically admissible state domain
$\{y \mid C_i \ge 0,\; \rho > 0,\; \rho u^* > 0\}$. -/
def IsAdmissibleState (y : State d n_s) : Prop :=
  (∀ i, 0 ≤ stateConc y i) ∧ 0 < density mix y ∧ 0 < shiftedInternalEnergyDensity mix y

@[simp]
theorem isAdmissibleState_iff (y : State d n_s) :
    IsAdmissibleState mix y ↔
      (∀ i, 0 ≤ stateConc y i) ∧ 0 < density mix y ∧ 0 < shiftedInternalEnergyDensity mix y :=
  Iff.rfl

theorem IsAdmissibleState.temperature_pos {y : State d n_s} (hy : IsAdmissibleState mix y) :
    0 < temperature mix y :=
  temperature_pos_of_admissible mix hy.1 hy.2.1 hy.2.2

/-- The boundary-inclusive admissible state domain is convex. -/
theorem convex_isAdmissibleState :
    Convex ℝ {y : State d n_s | IsAdmissibleState mix y} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · simp only [stateConc_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hy₁.1 i)) (mul_nonneg hb (hy₂.1 i))
  · exact convex_density_pos mix hy₁.2.1 hy₂.2.1 ha hb hab
  · have hcomb := (concaveOn_shiftedInternalEnergyDensity mix).2 hy₁.2.1 hy₂.2.1 ha hb hab
    have hpos : 0 < a • shiftedInternalEnergyDensity mix y₁ +
        b • shiftedInternalEnergyDensity mix y₂ := by
      simp only [smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | hapos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hy₂.2.2
      · exact add_pos_of_pos_of_nonneg (mul_pos hapos hy₁.2.2) (mul_nonneg hb hy₂.2.2.le)
    exact hpos.trans_le hcomb

/-- Strict interior admissible state domain $\{y \mid C_i > 0,\; \rho > 0,\; \rho u^* > 0\}$. -/
def IsStrictAdmissibleState (y : State d n_s) : Prop :=
  (∀ i, 0 < stateConc y i) ∧ 0 < density mix y ∧ 0 < shiftedInternalEnergyDensity mix y

@[simp]
theorem isStrictAdmissibleState_iff (y : State d n_s) :
    IsStrictAdmissibleState mix y ↔
      (∀ i, 0 < stateConc y i) ∧ 0 < density mix y ∧ 0 < shiftedInternalEnergyDensity mix y :=
  Iff.rfl

theorem IsStrictAdmissibleState.isAdmissibleState {y : State d n_s}
    (hy : IsStrictAdmissibleState mix y) : IsAdmissibleState mix y :=
  ⟨fun i ↦ (hy.1 i).le, hy.2.1, hy.2.2⟩

/-- For any mixture with $n_s \ge 1$, positivity of all species concentrations $C_i > 0$ and
shifted internal energy $\rho u^* > 0$ automatically implies `IsStrictAdmissibleState`. -/
theorem isStrictAdmissibleState_of_conc_pos [NeZero n_s] {y : State d n_s}
    (hC : ∀ i, 0 < stateConc y i) (hu : 0 < shiftedInternalEnergyDensity mix y) :
    IsStrictAdmissibleState mix y := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin n_s))
  exact ⟨hC, density_pos_of_exists_pos mix (fun i ↦ (hC i).le) ⟨i₀, hC i₀⟩, hu⟩

/-- The strict interior admissible domain is convex. -/
theorem convex_isStrictAdmissibleState :
    Convex ℝ {y : State d n_s | IsStrictAdmissibleState mix y} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨fun i ↦ ?_, convex_density_pos mix hy₁.2.1 hy₂.2.1 ha hb hab, ?_⟩
  · simp only [stateConc_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | hapos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa [stateConc_apply] using hy₂.1 i
    · exact add_pos_of_pos_of_nonneg (mul_pos hapos (hy₁.1 i)) (mul_nonneg hb (hy₂.1 i).le)
  · have hcomb := (concaveOn_shiftedInternalEnergyDensity mix).2 hy₁.2.1 hy₂.2.1 ha hb hab
    have hpos : 0 < a • shiftedInternalEnergyDensity mix y₁ +
        b • shiftedInternalEnergyDensity mix y₂ := by
      simp only [smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | hapos
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hy₂.2.2
      · exact add_pos_of_pos_of_nonneg (mul_pos hapos hy₁.2.2) (mul_nonneg hb hy₂.2.2.le)
    exact hpos.trans_le hcomb

end AdmissibleDomains

/-! ### 2. Entropy Variables and Entropy / Entropy-Flux Potentials -/

section EntropyVariablesAndPotentials

variable {d n_s : ℕ} (mix : ThermallyPerfectMixture n_s)

/-- Standard entropy variables $\mathsf{v}(y) = (\partial U / \partial y)^T$ associated with the
mathematical entropy $U(y) = -\rho s(y)$:
$\mathsf{v}(y) = \bigl(v_1/T, \dots, v_d/T, -1/T,
[W_i (g_i - \tfrac{1}{2}|v|^2)/T]_{i=1}^{n_s}\bigr)^T$. -/
noncomputable def entropyVars (y : State d n_s) : State d n_s :=
  let T := temperature mix y
  let halfVSq := (1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y k ^ 2
  mkState
    (fun k ↦ velocity mix y k / T)
    (-T⁻¹)
    (fun i ↦ mix.W i * ((speciesGibbs mix y i - halfVSq) / T))

theorem entropyVars_def (y : State d n_s) :
    entropyVars mix y =
      mkState
        (fun k ↦ velocity mix y k / temperature mix y)
        (-(temperature mix y)⁻¹)
        (fun i ↦ mix.W i *
          ((speciesGibbs mix y i - (1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y k ^ 2) /
            temperature mix y)) := by rfl

@[simp]
theorem stateMomentum_entropyVars (y : State d n_s) (k : Fin d) :
    stateMomentum (entropyVars mix y) k = velocity mix y k / temperature mix y := by
  simp [entropyVars_def]

@[simp]
theorem stateTotalEnergy_entropyVars (y : State d n_s) :
    stateTotalEnergy (entropyVars mix y) = -(temperature mix y)⁻¹ := by
  simp [entropyVars_def]

@[simp]
theorem stateConc_entropyVars (y : State d n_s) (i : Fin n_s) :
    stateConc (entropyVars mix y) i =
      mix.W i *
        ((speciesGibbs mix y i - (1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y k ^ 2) /
          temperature mix y) := by
  simp [entropyVars_def]

/-- Entropy potential $\mathcal{U}(y) = \mathsf{v}(y) \cdot y - U(y)$ (Section 4, line 797). -/
noncomputable def entropyPotential (y : State d n_s) : ℝ :=
  entropyVars mix y ⬝ᵥ y - mathEntropy mix y

theorem entropyPotential_def (y : State d n_s) :
    entropyPotential mix y = entropyVars mix y ⬝ᵥ y - mathEntropy mix y := by rfl

/-- Closed-form representation of the entropy potential $\mathcal{U}(y) = \sum_{i=1}^{n_s}
\rho_i R_i = R^0 \sum_{i=1}^{n_s} C_i$ on the admissible thermodynamic domain. -/
theorem entropyPotential_eq {y : State d n_s}
    (hC : ∀ i, 0 ≤ stateConc y i) (hρ : 0 < density mix y)
    (hustar : 0 < shiftedInternalEnergyDensity mix y) :
    entropyPotential mix y = mix.R0 * ∑ i : Fin n_s, stateConc y i := by
  have hT : 0 < temperature mix y := temperature_pos_of_admissible mix hC hρ hustar
  have hTne : temperature mix y ≠ 0 := hT.ne'
  have hρne : density mix y ≠ 0 := hρ.ne'
  rw [entropyPotential_def, state_dotProduct_eq, mathEntropy_def, volumetricEntropy_def]
  simp only [stateMomentum_entropyVars, stateTotalEnergy_entropyVars, stateConc_entropyVars,
    sub_neg_eq_add]
  have hmom :
      (∑ k : Fin d, velocity mix y k / temperature mix y * stateMomentum y k) =
        (∑ k : Fin d, stateMomentum y k ^ 2) / (density mix y * temperature mix y) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [velocity_apply]
    field_simp [hρne, hTne]
  have hconc :
      (∑ i : Fin n_s,
        mix.W i *
          ((speciesGibbs mix y i - (1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y k ^ 2) /
            temperature mix y) * stateConc y i) =
      (∑ i : Fin n_s, partialDensity mix y i * speciesEnthalpy mix i (temperature mix y)) /
        temperature mix y -
        (∑ i : Fin n_s, partialDensity mix y i * speciesEntropy mix y i) -
        (∑ k : Fin d, stateMomentum y k ^ 2) / (2 * density mix y * temperature mix y) := by
    have hsplit : ∀ i : Fin n_s,
        mix.W i *
          ((speciesGibbs mix y i - (1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y k ^ 2) /
            temperature mix y) * stateConc y i =
        partialDensity mix y i * speciesEnthalpy mix i (temperature mix y) / temperature mix y -
          partialDensity mix y i * speciesEntropy mix y i -
          partialDensity mix y i * ((1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y k ^ 2) /
            temperature mix y := fun i ↦ by
      rw [partialDensity_apply, speciesGibbs_apply]
      field_simp [hTne]
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul,
      partialDensity_apply, ← density_apply]
    congr 1
    have hvel : (∑ k : Fin d, velocity mix y k ^ 2) =
        (∑ k : Fin d, stateMomentum y k ^ 2) / density mix y ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [velocity_apply, div_pow]
    rw [hvel]
    field_simp [hρne, hTne]
  have hint :
      (∑ i : Fin n_s, partialDensity mix y i * speciesEnthalpy mix i (temperature mix y)) -
        internalEnergyDensity mix y =
      mix.R0 * temperature mix y * ∑ i : Fin n_s, stateConc y i := by
    rw [internalEnergyDensity_eq_sum mix hC hρ hustar, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [speciesInternalEnergy_def, partialDensity_apply]
    have hWR : mix.W i * speciesGasConst mix i = mix.R0 := weight_mul_speciesGasConst mix i
    calc mix.W i * stateConc y i * speciesEnthalpy mix i (temperature mix y) -
          mix.W i * stateConc y i *
            (speciesEnthalpy mix i (temperature mix y) -
              speciesGasConst mix i * temperature mix y)
        = (mix.W i * speciesGasConst mix i) * temperature mix y * stateConc y i := by ring
      _ = mix.R0 * temperature mix y * stateConc y i := by rw [hWR]
  rw [hmom, hconc]
  rw [internalEnergyDensity_def, kineticEnergyDensity_def] at hint
  have heq :
      (∑ k : Fin d, stateMomentum y k ^ 2) / (density mix y * temperature mix y) +
        -(temperature mix y)⁻¹ * stateTotalEnergy y +
        ((∑ i : Fin n_s, partialDensity mix y i * speciesEnthalpy mix i (temperature mix y)) /
            temperature mix y -
          ∑ i : Fin n_s, partialDensity mix y i * speciesEntropy mix y i -
          (∑ k : Fin d, stateMomentum y k ^ 2) / (2 * density mix y * temperature mix y)) +
        ∑ i : Fin n_s, partialDensity mix y i * speciesEntropy mix y i =
      ((∑ i : Fin n_s, partialDensity mix y i * speciesEnthalpy mix i (temperature mix y)) -
        (stateTotalEnergy y -
          (∑ k : Fin d, stateMomentum y k ^ 2) / (2 * density mix y))) / temperature mix y := by
    field_simp [hρne, hTne]
    ring
  rw [heq, hint, mul_comm mix.R0 (temperature mix y), mul_assoc, mul_div_cancel_left₀ _ hTne]

/-- Spatial entropy flux potential $\mathcal{F}_k^p(y) = \mathsf{v}(y) \cdot \mathcal{F}_k^c(y) -
\mathcal{F}_k^s(y)$ (Section 4, line 797). -/
noncomputable def entropyFluxPotential (k : Fin d) (y : State d n_s) : ℝ :=
  entropyVars mix y ⬝ᵥ convectiveFlux mix k y - entropyFlux mix k y

theorem entropyFluxPotential_def (k : Fin d) (y : State d n_s) :
    entropyFluxPotential mix k y =
      entropyVars mix y ⬝ᵥ convectiveFlux mix k y - entropyFlux mix k y := by rfl

/-- Closed-form representation of the spatial entropy flux potential
$\mathcal{F}_k^p(y) = R^0 v_k \sum_{i=1}^{n_s} C_i$ on the admissible thermodynamic domain. -/
theorem entropyFluxPotential_eq (k : Fin d) {y : State d n_s}
    (hC : ∀ i, 0 ≤ stateConc y i) (hρ : 0 < density mix y)
    (hustar : 0 < shiftedInternalEnergyDensity mix y) :
    entropyFluxPotential mix k y =
      mix.R0 * velocity mix y k * ∑ i : Fin n_s, stateConc y i := by
  have hT : 0 < temperature mix y := temperature_pos_of_admissible mix hC hρ hustar
  have hTne : temperature mix y ≠ 0 := hT.ne'
  have hU := entropyPotential_eq mix hC hρ hustar
  rw [entropyPotential_def, state_dotProduct_eq] at hU
  simp only [stateMomentum_entropyVars, stateTotalEnergy_entropyVars,
    stateConc_entropyVars] at hU
  rw [entropyFluxPotential_def, entropyFlux_def, state_dotProduct_eq]
  simp only [stateMomentum_entropyVars, stateTotalEnergy_entropyVars, stateConc_entropyVars,
    stateMomentum_convectiveFlux, stateTotalEnergy_convectiveFlux, stateConc_convectiveFlux]
  have hmom :
      (∑ l : Fin d,
        velocity mix y l / temperature mix y *
          (density mix y * velocity mix y k * velocity mix y l +
            if l = k then pressure mix y else 0)) =
      velocity mix y k *
        (∑ l : Fin d, velocity mix y l / temperature mix y * stateMomentum y l) +
        velocity mix y k * pressure mix y / temperature mix y := by
    have hsplit : ∀ l : Fin d,
        velocity mix y l / temperature mix y *
          (density mix y * velocity mix y k * velocity mix y l +
            if l = k then pressure mix y else 0) =
        velocity mix y k * (velocity mix y l / temperature mix y * stateMomentum y l) +
          if l = k then velocity mix y k * pressure mix y / temperature mix y else 0 := fun l ↦ by
      rw [velocity_apply, velocity_apply]
      split_ifs with hlk
      · subst hlk; field_simp [hTne, hρ.ne']
      · field_simp [hTne, hρ.ne']; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  have hconc :
      (∑ i : Fin n_s,
        mix.W i *
          ((speciesGibbs mix y i - (1 / 2 : ℝ) * ∑ l : Fin d, velocity mix y l ^ 2) /
            temperature mix y) *
          (velocity mix y k * stateConc y i)) =
      velocity mix y k *
        ∑ i : Fin n_s,
          mix.W i *
            ((speciesGibbs mix y i - (1 / 2 : ℝ) * ∑ l : Fin d, velocity mix y l ^ 2) /
              temperature mix y) *
            stateConc y i := by
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmom, hconc]
  have hpres : velocity mix y k * pressure mix y / temperature mix y =
      mix.R0 * velocity mix y k * ∑ i : Fin n_s, stateConc y i := by
    rw [pressure_def]
    field_simp [hTne]
  have hrest :
      velocity mix y k *
        (∑ l : Fin d, velocity mix y l / temperature mix y * stateMomentum y l) +
        -(temperature mix y)⁻¹ * (velocity mix y k * (stateTotalEnergy y + pressure mix y)) +
        velocity mix y k *
          (∑ i : Fin n_s,
            mix.W i *
              ((speciesGibbs mix y i - (1 / 2 : ℝ) * ∑ l : Fin d, velocity mix y l ^ 2) /
                temperature mix y) *
              stateConc y i) -
        mathEntropy mix y * velocity mix y k =
      velocity mix y k *
        ((∑ l : Fin d, velocity mix y l / temperature mix y * stateMomentum y l) +
          -(temperature mix y)⁻¹ * stateTotalEnergy y +
          (∑ i : Fin n_s,
            mix.W i *
              ((speciesGibbs mix y i - (1 / 2 : ℝ) * ∑ l : Fin d, velocity mix y l ^ 2) /
                temperature mix y) *
              stateConc y i) -
          mathEntropy mix y -
          pressure mix y / temperature mix y) := by
    ring
  calc
    velocity mix y k *
        (∑ l : Fin d, velocity mix y l / temperature mix y * stateMomentum y l) +
        velocity mix y k * pressure mix y / temperature mix y +
        -(temperature mix y)⁻¹ * (velocity mix y k * (stateTotalEnergy y + pressure mix y)) +
        velocity mix y k *
          (∑ i : Fin n_s,
            mix.W i *
              ((speciesGibbs mix y i - (1 / 2 : ℝ) * ∑ l : Fin d, velocity mix y l ^ 2) /
                temperature mix y) *
              stateConc y i) -
        mathEntropy mix y * velocity mix y k
      = velocity mix y k * pressure mix y / temperature mix y +
          (velocity mix y k *
            (∑ l : Fin d, velocity mix y l / temperature mix y * stateMomentum y l) +
            -(temperature mix y)⁻¹ * (velocity mix y k * (stateTotalEnergy y + pressure mix y)) +
            velocity mix y k *
              (∑ i : Fin n_s,
                mix.W i *
                  ((speciesGibbs mix y i - (1 / 2 : ℝ) * ∑ l : Fin d, velocity mix y l ^ 2) /
                    temperature mix y) *
                  stateConc y i) -
            mathEntropy mix y * velocity mix y k) := by ring
    _ = mix.R0 * velocity mix y k * ∑ i : Fin n_s, stateConc y i +
          velocity mix y k *
            (mix.R0 * (∑ i : Fin n_s, stateConc y i) -
              (mix.R0 * temperature mix y * ∑ i : Fin n_s, stateConc y i) /
                temperature mix y) := by
          rw [hpres, hrest, hU, pressure_def]
    _ = mix.R0 * velocity mix y k * ∑ i : Fin n_s, stateConc y i := by
          field_simp [hTne]; ring

/-- Nonpositivity of the mathematical entropy production due to chemical reactions for
$U(y) = -\rho s(y)$: $\mathcal{S}(y) \cdot \mathsf{v}(y) \le 0$ (Sections 4.2 and 6.3.2). -/
theorem chemicalSource_dot_entropyVars_nonpos (mech : ReactionMechanism n_s)
    (hmass : IsMassConservingMechanism mix mech) {y : State d n_s}
    (hC : ∀ i, 0 < stateConc y i) (hρ : 0 < density mix y)
    (hustar : 0 < shiftedInternalEnergyDensity mix y) :
    chemicalSource mix mech y ⬝ᵥ entropyVars mix y ≤ 0 := by
  have hT : 0 < temperature mix y :=
    temperature_pos_of_admissible mix (fun i ↦ (hC i).le) hρ hustar
  have hTne : temperature mix y ≠ 0 := hT.ne'
  have hR0ne : mix.R0 ≠ 0 := mix.hR0.ne'
  rw [state_dotProduct_eq]
  simp only [stateMomentum_chemicalSource, zero_mul, Finset.sum_const_zero,
    stateTotalEnergy_chemicalSource, add_zero, stateConc_chemicalSource, stateConc_entropyVars]
  have hsplit :
      (∑ i : Fin n_s,
        speciesProductionRate mix mech y i *
          (mix.W i *
            ((speciesGibbs mix y i - (1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y k ^ 2) /
              temperature mix y))) =
      (∑ i : Fin n_s,
        mix.W i * speciesProductionRate mix mech y i *
          (speciesGibbs mix y i / temperature mix y)) -
        ((1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y k ^ 2) / temperature mix y *
          (∑ i : Fin n_s, mix.W i * speciesProductionRate mix mech y i) := by
    conv_rhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsplit, chemicalSource_mass_conservation mix mech hmass y, mul_zero, sub_zero]
  have hreac :
      (∑ i : Fin n_s,
        mix.W i * speciesProductionRate mix mech y i *
          (speciesGibbs mix y i / temperature mix y)) =
      -mix.R0 *
        ∑ j : Fin mech.nr,
          mech.prefactor j (temperature mix y) (stateConc y) * symmetricRateConst mix mech y j *
            ((∑ i : Fin n_s, (mech.nuF i j : ℝ) * mix.W i * reducedChemPotential mix y i) -
              (∑ i : Fin n_s, (mech.nuR i j : ℝ) * mix.W i * reducedChemPotential mix y i)) *
            (Real.exp (∑ i : Fin n_s,
                (mech.nuF i j : ℝ) * mix.W i * reducedChemPotential mix y i) -
              Real.exp (∑ i : Fin n_s,
                (mech.nuR i j : ℝ) * mix.W i * reducedChemPotential mix y i)) := by
    simp only [speciesProductionRate_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rateOfProgress_eq_symmetric mix mech hC hT j]
    have hterm_i : ∀ i : Fin n_s,
        mix.W i * (netStoich mech i j *
          (mech.prefactor j (temperature mix y) (stateConc y) * symmetricRateConst mix mech y j *
            (Real.exp (∑ i' : Fin n_s,
                (mech.nuF i' j : ℝ) * mix.W i' * reducedChemPotential mix y i') -
              Real.exp (∑ i' : Fin n_s,
                (mech.nuR i' j : ℝ) * mix.W i' * reducedChemPotential mix y i')))) *
          (speciesGibbs mix y i / temperature mix y) =
        (-mix.R0 *
          (mech.prefactor j (temperature mix y) (stateConc y) * symmetricRateConst mix mech y j *
            (Real.exp (∑ i' : Fin n_s,
                (mech.nuF i' j : ℝ) * mix.W i' * reducedChemPotential mix y i') -
              Real.exp (∑ i' : Fin n_s,
                (mech.nuR i' j : ℝ) * mix.W i' * reducedChemPotential mix y i')))) *
          ((mech.nuF i j : ℝ) * mix.W i * reducedChemPotential mix y i -
            (mech.nuR i j : ℝ) * mix.W i * reducedChemPotential mix y i) := fun i ↦ by
      rw [netStoich_apply, reducedChemPotential_apply]
      field_simp [hTne, hR0ne]
      ring
    simp_rw [hterm_i, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  rw [hreac]
  have hsum_nonneg :
      0 ≤ ∑ j : Fin mech.nr,
        mech.prefactor j (temperature mix y) (stateConc y) * symmetricRateConst mix mech y j *
          ((∑ i : Fin n_s, (mech.nuF i j : ℝ) * mix.W i * reducedChemPotential mix y i) -
            (∑ i : Fin n_s, (mech.nuR i j : ℝ) * mix.W i * reducedChemPotential mix y i)) *
          (Real.exp (∑ i : Fin n_s,
              (mech.nuF i j : ℝ) * mix.W i * reducedChemPotential mix y i) -
            Real.exp (∑ i : Fin n_s,
              (mech.nuR i j : ℝ) * mix.W i * reducedChemPotential mix y i)) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hpre : 0 < mech.prefactor j (temperature mix y) (stateConc y) := by
      by_cases hns : 0 < n_s
      · exact mech.hprefactor j (temperature mix y) (stateConc y) hT
          (fun i ↦ (hC i).le) ⟨⟨0, hns⟩, hC ⟨0, hns⟩⟩
      · have hns0 : n_s = 0 := by omega
        subst hns0
        simp [density_apply] at hρ
    have hks : 0 < symmetricRateConst mix mech y j := symmetricRateConst_pos mix mech hT j
    set a := ∑ i : Fin n_s, (mech.nuF i j : ℝ) * mix.W i * reducedChemPotential mix y i
    set b := ∑ i : Fin n_s, (mech.nuR i j : ℝ) * mix.W i * reducedChemPotential mix y i
    have hmon : 0 ≤ (a - b) * (Real.exp a - Real.exp b) := by
      rcases le_total a b with hab | hba
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
          (sub_nonpos.mpr (Real.exp_le_exp.mpr hab))
      · exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr (Real.exp_le_exp.mpr hba))
    simpa [mul_assoc] using mul_nonneg (mul_nonneg hpre.le hks.le) hmon
  nlinarith [mix.hR0]

end EntropyVariablesAndPotentials

end Papers.arxiv_2211_16254
