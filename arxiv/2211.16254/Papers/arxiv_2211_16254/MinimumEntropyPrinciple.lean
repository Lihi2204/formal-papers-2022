module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric J. Ching, Ryan F. Johnson, Andrew D.
   Kercher, "Positivity-preserving and entropy-bounded discontinuous Galerkin method for the
   chemically reacting, compressible Euler equations. Part I: The one-dimensional case",
   arXiv:2211.16254, https://arxiv.org/abs/2211.16254, DOI:
   https://doi.org/10.1016/j.jcp.2024.112881. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2211_16254.Thermodynamics
public import Papers.arxiv_2211_16254.ChemicalKinetics
public import Papers.arxiv_2211_16254.EntropyVariables

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2211_16254.SpecificEntropyLemmas

/-!
# Minimum Entropy Principle for the Reacting Multicomponent Euler Equations

Formalizes Section 4, Section 4.1, Section 4.2, and Remark 8 (irreversible-reaction entropy
violation) of Eric J. Ching, Ryan F. Johnson, and Andrew D. Kercher, *"Positivity-preserving and
entropy-bounded discontinuous Galerkin method for the chemically reacting, compressible Euler
equations. Part I: The one-dimensional case"* (`arXiv:2211.16254`, *J. Comput. Phys.* 505 (2024)
112881) under standard Lean axioms.

## Main declarations

* `partialTimeDeriv`, `partialSpaceDeriv`, `materialDeriv`, `spatialDiv`: spacetime partial,
  material, and divergence differential operators on $\mathbb{R} \times \mathbb{R}^d$.
* `differentiableAt_temperature_comp`, `gibbs_relation_curve`, `gibbs_relation_materialDeriv`:
  differentiability of implicit mixture temperature $T(\gamma(\tau))$ and the differential Gibbs
  relation $T\,ds = du - \sum_i g_i\,dY_i - (P/\rho^2)\,d\rho$ along differentiable state curves
  and smooth spacetime fields.
* `specificEntropy_material_deriv_eq_zero`, `volumetricEntropy_transport_eq_zero`: smooth
  spacetime transport equations $Ds/Dt = 0$ and $\partial(\rho s)/\partial t + \nabla\cdot(\rho s v)
  = 0$ from the Gibbs relation (Eq. ).
* `gaussianKernel`, `gaussianKernel_pos`, `integral_gaussianKernel`: Gaussian mollifier
  $g_\epsilon(\mathfrak{s}) = (\epsilon\sqrt{\pi})^{-1}\exp(-\mathfrak{s}^2/\epsilon^2)$.
* `mollifiedCutoff`, `mollifiedCutoff_eq_sub`, `hasDerivAt_mollifiedCutoff`,
  `deriv_mollifiedCutoff_pos`, `hasDerivAt_mollifiedCutoff_deriv`,
  `mollifiedCutoff_secondDeriv_neg`, `abs_mollifiedCutoff_sub_le`, `tendsto_mollifiedCutoff`:
  smooth mollified cutoff
  $f_\epsilon(s) = \int \min(s - s_0 - \mathfrak{s}, 0)\,g_\epsilon(\mathfrak{s})\,d\mathfrak{s}$,
  with $f_\epsilon' > 0$, $f_\epsilon'' < 0$, and uniform convergence $f_\epsilon \to f_0$.
* `cone_entropy_cutoff_integral_nonneg`, `ae_ge_of_integral_density_mul_cutoff_nonneg`,
  `cone_minimum_entropy_principle`: Tadmor–Gouasmi truncated-cone minimum entropy principle
  (Eqs.  and ).
* `generalizedEntropyVars`, `generalizedEntropyVars_dot_chemicalSource_eq`,
  `generalizedEntropyVars_dot_chemicalSource_nonpos`: generalized entropy variables for
  $U = -\rho f(s)$ and nonpositivity of chemical entropy production $\mathcal{S} \cdot \mathsf{v}
  \le 0$ for $df/ds \ge 0$
  (Eq. ).
* `irreversibleChemicalSource`, `irreversible_reaction_entropy_violation_witness`,
  `irreversible_two_reaction_entropy_violation_witness`: Remark 8 counterexamples showing that
  irreversible forward reaction approximations without detailed balance can yield
  $\mathcal{S}^{\mathrm{irrev}} \cdot \mathsf{v} > 0$.

## Source correspondence

* `manuscript_pt1.tex`:
  - Section 4, lines 806–829:
    `specificEntropy_material_deriv_eq_zero`, `volumetricEntropy_transport_eq_zero`.
  - Section 4.1, lines 861–925:
    `gaussianKernel`, `mollifiedCutoff`, `hasDerivAt_mollifiedCutoff`,
    `hasDerivAt_mollifiedCutoff_deriv`, `abs_mollifiedCutoff_sub_le`, `tendsto_mollifiedCutoff`,
    `cone_entropy_cutoff_integral_nonneg`, `cone_minimum_entropy_principle`.
  - Section 4.2, lines 952–1030:
    `generalizedEntropyVars`, `generalizedEntropyVars_dot_chemicalSource_eq`,
    `generalizedEntropyVars_dot_chemicalSource_nonpos`.
  - Section 6.3.2, Remark 8 (lines 2337–2349): `irreversibleChemicalSource`,
    `irreversible_reaction_entropy_violation_witness`,
    `irreversible_two_reaction_entropy_violation_witness`.
-/

public section

open Filter Set MeasureTheory
open scoped BigOperators Topology Matrix

namespace Papers.arxiv_2211_16254

/-! ### 1. Smooth Entropy Transport Equations (Section 4) -/

section SmoothTransport

variable {d n_s : ℕ}

/-- Time partial derivative $\partial_t f(t, x)$ of a scalar spacetime field
$f : \mathbb{R} \to \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def partialTimeDeriv (f : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv (fun τ ↦ f τ x) t

theorem partialTimeDeriv_def (f : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    partialTimeDeriv f t x = deriv (fun τ ↦ f τ x) t := by rfl

/-- Spatial partial derivative $\partial_{x_k} f(t, x)$ along coordinate $k \in \mathrm{Fin}\,d$. -/
noncomputable def partialSpaceDeriv (f : ℝ → (Fin d → ℝ) → ℝ) (k : Fin d) (t : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  deriv (fun ξ ↦ f t (Function.update x k ξ)) (x k)

theorem partialSpaceDeriv_def (f : ℝ → (Fin d → ℝ) → ℝ) (k : Fin d) (t : ℝ) (x : Fin d → ℝ) :
    partialSpaceDeriv f k t x = deriv (fun ξ ↦ f t (Function.update x k ξ)) (x k) := by rfl

/-- Material derivative $Df/Dt = \partial_t f + \sum_{k=1}^d v_k \partial_{x_k} f$ along a
velocity vector $v \in \mathbb{R}^d$. -/
noncomputable def materialDeriv (v : Fin d → ℝ) (f : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  partialTimeDeriv f t x + ∑ k : Fin d, v k * partialSpaceDeriv f k t x

theorem materialDeriv_def (v : Fin d → ℝ) (f : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    materialDeriv v f t x =
      partialTimeDeriv f t x + ∑ k : Fin d, v k * partialSpaceDeriv f k t x := by rfl

/-- Spatial divergence $\nabla \cdot F = \sum_{k=1}^d \partial_{x_k} F_k$ of a spacetime vector
field $F : \mathrm{Fin}\,d \to \mathbb{R} \to \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def spatialDiv (F : Fin d → ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, partialSpaceDeriv (F k) k t x

theorem spatialDiv_def (F : Fin d → ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    spatialDiv F t x = ∑ k : Fin d, partialSpaceDeriv (F k) k t x := by rfl

private theorem differentiableAt_partialDensity_comp (mix : ThermallyPerfectMixture n_s)
    {γ : ℝ → State d n_s} {τ₀ : ℝ} (hγ : DifferentiableAt ℝ γ τ₀) (i : Fin n_s) :
    DifferentiableAt ℝ (fun τ ↦ partialDensity mix (γ τ) i) τ₀ :=
  ((differentiableAt_pi.mp hγ) ⟨d + 1 + (i : ℕ), by omega⟩).const_mul (mix.W i)

private theorem differentiableAt_density_comp (mix : ThermallyPerfectMixture n_s)
    {γ : ℝ → State d n_s} {τ₀ : ℝ} (hγ : DifferentiableAt ℝ γ τ₀) :
    DifferentiableAt ℝ (fun τ ↦ density mix (γ τ)) τ₀ :=
  DifferentiableAt.fun_sum fun i _ ↦ differentiableAt_partialDensity_comp mix hγ i

private theorem differentiableAt_internalEnergyDensity_comp (mix : ThermallyPerfectMixture n_s)
    {γ : ℝ → State d n_s} {τ₀ : ℝ} (hρ : density mix (γ τ₀) ≠ 0)
    (hγ : DifferentiableAt ℝ γ τ₀) :
    DifferentiableAt ℝ (fun τ ↦ internalEnergyDensity mix (γ τ)) τ₀ := by
  have hsum : DifferentiableAt ℝ (fun τ ↦ ∑ k : Fin d, (stateMomentum (γ τ) k) ^ 2) τ₀ :=
    DifferentiableAt.fun_sum fun k _ ↦ ((differentiableAt_pi.mp hγ) ⟨(k : ℕ), by omega⟩).pow 2
  exact ((differentiableAt_pi.mp hγ) ⟨d, by omega⟩).sub
    (hsum.div ((differentiableAt_density_comp mix hγ).const_mul 2) (mul_ne_zero two_ne_zero hρ))

private theorem eventually_isStrictAdmissibleState_comp (mix : ThermallyPerfectMixture n_s)
    {γ : ℝ → State d n_s} {τ₀ : ℝ} (hy : IsStrictAdmissibleState mix (γ τ₀))
    (hγ : DifferentiableAt ℝ γ τ₀) :
    ∀ᶠ τ in 𝓝 τ₀, IsStrictAdmissibleState mix (γ τ) := by
  obtain ⟨hC₀, hρ₀, hu₀⟩ := (isStrictAdmissibleState_iff mix (γ τ₀)).mp hy
  have hCall : ∀ᶠ τ in 𝓝 τ₀, ∀ i : Fin n_s, 0 < stateConc (γ τ) i :=
    eventually_all.mpr fun i ↦
      ((differentiableAt_pi.mp hγ) ⟨d + 1 + (i : ℕ), by omega⟩).continuousAt.eventually
        (Ioi_mem_nhds (hC₀ i))
  have hρev : ∀ᶠ τ in 𝓝 τ₀, 0 < density mix (γ τ) :=
    (differentiableAt_density_comp mix hγ).continuousAt.eventually (Ioi_mem_nhds hρ₀)
  have hsh : DifferentiableAt ℝ (fun τ ↦ shiftedInternalEnergyDensity mix (γ τ)) τ₀ :=
    (differentiableAt_internalEnergyDensity_comp mix hρ₀.ne' hγ).sub
      (DifferentiableAt.fun_sum fun i _ ↦
        (differentiableAt_partialDensity_comp mix hγ i).mul_const _)
  filter_upwards [hCall, hρev, hsh.continuousAt.eventually (Ioi_mem_nhds hu₀)] with τ hC hρ hu
  exact (isStrictAdmissibleState_iff mix (γ τ)).mpr ⟨hC, hρ, hu⟩

private theorem sum_partialDensity_mul_speciesCv_pos (mix : ThermallyPerfectMixture n_s)
    {y : State d n_s} (hy : IsStrictAdmissibleState mix y) :
    0 < ∑ i : Fin n_s, partialDensity mix y i * speciesCv mix i (temperature mix y) := by
  obtain ⟨hC, hρ, hu⟩ := (isStrictAdmissibleState_iff mix y).mp hy
  have hT := temperature_pos_of_admissible mix (fun i ↦ (hC i).le) hρ hu
  have hpos_i : ∃ i, 0 < partialDensity mix y i := by
    by_contra hall
    push Not at hall
    have hle : density mix y ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
    linarith
  obtain ⟨i₀, hi₀⟩ := hpos_i
  exact Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (mul_nonneg (mix.hW i).le (hC i).le) (speciesCv_pos mix i hT.le).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (speciesCv_pos mix i₀ hT.le)⟩

private noncomputable def speciesInternalEnergySlope (mix : ThermallyPerfectMixture n_s)
    (i : Fin n_s) (T₀ s : ℝ) : ℝ :=
  if s = T₀ then speciesCv mix i T₀
  else (speciesInternalEnergy mix i s - speciesInternalEnergy mix i T₀) / (s - T₀)

private theorem continuousAt_speciesInternalEnergySlope (mix : ThermallyPerfectMixture n_s)
    (i : Fin n_s) (T₀ : ℝ) :
    ContinuousAt (speciesInternalEnergySlope mix i T₀) T₀ := by
  have hval : speciesInternalEnergySlope mix i T₀ T₀ = speciesCv mix i T₀ := by
    simp only [speciesInternalEnergySlope, ite_true]
  rw [ContinuousAt, hval, Metric.tendsto_nhds]
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_speciesInternalEnergy mix i T₀))) ε hε
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with s hs
  by_cases hseq : s = T₀
  · rw [hseq, hval, dist_self]; exact hε
  · have hq : speciesInternalEnergySlope mix i T₀ s =
        slope (speciesInternalEnergy mix i) T₀ s := by
      rw [speciesInternalEnergySlope, ite_eq_right_iff.mpr fun h ↦ absurd h hseq, slope_def_field]
    rw [hq]
    exact hs hseq

private theorem hasDerivAt_temperature_comp (mix : ThermallyPerfectMixture n_s)
    {γ : ℝ → State d n_s} {τ₀ : ℝ} (hy : IsStrictAdmissibleState mix (γ τ₀))
    (hγ : DifferentiableAt ℝ γ τ₀) :
    HasDerivAt (fun τ ↦ temperature mix (γ τ))
      ((deriv (fun τ ↦ internalEnergyDensity mix (γ τ)) τ₀ -
          ∑ i : Fin n_s, speciesInternalEnergy mix i (temperature mix (γ τ₀)) *
            deriv (fun τ ↦ partialDensity mix (γ τ) i) τ₀) /
        (∑ i : Fin n_s, partialDensity mix (γ τ₀) i *
          speciesCv mix i (temperature mix (γ τ₀)))) τ₀ := by
  obtain ⟨hC₀, hρ₀, hu₀⟩ := (isStrictAdmissibleState_iff mix (γ τ₀)).mp hy
  set T : ℝ → ℝ := fun τ ↦ temperature mix (γ τ)
  set T₀ : ℝ := T τ₀
  have hρcv_pos := sum_partialDensity_mul_speciesCv_pos mix hy
  set N : ℝ := deriv (fun τ ↦ internalEnergyDensity mix (γ τ)) τ₀ -
    ∑ i : Fin n_s, speciesInternalEnergy mix i T₀ * deriv (fun τ ↦ partialDensity mix (γ τ) i) τ₀
  set D : ℝ := ∑ i : Fin n_s, partialDensity mix (γ τ₀) i * speciesCv mix i T₀
  rw [hasDerivAt_iff_tendsto_slope]
  have hnum_hd : HasDerivAt
      (fun τ ↦ internalEnergyDensity mix (γ τ) -
        ∑ i : Fin n_s, partialDensity mix (γ τ) i * speciesInternalEnergy mix i T₀) N τ₀ := by
    have h1 := (differentiableAt_internalEnergyDensity_comp mix hρ₀.ne' hγ).hasDerivAt
    have h2 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      ((differentiableAt_partialDensity_comp mix hγ i).hasDerivAt).mul_const
        (speciesInternalEnergy mix i T₀)
    have hsum_eq : (∑ i : Fin n_s,
        deriv (fun τ ↦ partialDensity mix (γ τ) i) τ₀ * speciesInternalEnergy mix i T₀) =
        ∑ i : Fin n_s,
          speciesInternalEnergy mix i T₀ * deriv (fun τ ↦ partialDensity mix (γ τ) i) τ₀ :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hsub := h1.fun_sub h2
    rwa [hsum_eq] at hsub
  have hnum_tend := hasDerivAt_iff_tendsto_slope.mp hnum_hd
  let Q : Fin n_s → ℝ → ℝ := fun i ↦ speciesInternalEnergySlope mix i T₀
  have hQ_val : ∀ i, Q i T₀ = speciesCv mix i T₀ := fun i ↦ by
    simp only [Q, speciesInternalEnergySlope, ite_true]
  have hT_cont : ContinuousAt T τ₀ := by
    have hev : ∀ᶠ τ in 𝓝 τ₀, γ τ ∈ {z : State d n_s | IsAdmissibleState mix z} :=
      (eventually_isStrictAdmissibleState_comp mix hy hγ).mono fun _ hτ ↦ hτ.isAdmissibleState mix
    exact (continuousOn_temperature_of_admissible mix (γ τ₀)
        (hy.isAdmissibleState mix)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ.continuousAt.tendsto hev)
  have hden_tend : Tendsto (fun τ ↦ ∑ i : Fin n_s, partialDensity mix (γ τ) i * Q i (T τ))
      (𝓝[≠] τ₀) (𝓝 D) := by
    have hcont_s : ∀ s : Finset (Fin n_s), ContinuousAt
        (fun τ ↦ ∑ i ∈ s, partialDensity mix (γ τ) i * Q i (T τ)) τ₀ := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuousAt_const
      | cons i s hi hs =>
        simp_rw [Finset.sum_cons]
        exact ((differentiableAt_partialDensity_comp mix hγ i).continuousAt.mul
          ((continuousAt_speciesInternalEnergySlope mix i T₀).comp hT_cont)).add hs
    have hcont := hcont_s Finset.univ
    have hval : (∑ i : Fin n_s, partialDensity mix (γ τ₀) i * Q i (T τ₀)) = D :=
      Finset.sum_congr rfl fun i _ ↦ by rw [show T τ₀ = T₀ from rfl, hQ_val i]
    simpa only [hval] using hcont.continuousWithinAt.tendsto
  refine (hnum_tend.div hden_tend hρcv_pos.ne').congr' ?_
  have hev_adm : ∀ᶠ τ in 𝓝[≠] τ₀, IsStrictAdmissibleState mix (γ τ) :=
    nhdsWithin_le_nhds (eventually_isStrictAdmissibleState_comp mix hy hγ)
  have hev_den := hden_tend.eventually (Ioi_mem_nhds hρcv_pos)
  filter_upwards [self_mem_nhdsWithin, hev_adm, hev_den] with τ hne hadm hden_pos
  obtain ⟨hC, hρ, hu⟩ := (isStrictAdmissibleState_iff mix (γ τ)).mp hadm
  have hEτ : internalEnergyDensity mix (γ τ) =
      ∑ i : Fin n_s, partialDensity mix (γ τ) i * speciesInternalEnergy mix i (T τ) :=
    internalEnergyDensity_eq_sum mix (fun i ↦ (hC i).le) hρ hu
  have hE₀ : internalEnergyDensity mix (γ τ₀) =
      ∑ i : Fin n_s, partialDensity mix (γ τ₀) i * speciesInternalEnergy mix i T₀ :=
    internalEnergyDensity_eq_sum mix (fun i ↦ (hC₀ i).le) hρ₀ hu₀
  have hdiff_eq :
      (internalEnergyDensity mix (γ τ) -
          ∑ i : Fin n_s, partialDensity mix (γ τ) i * speciesInternalEnergy mix i T₀) -
        (internalEnergyDensity mix (γ τ₀) -
          ∑ i : Fin n_s, partialDensity mix (γ τ₀) i * speciesInternalEnergy mix i T₀) =
      (T τ - T₀) * ∑ i : Fin n_s, partialDensity mix (γ τ) i * Q i (T τ) := by
    rw [hEτ, hE₀, sub_self, sub_zero, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hTeq : T τ = T₀
    · rw [hTeq, sub_self, sub_self, zero_mul]
    · have hsub_ne : T τ - T₀ ≠ 0 := sub_ne_zero.mpr hTeq
      simp only [Q, speciesInternalEnergySlope, ite_eq_right_iff.mpr fun h ↦ absurd h hTeq]
      rw [← mul_sub, ← mul_assoc, mul_comm (T τ - T₀), mul_assoc, mul_div_cancel₀ _ hsub_ne]
  dsimp only [Pi.div_apply]
  simp only [slope_def_field]
  rw [hdiff_eq, div_right_comm, mul_div_cancel_right₀ _ hden_pos.ne']

/-- Differentiability of the implicitly defined mixture temperature $T(\gamma(\tau))$ along any
differentiable curve $\gamma : \mathbb{R} \to \mathrm{State}\,d\,n_s$ through a strictly
admissible state. -/
theorem differentiableAt_temperature_comp (mix : ThermallyPerfectMixture n_s)
    {γ : ℝ → State d n_s} {τ₀ : ℝ} (hy : IsStrictAdmissibleState mix (γ τ₀))
    (hγ : DifferentiableAt ℝ γ τ₀) :
    DifferentiableAt ℝ (fun τ ↦ temperature mix (γ τ)) τ₀ :=
  (hasDerivAt_temperature_comp mix hy hγ).differentiableAt

private theorem speciesEntropy_deriv_alg {cp Rᵢ T dT C dC R0 P : ℝ}
    (hC : C ≠ 0) (hT : T ≠ 0) (hR0 : R0 ≠ 0) (hP : P ≠ 0) :
    (cp / T) * dT - Rᵢ * ((C * R0 * T / P)⁻¹ * (((dC * R0) * T + (C * R0) * dT) / P)) =
      ((cp - Rᵢ) / T) * dT - (Rᵢ / C) * dC := by
  field_simp [hC, hT, hR0, hP]
  ring

private theorem gibbs_curve_alg {T ρ dρ dE dS E S P A B C : ℝ}
    (hvol : T * dS = C + (dE - A) - B) :
    T * ((dS * ρ - S * dρ) / ρ ^ 2) =
      (dE * ρ - E * dρ) / ρ ^ 2 -
        (((A + B - C) * ρ - (E + P - T * S) * dρ) / ρ ^ 2) -
        (P / ρ ^ 2) * dρ := by
  rw [← mul_div_assoc, div_mul_eq_mul_div, ← sub_div, ← sub_div]
  congr 1
  linear_combination ρ * hvol

private theorem hasDerivAt_speciesEntropy_comp (mix : ThermallyPerfectMixture n_s)
    {γ : ℝ → State d n_s} {τ₀ : ℝ} (hy : IsStrictAdmissibleState mix (γ τ₀))
    (hγ : DifferentiableAt ℝ γ τ₀) (i : Fin n_s) :
    HasDerivAt (fun τ ↦ speciesEntropy mix (γ τ) i)
      ((speciesCv mix i (temperature mix (γ τ₀)) / temperature mix (γ τ₀)) *
          deriv (fun τ ↦ temperature mix (γ τ)) τ₀ -
        (speciesGasConst mix i / stateConc (γ τ₀) i) *
          deriv (fun τ ↦ stateConc (γ τ) i) τ₀) τ₀ := by
  obtain ⟨hC₀, hρ₀, hu₀⟩ := (isStrictAdmissibleState_iff mix (γ τ₀)).mp hy
  set T₀ := temperature mix (γ τ₀)
  have hT₀ : 0 < T₀ := temperature_pos_of_admissible mix (fun i ↦ (hC₀ i).le) hρ₀ hu₀
  have hT_hd := (differentiableAt_temperature_comp mix hy hγ).hasDerivAt
  have hC_hd : HasDerivAt (fun τ ↦ stateConc (γ τ) i) (deriv (fun τ ↦ stateConc (γ τ) i) τ₀) τ₀ :=
    ((differentiableAt_pi.mp hγ) ⟨d + 1 + (i : ℕ), by omega⟩).hasDerivAt
  have hs0_hd := (hasDerivAt_speciesStandardEntropy mix i hT₀).comp
    (h := fun τ ↦ temperature mix (γ τ)) τ₀ hT_hd
  have harg_hd := ((hC_hd.mul_const mix.R0).fun_mul hT_hd).div_const mix.Pref
  have harg_pos : 0 < stateConc (γ τ₀) i * mix.R0 * T₀ / mix.Pref :=
    div_pos (mul_pos (mul_pos (hC₀ i) mix.hR0) hT₀) mix.hPref
  have hlog_hd := ((Real.hasDerivAt_log harg_pos.ne').comp
    (h := fun τ ↦ stateConc (γ τ) i * mix.R0 * temperature mix (γ τ) / mix.Pref)
    τ₀ harg_hd).const_mul (speciesGasConst mix i)
  have hfun : (fun τ ↦ speciesEntropy mix (γ τ) i) = fun τ ↦
      speciesStandardEntropy mix i (temperature mix (γ τ)) -
        speciesGasConst mix i *
          Real.log (stateConc (γ τ) i * mix.R0 * temperature mix (γ τ) / mix.Pref) :=
    funext fun τ ↦ speciesEntropy_apply mix (γ τ) i
  have heq := speciesEntropy_deriv_alg (cp := speciesCp mix i T₀) (Rᵢ := speciesGasConst mix i)
    (T := T₀) (dT := deriv (fun τ ↦ temperature mix (γ τ)) τ₀) (C := stateConc (γ τ₀) i)
    (dC := deriv (fun τ ↦ stateConc (γ τ) i) τ₀) (R0 := mix.R0) (P := mix.Pref)
    (hC₀ i).ne' hT₀.ne' mix.hR0.ne' mix.hPref.ne'
  rw [← speciesCv_def] at heq
  rw [hfun]
  change HasDerivAt _ ((speciesCv mix i T₀ / T₀) * deriv (fun τ ↦ temperature mix (γ τ)) τ₀ -
    (speciesGasConst mix i / stateConc (γ τ₀) i) * deriv (fun τ ↦ stateConc (γ τ) i) τ₀) τ₀
  rw [← heq]
  exact hs0_hd.fun_sub hlog_hd

private theorem hasDerivAt_volumetricEntropy_comp (mix : ThermallyPerfectMixture n_s)
    {γ : ℝ → State d n_s} {τ₀ : ℝ} (hy : IsStrictAdmissibleState mix (γ τ₀))
    (hγ : DifferentiableAt ℝ γ τ₀) :
    HasDerivAt (fun τ ↦ volumetricEntropy mix (γ τ))
      (∑ i : Fin n_s,
        (deriv (fun τ ↦ partialDensity mix (γ τ) i) τ₀ * speciesEntropy mix (γ τ₀) i +
          partialDensity mix (γ τ₀) i *
            ((speciesCv mix i (temperature mix (γ τ₀)) / temperature mix (γ τ₀)) *
                deriv (fun τ ↦ temperature mix (γ τ)) τ₀ -
              (speciesGasConst mix i / stateConc (γ τ₀) i) *
                deriv (fun τ ↦ stateConc (γ τ) i) τ₀))) τ₀ :=
  HasDerivAt.fun_sum fun i _ ↦
    ((differentiableAt_partialDensity_comp mix hγ i).hasDerivAt).mul
      (hasDerivAt_speciesEntropy_comp mix hy hγ i)

/-- Differential Gibbs relation
$T \frac{ds}{d\tau} = \frac{du}{d\tau} - \sum_{i=1}^{n_s} g_i \frac{dY_i}{d\tau} -
\frac{P}{\rho^2} \frac{d\rho}{d\tau}$
along any differentiable curve $\gamma : \mathbb{R} \to \mathrm{State}\,d\,n_s$ through a strictly
admissible state $\gamma(\tau_0)$ (Section 4, line 808). -/
theorem gibbs_relation_curve (mix : ThermallyPerfectMixture n_s)
    {γ : ℝ → State d n_s} {τ₀ : ℝ}
    (hy : IsStrictAdmissibleState mix (γ τ₀)) (hγ : DifferentiableAt ℝ γ τ₀) :
    temperature mix (γ τ₀) * deriv (fun τ ↦ specificEntropy mix (γ τ)) τ₀ =
      deriv (fun τ ↦ internalEnergyDensity mix (γ τ) / density mix (γ τ)) τ₀ -
        (∑ i : Fin n_s, speciesGibbs mix (γ τ₀) i *
          deriv (fun τ ↦ massFraction mix (γ τ) i) τ₀) -
        (pressure mix (γ τ₀) / density mix (γ τ₀) ^ 2) *
          deriv (fun τ ↦ density mix (γ τ)) τ₀ := by
  obtain ⟨hC₀, hρ₀, hu₀⟩ := (isStrictAdmissibleState_iff mix (γ τ₀)).mp hy
  set T₀ := temperature mix (γ τ₀)
  set ρ₀ := density mix (γ τ₀)
  have hT₀ : 0 < T₀ := temperature_pos_of_admissible mix (fun i ↦ (hC₀ i).le) hρ₀ hu₀
  set dρ := deriv (fun τ ↦ density mix (γ τ)) τ₀
  set dE := deriv (fun τ ↦ internalEnergyDensity mix (γ τ)) τ₀
  set dT := deriv (fun τ ↦ temperature mix (γ τ)) τ₀
  set dρi : Fin n_s → ℝ := fun i ↦ deriv (fun τ ↦ partialDensity mix (γ τ) i) τ₀
  have hdρi_eq : ∀ i, dρi i = mix.W i * deriv (fun τ ↦ stateConc (γ τ) i) τ₀ := fun i ↦
    ((((differentiableAt_pi.mp hγ) ⟨d + 1 + (i : ℕ), by omega⟩).hasDerivAt).const_mul
      (mix.W i)).deriv
  have hdT_rel : (∑ i : Fin n_s, partialDensity mix (γ τ₀) i * speciesCv mix i T₀) * dT =
      dE - ∑ i : Fin n_s, speciesInternalEnergy mix i T₀ * dρi i := by
    have hdT_val : dT = (dE - ∑ i : Fin n_s, speciesInternalEnergy mix i T₀ * dρi i) /
        (∑ i : Fin n_s, partialDensity mix (γ τ₀) i * speciesCv mix i T₀) :=
      (hasDerivAt_temperature_comp mix hy hγ).deriv
    rw [hdT_val, mul_div_cancel₀ _ (sum_partialDensity_mul_speciesCv_pos mix hy).ne']
  have hvol_hd := hasDerivAt_volumetricEntropy_comp mix hy hγ
  have hρ_hd := (differentiableAt_density_comp mix hγ).hasDerivAt
  have hs_hd : HasDerivAt (fun τ ↦ specificEntropy mix (γ τ))
      ((deriv (fun τ ↦ volumetricEntropy mix (γ τ)) τ₀ * ρ₀ -
          volumetricEntropy mix (γ τ₀) * dρ) / ρ₀ ^ 2) τ₀ :=
    hvol_hd.differentiableAt.hasDerivAt.div hρ_hd hρ₀.ne'
  have hu_hd : HasDerivAt (fun τ ↦ internalEnergyDensity mix (γ τ) / density mix (γ τ))
      ((dE * ρ₀ - internalEnergyDensity mix (γ τ₀) * dρ) / ρ₀ ^ 2) τ₀ :=
    ((differentiableAt_internalEnergyDensity_comp mix hρ₀.ne' hγ).hasDerivAt).div hρ_hd hρ₀.ne'
  have hY_hd : ∀ i : Fin n_s, HasDerivAt (fun τ ↦ massFraction mix (γ τ) i)
      ((dρi i * ρ₀ - partialDensity mix (γ τ₀) i * dρ) / ρ₀ ^ 2) τ₀ := fun i ↦
    ((differentiableAt_partialDensity_comp mix hγ i).hasDerivAt).div hρ_hd hρ₀.ne'
  have hvol_val : T₀ * deriv (fun τ ↦ volumetricEntropy mix (γ τ)) τ₀ =
      (∑ i : Fin n_s, T₀ * speciesEntropy mix (γ τ₀) i * dρi i) +
        (dE - ∑ i : Fin n_s, speciesInternalEnergy mix i T₀ * dρi i) -
        ∑ i : Fin n_s, speciesGasConst mix i * T₀ * dρi i := by
    rw [hvol_hd.deriv, Finset.mul_sum, ← hdT_rel, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change T₀ * (dρi i * speciesEntropy mix (γ τ₀) i + partialDensity mix (γ τ₀) i *
      ((speciesCv mix i T₀ / T₀) * dT -
        (speciesGasConst mix i / stateConc (γ τ₀) i) * deriv (fun τ ↦ stateConc (γ τ) i) τ₀)) = _
    rw [hdρi_eq i, partialDensity_apply]
    field_simp [hT₀.ne', (hC₀ i).ne']
    ring
  have hP₀ : pressure mix (γ τ₀) =
      ∑ i : Fin n_s, partialDensity mix (γ τ₀) i * (speciesGasConst mix i * T₀) := by
    rw [pressure_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDensity_apply, ← weight_mul_speciesGasConst mix i]; ring
  have hsum_g_dρi : (∑ i : Fin n_s, speciesGibbs mix (γ τ₀) i * dρi i) =
      (∑ i : Fin n_s, speciesInternalEnergy mix i T₀ * dρi i) +
        (∑ i : Fin n_s, speciesGasConst mix i * T₀ * dρi i) -
        (∑ i : Fin n_s, T₀ * speciesEntropy mix (γ τ₀) i * dρi i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [speciesGibbs_apply, speciesInternalEnergy_def]; ring
  have hsum_g_ρi : (∑ i : Fin n_s, speciesGibbs mix (γ τ₀) i * partialDensity mix (γ τ₀) i) =
      internalEnergyDensity mix (γ τ₀) + pressure mix (γ τ₀) -
        T₀ * volumetricEntropy mix (γ τ₀) := by
    rw [internalEnergyDensity_eq_sum mix (fun i ↦ (hC₀ i).le) hρ₀ hu₀, hP₀,
      volumetricEntropy_def, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [speciesGibbs_apply, speciesInternalEnergy_def]; ring
  have hY_sum :
      (∑ i : Fin n_s, speciesGibbs mix (γ τ₀) i * deriv (fun τ ↦ massFraction mix (γ τ) i) τ₀) =
        ((∑ i : Fin n_s, speciesGibbs mix (γ τ₀) i * dρi i) * ρ₀ -
          (∑ i : Fin n_s, speciesGibbs mix (γ τ₀) i * partialDensity mix (γ τ₀) i) * dρ) /
        ρ₀ ^ 2 := by
    simp_rw [fun i ↦ (hY_hd i).deriv, mul_div_assoc', ← Finset.sum_div]
    congr 1
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  rw [hs_hd.deriv, hu_hd.deriv, hY_sum, hsum_g_dρi, hsum_g_ρi]
  exact gibbs_curve_alg hvol_val

/-- Material-derivative form of the Gibbs relation
$T \frac{Ds}{Dt} = \frac{Du}{Dt} - \sum_{i=1}^{n_s} g_i \frac{DY_i}{Dt} -
\frac{P}{\rho^2} \frac{D\rho}{Dt}$
for a smooth spacetime state field $y : \mathbb{R} \to \mathbb{R}^d \to \mathrm{State}\,d\,n_s$
that is strictly admissible at $(t, x)$. -/
theorem gibbs_relation_materialDeriv (mix : ThermallyPerfectMixture n_s)
    {y : ℝ → (Fin d → ℝ) → State d n_s} {t : ℝ} {x : Fin d → ℝ}
    (hy : IsStrictAdmissibleState mix (y t x))
    (hyt : DifferentiableAt ℝ (fun τ ↦ y τ x) t)
    (hyx : ∀ k : Fin d, DifferentiableAt ℝ (fun ξ ↦ y t (Function.update x k ξ)) (x k)) :
    temperature mix (y t x) *
        materialDeriv (velocity mix (y t x)) (fun τ ξ ↦ specificEntropy mix (y τ ξ)) t x =
      materialDeriv (velocity mix (y t x))
          (fun τ ξ ↦ internalEnergyDensity mix (y τ ξ) / density mix (y τ ξ)) t x -
        (∑ i : Fin n_s, speciesGibbs mix (y t x) i *
          materialDeriv (velocity mix (y t x)) (fun τ ξ ↦ massFraction mix (y τ ξ) i) t x) -
        (pressure mix (y t x) / density mix (y t x) ^ 2) *
          materialDeriv (velocity mix (y t x)) (fun τ ξ ↦ density mix (y τ ξ)) t x := by
  have ht := gibbs_relation_curve mix (γ := fun τ ↦ y τ x) (τ₀ := t) hy hyt
  have hx : ∀ k : Fin d,
      temperature mix (y t x) *
          partialSpaceDeriv (fun τ ξ ↦ specificEntropy mix (y τ ξ)) k t x =
        partialSpaceDeriv (fun τ ξ ↦ internalEnergyDensity mix (y τ ξ) / density mix (y τ ξ))
            k t x -
          (∑ i : Fin n_s, speciesGibbs mix (y t x) i *
            partialSpaceDeriv (fun τ ξ ↦ massFraction mix (y τ ξ) i) k t x) -
          (pressure mix (y t x) / density mix (y t x) ^ 2) *
            partialSpaceDeriv (fun τ ξ ↦ density mix (y τ ξ)) k t x := fun k ↦ by
    have hupd : Function.update x k (x k) = x := Function.update_eq_self k x
    have hk := gibbs_relation_curve mix (γ := fun ξ ↦ y t (Function.update x k ξ)) (τ₀ := x k)
      (by rwa [hupd]) (hyx k)
    simpa only [hupd, partialSpaceDeriv_def] using hk
  simp only [materialDeriv_def, partialTimeDeriv_def]
  have hswap :
      (∑ i : Fin n_s, speciesGibbs mix (y t x) i *
          (deriv (fun τ ↦ massFraction mix (y τ x) i) t +
            ∑ k : Fin d, velocity mix (y t x) k *
              partialSpaceDeriv (fun τ ξ ↦ massFraction mix (y τ ξ) i) k t x)) =
        (∑ i : Fin n_s, speciesGibbs mix (y t x) i *
            deriv (fun τ ↦ massFraction mix (y τ x) i) t) +
          ∑ k : Fin d, velocity mix (y t x) k *
            (∑ i : Fin n_s, speciesGibbs mix (y t x) i *
              partialSpaceDeriv (fun τ ξ ↦ massFraction mix (y τ ξ) i) k t x) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap, mul_add, Finset.mul_sum, mul_add, Finset.mul_sum]
  have hsp :
      (∑ k : Fin d, temperature mix (y t x) * (velocity mix (y t x) k *
          partialSpaceDeriv (fun τ ξ ↦ specificEntropy mix (y τ ξ)) k t x)) =
        (∑ k : Fin d, velocity mix (y t x) k *
          partialSpaceDeriv (fun τ ξ ↦ internalEnergyDensity mix (y τ ξ) / density mix (y τ ξ))
            k t x) -
        (∑ k : Fin d, velocity mix (y t x) k *
          (∑ i : Fin n_s, speciesGibbs mix (y t x) i *
            partialSpaceDeriv (fun τ ξ ↦ massFraction mix (y τ ξ) i) k t x)) -
        (∑ k : Fin d, pressure mix (y t x) / density mix (y t x) ^ 2 *
          (velocity mix (y t x) k *
            partialSpaceDeriv (fun τ ξ ↦ density mix (y τ ξ)) k t x)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by linear_combination velocity mix (y t x) k * hx k
  linear_combination ht + hsp

/-- Specific entropy transport equation $Ds/Dt = 0$ (Equation `eq:entropy-transport-equation`)
for a smooth spacetime state field $y(t, x)$ satisfying the multicomponent Euler material
balance equations $DY_i/Dt = 0$, $D\rho/Dt + \rho\nabla\cdot v = 0$, and
$Du/Dt + (P/\rho)\nabla\cdot v = 0$. -/
theorem specificEntropy_material_deriv_eq_zero (mix : ThermallyPerfectMixture n_s)
    {y : ℝ → (Fin d → ℝ) → State d n_s} {t : ℝ} {x : Fin d → ℝ}
    (hy : IsStrictAdmissibleState mix (y t x))
    (hyt : DifferentiableAt ℝ (fun τ ↦ y τ x) t)
    (hyx : ∀ k : Fin d, DifferentiableAt ℝ (fun ξ ↦ y t (Function.update x k ξ)) (x k))
    (hDY : ∀ i : Fin n_s,
      materialDeriv (velocity mix (y t x)) (fun τ ξ ↦ massFraction mix (y τ ξ) i) t x = 0)
    (hDρ : materialDeriv (velocity mix (y t x)) (fun τ ξ ↦ density mix (y τ ξ)) t x +
      density mix (y t x) * spatialDiv (fun k τ ξ ↦ velocity mix (y τ ξ) k) t x = 0)
    (hDu : materialDeriv (velocity mix (y t x))
        (fun τ ξ ↦ internalEnergyDensity mix (y τ ξ) / density mix (y τ ξ)) t x +
      (pressure mix (y t x) / density mix (y t x)) *
        spatialDiv (fun k τ ξ ↦ velocity mix (y τ ξ) k) t x = 0) :
    materialDeriv (velocity mix (y t x)) (fun τ ξ ↦ specificEntropy mix (y τ ξ)) t x = 0 := by
  obtain ⟨hC₀, hρ₀, hu₀⟩ := (isStrictAdmissibleState_iff mix (y t x)).mp hy
  have hT₀ := temperature_pos_of_admissible mix (fun i ↦ (hC₀ i).le) hρ₀ hu₀
  have hgibbs := gibbs_relation_materialDeriv mix hy hyt hyx
  have hsum0 : (∑ i : Fin n_s, speciesGibbs mix (y t x) i *
      materialDeriv (velocity mix (y t x)) (fun τ ξ ↦ massFraction mix (y τ ξ) i) t x) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hDY i, mul_zero]
  set divV := spatialDiv (fun k τ ξ ↦ velocity mix (y τ ξ) k) t x
  have hDρ' : materialDeriv (velocity mix (y t x)) (fun τ ξ ↦ density mix (y τ ξ)) t x =
      -density mix (y t x) * divV := by linarith
  have hDu' : materialDeriv (velocity mix (y t x))
        (fun τ ξ ↦ internalEnergyDensity mix (y τ ξ) / density mix (y τ ξ)) t x =
      -(pressure mix (y t x) / density mix (y t x)) * divV := by linarith
  rw [hsum0, hDρ', hDu'] at hgibbs
  have hTDs : temperature mix (y t x) *
      materialDeriv (velocity mix (y t x)) (fun τ ξ ↦ specificEntropy mix (y τ ξ)) t x = 0 := by
    rw [hgibbs]; field_simp [hρ₀.ne']; ring
  exact (mul_eq_zero.mp hTDs).resolve_left hT₀.ne'

/-- Volumetric entropy conservation equation
$\frac{\partial (\rho s)}{\partial t} + \nabla\cdot(\rho s v) = 0$
(Section 4, line 828) derived via the product rule from the smooth multicomponent Euler material
balance equations and `specificEntropy_material_deriv_eq_zero`. -/
theorem volumetricEntropy_transport_eq_zero (mix : ThermallyPerfectMixture n_s)
    {y : ℝ → (Fin d → ℝ) → State d n_s} {t : ℝ} {x : Fin d → ℝ}
    (hy : IsStrictAdmissibleState mix (y t x))
    (hyt : DifferentiableAt ℝ (fun τ ↦ y τ x) t)
    (hyx : ∀ k : Fin d, DifferentiableAt ℝ (fun ξ ↦ y t (Function.update x k ξ)) (x k))
    (hDY : ∀ i : Fin n_s,
      materialDeriv (velocity mix (y t x)) (fun τ ξ ↦ massFraction mix (y τ ξ) i) t x = 0)
    (hDρ : materialDeriv (velocity mix (y t x)) (fun τ ξ ↦ density mix (y τ ξ)) t x +
      density mix (y t x) * spatialDiv (fun k τ ξ ↦ velocity mix (y τ ξ) k) t x = 0)
    (hDu : materialDeriv (velocity mix (y t x))
        (fun τ ξ ↦ internalEnergyDensity mix (y τ ξ) / density mix (y τ ξ)) t x +
      (pressure mix (y t x) / density mix (y t x)) *
        spatialDiv (fun k τ ξ ↦ velocity mix (y τ ξ) k) t x = 0) :
    partialTimeDeriv (fun τ ξ ↦ volumetricEntropy mix (y τ ξ)) t x +
      spatialDiv (fun k τ ξ ↦ volumetricEntropy mix (y τ ξ) * velocity mix (y τ ξ) k) t x = 0 := by
  obtain ⟨_, hρ₀, _⟩ := (isStrictAdmissibleState_iff mix (y t x)).mp hy
  have hDs := specificEntropy_material_deriv_eq_zero mix hy hyt hyx hDY hDρ hDu
  have hs_diff : ∀ {γ : ℝ → State d n_s} {τ₀ : ℝ}, IsStrictAdmissibleState mix (γ τ₀) →
      DifferentiableAt ℝ γ τ₀ → DifferentiableAt ℝ (fun τ ↦ specificEntropy mix (γ τ)) τ₀ :=
    fun hyγ hγ ↦ ((hasDerivAt_volumetricEntropy_comp mix hyγ hγ).differentiableAt).div
      (differentiableAt_density_comp mix hγ) ((isStrictAdmissibleState_iff mix _).mp hyγ).2.1.ne'
  have hdt : partialTimeDeriv (fun τ ξ ↦ volumetricEntropy mix (y τ ξ)) t x =
      partialTimeDeriv (fun τ ξ ↦ density mix (y τ ξ)) t x * specificEntropy mix (y t x) +
        density mix (y t x) * partialTimeDeriv (fun τ ξ ↦ specificEntropy mix (y τ ξ)) t x := by
    have hprod := ((differentiableAt_density_comp mix hyt).hasDerivAt).mul
      (hs_diff hy hyt).hasDerivAt
    have hev : (fun τ ↦ volumetricEntropy mix (y τ x)) =ᶠ[𝓝 t]
        fun τ ↦ density mix (y τ x) * specificEntropy mix (y τ x) :=
      (eventually_isStrictAdmissibleState_comp mix hy hyt).mono fun _ hτ ↦
        volumetricEntropy_eq_density_mul_specificEntropy mix
          ((isStrictAdmissibleState_iff mix _).mp hτ).2.1.ne'
    exact (hprod.congr_of_eventuallyEq hev).deriv
  have hdx : ∀ k : Fin d,
      partialSpaceDeriv (fun τ ξ ↦ volumetricEntropy mix (y τ ξ) * velocity mix (y τ ξ) k) k t x =
        (partialSpaceDeriv (fun τ ξ ↦ density mix (y τ ξ)) k t x * specificEntropy mix (y t x) +
          density mix (y t x) *
            partialSpaceDeriv (fun τ ξ ↦ specificEntropy mix (y τ ξ)) k t x) *
            velocity mix (y t x) k +
        (density mix (y t x) * specificEntropy mix (y t x)) *
          partialSpaceDeriv (fun τ ξ ↦ velocity mix (y τ ξ) k) k t x := fun k ↦ by
    have hupd : Function.update x k (x k) = x := Function.update_eq_self k x
    have hyk : IsStrictAdmissibleState mix (y t (Function.update x k (x k))) := by rwa [hupd]
    have hρk : density mix (y t (Function.update x k (x k))) ≠ 0 := by rw [hupd]; exact hρ₀.ne'
    have hvk : DifferentiableAt ℝ (fun ξ ↦ velocity mix (y t (Function.update x k ξ)) k) (x k) :=
      ((differentiableAt_pi.mp (hyx k)) ⟨(k : ℕ), by omega⟩).div
        (differentiableAt_density_comp mix (hyx k)) hρk
    have hprod := (((differentiableAt_density_comp mix (hyx k)).hasDerivAt).mul
      (hs_diff hyk (hyx k)).hasDerivAt).mul hvk.hasDerivAt
    have hev : (fun ξ ↦ volumetricEntropy mix (y t (Function.update x k ξ)) *
          velocity mix (y t (Function.update x k ξ)) k) =ᶠ[𝓝 (x k)]
        fun ξ ↦ (density mix (y t (Function.update x k ξ)) *
          specificEntropy mix (y t (Function.update x k ξ))) *
          velocity mix (y t (Function.update x k ξ)) k :=
      (eventually_isStrictAdmissibleState_comp mix hyk (hyx k)).mono fun _ hξ ↦ by
        dsimp only
        rw [volumetricEntropy_eq_density_mul_specificEntropy mix
          ((isStrictAdmissibleState_iff mix _).mp hξ).2.1.ne']
    simpa only [partialSpaceDeriv_def, hupd, Pi.mul_apply] using
      (hprod.congr_of_eventuallyEq hev).deriv
  rw [hdt, spatialDiv_def]
  simp_rw [hdx, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [materialDeriv_def, spatialDiv_def] at hDρ
  rw [materialDeriv_def] at hDs
  have h1 :
      (∑ k : Fin d, partialSpaceDeriv (fun τ ξ ↦ density mix (y τ ξ)) k t x *
          specificEntropy mix (y t x) * velocity mix (y t x) k) =
        specificEntropy mix (y t x) *
          (∑ k : Fin d, velocity mix (y t x) k *
            partialSpaceDeriv (fun τ ξ ↦ density mix (y τ ξ)) k t x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 :
      (∑ k : Fin d, density mix (y t x) *
          partialSpaceDeriv (fun τ ξ ↦ specificEntropy mix (y τ ξ)) k t x *
          velocity mix (y t x) k) =
        density mix (y t x) *
          (∑ k : Fin d, velocity mix (y t x) k *
            partialSpaceDeriv (fun τ ξ ↦ specificEntropy mix (y τ ξ)) k t x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2]
  linear_combination specificEntropy mix (y t x) * hDρ + density mix (y t x) * hDs

end SmoothTransport

/-! ### 2. Gaussian Mollifier, Smooth Cutoff, and Truncated-Cone MVP (Section 4.1) -/

section MollifiedCutoff

/-- Gaussian mollifier kernel
$g_\epsilon(\mathfrak{s}) = \frac{1}{\epsilon\sqrt{\pi}}\exp(-\mathfrak{s}^2/\epsilon^2)$
(Section 4.1, line 894). -/
noncomputable def gaussianKernel (ε s : ℝ) : ℝ :=
  (1 / (ε * Real.sqrt Real.pi)) * Real.exp (-(s ^ 2 / ε ^ 2))

theorem gaussianKernel_def (ε s : ℝ) :
    gaussianKernel ε s = (1 / (ε * Real.sqrt Real.pi)) * Real.exp (-(s ^ 2 / ε ^ 2)) := by rfl

@[simp]
theorem gaussianKernel_neg (ε s : ℝ) :
    gaussianKernel ε (-s) = gaussianKernel ε s := by
  simp only [gaussianKernel_def, neg_sq]

theorem gaussianKernel_pos {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 < gaussianKernel ε s := by
  rw [gaussianKernel_def]
  exact mul_pos (one_div_pos.mpr (mul_pos hε (Real.sqrt_pos.mpr Real.pi_pos))) (Real.exp_pos _)

theorem continuous_gaussianKernel (ε : ℝ) : Continuous (gaussianKernel ε) := by
  have hfn : gaussianKernel ε =
      fun s ↦ (1 / (ε * Real.sqrt Real.pi)) * Real.exp (-(s ^ 2 / ε ^ 2)) :=
    funext (gaussianKernel_def ε)
  rw [hfn]
  fun_prop

theorem integrable_gaussianKernel {ε : ℝ} (hε : 0 < ε) :
    Integrable (gaussianKernel ε) := by
  have hrew : gaussianKernel ε =
      fun s : ℝ ↦ (1 / (ε * Real.sqrt Real.pi)) * Real.exp (-((ε ^ 2)⁻¹) * s ^ 2) := by
    ext s; rw [gaussianKernel_def]; congr 2; ring
  rw [hrew]
  exact (integrable_exp_neg_mul_sq (inv_pos.mpr (sq_pos_of_pos hε))).const_mul _

/-- Unit mass $\int_{-\infty}^\infty g_\epsilon(\mathfrak{s})\,d\mathfrak{s} = 1$ for
$\epsilon > 0$. -/
theorem integral_gaussianKernel {ε : ℝ} (hε : 0 < ε) :
    ∫ s : ℝ, gaussianKernel ε s = 1 := by
  have hrew : (fun s : ℝ ↦ gaussianKernel ε s) =
      fun s : ℝ ↦ (1 / (ε * Real.sqrt Real.pi)) * Real.exp (-((ε ^ 2)⁻¹) * s ^ 2) := by
    ext s; rw [gaussianKernel_def]; congr 2; ring
  rw [hrew, MeasureTheory.integral_const_mul, integral_gaussian ((ε ^ 2)⁻¹)]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hε.le]
  field_simp [hε.ne', hpi.ne']

theorem integrable_mul_gaussianKernel {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : ℝ ↦ x * gaussianKernel ε x) := by
  have hrew : (fun x : ℝ ↦ x * gaussianKernel ε x) =
      fun x : ℝ ↦ (1 / (ε * Real.sqrt Real.pi)) * (x * Real.exp (-((ε ^ 2)⁻¹) * x ^ 2)) := by
    ext x; rw [gaussianKernel_def]; ring_nf
  rw [hrew]
  exact (integrable_mul_exp_neg_mul_sq (inv_pos.mpr (sq_pos_of_pos hε))).const_mul _

theorem integrable_abs_mul_gaussianKernel {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : ℝ ↦ |x| * gaussianKernel ε x) := by
  refine (integrable_mul_gaussianKernel hε).norm.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_pos hε x).le]

/-- Gaussian-mollified cutoff function
$f_\epsilon(s) = \int_{-\infty}^\infty \min(s - s_0 - \mathfrak{s}, 0)\,
g_\epsilon(\mathfrak{s})\,d\mathfrak{s}$. -/
noncomputable def mollifiedCutoff (s₀ ε s : ℝ) : ℝ :=
  ∫ x : ℝ, min (s - s₀ - x) 0 * gaussianKernel ε x

theorem mollifiedCutoff_def (s₀ ε s : ℝ) :
    mollifiedCutoff s₀ ε s = ∫ x : ℝ, min (s - s₀ - x) 0 * gaussianKernel ε x := by rfl

theorem mollifiedCutoff_nonpos (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    mollifiedCutoff s₀ ε s ≤ 0 := by
  rw [mollifiedCutoff_def]
  exact MeasureTheory.integral_nonpos fun x ↦
    mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (gaussianKernel_pos hε x).le

theorem integrable_mollifiedCutoff_integrand (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    Integrable (fun x : ℝ ↦ min (s - s₀ - x) 0 * gaussianKernel ε x) := by
  have hcont : Continuous (fun x : ℝ ↦ min (s - s₀ - x) 0 * gaussianKernel ε x) :=
    ((continuous_const.sub continuous_id).min continuous_const).mul (continuous_gaussianKernel ε)
  have hbd : Integrable (fun x : ℝ ↦ (|s - s₀| + |x|) * gaussianKernel ε x) := by
    have h1 : (fun x : ℝ ↦ (|s - s₀| + |x|) * gaussianKernel ε x) =
        fun x : ℝ ↦ |s - s₀| * gaussianKernel ε x + |x| * gaussianKernel ε x := by ext x; ring
    rw [h1]
    exact ((integrable_gaussianKernel hε).const_mul _).add (integrable_abs_mul_gaussianKernel hε)
  refine hbd.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_pos hε x).le]
  refine mul_le_mul_of_nonneg_right ?_ (gaussianKernel_pos hε x).le
  have hmin : |min (s - s₀ - x) 0| ≤ |s - s₀ - x| := by
    rcases le_total (s - s₀ - x) 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, abs_zero]; exact abs_nonneg _
  exact hmin.trans (abs_sub _ _)

/-- Closed-form decomposition of `mollifiedCutoff` over `Set.Ioi (s - s₀)`. -/
theorem mollifiedCutoff_eq_sub (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    mollifiedCutoff s₀ ε s =
      (s - s₀) * (∫ x in Set.Ioi (s - s₀), gaussianKernel ε x) -
        ∫ x in Set.Ioi (s - s₀), x * gaussianKernel ε x := by
  have hint := integrable_mollifiedCutoff_integrand s₀ hε s
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Iic (s - s₀)) measurableSet_Iic hint
  rw [Set.compl_Iic] at hsplit
  have hleft : ∫ x in Set.Iic (s - s₀), min (s - s₀ - x) 0 * gaussianKernel ε x = 0 := by
    rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero]
    intro x hx
    simp [min_eq_right (sub_nonneg.mpr hx)]
  have hright : ∫ x in Set.Ioi (s - s₀), min (s - s₀ - x) 0 * gaussianKernel ε x =
      ∫ x in Set.Ioi (s - s₀), ((s - s₀) * gaussianKernel ε x - x * gaussianKernel ε x) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [min_eq_left (sub_nonpos.mpr (le_of_lt hx))]
    ring
  rw [mollifiedCutoff_def, ← hsplit, hleft, zero_add, hright]
  exact (MeasureTheory.integral_sub
    ((integrable_gaussianKernel hε).const_mul _).integrableOn
    (integrable_mul_gaussianKernel hε).integrableOn).trans (by
      rw [MeasureTheory.integral_const_mul])

private theorem integral_Ioi_mul_gaussianKernel {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∫ x in Set.Ioi a, x * gaussianKernel ε x =
      (ε / (2 * Real.sqrt Real.pi)) * Real.exp (-(a ^ 2 / ε ^ 2)) := by
  let G : ℝ → ℝ := fun x ↦ -(ε / (2 * Real.sqrt Real.pi)) * Real.exp (-(x ^ 2 / ε ^ 2))
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt G (x * gaussianKernel ε x) x := by
    intro x _
    have hp : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / ε ^ 2)) (-(2 * x / ε ^ 2)) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      exact (hsq.div_const (ε ^ 2)).neg
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / ε ^ 2)))
        (Real.exp (-(x ^ 2 / ε ^ 2)) * -(2 * x / ε ^ 2)) x :=
      (Real.hasDerivAt_exp _).comp x hp
    convert hexp.const_mul (-(ε / (2 * Real.sqrt Real.pi))) using 1
    rw [gaussianKernel_def]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hε.ne', hpi]
  have hlim : Tendsto G atTop (nhds 0) := by
    have hquad : Tendsto (fun x : ℝ ↦ -(x ^ 2 / ε ^ 2)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).atTop_div_const (sq_pos_of_pos hε))
    simpa [G] using (Real.tendsto_exp_atBot.comp hquad).const_mul (-(ε / (2 * Real.sqrt Real.pi)))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrable_mul_gaussianKernel hε).integrableOn hlim]
  simp [G]

theorem integral_abs_mul_gaussianKernel {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, |x| * gaussianKernel ε x = ε / Real.sqrt Real.pi := by
  have heq : (fun x : ℝ ↦ |x| * gaussianKernel ε x) =
      fun x : ℝ ↦ (fun y : ℝ ↦ y * gaussianKernel ε y) |x| := by
    ext x; dsimp only; rw [gaussianKernel_def, gaussianKernel_def, sq_abs]
  rw [heq, integral_comp_abs (f := fun y : ℝ ↦ y * gaussianKernel ε y),
    integral_Ioi_mul_gaussianKernel hε 0]
  ring_nf
  rw [Real.exp_zero]
  ring

theorem mollifiedCutoff_eq_closed (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    mollifiedCutoff s₀ ε s =
      (s - s₀) * (∫ x in Set.Ioi (s - s₀), gaussianKernel ε x) -
        (ε / (2 * Real.sqrt Real.pi)) * Real.exp (-((s - s₀) ^ 2 / ε ^ 2)) := by
  rw [mollifiedCutoff_eq_sub s₀ hε s, integral_Ioi_mul_gaussianKernel hε (s - s₀)]

private theorem integral_Ioi_gaussianKernel_eq {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∫ x in Set.Ioi a, gaussianKernel ε x =
      1 / 2 - ∫ x in (0 : ℝ)..a, gaussianKernel ε x := by
  have hint := integrable_gaussianKernel hε
  have hsym : ∫ x in Set.Ioi (0 : ℝ), gaussianKernel ε x =
      ∫ x in Set.Iic (0 : ℝ), gaussianKernel ε x := by
    have hneg := integral_comp_neg_Ioi (0 : ℝ) (gaussianKernel ε)
    simp only [neg_zero, gaussianKernel_neg] at hneg
    exact hneg
  have hhalf : ∫ x in Set.Ioi (0 : ℝ), gaussianKernel ε x = 1 / 2 := by
    have hsplit := MeasureTheory.integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint
    rw [Set.compl_Iic, integral_gaussianKernel hε, ← hsym] at hsplit
    linarith
  have hsub := intervalIntegral.integral_Ioi_sub_Ioi'
    (hint.integrableOn (s := Set.Ioi 0)) (hint.integrableOn (s := Set.Ioi a))
  rw [hhalf] at hsub
  linarith

private theorem hasDerivAt_integral_Ioi_gaussianKernel {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in Set.Ioi t, gaussianKernel ε x) (-gaussianKernel ε a) a := by
  have hcont := continuous_gaussianKernel ε
  have hint_deriv : HasDerivAt (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, gaussianKernel ε x)
      (gaussianKernel ε a) a :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 a)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hfn : (fun t : ℝ ↦ ∫ x in Set.Ioi t, gaussianKernel ε x) =
      fun t : ℝ ↦ 1 / 2 - ∫ x in (0 : ℝ)..t, gaussianKernel ε x :=
    funext (integral_Ioi_gaussianKernel_eq hε)
  rw [hfn]
  simpa using (hasDerivAt_const a (1 / 2 : ℝ)).fun_sub hint_deriv

/-- First derivative of $f_\epsilon$:
$\frac{df_\epsilon}{ds}(s) = \int_{s - s_0}^\infty g_\epsilon(\mathfrak{s})\,d\mathfrak{s}$. -/
theorem hasDerivAt_mollifiedCutoff (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (mollifiedCutoff s₀ ε) (∫ x in Set.Ioi (s - s₀), gaussianKernel ε x) s := by
  let G : ℝ → ℝ := fun t ↦ ∫ x in Set.Ioi t, gaussianKernel ε x
  let H : ℝ → ℝ := fun t ↦ (ε / (2 * Real.sqrt Real.pi)) * Real.exp (-(t ^ 2 / ε ^ 2))
  have hG : ∀ a : ℝ, HasDerivAt G (-gaussianKernel ε a) a :=
    hasDerivAt_integral_Ioi_gaussianKernel hε
  have hH : ∀ a : ℝ, HasDerivAt H (-a * gaussianKernel ε a) a := by
    intro a
    have hp : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / ε ^ 2)) (-(2 * a / ε ^ 2)) a := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * a) a := by simpa using hasDerivAt_pow 2 a
      exact (hsq.div_const (ε ^ 2)).neg
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / ε ^ 2)))
        (Real.exp (-(a ^ 2 / ε ^ 2)) * -(2 * a / ε ^ 2)) a :=
      (Real.hasDerivAt_exp _).comp a hp
    convert hexp.const_mul (ε / (2 * Real.sqrt Real.pi)) using 1
    rw [gaussianKernel_def]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hε.ne', hpi]
  have hF : HasDerivAt (fun a : ℝ ↦ a * G a - H a) (G (s - s₀)) (s - s₀) := by
    have hmul := (hasDerivAt_id' (s - s₀)).mul (hG (s - s₀))
    convert hmul.sub (hH (s - s₀)) using 1
    ring
  have hcomp := hF.comp s ((hasDerivAt_id' s).sub_const s₀)
  have heq : mollifiedCutoff s₀ ε = fun t : ℝ ↦ (t - s₀) * G (t - s₀) - H (t - s₀) :=
    funext (mollifiedCutoff_eq_closed s₀ hε)
  rw [heq]
  simpa [Function.comp_def] using hcomp

theorem deriv_mollifiedCutoff_eq (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    deriv (mollifiedCutoff s₀ ε) s = ∫ x in Set.Ioi (s - s₀), gaussianKernel ε x :=
  (hasDerivAt_mollifiedCutoff s₀ hε s).deriv

/-- Strict positivity $\frac{df_\epsilon}{ds}(s) > 0$ for $\epsilon > 0$. -/
theorem deriv_mollifiedCutoff_pos (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 < ∫ x in Set.Ioi (s - s₀), gaussianKernel ε x := by
  have hint := (integrable_gaussianKernel hε).integrableOn (s := Set.Ioi (s - s₀))
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (s - s₀))] gaussianKernel ε :=
    Eventually.of_forall fun x ↦ (gaussianKernel_pos hε x).le
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsupp : Function.support (gaussianKernel ε) = Set.univ := by
    ext x; simp [(gaussianKernel_pos hε x).ne']
  rw [hsupp, Set.univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem strictMono_mollifiedCutoff (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    StrictMono (mollifiedCutoff s₀ ε) :=
  strictMono_of_deriv_pos fun s ↦ by
    rw [deriv_mollifiedCutoff_eq s₀ hε s]
    exact deriv_mollifiedCutoff_pos s₀ hε s

/-- Second derivative of $f_\epsilon$:
$\frac{d^2 f_\epsilon}{ds^2}(s) = -g_\epsilon(s - s_0)$. -/
theorem hasDerivAt_mollifiedCutoff_deriv (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in Set.Ioi (t - s₀), gaussianKernel ε x)
      (-gaussianKernel ε (s - s₀)) s := by
  have hcomp :=
    (hasDerivAt_integral_Ioi_gaussianKernel hε (s - s₀)).comp s ((hasDerivAt_id' s).sub_const s₀)
  simpa [Function.comp_def] using hcomp

/-- Strict negativity $\frac{d^2 f_\epsilon}{ds^2}(s) < 0$ for $\epsilon > 0$. -/
theorem mollifiedCutoff_secondDeriv_neg (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    deriv (deriv (mollifiedCutoff s₀ ε)) s < 0 := by
  have hd : deriv (mollifiedCutoff s₀ ε) = fun t ↦ ∫ x in Set.Ioi (t - s₀), gaussianKernel ε x :=
    funext (deriv_mollifiedCutoff_eq s₀ hε)
  rw [hd, (hasDerivAt_mollifiedCutoff_deriv s₀ hε s).deriv, neg_lt_zero]
  exact gaussianKernel_pos hε (s - s₀)

private theorem abs_min_zero_sub_min_zero (a b : ℝ) :
    |min a 0 - min b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, sub_zero, abs_of_nonpos ha, abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_left hb, zero_sub, abs_neg, abs_of_nonpos hb,
      abs_of_nonneg (by linarith)]
    linarith
  · simp [min_eq_right ha, min_eq_right hb]

/-- Uniform approximation bound
$|f_\epsilon(s) - \min(s - s_0, 0)| \le \int_{-\infty}^\infty |x|\,g_\epsilon(x)\,dx =
\frac{\epsilon}{\sqrt{\pi}}$. -/
theorem abs_mollifiedCutoff_sub_le (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |mollifiedCutoff s₀ ε s - min (s - s₀) 0| ≤ ε / Real.sqrt Real.pi := by
  have hint1 := integrable_mollifiedCutoff_integrand s₀ hε s
  have hint2 : Integrable (fun x : ℝ ↦ min (s - s₀) 0 * gaussianKernel ε x) :=
    (integrable_gaussianKernel hε).const_mul _
  have hconst : min (s - s₀) 0 = ∫ x : ℝ, min (s - s₀) 0 * gaussianKernel ε x := by
    rw [MeasureTheory.integral_const_mul, integral_gaussianKernel hε, mul_one]
  rw [mollifiedCutoff_def, hconst, ← MeasureTheory.integral_sub hint1 hint2]
  have hrew : (fun x : ℝ ↦ min (s - s₀ - x) 0 * gaussianKernel ε x -
      min (s - s₀) 0 * gaussianKernel ε x) =
      fun x : ℝ ↦ (min (s - s₀ - x) 0 - min (s - s₀) 0) * gaussianKernel ε x := by ext x; ring
  have hint_sub : Integrable (fun x : ℝ ↦
      (min (s - s₀ - x) 0 - min (s - s₀) 0) * gaussianKernel ε x) :=
    (hint1.sub hint2).congr (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [hrew, ← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  rw [← integral_abs_mul_gaussianKernel hε]
  refine MeasureTheory.integral_mono hint_sub.norm (integrable_abs_mul_gaussianKernel hε) fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel_pos hε x).le]
  refine mul_le_mul_of_nonneg_right ?_ (gaussianKernel_pos hε x).le
  simpa [sub_sub_cancel_left, abs_neg] using abs_min_zero_sub_min_zero (s - s₀ - x) (s - s₀)

/-- Uniform convergence $f_\epsilon(s) \to \min(s - s_0, 0)$ as $\epsilon \to 0^+$. -/
theorem tendsto_mollifiedCutoff (s₀ s : ℝ) :
    Tendsto (fun ε : ℝ ↦ mollifiedCutoff s₀ ε s) (𝓝[>] 0) (𝓝 (min (s - s₀) 0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun ε : ℝ ↦ ε / Real.sqrt Real.pi)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Real.norm_eq_abs]
    exact abs_mollifiedCutoff_sub_le s₀ hε s
  · have h0 : (0 : ℝ) / Real.sqrt Real.pi = 0 := zero_div _
    simpa [h0] using
      ((continuousAt_id (x := (0 : ℝ))).div_const (Real.sqrt Real.pi)).continuousWithinAt.tendsto

theorem tendsto_integral_density_mul_mollifiedCutoff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {Ω : Set X} {ρ s : X → ℝ} (s₀ : ℝ)
    (hρ_nonneg : 0 ≤ᵐ[μ.restrict Ω] ρ) (hρ_int : IntegrableOn ρ Ω μ)
    (hs_meas : AEMeasurable s (μ.restrict Ω))
    (hs_int : IntegrableOn (fun x ↦ ρ x * min (s x - s₀) 0) Ω μ) :
    Tendsto (fun ε : ℝ ↦ ∫ x in Ω, ρ x * mollifiedCutoff s₀ ε (s x) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x in Ω, ρ x * min (s x - s₀) 0 ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun ε : ℝ ↦ (ε / Real.sqrt Real.pi) * ∫ x in Ω, ρ x ∂μ)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hcont : Continuous (mollifiedCutoff s₀ ε) :=
      Differentiable.continuous fun t ↦ (hasDerivAt_mollifiedCutoff s₀ hε t).differentiableAt
    have hf_meas : AEStronglyMeasurable (fun x ↦ ρ x * mollifiedCutoff s₀ ε (s x))
        (μ.restrict Ω) :=
      hρ_int.aestronglyMeasurable.mul
        (hcont.measurable.comp_aemeasurable hs_meas).aestronglyMeasurable
    have hf_int : IntegrableOn (fun x ↦ ρ x * mollifiedCutoff s₀ ε (s x)) Ω μ := by
      refine (hs_int.norm.add (hρ_int.norm.const_mul (ε / Real.sqrt Real.pi))).mono' hf_meas ?_
      refine Eventually.of_forall fun x ↦ ?_
      simp only [Pi.add_apply, Real.norm_eq_abs]
      calc |ρ x * mollifiedCutoff s₀ ε (s x)|
          = |ρ x * min (s x - s₀) 0 + ρ x * (mollifiedCutoff s₀ ε (s x) - min (s x - s₀) 0)| := by
            ring_nf
        _ ≤ |ρ x * min (s x - s₀) 0| + |ρ x * (mollifiedCutoff s₀ ε (s x) - min (s x - s₀) 0)| :=
            abs_add_le _ _
        _ ≤ |ρ x * min (s x - s₀) 0| + (ε / Real.sqrt Real.pi) * |ρ x| := by
            gcongr
            rw [abs_mul, mul_comm (ε / Real.sqrt Real.pi) |ρ x|]
            exact mul_le_mul_of_nonneg_left (abs_mollifiedCutoff_sub_le s₀ hε (s x)) (abs_nonneg _)
    rw [← MeasureTheory.integral_sub hf_int hs_int]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono_ae (hf_int.sub hs_int).norm
      (hρ_int.const_mul (ε / Real.sqrt Real.pi)) ?_
    filter_upwards [hρ_nonneg] with x hx
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hx, mul_comm (ε / Real.sqrt Real.pi)]
    exact mul_le_mul_of_nonneg_left (abs_mollifiedCutoff_sub_le s₀ hε (s x)) hx
  · have h0 : (0 : ℝ) / Real.sqrt Real.pi * ∫ x in Ω, ρ x ∂μ = 0 := by simp
    simpa [h0] using (((continuousAt_id (x := (0 : ℝ))).div_const (Real.sqrt Real.pi)).mul_const
      (∫ x in Ω, ρ x ∂μ)).continuousWithinAt.tendsto

/-- Passing $\epsilon \to 0^+$ on both sides of the truncated-cone entropy inequality
(Equation `eq:entropy-inequality-inject-f`): if
$\int_{\Omega_0} \rho_0 f_\epsilon(s_{\mathrm{init}}) \le \int_{\Omega_t} \rho_t f_\epsilon(s_t)$
for all $\epsilon > 0$ and $s_0 \le s_{\mathrm{init}}$ a.e. on $\Omega_0$, then
$0 \le \int_{\Omega_t} \rho_t \min(s_t - s_0, 0)$. -/
theorem cone_entropy_cutoff_integral_nonneg {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {Ω₀ Ωₜ : Set X} {ρ₀ ρₜ sInit sₜ : X → ℝ} (s₀ : ℝ)
    (hρ₀_nonneg : 0 ≤ᵐ[μ.restrict Ω₀] ρ₀) (hρ₀_int : IntegrableOn ρ₀ Ω₀ μ)
    (hsInit_meas : AEMeasurable sInit (μ.restrict Ω₀))
    (hsInit_int : IntegrableOn (fun x ↦ ρ₀ x * min (sInit x - s₀) 0) Ω₀ μ)
    (hsInit_ge : ∀ᵐ x ∂(μ.restrict Ω₀), s₀ ≤ sInit x)
    (hρₜ_nonneg : 0 ≤ᵐ[μ.restrict Ωₜ] ρₜ) (hρₜ_int : IntegrableOn ρₜ Ωₜ μ)
    (hsₜ_meas : AEMeasurable sₜ (μ.restrict Ωₜ))
    (hsₜ_int : IntegrableOn (fun x ↦ ρₜ x * min (sₜ x - s₀) 0) Ωₜ μ)
    (hcone : ∀ ε : ℝ, 0 < ε →
      ∫ x in Ω₀, ρ₀ x * mollifiedCutoff s₀ ε (sInit x) ∂μ ≤
        ∫ x in Ωₜ, ρₜ x * mollifiedCutoff s₀ ε (sₜ x) ∂μ) :
    0 ≤ ∫ x in Ωₜ, ρₜ x * min (sₜ x - s₀) 0 ∂μ := by
  have hrhs0 : ∫ x in Ω₀, ρ₀ x * min (sInit x - s₀) 0 ∂μ = 0 := by
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    filter_upwards [hsInit_ge] with x hx
    simp [min_eq_right (sub_nonneg.mpr hx)]
  have hlim₀ := tendsto_integral_density_mul_mollifiedCutoff (μ := μ) (Ω := Ω₀) s₀
    hρ₀_nonneg hρ₀_int hsInit_meas hsInit_int
  have hlimₜ := tendsto_integral_density_mul_mollifiedCutoff (μ := μ) (Ω := Ωₜ) s₀
    hρₜ_nonneg hρₜ_int hsₜ_meas hsₜ_int
  rw [hrhs0] at hlim₀
  exact le_of_tendsto_of_tendsto hlim₀ hlimₜ
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hcone ε hε)

/-- If $\rho > 0$ a.e. on $\Omega$ and $\int_\Omega \rho \min(s - s_0, 0)\,d\mu \ge 0$, then
$s \ge s_0$ a.e. on $\Omega$. -/
theorem ae_ge_of_integral_density_mul_cutoff_nonneg {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {Ω : Set X} {ρ s : X → ℝ} (s₀ : ℝ)
    (hρ_pos : ∀ᵐ x ∂(μ.restrict Ω), 0 < ρ x)
    (hs_int : IntegrableOn (fun x ↦ ρ x * min (s x - s₀) 0) Ω μ)
    (hnonneg : 0 ≤ ∫ x in Ω, ρ x * min (s x - s₀) 0 ∂μ) :
    ∀ᵐ x ∂(μ.restrict Ω), s₀ ≤ s x := by
  have hf_nonneg : 0 ≤ᵐ[μ.restrict Ω] fun x ↦ -(ρ x * min (s x - s₀) 0) := by
    filter_upwards [hρ_pos] with x hx
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hx.le (min_le_right _ _))
  have hint_eq0 : ∫ x in Ω, -(ρ x * min (s x - s₀) 0) ∂μ = 0 :=
    le_antisymm (by rw [MeasureTheory.integral_neg]; exact neg_nonpos.mpr hnonneg)
      (MeasureTheory.integral_nonneg_of_ae hf_nonneg)
  have hae0 : (fun x ↦ -(ρ x * min (s x - s₀) 0)) =ᵐ[μ.restrict Ω] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hf_nonneg hs_int.neg).mp hint_eq0
  filter_upwards [hρ_pos, hae0] with x hx hfx
  have hmin0 : min (s x - s₀) 0 = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp hfx)).resolve_left hx.ne'
  have hsub : 0 ≤ s x - s₀ := hmin0 ▸ min_le_left (s x - s₀) 0
  linarith

/-- Truncated-cone minimum entropy principle (Equation `eq:minimum-entropy-principle`): if
$\rho_t > 0$ a.e. on $\Omega_t$, $s_{\mathrm{init}} \ge s_0$ a.e. on $\Omega_0$, and the mollified
truncated-cone entropy inequality holds for all $\epsilon > 0$, then $s_t \ge s_0$ a.e. on
$\Omega_t$. -/
theorem cone_minimum_entropy_principle {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {Ω₀ Ωₜ : Set X} {ρ₀ ρₜ sInit sₜ : X → ℝ} (s₀ : ℝ)
    (hρ₀_nonneg : 0 ≤ᵐ[μ.restrict Ω₀] ρ₀) (hρ₀_int : IntegrableOn ρ₀ Ω₀ μ)
    (hsInit_meas : AEMeasurable sInit (μ.restrict Ω₀))
    (hsInit_int : IntegrableOn (fun x ↦ ρ₀ x * min (sInit x - s₀) 0) Ω₀ μ)
    (hsInit_ge : ∀ᵐ x ∂(μ.restrict Ω₀), s₀ ≤ sInit x)
    (hρₜ_pos : ∀ᵐ x ∂(μ.restrict Ωₜ), 0 < ρₜ x) (hρₜ_int : IntegrableOn ρₜ Ωₜ μ)
    (hsₜ_meas : AEMeasurable sₜ (μ.restrict Ωₜ))
    (hsₜ_int : IntegrableOn (fun x ↦ ρₜ x * min (sₜ x - s₀) 0) Ωₜ μ)
    (hcone : ∀ ε : ℝ, 0 < ε →
      ∫ x in Ω₀, ρ₀ x * mollifiedCutoff s₀ ε (sInit x) ∂μ ≤
        ∫ x in Ωₜ, ρₜ x * mollifiedCutoff s₀ ε (sₜ x) ∂μ) :
    ∀ᵐ x ∂(μ.restrict Ωₜ), s₀ ≤ sₜ x :=
  ae_ge_of_integral_density_mul_cutoff_nonneg s₀ hρₜ_pos hsₜ_int
    (cone_entropy_cutoff_integral_nonneg s₀ hρ₀_nonneg hρ₀_int hsInit_meas hsInit_int hsInit_ge
      (hρₜ_pos.mono fun _ h ↦ h.le) hρₜ_int hsₜ_meas hsₜ_int hcone)

end MollifiedCutoff

/-! ### 3. Generalized Entropy Variables and Chemical Entropy Production (Section 4.2) -/

section ReactingMEP

variable {d n_s : ℕ}

/-- Generalized entropy variables $\mathsf{v}$ associated with a convex entropy function
$U = -\rho f(s)$ with scalar values $f = f(s)$ and $df = df/ds$. -/
noncomputable def generalizedEntropyVars (mix : ThermallyPerfectMixture n_s) (f df : ℝ)
    (y : State d n_s) : State d n_s :=
  let T := temperature mix y
  let halfVSq := (1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y k ^ 2
  mkState
    (fun k ↦ df * (velocity mix y k / T))
    (-df / T)
    (fun i ↦ mix.W i * df * ((speciesGibbs mix y i - halfVSq) / T + specificEntropy mix y) -
      mix.W i * f)

theorem generalizedEntropyVars_def (mix : ThermallyPerfectMixture n_s) (f df : ℝ)
    (y : State d n_s) :
    generalizedEntropyVars mix f df y =
      mkState
        (fun k ↦ df * (velocity mix y k / temperature mix y))
        (-df / temperature mix y)
        (fun i ↦
          mix.W i * df *
            ((speciesGibbs mix y i - (1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y k ^ 2) /
              temperature mix y + specificEntropy mix y) -
            mix.W i * f) := by rfl

@[simp]
theorem stateMomentum_generalizedEntropyVars (mix : ThermallyPerfectMixture n_s) (f df : ℝ)
    (y : State d n_s) (k : Fin d) :
    stateMomentum (generalizedEntropyVars mix f df y) k =
      df * (velocity mix y k / temperature mix y) := by
  rw [generalizedEntropyVars_def, stateMomentum_mkState]

@[simp]
theorem stateTotalEnergy_generalizedEntropyVars (mix : ThermallyPerfectMixture n_s) (f df : ℝ)
    (y : State d n_s) :
    stateTotalEnergy (generalizedEntropyVars mix f df y) = -df / temperature mix y := by
  rw [generalizedEntropyVars_def, stateTotalEnergy_mkState]

@[simp]
theorem stateConc_generalizedEntropyVars (mix : ThermallyPerfectMixture n_s) (f df : ℝ)
    (y : State d n_s) (i : Fin n_s) :
    stateConc (generalizedEntropyVars mix f df y) i =
      mix.W i * df *
        ((speciesGibbs mix y i - (1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y k ^ 2) /
          temperature mix y + specificEntropy mix y) -
        mix.W i * f := by
  rw [generalizedEntropyVars_def, stateConc_mkState]

/-- Chemical entropy production identity for $U = -\rho f(s)$ under mass conservation:
$\mathsf{v}^T \mathcal{S} = \frac{df}{ds} \sum_{i=1}^{n_s} W_i \omega_i \frac{g_i}{T}$. -/
theorem generalizedEntropyVars_dot_chemicalSource_eq_sum
    (mix : ThermallyPerfectMixture n_s) (mech : ReactionMechanism n_s)
    (hmass : IsMassConservingMechanism mix mech) (f df : ℝ) (y : State d n_s) :
    generalizedEntropyVars mix f df y ⬝ᵥ chemicalSource mix mech y =
      df * ∑ i : Fin n_s,
        mix.W i * speciesProductionRate mix mech y i *
          (speciesGibbs mix y i / temperature mix y) := by
  rw [state_dotProduct_eq]
  simp only [stateMomentum_chemicalSource, mul_zero, Finset.sum_const_zero,
    stateTotalEnergy_chemicalSource, add_zero, zero_add, stateConc_chemicalSource,
    stateConc_generalizedEntropyVars]
  have hsplit :
      (∑ i : Fin n_s,
        (mix.W i * df *
          ((speciesGibbs mix y i - (1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y k ^ 2) /
            temperature mix y + specificEntropy mix y) - mix.W i * f) *
          speciesProductionRate mix mech y i) =
      df * (∑ i : Fin n_s,
        mix.W i * speciesProductionRate mix mech y i *
          (speciesGibbs mix y i / temperature mix y)) +
      (-(1 / 2 : ℝ) * (∑ k : Fin d, velocity mix y k ^ 2) / temperature mix y * df +
          specificEntropy mix y * df - f) *
        (∑ i : Fin n_s, mix.W i * speciesProductionRate mix mech y i) := by
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, chemicalSource_mass_conservation mix mech hmass y, mul_zero, add_zero]

/-- Scaling of chemical entropy production by $df/ds$ under mass conservation:
$\mathsf{v}_{f}^T \mathcal{S} = \frac{df}{ds} (\mathsf{v}^T \mathcal{S})$. -/
theorem generalizedEntropyVars_dot_chemicalSource_eq
    (mix : ThermallyPerfectMixture n_s) (mech : ReactionMechanism n_s)
    (hmass : IsMassConservingMechanism mix mech) (f df : ℝ) (y : State d n_s) :
    generalizedEntropyVars mix f df y ⬝ᵥ chemicalSource mix mech y =
      df * (entropyVars mix y ⬝ᵥ chemicalSource mix mech y) := by
  rw [generalizedEntropyVars_dot_chemicalSource_eq_sum mix mech hmass f df y]
  congr 1
  rw [state_dotProduct_eq]
  simp only [stateMomentum_chemicalSource, mul_zero, Finset.sum_const_zero,
    stateTotalEnergy_chemicalSource, add_zero, zero_add, stateConc_chemicalSource,
    stateConc_entropyVars]
  have hsplit :
      (∑ i : Fin n_s,
        mix.W i *
          ((speciesGibbs mix y i - (1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y k ^ 2) /
            temperature mix y) *
          speciesProductionRate mix mech y i) =
      (∑ i : Fin n_s,
        mix.W i * speciesProductionRate mix mech y i *
          (speciesGibbs mix y i / temperature mix y)) -
      ((1 / 2 : ℝ) * ∑ k : Fin d, velocity mix y k ^ 2) / temperature mix y *
        (∑ i : Fin n_s, mix.W i * speciesProductionRate mix mech y i) := by
    conv_rhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, chemicalSource_mass_conservation mix mech hmass y, mul_zero, sub_zero]

/-- Nonpositivity of chemical entropy production for any entropy function $U = -\rho f(s)$ with
$df/ds \ge 0$ on the strict interior admissible domain
(Equation `eq:entropy-production-due-to-chemical-reactions-inequality`). -/
theorem generalizedEntropyVars_dot_chemicalSource_nonpos
    (mix : ThermallyPerfectMixture n_s) (mech : ReactionMechanism n_s)
    (hmass : IsMassConservingMechanism mix mech) {f df : ℝ} (hdf : 0 ≤ df)
    {y : State d n_s} (hy : IsStrictAdmissibleState mix y) :
    generalizedEntropyVars mix f df y ⬝ᵥ chemicalSource mix mech y ≤ 0 := by
  rw [generalizedEntropyVars_dot_chemicalSource_eq mix mech hmass f df y, dotProduct_comm]
  obtain ⟨hC, hρ, hustar⟩ := (isStrictAdmissibleState_iff mix y).mp hy
  exact mul_nonpos_of_nonneg_of_nonpos hdf
    (chemicalSource_dot_entropyVars_nonpos mix mech hmass hC hρ hustar)

/-- Specialization of `generalizedEntropyVars_dot_chemicalSource_nonpos` to the Gaussian-mollified
cutoff $U = -\rho f_\epsilon(s)$ for every $\epsilon > 0$. -/
theorem mollifiedCutoff_generalizedEntropyVars_dot_chemicalSource_nonpos
    (mix : ThermallyPerfectMixture n_s) (mech : ReactionMechanism n_s)
    (hmass : IsMassConservingMechanism mix mech) (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε)
    {y : State d n_s} (hy : IsStrictAdmissibleState mix y) :
    generalizedEntropyVars mix (mollifiedCutoff s₀ ε (specificEntropy mix y))
        (deriv (mollifiedCutoff s₀ ε) (specificEntropy mix y)) y ⬝ᵥ
      chemicalSource mix mech y ≤ 0 := by
  refine generalizedEntropyVars_dot_chemicalSource_nonpos mix mech hmass ?_ hy
  rw [deriv_mollifiedCutoff_eq s₀ hε (specificEntropy mix y)]
  exact (deriv_mollifiedCutoff_pos s₀ hε (specificEntropy mix y)).le

end ReactingMEP

/-! ### 4. Irreversible-Reaction Entropy Violations (Section 6.3.2, Remark 8) -/

section IrreversibleViolations

variable {d n_s : ℕ}

/-- Irreversible forward-only reaction rate of progress
$q_j^{\mathrm{irrev}}(y) = \alpha_j(T, C) k_j^f(T) \prod_{i=1}^{n_s} C_i^{\nu_{ij}^f}$ obtained
by setting the reverse reaction rate to zero. -/
noncomputable def irreversibleRateOfProgress (mix : ThermallyPerfectMixture n_s)
    (mech : ReactionMechanism n_s) (y : State d n_s) (j : Fin mech.nr) : ℝ :=
  mech.prefactor j (temperature mix y) (stateConc y) *
    (mech.kf j (temperature mix y) * ∏ i : Fin n_s, stateConc y i ^ mech.nuF i j)

theorem irreversibleRateOfProgress_def (mix : ThermallyPerfectMixture n_s)
    (mech : ReactionMechanism n_s) (y : State d n_s) (j : Fin mech.nr) :
    irreversibleRateOfProgress mix mech y j =
      mech.prefactor j (temperature mix y) (stateConc y) *
        (mech.kf j (temperature mix y) * ∏ i : Fin n_s, stateConc y i ^ mech.nuF i j) := by rfl

/-- Species production rate $\omega_i^{\mathrm{irrev}} = \sum_j \nu_{ij} q_j^{\mathrm{irrev}}$
for irreversible forward-only reactions. -/
noncomputable def irreversibleSpeciesProductionRate (mix : ThermallyPerfectMixture n_s)
    (mech : ReactionMechanism n_s) (y : State d n_s) (i : Fin n_s) : ℝ :=
  ∑ j : Fin mech.nr, netStoich mech i j * irreversibleRateOfProgress mix mech y j

theorem irreversibleSpeciesProductionRate_apply (mix : ThermallyPerfectMixture n_s)
    (mech : ReactionMechanism n_s) (y : State d n_s) (i : Fin n_s) :
    irreversibleSpeciesProductionRate mix mech y i =
      ∑ j : Fin mech.nr, netStoich mech i j * irreversibleRateOfProgress mix mech y j := by rfl

/-- Chemical source vector $\mathcal{S}^{\mathrm{irrev}}(y)$ for irreversible forward-only
reactions (zero reverse reaction rates). -/
noncomputable def irreversibleChemicalSource (mix : ThermallyPerfectMixture n_s)
    (mech : ReactionMechanism n_s) (y : State d n_s) : State d n_s :=
  mkState (fun _ ↦ 0) 0 (irreversibleSpeciesProductionRate mix mech y)

theorem irreversibleChemicalSource_def (mix : ThermallyPerfectMixture n_s)
    (mech : ReactionMechanism n_s) (y : State d n_s) :
    irreversibleChemicalSource mix mech y =
      mkState (fun _ ↦ 0) 0 (irreversibleSpeciesProductionRate mix mech y) := by rfl

@[simp]
theorem stateMomentum_irreversibleChemicalSource (mix : ThermallyPerfectMixture n_s)
    (mech : ReactionMechanism n_s) (y : State d n_s) (k : Fin d) :
    stateMomentum (irreversibleChemicalSource mix mech y) k = 0 := by
  rw [irreversibleChemicalSource_def, stateMomentum_mkState]

@[simp]
theorem stateTotalEnergy_irreversibleChemicalSource (mix : ThermallyPerfectMixture n_s)
    (mech : ReactionMechanism n_s) (y : State d n_s) :
    stateTotalEnergy (irreversibleChemicalSource mix mech y) = 0 := by
  rw [irreversibleChemicalSource_def, stateTotalEnergy_mkState]

@[simp]
theorem stateConc_irreversibleChemicalSource (mix : ThermallyPerfectMixture n_s)
    (mech : ReactionMechanism n_s) (y : State d n_s) (i : Fin n_s) :
    stateConc (irreversibleChemicalSource mix mech y) i =
      irreversibleSpeciesProductionRate mix mech y i := by
  rw [irreversibleChemicalSource_def, stateConc_mkState]

private def remark5Mixture : ThermallyPerfectMixture 2 where
  R0 := 1
  Tref := 1
  Pref := 1
  W := fun _ ↦ 1
  href := fun _ ↦ 2
  sref := fun _ ↦ 0
  np := 0
  cpCoeff := fun _ _ ↦ 2
  hR0 := zero_lt_one
  hTref := zero_lt_one
  hPref := zero_lt_one
  hW := fun _ ↦ zero_lt_one
  hCv := fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ by simp; norm_num⟩

private def remark5State : State 1 2 := mkState (fun _ ↦ 0) 3 ![1, 2]

private theorem remark5State_conc_pos : ∀ i : Fin 2, 0 < stateConc remark5State i := fun i ↦ by
  fin_cases i <;> simp [remark5State]

private theorem remark5Mixture_sum_np (f : Fin (remark5Mixture.np + 1) → ℝ) :
    (∑ k, f k) = f ⟨0, by decide⟩ :=
  Fin.sum_univ_one f

private theorem remark5Mixture_b0 (i : Fin 2) : internalEnergyCoeff remark5Mixture i 0 = 0 := by
  rw [internalEnergyCoeff_zero, remark5Mixture_sum_np]
  simp [remark5Mixture]

private theorem remark5State_density : density remark5Mixture remark5State = 3 := by
  rw [density_apply, Fin.sum_univ_two]; simp [remark5Mixture, remark5State]; norm_num

private theorem remark5State_shiftedEnergy :
    shiftedInternalEnergyDensity remark5Mixture remark5State = 3 := by
  rw [shiftedInternalEnergyDensity_def, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [remark5Mixture_b0]
  simp [remark5Mixture, remark5State]

private theorem remark5State_strictAdmissible :
    IsStrictAdmissibleState remark5Mixture remark5State := by
  rw [isStrictAdmissibleState_iff]
  exact ⟨remark5State_conc_pos, by rw [remark5State_density]; norm_num,
    by rw [remark5State_shiftedEnergy]; norm_num⟩

private theorem remark5State_temperature : temperature remark5Mixture remark5State = 1 := by
  refine temperature_eq_of_sensibleEnergy remark5Mixture (fun i ↦ (remark5State_conc_pos i).le)
    (by rw [remark5State_density]; norm_num) (by rw [remark5State_shiftedEnergy]; norm_num)
    zero_lt_one ?_
  rw [sensibleEnergyAtTemp_def, remark5State_shiftedEnergy, Fin.sum_univ_two]
  simp only [partialDensity_apply, speciesInternalEnergy_def, speciesEnthalpy_def,
    speciesGasConst_def, remark5Mixture_b0, remark5Mixture_sum_np]
  simp [remark5Mixture, remark5State]
  norm_num

private theorem remark5State_speciesGibbs (i : Fin 2) :
    speciesGibbs remark5Mixture remark5State i = 2 + Real.log (stateConc remark5State i) := by
  rw [speciesGibbs_apply, remark5State_temperature, speciesEntropy_apply, remark5State_temperature,
    speciesEnthalpy_def, speciesStandardEntropy_def, speciesGasConst_def, remark5Mixture_b0,
    remark5Mixture_sum_np]
  simp [remark5Mixture]

private theorem remark5_irrev_dot (mech : ReactionMechanism 2) :
    irreversibleChemicalSource remark5Mixture mech remark5State ⬝ᵥ
        entropyVars remark5Mixture remark5State =
      irreversibleSpeciesProductionRate remark5Mixture mech remark5State 0 * 2 +
        irreversibleSpeciesProductionRate remark5Mixture mech remark5State 1 * (2 +
          Real.log 2) := by
  rw [state_dotProduct_eq]
  simp only [stateMomentum_irreversibleChemicalSource, zero_mul, Finset.sum_const_zero,
    stateTotalEnergy_irreversibleChemicalSource, add_zero, zero_add,
    stateConc_irreversibleChemicalSource, stateConc_entropyVars, Fin.sum_univ_two, Fin.sum_univ_one]
  have hv0 : velocity remark5Mixture remark5State 0 = 0 := by simp [velocity_apply, remark5State]
  rw [hv0, remark5State_temperature, remark5State_speciesGibbs 0, remark5State_speciesGibbs 1]
  simp [remark5Mixture, remark5State, Real.log_one]

/-- Counterexample for a single irreversible reaction ($A \to B$): there exist a non-degenerate
2-species thermally perfect gas mixture, a mass-conserving reaction mechanism, and a strictly
admissible state with $T > 0$ and $C_i > 0$ such that dropping the reverse reaction rate produces
strictly positive mathematical entropy production
$\mathcal{S}^{\mathrm{irrev}}(y) \cdot \mathsf{v}(y) > 0$. -/
theorem irreversible_reaction_entropy_violation_witness :
    ∃ (mix : ThermallyPerfectMixture 2) (mech : ReactionMechanism 2) (y : State 1 2),
      mech.nr = 1 ∧
      IsMassConservingMechanism mix mech ∧
      IsStrictAdmissibleState mix y ∧
      0 < temperature mix y ∧
      0 < irreversibleChemicalSource mix mech y ⬝ᵥ entropyVars mix y := by
  let mech : ReactionMechanism 2 :=
    { nr := 1
      nuF := fun i _ ↦ if i = 0 then 1 else 0
      nuR := fun i _ ↦ if i = 1 then 1 else 0
      kf := fun _ _ ↦ 1
      prefactor := fun _ _ _ ↦ 1
      hkf := fun _ _ _ ↦ zero_lt_one
      hprefactor := fun _ _ _ _ _ _ ↦ zero_lt_one }
  refine ⟨remark5Mixture, mech, remark5State, rfl, ?_, remark5State_strictAdmissible,
    by rw [remark5State_temperature]; exact zero_lt_one, ?_⟩
  · intro _; rw [Fin.sum_univ_two]; simp [mech, remark5Mixture, netStoich_apply]
  · rw [remark5_irrev_dot]
    simp only [irreversibleSpeciesProductionRate_apply, irreversibleRateOfProgress_def,
      Fin.sum_univ_one, Fin.prod_univ_two, netStoich_apply, mech, remark5State, stateConc_mkState,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    norm_num; linarith

/-- Counterexample for approximating a reversible reaction as two irreversible forward reactions
($A \to B$ and $B \to A$) without detailed balance: there exist a non-degenerate 2-species
thermally perfect gas mixture, a mass-conserving 2-reaction mechanism pairing opposite
stoichiometries with independent forward rates, and a strictly admissible state with $T > 0$ and
$C_i > 0$ such that $\mathcal{S}^{\mathrm{irrev}}(y) \cdot \mathsf{v}(y) > 0$. -/
theorem irreversible_two_reaction_entropy_violation_witness :
    ∃ (mix : ThermallyPerfectMixture 2) (mech : ReactionMechanism 2) (y : State 1 2)
      (h2 : mech.nr = 2),
      (∀ i : Fin 2,
        mech.nuF i ⟨0, by omega⟩ = mech.nuR i ⟨1, by omega⟩ ∧
        mech.nuR i ⟨0, by omega⟩ = mech.nuF i ⟨1, by omega⟩) ∧
      IsMassConservingMechanism mix mech ∧
      IsStrictAdmissibleState mix y ∧
      0 < temperature mix y ∧
      0 < irreversibleChemicalSource mix mech y ⬝ᵥ entropyVars mix y := by
  let mech : ReactionMechanism 2 :=
    { nr := 2
      nuF := fun i j ↦ if j = 0 then (if i = 0 then 1 else 0) else (if i = 1 then 1 else 0)
      nuR := fun i j ↦ if j = 0 then (if i = 1 then 1 else 0) else (if i = 0 then 1 else 0)
      kf := fun j _ ↦ if j = 0 then 1 else (1 / 4 : ℝ)
      prefactor := fun _ _ _ ↦ 1
      hkf := fun j _ _ ↦ by fin_cases j <;> norm_num
      hprefactor := fun _ _ _ _ _ _ ↦ zero_lt_one }
  refine ⟨remark5Mixture, mech, remark5State, rfl, ?_, ?_, remark5State_strictAdmissible,
    by rw [remark5State_temperature]; exact zero_lt_one, ?_⟩
  · intro i; fin_cases i <;> simp [mech]
  · intro j; fin_cases j <;> rw [Fin.sum_univ_two] <;> simp [mech, remark5Mixture, netStoich_apply]
  · rw [remark5_irrev_dot]
    simp only [irreversibleSpeciesProductionRate_apply, irreversibleRateOfProgress_def,
      Fin.sum_univ_two, Fin.prod_univ_two, netStoich_apply, mech, remark5State, stateConc_mkState,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    norm_num; linarith

end IrreversibleViolations

end Papers.arxiv_2211_16254
