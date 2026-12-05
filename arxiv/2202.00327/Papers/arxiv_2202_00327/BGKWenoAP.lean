module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Chertock, P. Degond, G. Dimarco, M.
   Lukáčová-Medviďová, A. Ruhi, "On a hybrid continuum-kinetic model for complex fluids",
   arXiv:2202.00327v1, https://arxiv.org/abs/2202.00327v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno
public import Papers.arxiv_2202_00327.BGKIMEXScheme

/-!
# Asymptotic-Preserving Limit of `ARS(2,2,2)` and WENO3 DVM-BGK Coupling

Formalization of the asymptotic-preserving (`τ → 0⁺`) convergence of the IMEX-RK `ARS(2,2,2)`
discretization, the third-order Lax–Friedrichs WENO3 spatial discretization hook, the coupled
WENO3 + `ARS(2,2,2)` AP theorem, and a non-vacuous 2D $2 \times 2$ DVM witness from Section 4.1
(`lines 880–948`) of `Hybrid_complex_fluids_submitted.tex`.

## Main declarations

- **Asymptotic-Preserving (`τ → 0⁺`) analysis for `ARS(2,2,2)`**:
  `Papers.arxiv_2202_00327.dvm_ars222_ap_stage_one`,
  `Papers.arxiv_2202_00327.dvm_ars222_ap_stage_two_sub_eq_zero`,
  `Papers.arxiv_2202_00327.dvm_ars222_ap_macroscopic_moments`,
  `Papers.arxiv_2202_00327.dvm_ars222_ap_stiffly_accurate_limit`.
- **WENO3 spatial discretization hook and 2D $2 \times 2$ witness**:
  `Papers.arxiv_2202_00327.dvmWeno3AdvOp`, `Papers.arxiv_2202_00327.dvmWeno3AdvOp_def`,
  `Papers.arxiv_2202_00327.dvmWeno3AdvOp_const`, `Papers.arxiv_2202_00327.dvmWeno3AdvOp_affine`,
  `Papers.arxiv_2202_00327.dvmWeno3AdvOp_sum_periodic_eq_zero`,
  `Papers.arxiv_2202_00327.dvmWeno3AdvOp_continuous`,
  `Papers.arxiv_2202_00327.dvm_ars222_weno3_ap_limit`,
  `Papers.arxiv_2202_00327.dvm2x2_ars222_witness`.

## Source correspondence

Corresponds to Section 4.1 (`lines 880–948`) of `Hybrid_complex_fluids_submitted.tex`:
- `\label{eq:GIMEX}` & `\label{eq:GIMEX2}` (`lines 942–948`): `dvm_ars222_ap_stage_one`,
  `dvm_ars222_ap_stage_two_sub_eq_zero`, `dvm_ars222_ap_macroscopic_moments`,
  `dvm_ars222_ap_stiffly_accurate_limit`.
- WENO3 spatial discretization (`line 880`) and full coupled AP theorem: `dvmWeno3AdvOp`,
  `dvmWeno3AdvOp_affine`, `dvmWeno3AdvOp_sum_periodic_eq_zero`, `dvmWeno3AdvOp_continuous`,
  `dvm_ars222_weno3_ap_limit`, `dvm2x2_ars222_witness`.

## Formalization notes

None.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2202_00327

section IMEXAP

/-- **AP Stage-1 Relaxation (`τ → 0⁺`)**: for any family `(F τ, fNext τ)` solving `ARS(2,2,2)`
(`dt > 0`) with conservative `eqM` (`IsDiscreteMaxwellianFor`), stage `F τ 1 x k` converges to the
exact τ-independent Maxwellian `eqM (ρ₁ x) (u₁ x) k` as `τ → 0⁺`. -/
theorem dvm_ars222_ap_stage_one
    (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) {dt : ℝ} (hdt : 0 < dt)
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (F : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fNext : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (hstep : ∀ τ > 0, IsIMEXDVMStageStep ars222Tableau K a Δv τ dt advOp eqM fn
      (F τ) (fNext τ))
    (hcons : ∀ τ > 0, ∀ j : Fin 3, ∀ x,
      IsDiscreteMaxwellianFor K a Δv
        (eqM (dvmDensity K Δv (F τ j x)) (dvmVelocity K a Δv (F τ j x))) (F τ j x))
    (x : EuclideanSpace ℝ (Fin 2)) {k : ℤ × ℤ} (hk : k ∈ K) :
    Tendsto (fun τ ↦ F τ 1 x k) (𝓝[>] 0)
      (𝓝 (eqM (ars222Stage1Density K Δv dt advOp fn x)
        (ars222Stage1Velocity K a Δv dt advOp fn x) k)) := by
  set ν := dirk2Nu
  set ρ1 := ars222Stage1Density K Δv dt advOp fn x
  set u1 := ars222Stage1Velocity K a Δv dt advOp fn x
  have hν_pos : 0 < ν := dirk2Nu_pos
  have hdtν_pos : 0 < dt * ν := mul_pos hdt hν_pos
  have heq : ∀ᶠ τ in 𝓝[>] 0,
      F τ 1 x k =
        (τ * (fn x k - dt * ν * advOp k (fun y ↦ fn y k) x) + dt * ν * eqM ρ1 u1 k) /
          (τ + dt * ν) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact ars222_stage1_closed_form hτ hdt.le (hstep τ hτ) (hcons τ hτ) x hk
  rw [tendsto_congr' heq]
  have hlim :
      Tendsto (fun τ : ℝ ↦
          (τ * (fn x k - dt * ν * advOp k (fun y ↦ fn y k) x) + dt * ν * eqM ρ1 u1 k) /
            (τ + dt * ν))
        (𝓝[>] 0)
        (𝓝 ((0 * (fn x k - dt * ν * advOp k (fun y ↦ fn y k) x) + dt * ν * eqM ρ1 u1 k) /
          (0 + dt * ν))) := by
    refine Tendsto.div ?_ ?_ (by positivity)
    · exact ((continuous_id.mul continuous_const).add
        continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact (continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [hdtν_pos.ne'] using hlim

/-- **AP Stage-2 Equilibrium Collapse (`τ → 0⁺`)**: if the explicit advection evaluation
`τ ↦ advOp k (fun y ↦ F τ 1 y k) x` and `τ ↦ eqM (ρ₂ τ x) (u₂ τ x) k` converge as `τ → 0⁺`,
then the stage-2 non-equilibrium defect `F τ 2 x k - M^(2)(τ)` vanishes as `τ → 0⁺`. -/
theorem dvm_ars222_ap_stage_two_sub_eq_zero
    (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) {dt : ℝ} (hdt : 0 < dt)
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (F : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fNext : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (hstep : ∀ τ > 0, IsIMEXDVMStageStep ars222Tableau K a Δv τ dt advOp eqM fn
      (F τ) (fNext τ))
    (hcons : ∀ τ > 0, ∀ j : Fin 3, ∀ x,
      IsDiscreteMaxwellianFor K a Δv
        (eqM (dvmDensity K Δv (F τ j x)) (dvmVelocity K a Δv (F τ j x))) (F τ j x))
    (x : EuclideanSpace ℝ (Fin 2)) {k : ℤ × ℤ} (hk : k ∈ K)
    {L1 M2lim : ℝ}
    (hadv_lim : Tendsto (fun τ ↦ advOp k (fun y ↦ F τ 1 y k) x) (𝓝[>] 0) (𝓝 L1))
    (hM2_lim : Tendsto
      (fun τ ↦ eqM (dvmDensity K Δv (F τ 2 x)) (dvmVelocity K a Δv (F τ 2 x)) k)
      (𝓝[>] 0) (𝓝 M2lim)) :
    Tendsto
      (fun τ ↦ F τ 2 x k - eqM (dvmDensity K Δv (F τ 2 x)) (dvmVelocity K a Δv (F τ 2 x)) k)
      (𝓝[>] 0) (𝓝 0) := by
  set ν := dirk2Nu
  set δ := ars222Delta
  set ρ1 := ars222Stage1Density K Δv dt advOp fn x
  set u1 := ars222Stage1Velocity K a Δv dt advOp fn x
  have hν_pos : 0 < ν := dirk2Nu_pos
  have hdtν_pos : 0 < dt * ν := mul_pos hdt hν_pos
  have hF1_eq : ∀ᶠ τ in 𝓝[>] 0,
      (1 / τ) * (eqM (dvmDensity K Δv (F τ 1 x)) (dvmVelocity K a Δv (F τ 1 x)) k - F τ 1 x k) =
        (eqM ρ1 u1 k - (fn x k - dt * ν * advOp k (fun y ↦ fn y k) x)) / (τ + dt * ν) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    obtain ⟨hρ, _, hu⟩ := ars222_stage1_moments_eq (hstep τ hτ) (hcons τ hτ) x
    have h1 := ars222_stage1_closed_form hτ hdt.le (hstep τ hτ) (hcons τ hτ) x hk
    dsimp only [ν, ρ1, u1]
    have hden1 : τ + dt * dirk2Nu ≠ 0 := by positivity
    rw [hρ, hu, h1]
    field_simp [hτ.ne', hden1]
    ring
  have hF2_diff : ∀ᶠ τ in 𝓝[>] 0,
      F τ 2 x k - eqM (dvmDensity K Δv (F τ 2 x)) (dvmVelocity K a Δv (F τ 2 x)) k =
        (τ / (τ + dt * ν)) *
          ((fn x k - dt * (δ * advOp k (fun y ↦ fn y k) x +
              (1 - δ) * advOp k (fun y ↦ F τ 1 y k) x) +
            dt * (1 - ν) * ((1 / τ) * (eqM (dvmDensity K Δv (F τ 1 x))
              (dvmVelocity K a Δv (F τ 1 x)) k - F τ 1 x k))) -
            eqM (dvmDensity K Δv (F τ 2 x)) (dvmVelocity K a Δv (F τ 2 x)) k) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hden_ne : ∀ i : Fin 3, τ + dt * ars222Tableau.implicit.matrix i i ≠ 0 :=
      fun i ↦ match i with
        | ⟨0, _⟩ => by change τ + dt * ars222Tableau.implicit.matrix 0 0 ≠ 0; simp [hτ.ne']
        | ⟨1, _⟩ => by
          change τ + dt * ars222Tableau.implicit.matrix 1 1 ≠ 0
          rw [ars222Tableau_implicit_matrix_one_one]; exact (add_pos hτ hdtν_pos).ne'
        | ⟨2, _⟩ => by
          change τ + dt * ars222Tableau.implicit.matrix 2 2 ≠ 0
          rw [ars222Tableau_implicit_matrix_two_two]; exact (add_pos hτ hdtν_pos).ne'
    have hcf := dvm_imex_stage_closed_form ars222Tableau_isDIRKExplicit
      hτ.ne' hden_ne (hstep τ hτ) 2 x hk
    rw [hcf, imexDVMStageExplicitPart_def, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_three, Fin.sum_univ_three]
    have hlt0 : (0 : Fin 3) < 2 := by decide
    have hlt1 : (1 : Fin 3) < 2 := by decide
    have hlt2 : ¬ ((2 : Fin 3) < 2) := by decide
    simp only [hlt0, hlt1, hlt2, ↓reduceIte,
      ars222Tableau_explicit_matrix_two_zero, ars222Tableau_explicit_matrix_two_one,
      ars222Tableau_implicit_matrix_two_zero, ars222Tableau_implicit_matrix_two_one,
      ars222Tableau_implicit_matrix_two_two, zero_mul, zero_add, add_zero,
      show (fun y ↦ F τ 0 y k) = fun y ↦ fn y k from
        funext fun y ↦ ars222_stage0_eq (hstep τ hτ) y hk]
    dsimp only [ν, δ]
    have hden2 : τ + dt * dirk2Nu ≠ 0 := (add_pos hτ hdtν_pos).ne'
    field_simp [hden2]
    ring
  rw [tendsto_congr' hF2_diff]
  have hcol_lim : Tendsto
      (fun τ ↦ (1 / τ) *
        (eqM (dvmDensity K Δv (F τ 1 x)) (dvmVelocity K a Δv (F τ 1 x)) k - F τ 1 x k))
      (𝓝[>] 0)
      (𝓝 ((eqM ρ1 u1 k - (fn x k - dt * ν * advOp k (fun y ↦ fn y k) x)) / (0 + dt * ν))) := by
    rw [tendsto_congr' hF1_eq]
    refine Tendsto.div tendsto_const_nhds ?_ (by positivity)
    exact (continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpre_lim : Tendsto (fun τ : ℝ ↦ τ / (τ + dt * ν)) (𝓝[>] 0) (𝓝 (0 / (0 + dt * ν))) := by
    refine Tendsto.div (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      (by positivity)
    exact (continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hbracket : Tendsto
      (fun τ ↦
        (fn x k - dt * (δ * advOp k (fun y ↦ fn y k) x +
            (1 - δ) * advOp k (fun y ↦ F τ 1 y k) x) +
          dt * (1 - ν) * ((1 / τ) * (eqM (dvmDensity K Δv (F τ 1 x))
            (dvmVelocity K a Δv (F τ 1 x)) k - F τ 1 x k))) -
          eqM (dvmDensity K Δv (F τ 2 x)) (dvmVelocity K a Δv (F τ 2 x)) k)
      (𝓝[>] 0)
      (𝓝 ((fn x k - dt * (δ * advOp k (fun y ↦ fn y k) x + (1 - δ) * L1) +
        dt * (1 - ν) * ((eqM ρ1 u1 k - (fn x k - dt * ν * advOp k (fun y ↦ fn y k) x)) /
          (0 + dt * ν))) - M2lim)) :=
    ((tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hadv_lim)))).add
      (tendsto_const_nhds.mul hcol_lim)).sub hM2_lim
  simpa using hpre_lim.mul hbracket

/-- **AP Macroscopic Moment Limit (`τ → 0⁺`)**: when the explicit stage-1 advection fluxes
`τ ↦ advOp m (fun y ↦ F τ 1 y m) x` converge to `advOp m (fun y ↦ M₁ y m) x` for all `m ∈ K`,
the `ARS(2,2,2)` readout density and momentum `(dvmDensity K Δv (fNext τ x),
dvmMomentum K a Δv (fNext τ x))` converge as `τ → 0⁺` to
`(ars222LimitingDensity, ars222LimitingMomentum)`. -/
theorem dvm_ars222_ap_macroscopic_moments
    (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) {dt : ℝ}
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (F : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fNext : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (hstep : ∀ τ > 0, IsIMEXDVMStageStep ars222Tableau K a Δv τ dt advOp eqM fn
      (F τ) (fNext τ))
    (hcons : ∀ τ > 0, ∀ j : Fin 3, ∀ x,
      IsDiscreteMaxwellianFor K a Δv
        (eqM (dvmDensity K Δv (F τ j x)) (dvmVelocity K a Δv (F τ j x))) (F τ j x))
    (x : EuclideanSpace ℝ (Fin 2))
    (M1 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (hadv1_lim : ∀ m ∈ K,
      Tendsto (fun τ ↦ advOp m (fun y ↦ F τ 1 y m) x) (𝓝[>] 0)
        (𝓝 (advOp m (fun y ↦ M1 y m) x))) :
    Tendsto (fun τ ↦ dvmDensity K Δv (fNext τ x)) (𝓝[>] 0)
      (𝓝 (ars222LimitingDensity K Δv dt advOp fn M1 x)) ∧
    Tendsto (fun τ ↦ dvmMomentum K a Δv (fNext τ x)) (𝓝[>] 0)
      (𝓝 (ars222LimitingMomentum K a Δv dt advOp fn M1 x)) := by
  set δ := ars222Delta
  have hd_eq : ∀ᶠ τ in 𝓝[>] 0,
      dvmDensity K Δv (fNext τ x) =
        dvmDensity K Δv (fn x) -
          dt * (δ * dvmDensity K Δv (fun m ↦ advOp m (fun y ↦ fn y m) x) +
            (1 - δ) * dvmDensity K Δv (fun m ↦ advOp m (fun y ↦ F τ 1 y m) x)) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hdec := dvm_imex_moment_decoupling
      (ars222Tableau_isDIRKExplicit.2) (hcons τ hτ) (hstep τ hτ)
    rw [hdec.2.2.1 x, Fin.sum_univ_three]
    simp only [ars222Tableau_explicit_weights_zero,
      ars222Tableau_explicit_weights_one, ars222Tableau_explicit_weights_two, zero_mul, add_zero]
    have hadv0 : dvmDensity K Δv (fun m ↦ advOp m (fun y ↦ F τ 0 y m) x) =
        dvmDensity K Δv (fun m ↦ advOp m (fun y ↦ fn y m) x) := by
      rw [dvmDensity_def, dvmDensity_def]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [show (fun y ↦ F τ 0 y m) = fun y ↦ fn y m from
          funext fun y ↦ ars222_stage0_eq (hstep τ hτ) y hm]
    rw [hadv0]
  have hm_eq : ∀ᶠ τ in 𝓝[>] 0,
      dvmMomentum K a Δv (fNext τ x) =
        dvmMomentum K a Δv (fn x) -
          dt • (δ • dvmMomentum K a Δv (fun m ↦ advOp m (fun y ↦ fn y m) x) +
            (1 - δ) • dvmMomentum K a Δv (fun m ↦ advOp m (fun y ↦ F τ 1 y m) x)) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hdec := dvm_imex_moment_decoupling
      (ars222Tableau_isDIRKExplicit.2) (hcons τ hτ) (hstep τ hτ)
    rw [hdec.2.2.2 x, Fin.sum_univ_three]
    simp only [ars222Tableau_explicit_weights_zero,
      ars222Tableau_explicit_weights_one, ars222Tableau_explicit_weights_two, zero_smul, add_zero]
    have hadv0 : dvmMomentum K a Δv (fun m ↦ advOp m (fun y ↦ F τ 0 y m) x) =
        dvmMomentum K a Δv (fun m ↦ advOp m (fun y ↦ fn y m) x) := by
      rw [dvmMomentum_def, dvmMomentum_def]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [show (fun y ↦ F τ 0 y m) = fun y ↦ fn y m from
          funext fun y ↦ ars222_stage0_eq (hstep τ hτ) y hm]
    rw [hadv0]
  have hd_sum_lim :
      Tendsto (fun τ ↦ dvmDensity K Δv (fun m ↦ advOp m (fun y ↦ F τ 1 y m) x))
        (𝓝[>] 0) (𝓝 (dvmDensity K Δv (fun m ↦ advOp m (fun y ↦ M1 y m) x))) := by
    simp only [dvmDensity_def]
    exact tendsto_finsetSum K fun m hm ↦ (hadv1_lim m hm).mul_const (dvmCellVol Δv)
  have hm_sum_lim :
      Tendsto (fun τ ↦ dvmMomentum K a Δv (fun m ↦ advOp m (fun y ↦ F τ 1 y m) x))
        (𝓝[>] 0) (𝓝 (dvmMomentum K a Δv (fun m ↦ advOp m (fun y ↦ M1 y m) x))) := by
    simp only [dvmMomentum_def]
    exact tendsto_finsetSum K fun m hm ↦
      ((hadv1_lim m hm).mul_const (dvmCellVol Δv)).smul_const (dvmVel a Δv m)
  refine ⟨?_, ?_⟩
  · rw [tendsto_congr' hd_eq, ars222LimitingDensity_def]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hd_sum_lim)))
  · rw [tendsto_congr' hm_eq, ars222LimitingMomentum_def]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.smul
      (tendsto_const_nhds.add (tendsto_const_nhds.smul hm_sum_lim)))

/-- **Asymptotic-Preserving (AP) Stiffly Accurate Limit (`τ → 0⁺`) (`lines 942–948`)**: under
`ARS(2,2,2)` (`dt > 0`) with conservative equilibrium `eqM` that is continuous at the limiting
nonvanishing macroscopic state `(ρLim, ρLim⁻¹ • mLim)`, the full next-step kinetic distribution
`fNext τ x k` converges as `τ → 0⁺` to the exact local Maxwellian `eqM ρLim (ρLim⁻¹ • mLim) k`. -/
theorem dvm_ars222_ap_stiffly_accurate_limit
    (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) {dt : ℝ} (hdt : 0 < dt)
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (F : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fNext : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (hstep : ∀ τ > 0, IsIMEXDVMStageStep ars222Tableau K a Δv τ dt advOp eqM fn
      (F τ) (fNext τ))
    (hcons : ∀ τ > 0, ∀ j : Fin 3, ∀ x,
      IsDiscreteMaxwellianFor K a Δv
        (eqM (dvmDensity K Δv (F τ j x)) (dvmVelocity K a Δv (F τ j x))) (F τ j x))
    (x : EuclideanSpace ℝ (Fin 2)) {k : ℤ × ℤ} (hk : k ∈ K)
    (M1 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (hadv1_lim : ∀ m ∈ K,
      Tendsto (fun τ ↦ advOp m (fun y ↦ F τ 1 y m) x) (𝓝[>] 0)
        (𝓝 (advOp m (fun y ↦ M1 y m) x)))
    (hρLim : ars222LimitingDensity K Δv dt advOp fn M1 x ≠ 0)
    (heqM_cont :
      ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ eqM p.1 p.2 k)
        (ars222LimitingDensity K Δv dt advOp fn M1 x,
          (ars222LimitingDensity K Δv dt advOp fn M1 x)⁻¹ •
            ars222LimitingMomentum K a Δv dt advOp fn M1 x)) :
    Tendsto (fun τ ↦ fNext τ x k) (𝓝[>] 0)
      (𝓝 (eqM (ars222LimitingDensity K Δv dt advOp fn M1 x)
        ((ars222LimitingDensity K Δv dt advOp fn M1 x)⁻¹ •
          ars222LimitingMomentum K a Δv dt advOp fn M1 x) k)) := by
  set ρLim := ars222LimitingDensity K Δv dt advOp fn M1 x
  set mLim := ars222LimitingMomentum K a Δv dt advOp fn M1 x
  have hmom := dvm_ars222_ap_macroscopic_moments K a Δv advOp eqM fn F fNext hstep hcons x
    M1 hadv1_lim
  have hF2_dens_lim : Tendsto (fun τ ↦ dvmDensity K Δv (F τ 2 x)) (𝓝[>] 0) (𝓝 ρLim) := by
    have hcongr : ∀ᶠ τ in 𝓝[>] 0,
        dvmDensity K Δv (F τ 2 x) = dvmDensity K Δv (fNext τ x) := by
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      rw [dvmDensity_def, dvmDensity_def]
      exact Finset.sum_congr rfl fun m hm ↦ by rw [ars222_stage_last_eq (hstep τ hτ) x hm]
    exact hmom.1.congr' (EventuallyEq.symm hcongr)
  have hF2_mom_lim : Tendsto (fun τ ↦ dvmMomentum K a Δv (F τ 2 x)) (𝓝[>] 0) (𝓝 mLim) := by
    have hcongr : ∀ᶠ τ in 𝓝[>] 0,
        dvmMomentum K a Δv (F τ 2 x) = dvmMomentum K a Δv (fNext τ x) := by
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      rw [dvmMomentum_def, dvmMomentum_def]
      exact Finset.sum_congr rfl fun m hm ↦ by rw [ars222_stage_last_eq (hstep τ hτ) x hm]
    exact hmom.2.congr' (EventuallyEq.symm hcongr)
  have hρ_ne_ev : ∀ᶠ τ in 𝓝[>] 0, dvmDensity K Δv (F τ 2 x) ≠ 0 :=
    hF2_dens_lim.eventually_ne hρLim
  have hF2_vel_lim :
      Tendsto (fun τ ↦ dvmVelocity K a Δv (F τ 2 x)) (𝓝[>] 0) (𝓝 (ρLim⁻¹ • mLim)) := by
    have hcongr : ∀ᶠ τ in 𝓝[>] 0,
        dvmVelocity K a Δv (F τ 2 x) =
          (dvmDensity K Δv (F τ 2 x))⁻¹ • dvmMomentum K a Δv (F τ 2 x) := by
      filter_upwards [hρ_ne_ev] with τ hne
      exact dvmVelocity_of_density_ne_zero hne
    rw [tendsto_congr' hcongr]
    exact (hF2_dens_lim.inv₀ hρLim).smul hF2_mom_lim
  have hM2_lim :
      Tendsto (fun τ ↦ eqM (dvmDensity K Δv (F τ 2 x)) (dvmVelocity K a Δv (F τ 2 x)) k)
        (𝓝[>] 0) (𝓝 (eqM ρLim (ρLim⁻¹ • mLim) k)) :=
    heqM_cont.tendsto.comp (hF2_dens_lim.prodMk_nhds hF2_vel_lim)
  have hdiff_lim := dvm_ars222_ap_stage_two_sub_eq_zero K a Δv hdt advOp eqM fn F fNext
    hstep hcons x hk (hadv1_lim k hk) hM2_lim
  have hF2_lim : Tendsto (fun τ ↦ F τ 2 x k) (𝓝[>] 0) (𝓝 (eqM ρLim (ρLim⁻¹ • mLim) k)) := by
    simpa using hdiff_lim.add hM2_lim
  have hcongr_next : ∀ᶠ τ in 𝓝[>] 0, fNext τ x k = F τ 2 x k := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact ars222_stage_last_eq (hstep τ hτ) x hk
  exact hF2_lim.congr' (EventuallyEq.symm hcongr_next)

end IMEXAP

/-! ### WENO3 Spatial Discretization Hook and 2D $2 \times 2$ Witness -/

section Weno3Advection

/-- Conservative third-order Lax–Friedrichs WENO3 discretization of the discrete-velocity
advection term `v_k · ∇_x g(x)` on `EuclideanSpace ℝ (Fin 2)` using
`NumericalAnalysis.weno3LFDivOp`. -/
noncomputable def dvmWeno3AdvOp (a Δv : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) (dx : Fin 2 → ℝ)
    (k : ℤ × ℤ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  NumericalAnalysis.weno3LFDivOp ε dx (fun j ↦ |dvmVel a Δv k j|)
    (fun j _ s ↦ dvmVel a Δv k j * s) g x

/-- Definitional unfolding of `dvmWeno3AdvOp`. -/
lemma dvmWeno3AdvOp_def (a Δv : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) (dx : Fin 2 → ℝ)
    (k : ℤ × ℤ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dvmWeno3AdvOp a Δv ε dx k g x =
      NumericalAnalysis.weno3LFDivOp ε dx (fun j ↦ |dvmVel a Δv k j|)
        (fun j _ s ↦ dvmVel a Δv k j * s) g x := rfl

/-- Constant-state annihilation of `dvmWeno3AdvOp` (`0 < ε`). -/
@[simp] theorem dvmWeno3AdvOp_const (a Δv : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε)
    (dx : Fin 2 → ℝ) (k : ℤ × ℤ) (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dvmWeno3AdvOp a Δv ε dx k (fun _ ↦ c) x = 0 :=
  NumericalAnalysis.weno3LFDivOp_const hε dx (fun j ↦ |dvmVel a Δv k j|) c
    (fun j ↦ dvmVel a Δv k j * c) (fun _ _ ↦ rfl) x

/-- Affine exactness of `dvmWeno3AdvOp`: for any `0 < ε` and `∀ j, dx j ≠ 0`, `dvmWeno3AdvOp`
recovers the exact directional derivative `∑ j, v_k j * b j` on `g(y) = c₀ + ∑ i, b i * y i`. -/
theorem dvmWeno3AdvOp_affine (a Δv : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε)
    {dx : Fin 2 → ℝ} (hdx : ∀ j, dx j ≠ 0) (k : ℤ × ℤ) (c₀ : ℝ) (b : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    dvmWeno3AdvOp a Δv ε dx k (fun y ↦ c₀ + ∑ i : Fin 2, b i * y i) x =
      ∑ j : Fin 2, dvmVel a Δv k j * b j := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ c₀ + ∑ i : Fin 2, b i * y i
  have hg_shift : ∀ j : Fin 2, ∀ z : EuclideanSpace ℝ (Fin 2), ∀ s : ℝ,
      g (z + EuclideanSpace.single j s) = g z + s * b j := fun j z s ↦ by
    dsimp only [g]
    have hsum : ∑ i : Fin 2, b i * (z + EuclideanSpace.single j s) i =
        (∑ i : Fin 2, b i * z i) + s * b j := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases j <;> simp <;> ring
    rw [hsum]
    ring
  have hweno_neg : ∀ u r : ℝ,
      NumericalAnalysis.weno3ReconNeg ε u (u + r) (u + 2 * r) = u + r / 2 := fun u r ↦ by
    have haff := NumericalAnalysis.weno3ReconNeg_affine hε (u + r) r
    convert haff using 1
    · congr 1 <;> ring
    · ring
  have hflux : ∀ j : Fin 2, ∀ z : EuclideanSpace ℝ (Fin 2),
      NumericalAnalysis.weno3LFFlux ε (dx j) |dvmVel a Δv k j|
          (fun _ s ↦ dvmVel a Δv k j * s) g j z =
        dvmVel a Δv k j * (g z + dx j * b j / 2) := fun j z ↦ by
    rw [NumericalAnalysis.weno3LFFlux_def]
    dsimp only
    set v := dvmVel a Δv k j
    set α := |dvmVel a Δv k j|
    have hL : g (z + EuclideanSpace.single j (-dx j)) = g z - dx j * b j := by
      rw [hg_shift]; ring
    have hR : g (z + EuclideanSpace.single j (dx j)) = g z + dx j * b j := hg_shift j z (dx j)
    have hR2 : g (z + EuclideanSpace.single j (2 * dx j)) = g z + 2 * (dx j * b j) := by
      rw [hg_shift]; ring
    have hp1 : NumericalAnalysis.lfFluxPos α (v * g (z + EuclideanSpace.single j (-dx j)))
        (g (z + EuclideanSpace.single j (-dx j))) =
        NumericalAnalysis.lfFluxPos α (v * g z) (g z) -
          ((1 / 2) * (v + α) * (dx j * b j)) := by
      rw [NumericalAnalysis.lfFluxPos_def, NumericalAnalysis.lfFluxPos_def, hL]; ring
    have hp2 : NumericalAnalysis.lfFluxPos α (v * g (z + EuclideanSpace.single j (dx j)))
        (g (z + EuclideanSpace.single j (dx j))) =
        NumericalAnalysis.lfFluxPos α (v * g z) (g z) +
          ((1 / 2) * (v + α) * (dx j * b j)) := by
      rw [NumericalAnalysis.lfFluxPos_def, NumericalAnalysis.lfFluxPos_def, hR]; ring
    have hm1 : NumericalAnalysis.lfFluxNeg α (v * g (z + EuclideanSpace.single j (dx j)))
        (g (z + EuclideanSpace.single j (dx j))) =
        NumericalAnalysis.lfFluxNeg α (v * g z) (g z) +
          ((1 / 2) * (v - α) * (dx j * b j)) := by
      rw [NumericalAnalysis.lfFluxNeg_def, NumericalAnalysis.lfFluxNeg_def, hR]; ring
    have hm2 : NumericalAnalysis.lfFluxNeg α (v * g (z + EuclideanSpace.single j (2 * dx j)))
        (g (z + EuclideanSpace.single j (2 * dx j))) =
        NumericalAnalysis.lfFluxNeg α (v * g z) (g z) +
          2 * ((1 / 2) * (v - α) * (dx j * b j)) := by
      rw [NumericalAnalysis.lfFluxNeg_def, NumericalAnalysis.lfFluxNeg_def, hR2]; ring
    rw [hp1, hp2, hm1, hm2, NumericalAnalysis.weno3ReconPos_affine hε, hweno_neg]
    rw [NumericalAnalysis.lfFluxPos_def, NumericalAnalysis.lfFluxNeg_def]
    ring
  rw [dvmWeno3AdvOp_def, NumericalAnalysis.weno3LFDivOp_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hflux j x, hflux j (x + EuclideanSpace.single j (-dx j)), hg_shift j x (-dx j)]
  have hj := hdx j
  field_simp [hj]
  ring

/-- Discrete periodic flux conservation of `dvmWeno3AdvOp`: summing `dvmWeno3AdvOp` over any
periodic 2D grid vanishes identically. -/
theorem dvmWeno3AdvOp_sum_periodic_eq_zero (a Δv : EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (dx : Fin 2 → ℝ) (k : ℤ × ℤ) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (N : Fin 2 → ℕ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (hg : ∀ j y, g (y + EuclideanSpace.single j ((N j : ℝ) * dx j)) = g y) :
    ∑ p : (j : Fin 2) → Fin (N j),
      dvmWeno3AdvOp a Δv ε dx k g
        (x₀ + ∑ j : Fin 2, EuclideanSpace.single j (((p j : ℕ) : ℝ) * dx j)) = 0 :=
  NumericalAnalysis.weno3LFDivOp_sum_periodic_eq_zero ε dx _ _ g N x₀ hg (fun _ _ _ ↦ rfl)

private lemma tendsto_weno3ReconPos {ε : ℝ} (hε : 0 < ε)
    {F₁ F₂ F₃ : ℝ → ℝ} {L₁ L₂ L₃ : ℝ}
    (h₁ : Tendsto F₁ (𝓝[>] 0) (𝓝 L₁))
    (h₂ : Tendsto F₂ (𝓝[>] 0) (𝓝 L₂))
    (h₃ : Tendsto F₃ (𝓝[>] 0) (𝓝 L₃)) :
    Tendsto (fun τ ↦ NumericalAnalysis.weno3ReconPos ε (F₁ τ) (F₂ τ) (F₃ τ))
      (𝓝[>] 0) (𝓝 (NumericalAnalysis.weno3ReconPos ε L₁ L₂ L₃)) := by
  have hβ0 : Tendsto (fun τ ↦ NumericalAnalysis.weno3Beta0 (F₁ τ) (F₂ τ))
      (𝓝[>] 0) (𝓝 (NumericalAnalysis.weno3Beta0 L₁ L₂)) := by
    simp only [NumericalAnalysis.weno3Beta0_def]
    exact (h₂.sub h₁).pow 2
  have hβ1 : Tendsto (fun τ ↦ NumericalAnalysis.weno3Beta1 (F₂ τ) (F₃ τ))
      (𝓝[>] 0) (𝓝 (NumericalAnalysis.weno3Beta1 L₂ L₃)) := by
    simp only [NumericalAnalysis.weno3Beta1_def]
    exact (h₃.sub h₂).pow 2
  have hα0 : Tendsto (fun τ ↦ NumericalAnalysis.weno3Alpha0 ε (F₁ τ) (F₂ τ))
      (𝓝[>] 0) (𝓝 (NumericalAnalysis.weno3Alpha0 ε L₁ L₂)) := by
    simp only [NumericalAnalysis.weno3Alpha0_def]
    refine tendsto_const_nhds.div ((tendsto_const_nhds.add hβ0).pow 2) ?_
    have h0 := NumericalAnalysis.add_weno3Beta0_pos hε L₁ L₂
    positivity
  have hα1 : Tendsto (fun τ ↦ NumericalAnalysis.weno3Alpha1 ε (F₂ τ) (F₃ τ))
      (𝓝[>] 0) (𝓝 (NumericalAnalysis.weno3Alpha1 ε L₂ L₃)) := by
    simp only [NumericalAnalysis.weno3Alpha1_def]
    refine tendsto_const_nhds.div ((tendsto_const_nhds.add hβ1).pow 2) ?_
    have h1 := NumericalAnalysis.add_weno3Beta1_pos hε L₂ L₃
    positivity
  have hden_ne :
      NumericalAnalysis.weno3Alpha0 ε L₁ L₂ + NumericalAnalysis.weno3Alpha1 ε L₂ L₃ ≠ 0 := by
    have ha0 := NumericalAnalysis.weno3Alpha0_pos hε L₁ L₂
    have ha1 := NumericalAnalysis.weno3Alpha1_pos hε L₂ L₃
    linarith
  have hw0 : Tendsto (fun τ ↦ NumericalAnalysis.weno3Weight0 ε (F₁ τ) (F₂ τ) (F₃ τ))
      (𝓝[>] 0) (𝓝 (NumericalAnalysis.weno3Weight0 ε L₁ L₂ L₃)) := by
    simp only [NumericalAnalysis.weno3Weight0_def]
    exact hα0.div (hα0.add hα1) hden_ne
  have hw1 : Tendsto (fun τ ↦ NumericalAnalysis.weno3Weight1 ε (F₁ τ) (F₂ τ) (F₃ τ))
      (𝓝[>] 0) (𝓝 (NumericalAnalysis.weno3Weight1 ε L₁ L₂ L₃)) := by
    simp only [NumericalAnalysis.weno3Weight1_def]
    exact hα1.div (hα0.add hα1) hden_ne
  simp only [NumericalAnalysis.weno3ReconPos_def]
  exact (hw0.mul ((tendsto_const_nhds.mul h₁).add (tendsto_const_nhds.mul h₂))).add
    (hw1.mul ((tendsto_const_nhds.mul h₂).add (tendsto_const_nhds.mul h₃)))

private lemma tendsto_weno3LFFlux_linear {ε : ℝ} (hε : 0 < ε) (h α v : ℝ)
    {G : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : EuclideanSpace ℝ (Fin 2) → ℝ}
    {j : Fin 2} {z : EuclideanSpace ℝ (Fin 2)}
    (hG : ∀ y, Tendsto (fun τ ↦ G τ y) (𝓝[>] 0) (𝓝 (M y))) :
    Tendsto
      (fun τ ↦ NumericalAnalysis.weno3LFFlux ε h α (fun _ s ↦ v * s) (G τ) j z)
      (𝓝[>] 0)
      (𝓝 (NumericalAnalysis.weno3LFFlux ε h α (fun _ s ↦ v * s) M j z)) := by
  have hP : ∀ w : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun τ ↦ NumericalAnalysis.lfFluxPos α (v * G τ w) (G τ w))
        (𝓝[>] 0) (𝓝 (NumericalAnalysis.lfFluxPos α (v * M w) (M w))) := fun w ↦ by
    simp only [NumericalAnalysis.lfFluxPos_def]
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (hG w)).add (tendsto_const_nhds.mul (hG w)))
  have hM : ∀ w : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun τ ↦ NumericalAnalysis.lfFluxNeg α (v * G τ w) (G τ w))
        (𝓝[>] 0) (𝓝 (NumericalAnalysis.lfFluxNeg α (v * M w) (M w))) := fun w ↦ by
    simp only [NumericalAnalysis.lfFluxNeg_def]
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (hG w)).sub (tendsto_const_nhds.mul (hG w)))
  simp_rw [NumericalAnalysis.weno3LFFlux_def, NumericalAnalysis.weno3ReconNeg_def]
  exact
    (tendsto_weno3ReconPos hε
      (hP (z + EuclideanSpace.single j (-h)))
      (hP z)
      (hP (z + EuclideanSpace.single j h))).add
    (tendsto_weno3ReconPos hε
      (hM (z + EuclideanSpace.single j (2 * h)))
      (hM (z + EuclideanSpace.single j h))
      (hM z))

/-- Stencil continuity of `dvmWeno3AdvOp` (`0 < ε`): whenever `G τ y → M y` pointwise on
`EuclideanSpace ℝ (Fin 2)` as `τ → 0⁺`,
`dvmWeno3AdvOp a Δv ε dx k (G τ) x → dvmWeno3AdvOp a Δv ε dx k M x`. -/
theorem dvmWeno3AdvOp_continuous (a Δv : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε)
    (dx : Fin 2 → ℝ) (k : ℤ × ℤ)
    {G : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {M : EuclideanSpace ℝ (Fin 2) → ℝ}
    (x : EuclideanSpace ℝ (Fin 2))
    (hG : ∀ y, Tendsto (fun τ ↦ G τ y) (𝓝[>] 0) (𝓝 (M y))) :
    Tendsto (fun τ ↦ dvmWeno3AdvOp a Δv ε dx k (G τ) x) (𝓝[>] 0)
      (𝓝 (dvmWeno3AdvOp a Δv ε dx k M x)) := by
  simp only [dvmWeno3AdvOp_def, NumericalAnalysis.weno3LFDivOp_def]
  exact tendsto_finsetSum Finset.univ fun j _ ↦
    ((tendsto_weno3LFFlux_linear hε (dx j) |dvmVel a Δv k j| (dvmVel a Δv k j) hG).sub
      (tendsto_weno3LFFlux_linear hε (dx j) |dvmVel a Δv k j| (dvmVel a Δv k j) hG)).div_const
      (dx j)

/-- **Full Coupled WENO3 + `ARS(2,2,2)` Asymptotic-Preserving Limit (`τ → 0⁺`)**:
combining `dvm_ars222_ap_stage_one`, `dvmWeno3AdvOp_continuous` (`0 < ε`), and
`dvm_ars222_ap_stiffly_accurate_limit`, the fully discrete WENO3 + `ARS(2,2,2)` kinetic update
`fNext τ x k` converges unconditionally as `τ → 0⁺` to the exact limiting discrete Maxwellian
`eqM ρLim (ρLim⁻¹ • mLim) k` constructed from `fn` and the stage-1 Maxwellian `M₁`. -/
theorem dvm_ars222_weno3_ap_limit
    (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) {ε dt : ℝ}
    (hε : 0 < ε) (hdt : 0 < dt) (dx : Fin 2 → ℝ)
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (F : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fNext : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (hstep : ∀ τ > 0, IsIMEXDVMStageStep ars222Tableau K a Δv τ dt
      (dvmWeno3AdvOp a Δv ε dx) eqM fn (F τ) (fNext τ))
    (hcons : ∀ τ > 0, ∀ j : Fin 3, ∀ y,
      IsDiscreteMaxwellianFor K a Δv
        (eqM (dvmDensity K Δv (F τ j y)) (dvmVelocity K a Δv (F τ j y))) (F τ j y))
    (x : EuclideanSpace ℝ (Fin 2)) {k : ℤ × ℤ} (hk : k ∈ K)
    (hρLim :
      let advOp := dvmWeno3AdvOp a Δv ε dx
      let M1 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun y ↦
        eqM (ars222Stage1Density K Δv dt advOp fn y)
          (ars222Stage1Velocity K a Δv dt advOp fn y)
      ars222LimitingDensity K Δv dt advOp fn M1 x ≠ 0)
    (heqM_cont :
      let advOp := dvmWeno3AdvOp a Δv ε dx
      let M1 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun y ↦
        eqM (ars222Stage1Density K Δv dt advOp fn y)
          (ars222Stage1Velocity K a Δv dt advOp fn y)
      let ρLim := ars222LimitingDensity K Δv dt advOp fn M1 x
      let mLim := ars222LimitingMomentum K a Δv dt advOp fn M1 x
      ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ eqM p.1 p.2 k)
        (ρLim, ρLim⁻¹ • mLim)) :
    let advOp := dvmWeno3AdvOp a Δv ε dx
    let M1 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun y ↦
      eqM (ars222Stage1Density K Δv dt advOp fn y)
        (ars222Stage1Velocity K a Δv dt advOp fn y)
    let ρLim := ars222LimitingDensity K Δv dt advOp fn M1 x
    let mLim := ars222LimitingMomentum K a Δv dt advOp fn M1 x
    Tendsto (fun τ ↦ fNext τ x k) (𝓝[>] 0) (𝓝 (eqM ρLim (ρLim⁻¹ • mLim) k)) := by
  let advOp := dvmWeno3AdvOp a Δv ε dx
  let M1 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun y ↦
    eqM (ars222Stage1Density K Δv dt advOp fn y)
      (ars222Stage1Velocity K a Δv dt advOp fn y)
  have hadv1_lim : ∀ m ∈ K,
      Tendsto (fun τ ↦ advOp m (fun y ↦ F τ 1 y m) x) (𝓝[>] 0)
        (𝓝 (advOp m (fun y ↦ M1 y m) x)) := fun m hm ↦
    dvmWeno3AdvOp_continuous a Δv hε dx m x fun y ↦
      dvm_ars222_ap_stage_one K a Δv hdt advOp eqM fn F fNext hstep hcons y hm
  exact dvm_ars222_ap_stiffly_accurate_limit K a Δv hdt advOp eqM fn F fNext hstep hcons x hk
    M1 hadv1_lim hρLim heqM_cont

private lemma dvm2x2_witness_moments
    (K : Finset (ℤ × ℤ)) (hK : K = dvmGrid 0 1 0 1)
    (a Δv : EuclideanSpace ℝ (Fin 2))
    (ha : a = WithLp.toLp 2 ![-(1 / 2 : ℝ), -(1 / 2 : ℝ)])
    (hΔv : Δv = WithLp.toLp 2 ![1, 1])
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (heqM : eqM = fun ρ u k ↦
      (ρ / 4) * (1 + 4 * (dvmVel a Δv k 0 * u 0 + dvmVel a Δv k 1 * u 1)))
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (hfn : fn = fun _ k ↦ if k = (0, 0) ∨ k = (1, 1) then 1 / 2 else 0) :
    (∀ ρ u, dvmDensity K Δv (eqM ρ u) = ρ) ∧
    (∀ ρ u, dvmMomentum K a Δv (eqM ρ u) = ρ • u) ∧
    (∀ x, dvmDensity K Δv (fn x) = 1) ∧
    (∀ x, dvmMomentum K a Δv (fn x) = 0) := by
  have hIcc : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
  have hvol : dvmCellVol Δv = 1 := by simp [dvmCellVol_def, hΔv]
  refine ⟨fun ρ u ↦ ?_, fun ρ u ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp only [dvmDensity_def, hK, dvmGrid_def, hIcc, hvol, mul_one]
    rw [Finset.sum_product, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    simp_rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    simp only [heqM, dvmVel_apply_zero, dvmVel_apply_one, ha, hΔv]; norm_num; ring
  · ext j; change dvmMomentum K a Δv (eqM ρ u) j = (ρ • u) j; rw [dvmMomentum_apply]
    simp only [hK, dvmGrid_def, hIcc, hvol, mul_one, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_product]
    fin_cases j <;>
    · rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
      simp_rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
      simp only [heqM, dvmVel_apply_zero, dvmVel_apply_one, ha, hΔv]; norm_num; ring
  · simp only [dvmDensity_def, hK, dvmGrid_def, hIcc, hvol, mul_one]
    rw [Finset.sum_product, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    simp_rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    simp only [hfn]; norm_num
  · ext j; change dvmMomentum K a Δv (fn _) j = 0; rw [dvmMomentum_apply]
    simp only [hK, dvmGrid_def, hIcc, hvol, mul_one, hfn]; rw [Finset.sum_product]
    fin_cases j <;>
    · rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
      simp_rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
      simp only [ha, hΔv]; norm_num

/-- **Explicit Non-Vacuous 2D $2 \times 2$ DVM + `ARS(2,2,2)` + WENO3 Witness**:
on the four-velocity grid `K = dvmGrid 0 1 0 1` (`(±1/2, ±1/2)`), with conservative discrete
equilibrium `eqM` and a non-equilibrium initial distribution `(1/2, 0, 0, 1/2)` (`ρ = 1`, `u = 0`),
all hypotheses of `dvm_ars222_explicit_stage_solution` and `dvm_ars222_weno3_ap_limit` hold
jointly, `fn 0 (0, 0) ≠ eqM 1 0 (0, 0)`, and the `ARS(2,2,2)` readout relaxes strictly to
`1 / 4 = eqM 1 0 (0, 0)` as `τ → 0⁺`. -/
theorem dvm2x2_ars222_witness (dt : ℝ) (hdt : 0 < dt) :
    let K := dvmGrid 0 1 0 1
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2 : ℝ), -(1 / 2 : ℝ)]
    let Δv : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let dx : Fin 2 → ℝ := fun _ ↦ 1
    let eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun ρ u k ↦
      (ρ / 4) * (1 + 4 * (dvmVel a Δv k 0 * u 0 + dvmVel a Δv k 1 * u 1))
    let fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun _ k ↦
      if k = (0, 0) ∨ k = (1, 1) then 1 / 2 else 0
    let advOp := dvmWeno3AdvOp a Δv (1 / 100) dx
    let F := fun τ ↦ ars222DVMForwardStages K a Δv τ dt advOp eqM fn
    (∀ τ > 0, IsIMEXDVMStageStep ars222Tableau K a Δv τ dt advOp eqM fn (F τ) (F τ 2)) ∧
    fn 0 (0, 0) ≠ eqM 1 0 (0, 0) ∧
    Tendsto (fun τ ↦ F τ 2 0 (0, 0)) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  let K := dvmGrid 0 1 0 1
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2 : ℝ), -(1 / 2 : ℝ)]
  let Δv : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let dx : Fin 2 → ℝ := fun _ ↦ 1
  let eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun ρ u k ↦
    (ρ / 4) * (1 + 4 * (dvmVel a Δv k 0 * u 0 + dvmVel a Δv k 1 * u 1))
  let fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun _ k ↦
    if k = (0, 0) ∨ k = (1, 1) then 1 / 2 else 0
  let advOp := dvmWeno3AdvOp a Δv (1 / 100) dx
  let F := fun τ ↦ ars222DVMForwardStages K a Δv τ dt advOp eqM fn
  obtain ⟨heq_dens, heq_mom, hfn_dens, hfn_mom⟩ :=
    dvm2x2_witness_moments K rfl a Δv rfl rfl eqM rfl fn rfl
  have hadv_fn : ∀ k x, advOp k (fun z ↦ fn z k) x = 0 := fun k x ↦
    dvmWeno3AdvOp_const a Δv (by norm_num) dx k _ x
  have hM1_eq : ∀ y,
      eqM (ars222Stage1Density K Δv dt advOp fn y)
        (ars222Stage1Velocity K a Δv dt advOp fn y) = eqM 1 0 := fun y ↦ by
    have hρ1 : ars222Stage1Density K Δv dt advOp fn y = 1 := by
      simp [ars222Stage1Density_def, hadv_fn, hfn_dens]
    have hm1 : ars222Stage1Momentum K a Δv dt advOp fn y = 0 := by
      simp [ars222Stage1Momentum_def, hadv_fn, hfn_mom]
    have hu1 : ars222Stage1Velocity K a Δv dt advOp fn y = 0 := by
      simp [ars222Stage1Velocity_def, hρ1, hm1]
    rw [hρ1, hu1]
  have hF1_const : ∀ τ x y k, F τ 1 x k = F τ 1 y k := fun τ x y k ↦ by
    dsimp only [F]
    rw [ars222DVMForwardStages_one, ars222DVMForwardStages_one, hadv_fn, hadv_fn, hM1_eq, hM1_eq]
  have hadv_F1 : ∀ τ k x, advOp k (fun z ↦ F τ 1 z k) x = 0 := fun τ k x ↦ by
    have hfun : (fun z ↦ F τ 1 z k) = fun _ ↦ F τ 1 0 k := funext fun z ↦ hF1_const τ z 0 k
    dsimp only [advOp]; rw [hfun]; exact dvmWeno3AdvOp_const a Δv (by norm_num) dx k _ x
  have hsol : ∀ τ > 0,
      IsIMEXDVMStageStep ars222Tableau K a Δv τ dt advOp eqM fn (F τ) (F τ 2) := fun τ hτ ↦ by
    refine (dvm_ars222_explicit_stage_solution K a Δv hτ hdt.le advOp eqM heq_dens heq_mom fn
      (fun x ↦ ?_) (fun x ↦ ?_)).1
    · simp [ars222Stage1Density_def, hadv_fn, hfn_dens]
    · have hadv_F1' : ∀ m,
          advOp m (fun y ↦ ars222DVMForwardStages K a Δv τ dt advOp eqM fn 1 y m) x = 0 :=
        fun m ↦ hadv_F1 τ m x
      simp [ars222LimitingDensity_def, hadv_fn, hadv_F1', hfn_dens]
  refine ⟨hsol, by dsimp only [fn, eqM, a, Δv, dvmVel_apply_zero, dvmVel_apply_one]; norm_num, ?_⟩
  have hF1_dens : ∀ τ > 0, ∀ y, dvmDensity K Δv (F τ 1 y) = 1 := fun τ hτ y ↦ by
    have hden_ne : τ + dt * dirk2Nu ≠ 0 := by have hν := dirk2Nu_pos; positivity
    have h1 : F τ 1 y = fun k ↦
        (τ / (τ + dt * dirk2Nu)) * fn y k +
          ((dt * dirk2Nu) / (τ + dt * dirk2Nu)) * eqM 1 0 k := by
      funext k; dsimp only [F]; rw [ars222DVMForwardStages_one, hadv_fn, hM1_eq]; ring
    rw [h1, dvmDensity_add, dvmDensity_smul, dvmDensity_smul, hfn_dens y, heq_dens]; field_simp
  have hF2_dens : ∀ τ > 0, ∀ y, dvmDensity K Δv (F τ 2 y) = 1 := fun τ hτ y ↦ by
    have hden_ne : τ + dt * dirk2Nu ≠ 0 := by have hν := dirk2Nu_pos; positivity
    have hρ2 : ars222LimitingDensity K Δv dt advOp fn (F τ 1) y = 1 := by
      simp [ars222LimitingDensity_def, hadv_fn, hadv_F1, hfn_dens]
    have hm2 : ars222LimitingMomentum K a Δv dt advOp fn (F τ 1) y = 0 := by
      simp [ars222LimitingMomentum_def, hadv_fn, hadv_F1, hfn_mom]
    have h2 : F τ 2 y = fun k ↦
        (τ / (τ + dt * dirk2Nu)) * fn y k +
          ((dt * (1 - dirk2Nu) / (τ + dt * dirk2Nu)) * (eqM 1 0 k - F τ 1 y k)) +
          ((dt * dirk2Nu) / (τ + dt * dirk2Nu)) * eqM 1 0 k := by
      funext k; dsimp only [F]; rw [ars222DVMForwardStages_two]
      change (τ * (fn y k - dt * (ars222Delta * advOp k (fun z ↦ fn z k) y +
            (1 - ars222Delta) * advOp k (fun z ↦ F τ 1 z k) y) +
            dt * (1 - dirk2Nu) * (1 / τ) *
              (eqM (ars222Stage1Density K Δv dt advOp fn y)
                (ars222Stage1Velocity K a Δv dt advOp fn y) k - F τ 1 y k)) +
          dt * dirk2Nu * eqM (ars222LimitingDensity K Δv dt advOp fn (F τ 1) y)
            (if ars222LimitingDensity K Δv dt advOp fn (F τ 1) y = 0 then 0
             else (ars222LimitingDensity K Δv dt advOp fn (F τ 1) y)⁻¹ •
               ars222LimitingMomentum K a Δv dt advOp fn (F τ 1) y) k) /
          (τ + dt * dirk2Nu) = _
      rw [hadv_fn, hadv_F1, hM1_eq, hρ2, hm2]
      simp only [one_ne_zero, ↓reduceIte, smul_zero, mul_zero, add_zero, sub_zero]
      field_simp [hτ.ne', hden_ne]; ring
    rw [h2, dvmDensity_add, dvmDensity_add, dvmDensity_smul, dvmDensity_smul, dvmDensity_smul,
      dvmDensity_sub, hfn_dens y, heq_dens, hF1_dens τ hτ y, sub_self, mul_zero, add_zero]
    field_simp
  have hcons : ∀ τ > 0, ∀ j : Fin 3, ∀ y,
      IsDiscreteMaxwellianFor K a Δv
        (eqM (dvmDensity K Δv (F τ j y)) (dvmVelocity K a Δv (F τ j y))) (F τ j y) :=
    fun τ hτ j y ↦ ⟨heq_dens _ _, by
      rw [heq_mom]; refine dvmDensity_smul_dvmVelocity (match j with
        | ⟨0, _⟩ => by
          change dvmDensity K Δv (F τ 0 y) ≠ 0
          rw [show F τ 0 y = fn y from
            congrFun (ars222DVMForwardStages_zero K a Δv τ dt advOp eqM fn) y, hfn_dens y]
          exact one_ne_zero
        | ⟨1, _⟩ => by change dvmDensity K Δv (F τ 1 y) ≠ 0; rw [hF1_dens τ hτ y]; exact one_ne_zero
        | ⟨2, _⟩ => by
          change dvmDensity K Δv (F τ 2 y) ≠ 0; rw [hF2_dens τ hτ y]; exact one_ne_zero)⟩
  let M1 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun y ↦
    eqM (ars222Stage1Density K Δv dt advOp fn y) (ars222Stage1Velocity K a Δv dt advOp fn y)
  have hadv_M1 : ∀ m, advOp m (fun z ↦ M1 z m) 0 = 0 := fun m ↦ by
    have hfun : (fun z ↦ M1 z m) = fun _ ↦ eqM 1 0 m := funext fun z ↦ by
      simpa [M1] using congrFun (hM1_eq z) m
    dsimp only [advOp]; rw [hfun]; exact dvmWeno3AdvOp_const a Δv (by norm_num) dx m _ 0
  have hρLim : ars222LimitingDensity K Δv dt advOp fn M1 0 = 1 := by
    simp [ars222LimitingDensity_def, hadv_fn, hadv_M1, hfn_dens]
  have hmLim : ars222LimitingMomentum K a Δv dt advOp fn M1 0 = 0 := by
    simp [ars222LimitingMomentum_def, hadv_fn, hadv_M1, hfn_mom]
  have heqM_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ eqM p.1 p.2 (0, 0)) := by
    dsimp only [eqM]
    have hc0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd
    have hc1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd
    exact (continuous_fst.div_const 4).mul (continuous_const.add (continuous_const.mul
      ((continuous_const.mul hc0).add (continuous_const.mul hc1))))
  have hlim := dvm_ars222_weno3_ap_limit K a Δv (by norm_num) hdt dx eqM fn F
    (fun τ ↦ F τ 2) hsol hcons 0 (by simp [K, mem_dvmGrid_iff])
    (by dsimp only; rw [show dvmWeno3AdvOp a Δv (1 / 100) dx = advOp from rfl, hρLim]
        exact one_ne_zero)
    heqM_cont.continuousAt
  have hlim_rhs :
      eqM (ars222LimitingDensity K Δv dt (dvmWeno3AdvOp a Δv (1 / 100) dx) fn M1 0)
        ((ars222LimitingDensity K Δv dt (dvmWeno3AdvOp a Δv (1 / 100) dx) fn M1 0)⁻¹ •
          ars222LimitingMomentum K a Δv dt (dvmWeno3AdvOp a Δv (1 / 100) dx) fn M1 0) (0, 0) =
      1 / 4 := by
    change eqM (ars222LimitingDensity K Δv dt advOp fn M1 0)
      ((ars222LimitingDensity K Δv dt advOp fn M1 0)⁻¹ •
        ars222LimitingMomentum K a Δv dt advOp fn M1 0) (0, 0) = 1 / 4
    rw [hρLim, hmLim, smul_zero]; dsimp only [eqM]; norm_num
  convert hlim using 2; exact hlim_rhs.symm

end Weno3Advection

end Papers.arxiv_2202_00327
