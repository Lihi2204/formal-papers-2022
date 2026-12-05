module

public import Papers.arxiv_2205_12200.NonlinearShiftContinuity
public import Papers.arxiv_2205_12200.Recurrence

/-!
# Massera-Type Theorems for the Nonlinear Boundary-Forced Kawahara System

Section 3 of Roberto de A. Capistrano-Filho and Isadora Maria de Jesus, *Massera's theorems for a
higher order dispersive system* (`arXiv:2205.12200v1`, *Acta Applicandae Mathematicae* 185, 5
(2023)): existence and uniqueness of `T`-periodic (Theorem 1.3 / `main3`), quasi-periodic and
`ω`-quasi-periodic (Theorem 1.4 / `main4`, together with Claims 1 and 2 on the phase-shifted hull),
and Bohr/metric almost-periodic (Theorem 1.5 / `main5`) small bounded mild solutions in
`X = C_b(ℝ, H²(I))` for the boundary-forced Kawahara equation on `I = (0, 1)` with `|α| < 1`, plus
concrete non-trivial periodic and genuinely non-periodic two-frequency quasi-periodic solution
witnesses. All results are proved under standard Lean axioms.

## Main declarations

* `theorem_1_3_periodic_solution`, `theorem_1_3_periodic_solution_of_unique`: Theorem 1.3 (`main3`),
  `T`-periodicity of the unique small bounded Kawahara solution for `T`-periodic forcing `φ`.
* `claim_1_phase_shift`, `claim_2_hull_periodic`: Claims 1 and 2 of Section 3.2 on the phase-shifted
  family `u_{ᾱ}` and `2π`-periodicity of `U(ᾱ) = u_{ᾱ}(0)`.
* `theorem_1_4_omega_quasiperiodic_solution`, `theorem_1_4_quasiperiodic_solution`,
  `theorem_1_4_quasiperiodic_solution_of_unique`: Theorem 1.4 (`main4`), quasi-periodicity and
  `ω`-quasi-periodicity (both as `H²(I)` curves, as uniformly quasi-periodic spacetime profiles on
  `[0, 1] × ℝ`, and in the canonical `ODE.IsQuasiPeriodic` sense) without extra `C¹` assumptions on
  the torus profile `Φ`.
* `theorem_1_5_almost_periodic_lifted_solution`, `theorem_1_5_almost_periodic_solution`,
  `theorem_1_5_almost_periodic_solution_of_unique`: Theorem 1.5 (`main5`), metric and Bohr almost
  periodicity of `y` and `u` when `φ` and `φ'` are almost periodic.
* `exists_nontrivial_periodic_kawahara_solution`,
  `exists_nontrivial_nonperiodic_quasiperiodic_kawahara_solution`: concrete non-vacuity witnesses
  at `α = 1 / 2` producing nonzero `2π`-periodic and nonzero non-periodic `(1, √2)`-quasi-periodic
  mild solutions of the nonlinear Kawahara system.

## Source correspondence

* Section 1.5 & Section 3.1, Theorem 1.3 (`main.tex` L209–211,
  L584–596): `theorem_1_3_periodic_solution`.
* Section 1.5 & Section 3.2, Claims 1–2 & Theorem 1.4 (`main.tex` L214–216, L598–661,
  `\eqref{eq29}`): `claim_1_phase_shift`, `claim_2_hull_periodic`,
  `theorem_1_4_omega_quasiperiodic_solution`, `theorem_1_4_quasiperiodic_solution`.
* Section 1.5 & Section 3.3, Theorem 1.5 (`main.tex` L220–222, L663–741):
  `theorem_1_5_almost_periodic_lifted_solution`, `theorem_1_5_almost_periodic_solution`.
-/

public noncomputable section

open BoundedContinuousFunction

namespace Papers.arxiv_2205_12200

/-! ### 1. Periodic solutions: Theorem 1.3 (`main3`) -/

/-- **Theorem 1.3 (`main3`)**: if `φ ∈ C¹_b(ℝ)` satisfies `‖φ‖ ≤ kawaharaSmallForcingEps α hα` and
is `T`-periodic, then the unique small bounded mild solution `u = boundedKawaharaSolution α hα φ hφ`
is `T`-periodic in `H²(I)` and pointwise uniformly on `[0, 1]`. -/
theorem theorem_1_3_periodic_solution {α : ℝ} (hα : |α| < 1) (φ : ContDiffBoundedOne)
    (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) {T : ℝ}
    (hper : Function.Periodic (φ : ℝ → ℝ) T) :
    Function.Periodic (boundedKawaharaSolution α hα φ hφ : ℝ → HkSpace 2) T ∧
      ∀ (x : Set.Icc (0 : ℝ) 1) (t : ℝ),
        iteratedRepL 0 2 (by decide) (boundedKawaharaSolution α hα φ hφ (t + T)) x =
          iteratedRepL 0 2 (by decide) (boundedKawaharaSolution α hα φ hφ t) x := by
  have hφ_shift : φ.shift T = φ := by
    ext t
    rw [ContDiffBoundedOne.shift_apply]
    exact hper t
  have hu_shift : solutionShift T (boundedKawaharaSolution α hα φ hφ) =
      boundedKawaharaSolution α hα φ hφ := by
    refine eq_boundedKawaharaSolution_of_mild hα hφ ?_ ?_
    · have hs := (isKawaharaMildSolution_boundedKawaharaSolution hα hφ).shift T
      rwa [hφ_shift] at hs
    · rw [norm_solutionShift]
      exact norm_boundedKawaharaSolution_le hα hφ
  have hper_u : Function.Periodic (boundedKawaharaSolution α hα φ hφ : ℝ → HkSpace 2) T :=
    fun t ↦ by
      have ht := congrArg (fun v : SolutionSpace ↦ v t) hu_shift
      rw [solutionShift_apply] at ht
      exact ht
  exact ⟨hper_u, fun x t ↦ congrArg (fun w ↦ iteratedRepL 0 2 (by decide) w x) (hper_u t)⟩

/-- Corollary of Theorem 1.3 (`main3`) stated directly for any mild solution `u` satisfying the
Theorem 1.2 smallness bound `‖u‖ ≤ C ε`. -/
theorem theorem_1_3_periodic_solution_of_unique {α : ℝ} (hα : |α| < 1) (φ : ContDiffBoundedOne)
    (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) {u : SolutionSpace}
    (hu_mild : IsKawaharaMildSolution α hα φ u)
    (hu_norm : ‖u‖ ≤ kawaharaSolutionBoundConst α hα * kawaharaSmallForcingEps α hα)
    {T : ℝ} (hper : Function.Periodic (φ : ℝ → ℝ) T) :
    Function.Periodic (u : ℝ → HkSpace 2) T := by
  rw [eq_boundedKawaharaSolution_of_mild hα hφ hu_mild hu_norm]
  exact (theorem_1_3_periodic_solution hα φ hφ hper).1

/-! ### 2. Quasi-periodic solutions: Claims 1–2 and Theorem 1.4 (`main4`) -/

/-- **Claim 1** (Section 3.2, `main.tex:634–641`): for a phase-shifted family of small `C¹_b(ℝ)`
forcings `φ_{ᾱ}(t) = Φ(ᾱ + t ω)` generated by a `2π`-periodic profile `Φ`, the corresponding
unique small bounded Kawahara solutions satisfy `u_{ᾱ}(t + h) = u_{ᾱ + h ω}(t)` for all
`ᾱ ∈ ℝ^k` and `t, h ∈ ℝ`. -/
theorem claim_1_phase_shift {α : ℝ} (hα : |α| < 1) {k : ℕ} (ω : Fin k → ℝ)
    (Φ : C(Fin k → ℝ, ℝ))
    (φ_fam : (Fin k → ℝ) → ContDiffBoundedOne)
    (hφ_eq : ∀ (a : Fin k → ℝ) (t : ℝ), φ_fam a t = Φ (fun i ↦ a i + t * ω i))
    (hφ_small : ∀ a : Fin k → ℝ, ‖φ_fam a‖ ≤ kawaharaSmallForcingEps α hα)
    (a : Fin k → ℝ) (h : ℝ) :
    solutionShift h (boundedKawaharaSolution α hα (φ_fam a) (hφ_small a)) =
      boundedKawaharaSolution α hα (φ_fam (a + h • ω)) (hφ_small (a + h • ω)) ∧
      ∀ t : ℝ,
        boundedKawaharaSolution α hα (φ_fam a) (hφ_small a) (t + h) =
          boundedKawaharaSolution α hα (φ_fam (a + h • ω)) (hφ_small (a + h • ω)) t := by
  have hshift_eq : (φ_fam a).shift h = φ_fam (a + h • ω) := by
    ext t
    rw [ContDiffBoundedOne.shift_apply, hφ_eq, hφ_eq]
    congr 1; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hsol : solutionShift h (boundedKawaharaSolution α hα (φ_fam a) (hφ_small a)) =
      boundedKawaharaSolution α hα (φ_fam (a + h • ω)) (hφ_small (a + h • ω)) := by
    refine eq_boundedKawaharaSolution_of_mild hα (hφ_small (a + h • ω)) ?_ ?_
    · have hs := (isKawaharaMildSolution_boundedKawaharaSolution hα (hφ_small a)).shift h
      rwa [hshift_eq] at hs
    · rw [norm_solutionShift]
      exact norm_boundedKawaharaSolution_le hα (hφ_small a)
  exact ⟨hsol, fun t ↦ by
    have ht := congrArg (fun v : SolutionSpace ↦ v t) hsol
    rw [solutionShift_apply] at ht
    exact ht⟩

/-- **Claim 2** (Section 3.2, `main.tex:645–658`, `\eqref{eq29}`): defining `U(ᾱ) := u_{ᾱ}(0)` for
the phase-shifted solution family of Claim 1 with `2π`-periodic `Φ`, we have
`u_{ᾱ}(t) = U(ᾱ + t ω)`, `U(ᾱ + 2π e_i) = U(ᾱ)` for every coordinate `i : Fin k`, and
`u_0(t) = U(t ω)`. -/
theorem claim_2_hull_periodic {α : ℝ} (hα : |α| < 1) {k : ℕ} (ω : Fin k → ℝ)
    (Φ : C(Fin k → ℝ, ℝ))
    (hΦ_per : ∀ (v : Fin k → ℝ) (i : Fin k), Φ (v + (2 * Real.pi) • Pi.single i 1) = Φ v)
    (φ_fam : (Fin k → ℝ) → ContDiffBoundedOne)
    (hφ_eq : ∀ (a : Fin k → ℝ) (t : ℝ), φ_fam a t = Φ (fun i ↦ a i + t * ω i))
    (hφ_small : ∀ a : Fin k → ℝ, ‖φ_fam a‖ ≤ kawaharaSmallForcingEps α hα) :
    let U : (Fin k → ℝ) → HkSpace 2 :=
      fun a ↦ boundedKawaharaSolution α hα (φ_fam a) (hφ_small a) 0
    (∀ (a : Fin k → ℝ) (t : ℝ),
      boundedKawaharaSolution α hα (φ_fam a) (hφ_small a) t = U (a + t • ω)) ∧
    (∀ (a : Fin k → ℝ) (i : Fin k), U (a + (2 * Real.pi) • Pi.single i 1) = U a) ∧
    (∀ t : ℝ, boundedKawaharaSolution α hα (φ_fam 0) (hφ_small 0) t = U (fun i ↦ t * ω i)) := by
  intro U
  have hrep : ∀ (a : Fin k → ℝ) (t : ℝ),
      boundedKawaharaSolution α hα (φ_fam a) (hφ_small a) t = U (a + t • ω) := fun a t ↦ by
    have h1 := (claim_1_phase_shift hα ω Φ φ_fam hφ_eq hφ_small a t).2 0
    simpa [U] using h1
  have hper : ∀ (a : Fin k → ℝ) (i : Fin k), U (a + (2 * Real.pi) • Pi.single i 1) = U a := by
    intro a i
    let e : Fin k → ℝ := Pi.single i 1
    have hφ_per : φ_fam (a + (2 * Real.pi) • e) = φ_fam a := by
      ext t
      rw [hφ_eq, hφ_eq]
      have hvec : (fun j ↦ (a + (2 * Real.pi) • e) j + t * ω j) =
          (fun j ↦ a j + t * ω j) + (2 * Real.pi) • e := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hvec, hΦ_per]
    let v := boundedKawaharaSolution α hα (φ_fam (a + (2 * Real.pi) • e))
      (hφ_small (a + (2 * Real.pi) • e))
    have hv_mild : IsKawaharaMildSolution α hα (φ_fam a) v := by
      rw [← hφ_per]
      exact isKawaharaMildSolution_boundedKawaharaSolution hα (hφ_small (a + (2 * Real.pi) • e))
    have hv_norm : ‖v‖ ≤ kawaharaSolutionBoundConst α hα * kawaharaSmallForcingEps α hα :=
      norm_boundedKawaharaSolution_le hα (hφ_small (a + (2 * Real.pi) • e))
    have hsol : v = boundedKawaharaSolution α hα (φ_fam a) (hφ_small a) :=
      eq_boundedKawaharaSolution_of_mild hα (hφ_small a) hv_mild hv_norm
    exact congrArg (fun w : SolutionSpace ↦ w 0) hsol
  refine ⟨hrep, hper, fun t ↦ ?_⟩
  rw [hrep 0 t]
  congr 1; ext i; simp [smul_eq_mul]

/-- **Theorem 1.4 (`main4`, `ω`-quasi-periodic part)**: if `φ ∈ C¹_b(ℝ)` satisfies
`‖φ‖ ≤ kawaharaSmallForcingEps α hα` and is `ω`-quasi-periodic (with continuous `2π`-periodic
profile `Φ ∈ C(ℝ^k, ℝ)`, no `C¹` hypothesis on `Φ` required), then the unique small bounded mild
solution `u = boundedKawaharaSolution α hα φ hφ` is `ω`-quasi-periodic in `H²(I)` and admits a
continuous `2π`-periodic torus representation uniformly in `x ∈ [0, 1]`. -/
theorem theorem_1_4_omega_quasiperiodic_solution {α : ℝ} (hα : |α| < 1) {k : ℕ} (ω : Fin k → ℝ)
    (φ : ContDiffBoundedOne) (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα)
    (hqp : IsOmegaQuasiPeriodicForcing ω (φ : ℝ → ℝ)) :
    IsOmegaQuasiPeriodicCurve ω (boundedKawaharaSolution α hα φ hφ : ℝ → HkSpace 2) ∧
      IsOmegaTorusQuasiPeriodicUniform ω
        (fun x t ↦ iteratedRepL 0 2 (by decide) (boundedKawaharaSolution α hα φ hφ t) x) := by
  have hcurve : IsOmegaQuasiPeriodicCurve ω (boundedKawaharaSolution α hα φ hφ : ℝ → HkSpace 2) :=
    omegaQuasiPeriodicCurve_of_forcing_lipschitz hqp
      (boundedKawaharaSolution_shift_uniform_of_sup_close hα φ hφ)
  exact ⟨hcurve, isOmegaTorusQuasiPeriodicUniform_of_curve hcurve⟩

/-- **Theorem 1.4 (`main4`, full statement)**: for `φ ∈ C¹_b(ℝ)` with
`‖φ‖ ≤ kawaharaSmallForcingEps α hα` and `u = boundedKawaharaSolution α hα φ hφ`:
1. If `φ` is quasi-periodic (with rationally independent frequencies), then `u` is quasi-periodic
   in `H²(I)`, uniformly quasi-periodic on `[0, 1] × ℝ`, and `ODE.IsQuasiPeriodic`.
2. Moreover, for any frequency vector `ω : Fin k → ℝ`, if `φ` is `ω`-quasi-periodic in `t`, then `u`
   is `ω`-quasi-periodic in `t` (both in `H²(I)` and uniformly on `[0, 1]`), and if `ω` is
   rationally independent then `u` is uniformly `ω`-quasi-periodic
   (`IsOmegaQuasiPeriodicUniform`). -/
theorem theorem_1_4_quasiperiodic_solution {α : ℝ} (hα : |α| < 1) (φ : ContDiffBoundedOne)
    (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) :
    (IsQuasiPeriodicForcing (φ : ℝ → ℝ) →
      IsQuasiPeriodicCurve (boundedKawaharaSolution α hα φ hφ : ℝ → HkSpace 2) ∧
      IsQuasiPeriodicUniform
        (fun x t ↦ iteratedRepL 0 2 (by decide) (boundedKawaharaSolution α hα φ hφ t) x) ∧
      ODE.IsQuasiPeriodic (boundedKawaharaSolution α hα φ hφ : ℝ → HkSpace 2)) ∧
    (∀ {k : ℕ} (ω : Fin k → ℝ), IsOmegaQuasiPeriodicForcing ω (φ : ℝ → ℝ) →
      IsOmegaQuasiPeriodicCurve ω (boundedKawaharaSolution α hα φ hφ : ℝ → HkSpace 2) ∧
      IsOmegaTorusQuasiPeriodicUniform ω
        (fun x t ↦ iteratedRepL 0 2 (by decide) (boundedKawaharaSolution α hα φ hφ t) x) ∧
      (IsRationallyIndependent ω →
        IsOmegaQuasiPeriodicUniform ω
          (fun x t ↦ iteratedRepL 0 2 (by decide) (boundedKawaharaSolution α hα φ hφ t) x))) := by
  constructor
  · intro hqp
    have hcurve : IsQuasiPeriodicCurve (boundedKawaharaSolution α hα φ hφ : ℝ → HkSpace 2) :=
      isQuasiPeriodicCurve_of_forcing_lipschitz hqp
        (boundedKawaharaSolution_shift_uniform_of_sup_close hα φ hφ)
    exact ⟨hcurve, isQuasiPeriodicUniform_of_curve hcurve,
      isQuasiPeriodicCurve_iff_isQuasiPeriodic.mp hcurve⟩
  · intro k ω hqp
    obtain ⟨hcurve, htorus⟩ := theorem_1_4_omega_quasiperiodic_solution hα ω φ hφ hqp
    exact ⟨hcurve, htorus, fun hω ↦ isOmegaQuasiPeriodicUniform_iff.mpr ⟨hω, htorus⟩⟩

/-- Corollary of Theorem 1.4 (`main4`) stated directly for any mild solution `u` satisfying the
Theorem 1.2 smallness bound `‖u‖ ≤ C ε`. -/
theorem theorem_1_4_quasiperiodic_solution_of_unique {α : ℝ} (hα : |α| < 1) (φ : ContDiffBoundedOne)
    (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) {u : SolutionSpace}
    (hu_mild : IsKawaharaMildSolution α hα φ u)
    (hu_norm : ‖u‖ ≤ kawaharaSolutionBoundConst α hα * kawaharaSmallForcingEps α hα)
    (hqp : IsQuasiPeriodicForcing (φ : ℝ → ℝ)) :
    IsQuasiPeriodicCurve (u : ℝ → HkSpace 2) ∧ ODE.IsQuasiPeriodic (u : ℝ → HkSpace 2) := by
  rw [eq_boundedKawaharaSolution_of_mild hα hφ hu_mild hu_norm]
  have h := (theorem_1_4_quasiperiodic_solution hα φ hφ).1 hqp
  exact ⟨h.1, h.2.2⟩

/-! ### 3. Almost periodic solutions: Theorem 1.5 (`main5`) -/

/-- **Theorem 1.5 (`main5`, lifted homogeneous part)**: if `φ ∈ C¹_b(ℝ)` satisfies
`‖φ‖ ≤ kawaharaSmallForcingEps α hα` and both `φ` and `φ'` are almost periodic, then the unique
small homogenized solution `y = boundedLiftedSolution α hα φ hφ` is metric and Bohr almost periodic
in `H²(I)`. -/
theorem theorem_1_5_almost_periodic_lifted_solution {α : ℝ} (hα : |α| < 1) (φ : ContDiffBoundedOne)
    (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα)
    (hφ_ap : IsMetricAlmostPeriodic (φ : ℝ → ℝ))
    (hdφ_ap : IsMetricAlmostPeriodic (deriv (φ : ℝ → ℝ))) :
    IsMetricAlmostPeriodic (boundedLiftedSolution α hα φ hφ : ℝ → HkSpace 2) ∧
      ODE.IsBohrAlmostPeriodic (boundedLiftedSolution α hα φ hφ : ℝ → HkSpace 2) := by
  have hctrl : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ σ : ℝ,
      ‖φ.shift σ - φ‖ < η →
      ‖solutionShift σ (boundedLiftedSolution α hα φ hφ) -
        boundedLiftedSolution α hα φ hφ‖ < ε := by
    intro ε hε
    let L : ℝ := liftedSolutionLipschitzConst α hα + 1
    have hL_pos : 0 < L := by
      have := liftedSolutionLipschitzConst_nonneg hα
      dsimp [L]; linarith
    refine ⟨ε / L, div_pos hε hL_pos, fun σ hσ ↦ ?_⟩
    have hbd : ‖solutionShift σ (boundedLiftedSolution α hα φ hφ) -
        boundedLiftedSolution α hα φ hφ‖ ≤
        liftedSolutionLipschitzConst α hα * ‖φ.shift σ - φ‖ := by
      rw [boundedLiftedSolution_shift hα φ hφ σ]
      exact norm_boundedLiftedSolution_sub_le hα (φ.shift σ) φ (by rwa [φ.norm_shift σ]) hφ
    have hle : liftedSolutionLipschitzConst α hα * ‖φ.shift σ - φ‖ ≤ L * ‖φ.shift σ - φ‖ :=
      mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
    calc ‖solutionShift σ (boundedLiftedSolution α hα φ hφ) -
            boundedLiftedSolution α hα φ hφ‖
        ≤ L * ‖φ.shift σ - φ‖ := hbd.trans hle
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hσ hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  exact ⟨isMetricAlmostPeriodic_of_shift_controlled hφ_ap hdφ_ap hctrl,
    isBohrAlmostPeriodic_of_shift_controlled hφ_ap hdφ_ap hctrl⟩

/-- **Theorem 1.5 (`main5`)**: if `φ ∈ C¹_b(ℝ)` satisfies `‖φ‖ ≤ kawaharaSmallForcingEps α hα` and
both `φ` and `φ'` are almost periodic, then the unique small bounded mild solution
`u = boundedKawaharaSolution α hα φ hφ` is metric and Bohr almost periodic in `H²(I)`. -/
theorem theorem_1_5_almost_periodic_solution {α : ℝ} (hα : |α| < 1) (φ : ContDiffBoundedOne)
    (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα)
    (hφ_ap : IsMetricAlmostPeriodic (φ : ℝ → ℝ))
    (hdφ_ap : IsMetricAlmostPeriodic (deriv (φ : ℝ → ℝ))) :
    IsMetricAlmostPeriodic (boundedKawaharaSolution α hα φ hφ : ℝ → HkSpace 2) ∧
      ODE.IsBohrAlmostPeriodic (boundedKawaharaSolution α hα φ hφ : ℝ → HkSpace 2) := by
  have hctrl : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ σ : ℝ,
      ‖φ.shift σ - φ‖ < η →
      ‖solutionShift σ (boundedKawaharaSolution α hα φ hφ) -
        boundedKawaharaSolution α hα φ hφ‖ < ε := by
    intro ε hε
    let L : ℝ := liftedSolutionLipschitzConst α hα + ‖kawaharaLiftHk α 2‖ + 1
    have hL_pos : 0 < L := by
      have := liftedSolutionLipschitzConst_nonneg hα
      have := norm_nonneg (kawaharaLiftHk α 2)
      dsimp [L]; linarith
    refine ⟨ε / L, div_pos hε hL_pos, fun σ hσ ↦ ?_⟩
    have hbd := norm_solutionShift_boundedKawaharaSolution_sub_le hα φ hφ σ
    have hle : (liftedSolutionLipschitzConst α hα + ‖kawaharaLiftHk α 2‖) * ‖φ.shift σ - φ‖ ≤
        L * ‖φ.shift σ - φ‖ :=
      mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
    calc ‖solutionShift σ (boundedKawaharaSolution α hα φ hφ) -
            boundedKawaharaSolution α hα φ hφ‖
        ≤ L * ‖φ.shift σ - φ‖ := hbd.trans hle
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hσ hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  exact ⟨isMetricAlmostPeriodic_of_shift_controlled hφ_ap hdφ_ap hctrl,
    isBohrAlmostPeriodic_of_shift_controlled hφ_ap hdφ_ap hctrl⟩

/-- Corollary of Theorem 1.5 (`main5`) stated directly for any mild solution `u` satisfying the
Theorem 1.2 smallness bound `‖u‖ ≤ C ε`. -/
theorem theorem_1_5_almost_periodic_solution_of_unique {α : ℝ} (hα : |α| < 1)
    (φ : ContDiffBoundedOne) (hφ : ‖φ‖ ≤ kawaharaSmallForcingEps α hα) {u : SolutionSpace}
    (hu_mild : IsKawaharaMildSolution α hα φ u)
    (hu_norm : ‖u‖ ≤ kawaharaSolutionBoundConst α hα * kawaharaSmallForcingEps α hα)
    (hφ_ap : IsMetricAlmostPeriodic (φ : ℝ → ℝ))
    (hdφ_ap : IsMetricAlmostPeriodic (deriv (φ : ℝ → ℝ))) :
    IsMetricAlmostPeriodic (u : ℝ → HkSpace 2) ∧ ODE.IsBohrAlmostPeriodic (u : ℝ → HkSpace 2) := by
  rw [eq_boundedKawaharaSolution_of_mild hα hφ hu_mild hu_norm]
  exact theorem_1_5_almost_periodic_solution hα φ hφ hφ_ap hdφ_ap

/-! ### 4. Concrete non-vacuity intended-domain witnesses -/

/-- Concrete intended-domain witness at `α = 1 / 2`: there exists a **nonzero**, `2π`-periodic,
almost-periodic small bounded mild solution `u ∈ C_b(ℝ, H²(I))` of the nonlinear boundary-forced
Kawahara system with boundary forcing `φ(t) = δ sin t`. -/
theorem exists_nontrivial_periodic_kawahara_solution :
    ∃ (hα : |(1 / 2 : ℝ)| < 1) (φ : ContDiffBoundedOne) (u : SolutionSpace),
      ‖φ‖ ≤ kawaharaSmallForcingEps (1 / 2) hα ∧
      IsKawaharaMildSolution (1 / 2) hα φ u ∧
      ‖u‖ ≤ kawaharaSolutionBoundConst (1 / 2) hα * kawaharaSmallForcingEps (1 / 2) hα ∧
      Function.Periodic (u : ℝ → HkSpace 2) (2 * Real.pi) ∧
      IsMetricAlmostPeriodic (u : ℝ → HkSpace 2) ∧
      u ≠ 0 := by
  have hα : |(1 / 2 : ℝ)| < 1 := by norm_num
  let δ : ℝ := kawaharaSmallForcingEps (1 / 2) hα / 4
  have hδ_pos : 0 < δ := div_pos (kawaharaSmallForcingEps_pos hα) (by norm_num)
  let φ : ContDiffBoundedOne := periodicSinForcing δ
  have hφ : ‖φ‖ ≤ kawaharaSmallForcingEps (1 / 2) hα := by
    have h1 := norm_periodicSinForcing_le δ
    rw [abs_of_pos hδ_pos] at h1
    dsimp [φ, δ] at h1 ⊢
    linarith [kawaharaSmallForcingEps_pos hα]
  let u : SolutionSpace := boundedKawaharaSolution (1 / 2) hα φ hφ
  have hu_mild : IsKawaharaMildSolution (1 / 2) hα φ u :=
    isKawaharaMildSolution_boundedKawaharaSolution hα hφ
  have hu_ne : u ≠ 0 := by
    intro hu0
    have htr := traceZeroL_zero_of_isKawaharaMildSolution hu_mild (Real.pi / 2)
    rw [hu0] at htr
    simp only [FunLike.coe_zero, Pi.zero_apply, map_zero] at htr
    exact periodicSinForcing_pi_div_two_ne_zero hδ_pos.ne' htr.symm
  refine ⟨hα, φ, u, hφ, hu_mild, norm_boundedKawaharaSolution_le hα hφ,
    (theorem_1_3_periodic_solution hα φ hφ (periodic_periodicSinForcing δ)).1,
    (theorem_1_5_almost_periodic_solution hα φ hφ
      (isMetricAlmostPeriodic_periodicSinForcing δ)
      (isMetricAlmostPeriodic_deriv_periodicSinForcing δ)).1,
    hu_ne⟩

/-- Concrete intended-domain witness at `α = 1 / 2`: there exists a **nonzero**, **genuinely
non-periodic**, `(1, √2)`-quasi-periodic and Bohr almost-periodic small bounded mild solution
`u ∈ C_b(ℝ, H²(I))` of the nonlinear boundary-forced Kawahara system with two-frequency forcing
`φ(t) = δ (sin t + sin(√2 t))`. -/
theorem exists_nontrivial_nonperiodic_quasiperiodic_kawahara_solution :
    ∃ (hα : |(1 / 2 : ℝ)| < 1) (φ : ContDiffBoundedOne) (u : SolutionSpace),
      ‖φ‖ ≤ kawaharaSmallForcingEps (1 / 2) hα ∧
      IsKawaharaMildSolution (1 / 2) hα φ u ∧
      ‖u‖ ≤ kawaharaSolutionBoundConst (1 / 2) hα * kawaharaSmallForcingEps (1 / 2) hα ∧
      IsOmegaQuasiPeriodicCurve ![1, Real.sqrt 2] (u : ℝ → HkSpace 2) ∧
      IsQuasiPeriodicCurve (u : ℝ → HkSpace 2) ∧
      ODE.IsQuasiPeriodic (u : ℝ → HkSpace 2) ∧
      IsMetricAlmostPeriodic (u : ℝ → HkSpace 2) ∧
      ODE.IsBohrAlmostPeriodic (u : ℝ → HkSpace 2) ∧
      u ≠ 0 ∧
      ¬ ∃ T : ℝ, 0 < T ∧ Function.Periodic (u : ℝ → HkSpace 2) T := by
  have hα : |(1 / 2 : ℝ)| < 1 := by norm_num
  let δ : ℝ := kawaharaSmallForcingEps (1 / 2) hα / 10
  have hδ_pos : 0 < δ := div_pos (kawaharaSmallForcingEps_pos hα) (by norm_num)
  let φ : ContDiffBoundedOne := quasiPeriodicTwoFreqForcing δ
  have hφ : ‖φ‖ ≤ kawaharaSmallForcingEps (1 / 2) hα := by
    have h1 := norm_quasiPeriodicTwoFreqForcing_le δ
    rw [abs_of_pos hδ_pos] at h1
    dsimp [φ, δ] at h1 ⊢
    linarith [kawaharaSmallForcingEps_pos hα]
  let u : SolutionSpace := boundedKawaharaSolution (1 / 2) hα φ hφ
  have hu_mild : IsKawaharaMildSolution (1 / 2) hα φ u :=
    isKawaharaMildSolution_boundedKawaharaSolution hα hφ
  have hu_ne : u ≠ 0 := by
    intro hu0
    have htr := traceZeroL_zero_of_isKawaharaMildSolution hu_mild (Real.pi / 2)
    rw [hu0] at htr
    simp only [FunLike.coe_zero, Pi.zero_apply, map_zero] at htr
    exact quasiPeriodicTwoFreqForcing_pi_div_two_ne_zero hδ_pos.ne' htr.symm
  have hu_not_per : ¬ ∃ T : ℝ, 0 < T ∧ Function.Periodic (u : ℝ → HkSpace 2) T := by
    rintro ⟨T, hT, hper⟩
    refine not_exists_periodic_quasiPeriodicTwoFreqForcing hδ_pos.ne' ⟨T, hT, fun t ↦ ?_⟩
    have h1 := traceZeroL_zero_of_isKawaharaMildSolution hu_mild (t + T)
    have h2 := traceZeroL_zero_of_isKawaharaMildSolution hu_mild t
    rw [hper t] at h1
    exact h1.symm.trans h2
  have h14 := theorem_1_4_quasiperiodic_solution hα φ hφ
  have h14_full := h14.1 (isQuasiPeriodicForcing_quasiPeriodicTwoFreqForcing δ)
  have h14_om := h14.2 ![1, Real.sqrt 2] (isOmegaQuasiPeriodicForcing_quasiPeriodicTwoFreqForcing δ)
  have h15 := theorem_1_5_almost_periodic_solution hα φ hφ
    (isMetricAlmostPeriodic_quasiPeriodicTwoFreqForcing δ)
    (isMetricAlmostPeriodic_deriv_quasiPeriodicTwoFreqForcing δ)
  exact ⟨hα, φ, u, hφ, hu_mild, norm_boundedKawaharaSolution_le hα hφ,
    h14_om.1, h14_full.1, h14_full.2.2, h15.1, h15.2, hu_ne, hu_not_per⟩

end Papers.arxiv_2205_12200
