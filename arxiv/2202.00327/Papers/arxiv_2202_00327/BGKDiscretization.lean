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

public import Papers.arxiv_2202_00327.MaxwellianMoments

/-!
# Continuous BGK Equation and Cartesian Discrete Velocity Model (DVM)

Formalization of the continuous BGK kinetic model `\label{bgk}` / `\label{max}` and the Cartesian
Discrete Velocity Model (DVM) `\label{disc_space}` / `\label{eq:DM1}` from Section 4.1
(`lines 840–879`) of `Hybrid_complex_fluids_submitted.tex`.
The IMEX-RK `ARS(2,2,2)` discretization and WENO3 asymptotic-preserving limit are developed in
`Papers/arxiv_2202_00327/BGKIMEXScheme.lean` and `Papers/arxiv_2202_00327/BGKWenoAP.lean`.

## Main declarations

- **Continuous BGK equation and $R = T = 1$ Maxwellian**:
  `Papers.arxiv_2202_00327.bgkMaxwellian`, `Papers.arxiv_2202_00327.bgkMaxwellian_eq_maxwellian`,
  `Papers.arxiv_2202_00327.bgkMaxwellian_nonneg`,
  `Papers.arxiv_2202_00327.bgkMaxwellian_pos`, `Papers.arxiv_2202_00327.integrable_bgkMaxwellian`,
  `Papers.arxiv_2202_00327.integral_bgkMaxwellian`,
  `Papers.arxiv_2202_00327.integrable_smul_bgkMaxwellian`,
  `Papers.arxiv_2202_00327.integral_smul_bgkMaxwellian`,
  `Papers.arxiv_2202_00327.integrable_coord_mul_bgkMaxwellian`,
  `Papers.arxiv_2202_00327.integral_coord_mul_bgkMaxwellian`,
  `Papers.arxiv_2202_00327.IsBGKSolution`,
  `Papers.arxiv_2202_00327.IsBGKSolution.momentum_coord_eq`,
  `Papers.arxiv_2202_00327.transport_coord_expansion`,
  `Papers.arxiv_2202_00327.IsBGKSolution.collision_mass_integral_eq_zero`,
  `Papers.arxiv_2202_00327.IsBGKSolution.collision_momentum_integral_eq_zero`,
  `Papers.arxiv_2202_00327.isBGKSolution_maxwellian_const`,
  `Papers.arxiv_2202_00327.isBGKSolution_homogeneous_relaxation`,
  `Papers.arxiv_2202_00327.IsLiteralLine851Moments`,
  `Papers.arxiv_2202_00327.erratum_line851_counterexample`.
- **Cartesian Discrete Velocity Model (DVM) and ODE `(eq:DM1)`**:
  `Papers.arxiv_2202_00327.dvmGrid`, `Papers.arxiv_2202_00327.dvmVel`,
  `Papers.arxiv_2202_00327.dvmCellVol`, `Papers.arxiv_2202_00327.dvmDensity`,
  `Papers.arxiv_2202_00327.dvmMomentum`, `Papers.arxiv_2202_00327.dvmVelocity`,
  `Papers.arxiv_2202_00327.IsDiscreteMaxwellianFor`, `Papers.arxiv_2202_00327.IsDVMBGKSolution`,
  `Papers.arxiv_2202_00327.IsDVMBGKSolution.macroscopic_mass_balance`,
  `Papers.arxiv_2202_00327.IsDVMBGKSolution.macroscopic_momentum_balance`.

## Source correspondence

Corresponds to Section 4.1 (`lines 840–879`) of `Hybrid_complex_fluids_submitted.tex`:
- `\label{bgk}` & `\label{max}`: `bgkMaxwellian`, `integral_bgkMaxwellian`,
  `integral_coord_mul_bgkMaxwellian`, `IsBGKSolution`.
- `\label{disc_space}` & `\label{eq:DM1}`: `dvmGrid`, `dvmVel`, `dvmCellVol`, `dvmDensity`,
  `dvmMomentum`, `dvmVelocity`, `IsDiscreteMaxwellianFor`, `IsDVMBGKSolution`.

## Formalization notes

- **Line 851 (`README.md#formalization-notes` §7)**: The paper prints
  $\bm{u} = \int_{\mathbb{R}^d} \bm{v} f\, d\bm{v}$,
  omitting the density factor $\rho$ on the left-hand side. The physical momentum relation is
  $\rho \bm{u} = \int_{\mathbb{R}^d} \bm{v} f\, d\bm{v}$; `IsLiteralLine851Moments` and
  `erratum_line851_counterexample` witness the discrepancy at
  $f = M_{2, (1, 0)}$ where $\int v_0 f\, d\bm{v} = 2 \neq 1 = u_0$.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2202_00327

/-! ### 1. Continuous BGK Equation `(bgk)` and $R = T = 1$ Maxwellian -/

section ContinuousBGK

/-- The $d$-dimensional local Maxwellian equilibrium with gas constant $R = 1$ and temperature
$T = 1$:
$$M_{\rho,\bm{u}}(\bm{v}) = \frac{\rho}{(2\pi)^{d/2}}
\exp\!\left(-\frac{\|\bm{v} - \bm{u}\|^2}{2}\right).$$ -/
noncomputable def bgkMaxwellian (d : ℕ) (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  maxwellian d 1 1 ρ u v

/-- Identification of `bgkMaxwellian` with the $R = 1, T = 1$ instance of `maxwellian`. -/
lemma bgkMaxwellian_eq_maxwellian (d : ℕ) (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    bgkMaxwellian d ρ u v = maxwellian d 1 1 ρ u v := rfl

/-- Definitional unfolding of `bgkMaxwellian`. -/
lemma bgkMaxwellian_def (d : ℕ) (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    bgkMaxwellian d ρ u v =
      (ρ / (2 * Real.pi) ^ ((d : ℝ) / 2)) * Real.exp (-‖v - u‖ ^ 2 / 2) := by
  rw [bgkMaxwellian_eq_maxwellian, maxwellian_def]
  simp

/-- At `ρ = 0`, `bgkMaxwellian` vanishes identically. -/
@[simp, grind =] lemma bgkMaxwellian_zero_left (d : ℕ) (u v : EuclideanSpace ℝ (Fin d)) :
    bgkMaxwellian d 0 u v = 0 := by
  simp [bgkMaxwellian_eq_maxwellian]

/-- Nonnegativity of `bgkMaxwellian` whenever `0 ≤ ρ`. -/
theorem bgkMaxwellian_nonneg {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (u v : EuclideanSpace ℝ (Fin d)) : 0 ≤ bgkMaxwellian d ρ u v :=
  bgkMaxwellian_eq_maxwellian d ρ u v ▸ maxwellian_nonneg zero_le_one zero_le_one hρ u v

/-- Positivity of `bgkMaxwellian` whenever `0 < ρ`. -/
theorem bgkMaxwellian_pos {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (u v : EuclideanSpace ℝ (Fin d)) : 0 < bgkMaxwellian d ρ u v :=
  bgkMaxwellian_eq_maxwellian d ρ u v ▸ maxwellian_pos zero_lt_one zero_lt_one hρ u v

/-- Scaling homogeneity of `bgkMaxwellian` in the macroscopic density `ρ`. -/
@[simp, grind =] lemma bgkMaxwellian_smul_density (d : ℕ) (c ρ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    bgkMaxwellian d (c * ρ) u v = c * bgkMaxwellian d ρ u v := by
  simp only [bgkMaxwellian_def]
  ring

/-- The $R = T = 1$ Maxwellian `bgkMaxwellian d ρ u` is Lebesgue integrable on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_bgkMaxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v ↦ bgkMaxwellian d ρ u v) := by
  simpa [bgkMaxwellian_eq_maxwellian] using
    integrable_poly_mul_maxwellian zero_lt_one zero_lt_one ρ u (Φ := fun _ ↦ (1 : ℝ))
      aestronglyMeasurable_const ⟨1, 0, fun _ ↦ by norm_num⟩

/-- Exact mass moment of the $R = T = 1$ Maxwellian: `∫ v, bgkMaxwellian d ρ u v = ρ`. -/
theorem integral_bgkMaxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ v, bgkMaxwellian d ρ u v = ρ := by
  simpa [bgkMaxwellian_eq_maxwellian] using integral_maxwellian zero_lt_one zero_lt_one ρ u

/-- Integrability of each coordinate velocity moment `v ↦ v j * bgkMaxwellian d ρ u v`. -/
theorem integrable_coord_mul_bgkMaxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : Integrable (fun v ↦ v j * bgkMaxwellian d ρ u v) := by
  simpa [bgkMaxwellian_eq_maxwellian] using
    integrable_poly_mul_maxwellian zero_lt_one zero_lt_one ρ u
      (Φ := fun v : EuclideanSpace ℝ (Fin d) ↦ v j)
      (EuclideanSpace.proj j).continuous.aestronglyMeasurable
      ⟨1, 1, fun v ↦ by simpa using (PiLp.norm_apply_le v j).trans (by linarith [norm_nonneg v])⟩

/-- Exact coordinatewise momentum moment of the $R = T = 1$ Maxwellian:
`∫ v, v j * bgkMaxwellian d ρ u v = ρ * u j`. -/
theorem integral_coord_mul_bgkMaxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : ∫ v, v j * bgkMaxwellian d ρ u v = ρ * u j := by
  simpa [bgkMaxwellian_eq_maxwellian] using
    integral_coord_mul_maxwellian zero_lt_one zero_lt_one ρ u j

/-- Integrability of the vector-valued velocity moment `v ↦ bgkMaxwellian d ρ u v • v`. -/
theorem integrable_smul_bgkMaxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v ↦ bgkMaxwellian d ρ u v • v) := by
  have hsum : (fun v : EuclideanSpace ℝ (Fin d) ↦ bgkMaxwellian d ρ u v • v) =
      fun v ↦ ∑ j : Fin d, (v j * bgkMaxwellian d ρ u v) •
        EuclideanSpace.single j (1 : ℝ) := by
    funext v
    ext i
    change bgkMaxwellian d ρ u v * v i =
      (WithLp.ofLp (∑ j : Fin d, (v j * bgkMaxwellian d ρ u v) •
        EuclideanSpace.single j (1 : ℝ))) i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [PiLp.single_apply, mul_comm]
  rw [hsum]
  exact integrable_finsetSum _ fun j _ ↦
    (integrable_coord_mul_bgkMaxwellian d ρ u j).smul_const _

/-- Exact vector-valued momentum moment of `bgkMaxwellian`:
`∫ v, bgkMaxwellian d ρ u v • v = ρ • u`. -/
theorem integral_smul_bgkMaxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ v, bgkMaxwellian d ρ u v • v = ρ • u := by
  ext j
  have hproj :=
    (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).integral_comp_comm
      (integrable_smul_bgkMaxwellian d ρ u)
  change (∫ v, bgkMaxwellian d ρ u v • v) j = ρ * u j
  calc (∫ v, bgkMaxwellian d ρ u v • v) j
      = (EuclideanSpace.proj j) (∫ v, bgkMaxwellian d ρ u v • v) := rfl
    _ = ∫ v, (EuclideanSpace.proj j) (bgkMaxwellian d ρ u v • v) := hproj.symm
    _ = ∫ v, v j * bgkMaxwellian d ρ u v :=
          integral_congr_ae (.of_forall fun v ↦ by simp [smul_eq_mul, mul_comm])
    _ = ρ * u j := integral_coord_mul_bgkMaxwellian d ρ u j

/-- Predicate formalizing a smooth integrable solution $(f, \rho, \bm{u})$ of the continuous
BGK relaxation equation `(bgk)` with relaxation parameter $\tau > 0$:
$$\partial_t f + \bm{v} \cdot \nabla_{\bm{x}} f =
  \frac{1}{\tau}\bigl(M_{\rho,\bm{u}}(\bm{v}) - f\bigr),$$
coupled with the exact macroscopic mass and momentum moments
$\rho = \int f\, d\bm{v}$ and $\rho \bm{u} = \int \bm{v} f\, d\bm{v}$. -/
def IsBGKSolution (d : ℕ) (τ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < τ ∧
  (∀ t x v, DifferentiableAt ℝ (fun s ↦ f s x v) t) ∧
  (∀ t x v, DifferentiableAt ℝ (fun y ↦ f t y v) x) ∧
  (∀ t x, Integrable (fun v ↦ f t x v)) ∧
  (∀ t x, Integrable (fun v ↦ f t x v • v)) ∧
  (∀ t x, ρ t x = ∫ v, f t x v) ∧
  (∀ t x, ρ t x • u t x = ∫ v, f t x v • v) ∧
  (∀ t x v,
    deriv (fun s ↦ f s x v) t + fderiv ℝ (fun y ↦ f t y v) x v =
      (1 / τ) * (bgkMaxwellian d (ρ t x) (u t x) v - f t x v))

/-- Definitional unfolding of `IsBGKSolution`. -/
lemma isBGKSolution_def (d : ℕ) (τ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsBGKSolution d τ f ρ u =
      (0 < τ ∧
      (∀ t x v, DifferentiableAt ℝ (fun s ↦ f s x v) t) ∧
      (∀ t x v, DifferentiableAt ℝ (fun y ↦ f t y v) x) ∧
      (∀ t x, Integrable (fun v ↦ f t x v)) ∧
      (∀ t x, Integrable (fun v ↦ f t x v • v)) ∧
      (∀ t x, ρ t x = ∫ v, f t x v) ∧
      (∀ t x, ρ t x • u t x = ∫ v, f t x v • v) ∧
      (∀ t x v,
        deriv (fun s ↦ f s x v) t + fderiv ℝ (fun y ↦ f t y v) x v =
          (1 / τ) * (bgkMaxwellian d (ρ t x) (u t x) v - f t x v))) := rfl

/-- Characterization of `IsBGKSolution`. -/
@[simp, grind =] lemma isBGKSolution_iff {d : ℕ} {τ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsBGKSolution d τ f ρ u ↔
      0 < τ ∧
      (∀ t x v, DifferentiableAt ℝ (fun s ↦ f s x v) t) ∧
      (∀ t x v, DifferentiableAt ℝ (fun y ↦ f t y v) x) ∧
      (∀ t x, Integrable (fun v ↦ f t x v)) ∧
      (∀ t x, Integrable (fun v ↦ f t x v • v)) ∧
      (∀ t x, ρ t x = ∫ v, f t x v) ∧
      (∀ t x, ρ t x • u t x = ∫ v, f t x v • v) ∧
      (∀ t x v,
        deriv (fun s ↦ f s x v) t + fderiv ℝ (fun y ↦ f t y v) x v =
          (1 / τ) * (bgkMaxwellian d (ρ t x) (u t x) v - f t x v)) := Iff.rfl

/-- Coordinatewise macroscopic momentum identity `ρ t x * u t x j = ∫ v, v j * f t x v` for any
BGK solution. -/
theorem IsBGKSolution.momentum_coord_eq {d : ℕ} {τ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : IsBGKSolution d τ f ρ u) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ρ t x * u t x j = ∫ v, v j * f t x v := by
  have hint : Integrable (fun v ↦ f t x v • v) := hf.2.2.2.2.1 t x
  have hproj :=
    (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).integral_comp_comm hint
  have hmom := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) (hf.2.2.2.2.2.2.1 t x)
  simp only [PiLp.smul_apply, smul_eq_mul] at hmom
  simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul] at hproj
  rw [hmom, ← hproj]
  exact integral_congr_ae (.of_forall fun v ↦ mul_comm _ _)

/-- Coordinate expansion of the spatial advection derivative
`v · ∇_x g = ∑ j, v j * ∂_{x_j} g` along the standard basis of `EuclideanSpace ℝ (Fin d)`. -/
theorem transport_coord_expansion {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ g x v =
      ∑ j : Fin d, v j * fderiv ℝ g x (EuclideanSpace.single j 1) := by
  have hsum : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    change v i = (WithLp.ofLp (∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ))) i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [PiLp.single_apply]
  conv_lhs => arg 2; rw [hsum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- Mass collision invariance of the BGK relaxation operator:
`∫ v, (1 / τ) * (M_{ρ,u}(v) - f(t,x,v)) = 0`. -/
theorem IsBGKSolution.collision_mass_integral_eq_zero {d : ℕ} {τ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : IsBGKSolution d τ f ρ u) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ v, (1 / τ) * (bgkMaxwellian d (ρ t x) (u t x) v - f t x v) = 0 := by
  rw [integral_const_mul,
    integral_sub (integrable_bgkMaxwellian d (ρ t x) (u t x)) (hf.2.2.2.1 t x),
    integral_bgkMaxwellian, ← hf.2.2.2.2.2.1 t x, sub_self, mul_zero]

/-- Momentum collision invariance of the BGK relaxation operator:
`∫ v, ((1 / τ) * (M_{ρ,u}(v) - f(t,x,v))) • v = 0`. -/
theorem IsBGKSolution.collision_momentum_integral_eq_zero {d : ℕ} {τ : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : IsBGKSolution d τ f ρ u) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ v, ((1 / τ) * (bgkMaxwellian d (ρ t x) (u t x) v - f t x v)) • v = 0 := by
  have hfactor :
      (fun v ↦ ((1 / τ) * (bgkMaxwellian d (ρ t x) (u t x) v - f t x v)) • v) =
        fun v ↦ (1 / τ) • (bgkMaxwellian d (ρ t x) (u t x) v • v - f t x v • v) := by
    funext v
    rw [← smul_smul, sub_smul]
  rw [hfactor, integral_smul,
    integral_sub (integrable_smul_bgkMaxwellian d (ρ t x) (u t x)) (hf.2.2.2.2.1 t x),
    integral_smul_bgkMaxwellian, ← hf.2.2.2.2.2.2.1 t x, sub_self, smul_zero]

/-- Steady uniform equilibrium witness: any constant `(ρ₀, u₀)` and `τ > 0` yields a global
Maxwellian solution of `IsBGKSolution`. -/
theorem isBGKSolution_maxwellian_const {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (ρ₀ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    IsBGKSolution d τ (fun _ _ v ↦ bgkMaxwellian d ρ₀ u₀ v) (fun _ _ ↦ ρ₀) (fun _ _ ↦ u₀) := by
  refine ⟨hτ, fun _ _ _ ↦ differentiableAt_const _, fun _ _ _ ↦ differentiableAt_const _,
    fun _ _ ↦ integrable_bgkMaxwellian d ρ₀ u₀, fun _ _ ↦ integrable_smul_bgkMaxwellian d ρ₀ u₀,
    fun _ _ ↦ (integral_bgkMaxwellian d ρ₀ u₀).symm,
    fun _ _ ↦ (integral_smul_bgkMaxwellian d ρ₀ u₀).symm, fun t x v ↦ ?_⟩
  simp

/-- Non-equilibrium time-dependent relaxation witness for `IsBGKSolution`: adding an exponentially
decaying symmetric zero-mass, zero-momentum Maxwellian dipole `e^{-t/τ} (M_{1, e_k} + M_{1, -e_k} -
2 M_{1, 0})` to a stationary equilibrium yields an exact global non-equilibrium BGK solution. -/
theorem isBGKSolution_homogeneous_relaxation {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (ρ₀ c : ℝ)
    (k : Fin d) :
    let e := EuclideanSpace.single k (1 : ℝ)
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
      bgkMaxwellian d 1 e v + bgkMaxwellian d 1 (-e) v - 2 * bgkMaxwellian d 1 0 v
    let f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun t _ v ↦
      bgkMaxwellian d ρ₀ 0 v + c * Real.exp (-t / τ) * g v
    IsBGKSolution d τ f (fun _ _ ↦ ρ₀) (fun _ _ ↦ 0) := by
  dsimp only
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    bgkMaxwellian d 1 e v + bgkMaxwellian d 1 (-e) v - 2 * bgkMaxwellian d 1 0 v
  let f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun t _ v ↦
    bgkMaxwellian d ρ₀ 0 v + c * Real.exp (-t / τ) * g v
  have hg_int : Integrable g :=
    ((integrable_bgkMaxwellian d 1 e).add (integrable_bgkMaxwellian d 1 (-e))).sub
      ((integrable_bgkMaxwellian d 1 0).const_mul 2)
  have hg_mass : ∫ v, g v = 0 := by
    have hsum_int :
        Integrable (fun v ↦ bgkMaxwellian d 1 e v + bgkMaxwellian d 1 (-e) v) :=
      (integrable_bgkMaxwellian d 1 e).add (integrable_bgkMaxwellian d 1 (-e))
    change ∫ v, (bgkMaxwellian d 1 e v + bgkMaxwellian d 1 (-e) v) -
      2 * bgkMaxwellian d 1 0 v = 0
    rw [integral_sub hsum_int ((integrable_bgkMaxwellian d 1 0).const_mul 2),
      integral_add (integrable_bgkMaxwellian d 1 e) (integrable_bgkMaxwellian d 1 (-e)),
      integral_const_mul, integral_bgkMaxwellian, integral_bgkMaxwellian, integral_bgkMaxwellian]
    ring
  have hsplit_g : (fun v ↦ g v • v) =
      fun v ↦ (bgkMaxwellian d 1 e v • v + bgkMaxwellian d 1 (-e) v • v) -
        (2 : ℝ) • (bgkMaxwellian d 1 0 v • v) := by
    funext v
    simp only [g, add_smul, sub_smul, smul_smul]
  have hg_smul_int : Integrable (fun v ↦ g v • v) := by
    rw [hsplit_g]
    exact ((integrable_smul_bgkMaxwellian d 1 e).add
      (integrable_smul_bgkMaxwellian d 1 (-e))).sub
      ((integrable_smul_bgkMaxwellian d 1 0).smul (2 : ℝ))
  have hg_mom : ∫ v, g v • v = 0 := by
    have hsum12 : Integrable
        (fun v ↦ bgkMaxwellian d 1 e v • v + bgkMaxwellian d 1 (-e) v • v) :=
      (integrable_smul_bgkMaxwellian d 1 e).add (integrable_smul_bgkMaxwellian d 1 (-e))
    have h20 : Integrable (fun v ↦ (2 : ℝ) • (bgkMaxwellian d 1 0 v • v)) :=
      (integrable_smul_bgkMaxwellian d 1 0).smul (2 : ℝ)
    rw [hsplit_g, integral_sub hsum12 h20,
      integral_add (integrable_smul_bgkMaxwellian d 1 e)
        (integrable_smul_bgkMaxwellian d 1 (-e)),
      integral_smul, integral_smul_bgkMaxwellian, integral_smul_bgkMaxwellian,
      integral_smul_bgkMaxwellian]
    simp
  refine ⟨hτ, fun t _ v ↦ ?_, fun _ _ _ ↦ differentiableAt_const _, fun t _ ↦ ?_,
    fun t _ ↦ ?_, fun t _ ↦ ?_, fun t x ↦ ?_, fun t x v ↦ ?_⟩
  · have hexp : DifferentiableAt ℝ (fun s ↦ Real.exp (-s / τ)) t := by fun_prop
    exact (differentiableAt_const _).add ((hexp.const_mul c).mul_const (g v))
  · exact (integrable_bgkMaxwellian d ρ₀ 0).add (hg_int.const_mul _)
  · have hsplit : (fun v ↦ f t 0 v • v) =
        fun v ↦ bgkMaxwellian d ρ₀ 0 v • v + (c * Real.exp (-t / τ)) • (g v • v) := by
      funext v
      simp only [f, add_smul, smul_smul]
    change Integrable (fun v ↦ f t 0 v • v)
    rw [hsplit]
    exact (integrable_smul_bgkMaxwellian d ρ₀ 0).add (hg_smul_int.smul (c * Real.exp (-t / τ)))
  · change ρ₀ = ∫ v, bgkMaxwellian d ρ₀ 0 v + c * Real.exp (-t / τ) * g v
    rw [integral_add (integrable_bgkMaxwellian d ρ₀ 0) (hg_int.const_mul _),
      integral_bgkMaxwellian, integral_const_mul, hg_mass, mul_zero, add_zero]
  · have hsplit : (fun v ↦ f t x v • v) =
        fun v ↦ bgkMaxwellian d ρ₀ 0 v • v + (c * Real.exp (-t / τ)) • (g v • v) := by
      funext v
      simp only [f, add_smul, smul_smul]
    have hsmul_g : Integrable (fun v ↦ (c * Real.exp (-t / τ)) • (g v • v)) :=
      hg_smul_int.smul (c * Real.exp (-t / τ))
    change ρ₀ • (0 : EuclideanSpace ℝ (Fin d)) = ∫ v, f t x v • v
    rw [hsplit, integral_add (integrable_smul_bgkMaxwellian d ρ₀ 0) hsmul_g,
      integral_smul, integral_smul_bgkMaxwellian, hg_mom]
    simp
  · have hd_lin : HasDerivAt (fun s ↦ -s / τ) (-1 / τ) t := by
      simpa using ((hasDerivAt_id t).neg.div_const τ)
    have hd_f : HasDerivAt (fun s ↦ f s x v)
        (0 + c * (Real.exp (-t / τ) * (-1 / τ)) * g v) t :=
      (hasDerivAt_const t (bgkMaxwellian d ρ₀ 0 v)).add
        (((hd_lin.exp).const_mul c).mul_const (g v))
    have hfderiv : fderiv ℝ (fun y ↦ f t y v) x = 0 :=
      (hasFDerivAt_const (f t x v) x).fderiv
    rw [hd_f.deriv, hfderiv, zero_apply, add_zero]
    dsimp only [f]
    ring

/-- Literal moment relation as printed at line 851 of the paper:
`ρ = ∫ v, f v` and `u = ∫ v, f v • v` (omitting the density factor `ρ` multiplying `u`). -/
def IsLiteralLine851Moments {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) : Prop :=
  ρ = ∫ v, f v ∧ u = ∫ v, f v • v

/-- Definitional unfolding of `IsLiteralLine851Moments`. -/
lemma isLiteralLine851Moments_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    IsLiteralLine851Moments f ρ u = (ρ = ∫ v, f v ∧ u = ∫ v, f v • v) := rfl

/-- Characterization of `IsLiteralLine851Moments`. -/
@[simp, grind =] lemma isLiteralLine851Moments_iff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} :
    IsLiteralLine851Moments f ρ u ↔ ρ = ∫ v, f v ∧ u = ∫ v, f v • v := Iff.rfl

/-- General refutation of literal line-851 moments on `bgkMaxwellian`: whenever `ρ ≠ 1` and
`u ≠ 0`, `bgkMaxwellian d ρ u` violates `IsLiteralLine851Moments (bgkMaxwellian d ρ u) ρ u`. -/
theorem not_isLiteralLine851Moments_of_maxwellian {d : ℕ} {ρ : ℝ} (hρ : ρ ≠ 1)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    ¬ IsLiteralLine851Moments (bgkMaxwellian d ρ u) ρ u := by
  intro ⟨_, hum⟩
  rw [integral_smul_bgkMaxwellian] at hum
  have hzero : (ρ - 1) • u = 0 := by
    rw [sub_smul, one_smul, hum.symm, sub_self]
  rcases smul_eq_zero.mp hzero with hρ1 | hu0
  · exact hρ (sub_eq_zero.mp hρ1)
  · exact hu hu0

/-- **Counterexample to literal line 851**: for the 2D Maxwellian
$f = M_{2, (1, 0)}$ (`ρ = 2`, `u = (1, 0)`), the true momentum integral evaluates to
$\int v_0 f\, d\bm{v} = 2 \neq 1 = u_0$, refuting the literal line-851 identity
$\bm{u} = \int \bm{v} f\, d\bm{v}$. -/
theorem erratum_line851_counterexample :
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := bgkMaxwellian 2 2 u
    (∫ v, v 0 * f v = 2) ∧ (u 0 = 1) ∧ (∫ v, v 0 * f v) ≠ u 0 ∧
      ¬ IsLiteralLine851Moments f 2 u := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := bgkMaxwellian 2 2 u
  have hu0 : u 0 = 1 := rfl
  have hint : ∫ v, v 0 * f v = 2 := by
    simpa [f, hu0] using integral_coord_mul_bgkMaxwellian 2 2 u 0
  have hu_ne : u ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [u] at h0
  refine ⟨hint, hu0, ?_, not_isLiteralLine851Moments_of_maxwellian (by norm_num) hu_ne⟩
  rw [hint, hu0]
  norm_num

end ContinuousBGK

/-! ### 2. Cartesian Discrete Velocity Model (DVM) Grid and ODE `(eq:DM1)` -/

section CartesianDVM

/-- Finite 2D Cartesian discrete velocity index box
`[l₁, u₁] × [l₂, u₂] ⊆ ℤ × ℤ` (`\label{disc_space}`). -/
def dvmGrid (l₁ u₁ l₂ u₂ : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc l₁ u₁ ×ˢ Finset.Icc l₂ u₂

/-- Definitional unfolding of `dvmGrid`. -/
lemma dvmGrid_def (l₁ u₁ l₂ u₂ : ℤ) :
    dvmGrid l₁ u₁ l₂ u₂ = Finset.Icc l₁ u₁ ×ˢ Finset.Icc l₂ u₂ := rfl

/-- Membership characterization for `dvmGrid`. -/
@[simp, grind =] lemma mem_dvmGrid_iff {l₁ u₁ l₂ u₂ : ℤ} {k : ℤ × ℤ} :
    k ∈ dvmGrid l₁ u₁ l₂ u₂ ↔ (l₁ ≤ k.1 ∧ k.1 ≤ u₁) ∧ (l₂ ≤ k.2 ∧ k.2 ≤ u₂) := by
  simp [dvmGrid_def, Finset.mem_product, Finset.mem_Icc]

/-- Discrete velocity node `v_k = a + (k.1 * Δv₀, k.2 * Δv₁)` in `EuclideanSpace ℝ (Fin 2)`
(`\label{disc_space}`). -/
noncomputable def dvmVel (a Δv : EuclideanSpace ℝ (Fin 2)) (k : ℤ × ℤ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a 0 + (k.1 : ℝ) * Δv 0, a 1 + (k.2 : ℝ) * Δv 1]

/-- Definitional unfolding of `dvmVel`. -/
lemma dvmVel_def (a Δv : EuclideanSpace ℝ (Fin 2)) (k : ℤ × ℤ) :
    dvmVel a Δv k = WithLp.toLp 2 ![a 0 + (k.1 : ℝ) * Δv 0, a 1 + (k.2 : ℝ) * Δv 1] := rfl

/-- First velocity coordinate `(dvmVel a Δv k) 0 = a 0 + k.1 * Δv 0`. -/
@[simp, grind =] lemma dvmVel_apply_zero (a Δv : EuclideanSpace ℝ (Fin 2)) (k : ℤ × ℤ) :
    dvmVel a Δv k 0 = a 0 + (k.1 : ℝ) * Δv 0 := rfl

/-- Second velocity coordinate `(dvmVel a Δv k) 1 = a 1 + k.2 * Δv 1`. -/
@[simp, grind =] lemma dvmVel_apply_one (a Δv : EuclideanSpace ℝ (Fin 2)) (k : ℤ × ℤ) :
    dvmVel a Δv k 1 = a 1 + (k.2 : ℝ) * Δv 1 := rfl

/-- Injectivity of the discrete velocity grid map `dvmVel a Δv` whenever `Δv 0 ≠ 0` and
`Δv 1 ≠ 0`. -/
theorem dvmVel_injective {a Δv : EuclideanSpace ℝ (Fin 2)}
    (h0 : Δv 0 ≠ 0) (h1 : Δv 1 ≠ 0) : Function.Injective (dvmVel a Δv) := by
  intro k m hkm
  have hk0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hkm
  have hk1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hkm
  simp only [dvmVel_apply_zero, dvmVel_apply_one, add_right_inj, mul_eq_mul_right_iff,
    Int.cast_inj] at hk0 hk1
  ext
  · exact hk0.resolve_right h0
  · exact hk1.resolve_right h1

/-- Velocity cell volume `Δv₀ * Δv₁` for the 2D Cartesian DVM grid. -/
def dvmCellVol (Δv : EuclideanSpace ℝ (Fin 2)) : ℝ := Δv 0 * Δv 1

/-- Definitional unfolding of `dvmCellVol`. -/
lemma dvmCellVol_def (Δv : EuclideanSpace ℝ (Fin 2)) : dvmCellVol Δv = Δv 0 * Δv 1 := rfl

/-- Positivity of `dvmCellVol Δv` when both mesh widths are positive. -/
theorem dvmCellVol_pos {Δv : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < Δv 0) (h1 : 0 < Δv 1) :
    0 < dvmCellVol Δv := mul_pos h0 h1

/-- Discrete velocity density moment `⟨1, f⟩_K = ∑ k ∈ K, f k * dvmCellVol Δv`. -/
def dvmDensity (K : Finset (ℤ × ℤ)) (Δv : EuclideanSpace ℝ (Fin 2)) (f : ℤ × ℤ → ℝ) : ℝ :=
  ∑ k ∈ K, f k * dvmCellVol Δv

/-- Definitional unfolding of `dvmDensity`. -/
lemma dvmDensity_def (K : Finset (ℤ × ℤ)) (Δv : EuclideanSpace ℝ (Fin 2)) (f : ℤ × ℤ → ℝ) :
    dvmDensity K Δv f = ∑ k ∈ K, f k * dvmCellVol Δv := rfl

@[simp, grind =] lemma dvmDensity_zero (K : Finset (ℤ × ℤ)) (Δv : EuclideanSpace ℝ (Fin 2)) :
    dvmDensity K Δv (fun _ ↦ 0) = 0 := by simp [dvmDensity_def]

@[simp] lemma dvmDensity_add (K : Finset (ℤ × ℤ)) (Δv : EuclideanSpace ℝ (Fin 2))
    (f g : ℤ × ℤ → ℝ) :
    dvmDensity K Δv (fun k ↦ f k + g k) = dvmDensity K Δv f + dvmDensity K Δv g := by
  simp only [dvmDensity_def, add_mul, Finset.sum_add_distrib]

@[simp] lemma dvmDensity_sub (K : Finset (ℤ × ℤ)) (Δv : EuclideanSpace ℝ (Fin 2))
    (f g : ℤ × ℤ → ℝ) :
    dvmDensity K Δv (fun k ↦ f k - g k) = dvmDensity K Δv f - dvmDensity K Δv g := by
  simp only [dvmDensity_def, sub_mul, Finset.sum_sub_distrib]

@[simp] lemma dvmDensity_smul (K : Finset (ℤ × ℤ)) (Δv : EuclideanSpace ℝ (Fin 2))
    (c : ℝ) (f : ℤ × ℤ → ℝ) :
    dvmDensity K Δv (fun k ↦ c * f k) = c * dvmDensity K Δv f := by
  simp only [dvmDensity_def, mul_assoc, ← Finset.mul_sum]

/-- Linearity of `dvmDensity` over finite sums. -/
lemma dvmDensity_sum {ι : Type*} (s : Finset ι) (K : Finset (ℤ × ℤ))
    (Δv : EuclideanSpace ℝ (Fin 2)) (g : ι → ℤ × ℤ → ℝ) :
    dvmDensity K Δv (fun k ↦ ∑ i ∈ s, g i k) = ∑ i ∈ s, dvmDensity K Δv (g i) := by
  simp only [dvmDensity_def, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Nonnegativity of `dvmDensity` for nonnegative distributions and positive mesh widths. -/
theorem dvmDensity_nonneg {K : Finset (ℤ × ℤ)} {Δv : EuclideanSpace ℝ (Fin 2)}
    {f : ℤ × ℤ → ℝ} (hΔ : 0 ≤ dvmCellVol Δv) (hf : ∀ k ∈ K, 0 ≤ f k) :
    0 ≤ dvmDensity K Δv f :=
  Finset.sum_nonneg fun k hk ↦ mul_nonneg (hf k hk) hΔ

/-- Discrete velocity momentum moment
`⟨v, f⟩_K = ∑ k ∈ K, (f k * dvmCellVol Δv) • dvmVel a Δv k`. -/
noncomputable def dvmMomentum (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2))
    (f : ℤ × ℤ → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ k ∈ K, (f k * dvmCellVol Δv) • dvmVel a Δv k

/-- Definitional unfolding of `dvmMomentum`. -/
lemma dvmMomentum_def (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2))
    (f : ℤ × ℤ → ℝ) :
    dvmMomentum K a Δv f = ∑ k ∈ K, (f k * dvmCellVol Δv) • dvmVel a Δv k := rfl

@[simp, grind =] lemma dvmMomentum_zero (K : Finset (ℤ × ℤ))
    (a Δv : EuclideanSpace ℝ (Fin 2)) :
    dvmMomentum K a Δv (fun _ ↦ 0) = 0 := by simp [dvmMomentum_def]

@[simp] lemma dvmMomentum_add (K : Finset (ℤ × ℤ))
    (a Δv : EuclideanSpace ℝ (Fin 2)) (f g : ℤ × ℤ → ℝ) :
    dvmMomentum K a Δv (fun k ↦ f k + g k) =
      dvmMomentum K a Δv f + dvmMomentum K a Δv g := by
  simp only [dvmMomentum_def, add_mul, add_smul, Finset.sum_add_distrib]

@[simp] lemma dvmMomentum_sub (K : Finset (ℤ × ℤ))
    (a Δv : EuclideanSpace ℝ (Fin 2)) (f g : ℤ × ℤ → ℝ) :
    dvmMomentum K a Δv (fun k ↦ f k - g k) =
      dvmMomentum K a Δv f - dvmMomentum K a Δv g := by
  simp only [dvmMomentum_def, sub_mul, sub_smul, Finset.sum_sub_distrib]

@[simp] lemma dvmMomentum_smul (K : Finset (ℤ × ℤ))
    (a Δv : EuclideanSpace ℝ (Fin 2)) (c : ℝ) (f : ℤ × ℤ → ℝ) :
    dvmMomentum K a Δv (fun k ↦ c * f k) = c • dvmMomentum K a Δv f := by
  simp only [dvmMomentum_def, mul_assoc, ← smul_smul, ← Finset.smul_sum]

/-- Linearity of `dvmMomentum` over finite sums. -/
lemma dvmMomentum_sum {ι : Type*} (s : Finset ι) (K : Finset (ℤ × ℤ))
    (a Δv : EuclideanSpace ℝ (Fin 2)) (g : ι → ℤ × ℤ → ℝ) :
    dvmMomentum K a Δv (fun k ↦ ∑ i ∈ s, g i k) =
      ∑ i ∈ s, dvmMomentum K a Δv (g i) := by
  simp only [dvmMomentum_def, Finset.sum_mul]
  have hsum : ∀ k, (∑ i ∈ s, g i k * dvmCellVol Δv) • dvmVel a Δv k =
      ∑ i ∈ s, (g i k * dvmCellVol Δv) • dvmVel a Δv k := fun k ↦ by
    rw [Finset.sum_smul]
  simp_rw [hsum]
  rw [Finset.sum_comm]

/-- Componentwise readout of `dvmMomentum`. -/
lemma dvmMomentum_apply (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2))
    (f : ℤ × ℤ → ℝ) (j : Fin 2) :
    dvmMomentum K a Δv f j = ∑ k ∈ K, f k * dvmCellVol Δv * dvmVel a Δv k j := by
  change (WithLp.ofLp (∑ k ∈ K, (f k * dvmCellVol Δv) • dvmVel a Δv k)) j = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [smul_eq_mul]

/-- Discrete mean fluid velocity `u = ρ⁻¹ • (ρu)` guarded at `ρ = 0`. -/
noncomputable def dvmVelocity (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2))
    (f : ℤ × ℤ → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if dvmDensity K Δv f = 0 then 0 else (dvmDensity K Δv f)⁻¹ • dvmMomentum K a Δv f

/-- Definitional unfolding of `dvmVelocity`. -/
lemma dvmVelocity_def (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) (f : ℤ × ℤ → ℝ) :
    dvmVelocity K a Δv f =
      if dvmDensity K Δv f = 0 then 0 else (dvmDensity K Δv f)⁻¹ • dvmMomentum K a Δv f := rfl

/-- When `dvmDensity K Δv f ≠ 0`, `dvmVelocity` equals `(dvmDensity K Δv f)⁻¹ • dvmMomentum`. -/
lemma dvmVelocity_of_density_ne_zero {K : Finset (ℤ × ℤ)} {a Δv : EuclideanSpace ℝ (Fin 2)}
    {f : ℤ × ℤ → ℝ} (hρ : dvmDensity K Δv f ≠ 0) :
    dvmVelocity K a Δv f = (dvmDensity K Δv f)⁻¹ • dvmMomentum K a Δv f := by
  simp [dvmVelocity_def, hρ]

/-- Fundamental momentum recovery `dvmDensity K Δv f • dvmVelocity K a Δv f = dvmMomentum` whenever
`dvmDensity K Δv f ≠ 0`. -/
theorem dvmDensity_smul_dvmVelocity {K : Finset (ℤ × ℤ)} {a Δv : EuclideanSpace ℝ (Fin 2)}
    {f : ℤ × ℤ → ℝ} (hρ : dvmDensity K Δv f ≠ 0) :
    dvmDensity K Δv f • dvmVelocity K a Δv f = dvmMomentum K a Δv f := by
  rw [dvmVelocity_of_density_ne_zero hρ, smul_smul, mul_inv_cancel₀ hρ, one_smul]

/-- Discrete collision-invariant moment preservation for an equilibrium vector `M` relative to a
distribution vector `f` on grid `K`: `dvmDensity K Δv M = dvmDensity K Δv f` and
`dvmMomentum K a Δv M = dvmMomentum K a Δv f`. -/
def IsDiscreteMaxwellianFor (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2))
    (M f : ℤ × ℤ → ℝ) : Prop :=
  dvmDensity K Δv M = dvmDensity K Δv f ∧ dvmMomentum K a Δv M = dvmMomentum K a Δv f

/-- Definitional unfolding of `IsDiscreteMaxwellianFor`. -/
lemma isDiscreteMaxwellianFor_def (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2))
    (M f : ℤ × ℤ → ℝ) :
    IsDiscreteMaxwellianFor K a Δv M f =
      (dvmDensity K Δv M = dvmDensity K Δv f ∧
        dvmMomentum K a Δv M = dvmMomentum K a Δv f) := rfl

/-- Characterization of `IsDiscreteMaxwellianFor`. -/
@[simp, grind =] lemma isDiscreteMaxwellianFor_iff {K : Finset (ℤ × ℤ)}
    {a Δv : EuclideanSpace ℝ (Fin 2)} {M f : ℤ × ℤ → ℝ} :
    IsDiscreteMaxwellianFor K a Δv M f ↔
      dvmDensity K Δv M = dvmDensity K Δv f ∧ dvmMomentum K a Δv M = dvmMomentum K a Δv f :=
  Iff.rfl

/-- Collision mass cancellation: `dvmDensity K Δv (fun k ↦ M k - f k) = 0`. -/
theorem IsDiscreteMaxwellianFor.density_sub_eq_zero {K : Finset (ℤ × ℤ)}
    {a Δv : EuclideanSpace ℝ (Fin 2)} {M f : ℤ × ℤ → ℝ}
    (hM : IsDiscreteMaxwellianFor K a Δv M f) :
    dvmDensity K Δv (fun k ↦ M k - f k) = 0 := by
  rw [dvmDensity_sub, hM.1, sub_self]

/-- Collision momentum cancellation: `dvmMomentum K a Δv (fun k ↦ M k - f k) = 0`. -/
theorem IsDiscreteMaxwellianFor.momentum_sub_eq_zero {K : Finset (ℤ × ℤ)}
    {a Δv : EuclideanSpace ℝ (Fin 2)} {M f : ℤ × ℤ → ℝ}
    (hM : IsDiscreteMaxwellianFor K a Δv M f) :
    dvmMomentum K a Δv (fun k ↦ M k - f k) = 0 := by
  rw [dvmMomentum_sub, hM.2, sub_self]

/-- Continuous-in-time DVM-BGK system `(eq:DM1)` on discrete velocity grid `K`:
$$\partial_t f_{\bm{k}} + \bm{v}_{\bm{k}} \cdot \nabla_{\bm{x}} f_{\bm{k}} =
  \frac{1}{\tau}(M_{\bm{k}} - f_{\bm{k}})$$
for all `k ∈ K`, together with discrete collision-invariant moment preservation
`IsDiscreteMaxwellianFor K a Δv (M t x) (f t x)`. -/
def IsDVMBGKSolution (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) (τ : ℝ)
    (f M : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) : Prop :=
  0 < τ ∧
  (∀ t x, ∀ k ∈ K, DifferentiableAt ℝ (fun s ↦ f s x k) t) ∧
  (∀ t x, ∀ k ∈ K, DifferentiableAt ℝ (fun y ↦ f t y k) x) ∧
  (∀ t x, IsDiscreteMaxwellianFor K a Δv (M t x) (f t x)) ∧
  (∀ t x, ∀ k ∈ K,
    deriv (fun s ↦ f s x k) t + fderiv ℝ (fun y ↦ f t y k) x (dvmVel a Δv k) =
      (1 / τ) * (M t x k - f t x k))

/-- Definitional unfolding of `IsDVMBGKSolution`. -/
lemma isDVMBGKSolution_def (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) (τ : ℝ)
    (f M : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) :
    IsDVMBGKSolution K a Δv τ f M =
      (0 < τ ∧
      (∀ t x, ∀ k ∈ K, DifferentiableAt ℝ (fun s ↦ f s x k) t) ∧
      (∀ t x, ∀ k ∈ K, DifferentiableAt ℝ (fun y ↦ f t y k) x) ∧
      (∀ t x, IsDiscreteMaxwellianFor K a Δv (M t x) (f t x)) ∧
      (∀ t x, ∀ k ∈ K,
        deriv (fun s ↦ f s x k) t + fderiv ℝ (fun y ↦ f t y k) x (dvmVel a Δv k) =
          (1 / τ) * (M t x k - f t x k))) := rfl

/-- Characterization of `IsDVMBGKSolution`. -/
@[simp, grind =] lemma isDVMBGKSolution_iff {K : Finset (ℤ × ℤ)}
    {a Δv : EuclideanSpace ℝ (Fin 2)} {τ : ℝ}
    {f M : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ} :
    IsDVMBGKSolution K a Δv τ f M ↔
      0 < τ ∧
      (∀ t x, ∀ k ∈ K, DifferentiableAt ℝ (fun s ↦ f s x k) t) ∧
      (∀ t x, ∀ k ∈ K, DifferentiableAt ℝ (fun y ↦ f t y k) x) ∧
      (∀ t x, IsDiscreteMaxwellianFor K a Δv (M t x) (f t x)) ∧
      (∀ t x, ∀ k ∈ K,
        deriv (fun s ↦ f s x k) t + fderiv ℝ (fun y ↦ f t y k) x (dvmVel a Δv k) =
          (1 / τ) * (M t x k - f t x k)) := Iff.rfl

/-- Discrete macroscopic mass balance for any solution of `(eq:DM1)`. -/
theorem IsDVMBGKSolution.macroscopic_mass_balance {K : Finset (ℤ × ℤ)}
    {a Δv : EuclideanSpace ℝ (Fin 2)} {τ : ℝ}
    {f M : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    (hf : IsDVMBGKSolution K a Δv τ f M) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dvmDensity K Δv
      (fun k ↦ deriv (fun s ↦ f s x k) t + fderiv ℝ (fun y ↦ f t y k) x (dvmVel a Δv k)) = 0 := by
  have hcongr :
      dvmDensity K Δv
          (fun k ↦ deriv (fun s ↦ f s x k) t + fderiv ℝ (fun y ↦ f t y k) x (dvmVel a Δv k)) =
        dvmDensity K Δv (fun k ↦ (1 / τ) * (M t x k - f t x k)) := by
    rw [dvmDensity_def, dvmDensity_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact congrArg (· * dvmCellVol Δv) (hf.2.2.2.2 t x k hk)
  rw [hcongr, dvmDensity_smul, (hf.2.2.2.1 t x).density_sub_eq_zero, mul_zero]

/-- Discrete macroscopic momentum balance for any solution of `(eq:DM1)`. -/
theorem IsDVMBGKSolution.macroscopic_momentum_balance {K : Finset (ℤ × ℤ)}
    {a Δv : EuclideanSpace ℝ (Fin 2)} {τ : ℝ}
    {f M : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    (hf : IsDVMBGKSolution K a Δv τ f M) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dvmMomentum K a Δv
      (fun k ↦ deriv (fun s ↦ f s x k) t + fderiv ℝ (fun y ↦ f t y k) x (dvmVel a Δv k)) = 0 := by
  have hcongr :
      dvmMomentum K a Δv
          (fun k ↦ deriv (fun s ↦ f s x k) t + fderiv ℝ (fun y ↦ f t y k) x (dvmVel a Δv k)) =
        dvmMomentum K a Δv (fun k ↦ (1 / τ) * (M t x k - f t x k)) := by
    rw [dvmMomentum_def, dvmMomentum_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact congrArg (fun r ↦ (r * dvmCellVol Δv) • dvmVel a Δv k) (hf.2.2.2.2 t x k hk)
  rw [hcongr, dvmMomentum_smul, (hf.2.2.2.1 t x).momentum_sub_eq_zero, smul_zero]

end CartesianDVM

end Papers.arxiv_2202_00327
