/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Behr, Georg Dolzmann, Klaus Hackl,
   Ghina Jezdan, "Analytical and numerical relaxation results for models in soil mechanics",
   arXiv:2212.11783 (arXiv:2212.11783v1), https://arxiv.org/abs/2212.11783, DOI:
   https://doi.org/10.1007/s00161-023-01225-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LocalConvexity
public import PaperLib.Analysis.Elasticity.WalpoleProjector

/-!
# One-Dimensional Variational Plasticity Model Problem (`arXiv:2212.11783`)

Formalization of the one-dimensional variational model problem for pressure-dependent plasticity
from Behr, Dolzmann, Hackl, and Jezdan, *Analytical and numerical relaxation results for models in
soil mechanics* (`arXiv:2212.11783v1`, Sections 4, 5 setup, and 7.1):

1. **Euclidean plane coordinate API**: linear and continuous linear equivalences
   `VariationalPlasticity.coordEquiv` and `VariationalPlasticity.coordCLE` between `ℝ × ℝ` and
   `EuclideanSpace ℝ (Fin 2)`, together with `VariationalPlasticity.pair` and coordinate-wise
   norm, inner-product, and continuity lemmas.
2. **One-dimensional ansatz kinematics and energies**: displacement field
   `VariationalPlasticity.dispField1D`, linearized strain tensor `VariationalPlasticity.strain1D`
   and its deviatoric Frobenius norm, free energy `VariationalPlasticity.freeEnergy1D`, the
   three-dimensional Frobenius dissipation minimization
   `VariationalPlasticity.exactInfimum_freeEnergy1D_frob`, and the exact algebraic discrepancy
   between the paper's condensed energy formulas `VariationalPlasticity.paperCondensedEnergy25`
   and `VariationalPlasticity.paperCondensedEnergy27`.
3. **Admissible dissipation functions, order lemma, and superlinear growth**:
   `VariationalPlasticity.IsAdmissibleDissipation`, the triangular lower-envelope dissipation
   `VariationalPlasticity.rZero`, `VariationalPlasticity.ConditionSmallb` and its pointwise
   comparison `VariationalPlasticity.rZero_le_of_conditionSmallb`, the condensed energy
   `VariationalPlasticity.condensedEnergy`, the convex minorant
   `VariationalPlasticity.convexLowerBoundG`, the phase-plane partition into
   `VariationalPlasticity.tildeY`, `VariationalPlasticity.regionY0`,
   `VariationalPlasticity.regionYPos`, and `VariationalPlasticity.regionYNeg`, pointwise
   monotonicity, and superlinear growth at infinity.
4. **Drucker--Prager benchmark**: concrete piecewise-quadratic yield function
   `VariationalPlasticity.rDP`, verified admissible via local-to-global closed-interval gluing
   and satisfying `VariationalPlasticity.ConditionSmallb`.

## Main declarations

* `VariationalPlasticity.coordEquiv`, `VariationalPlasticity.coordCLE`,
  `VariationalPlasticity.pair`, `VariationalPlasticity.norm_sq_coordEquiv`,
  `VariationalPlasticity.inner_coordEquiv`, `VariationalPlasticity.continuous_coordEquiv`,
  `VariationalPlasticity.continuous_pair`.
* `VariationalPlasticity.dispField1D`, `VariationalPlasticity.strain1D`,
  `VariationalPlasticity.infinitesimalStrain_deformationMatrix_dispField1D`,
  `VariationalPlasticity.deviatoric_strain1D`, `VariationalPlasticity.norm_deviatoric_strain1D`,
  `VariationalPlasticity.freeEnergy1D`, `VariationalPlasticity.paperCondensedEnergy25`,
  `VariationalPlasticity.paperCondensedEnergy27`,
  `VariationalPlasticity.paperCondensedEnergy25_sub_paperCondensedEnergy27`,
  `VariationalPlasticity.erratum2_eq25_ne_eq27`,
  `VariationalPlasticity.exactInfimum_freeEnergy1D_frob`,
  `VariationalPlasticity.exactInfimum_freeEnergy1D_frob_eq_condensedEnergy`.
* `VariationalPlasticity.IsAdmissibleDissipation`, `VariationalPlasticity.yMid`,
  `VariationalPlasticity.halfWidth`, `VariationalPlasticity.rZero`,
  `VariationalPlasticity.isAdmissibleDissipation_rZero`,
  `VariationalPlasticity.ConditionSmallb`, `VariationalPlasticity.rZero_le_of_conditionSmallb`,
  `VariationalPlasticity.condensedEnergy`, `VariationalPlasticity.convexLowerBoundG`,
  `VariationalPlasticity.convexOn_convexLowerBoundG`, `VariationalPlasticity.tildeY`,
  `VariationalPlasticity.regionY0`, `VariationalPlasticity.regionYPos`,
  `VariationalPlasticity.regionYNeg`, `VariationalPlasticity.condensedEnergy_mono_at`,
  `VariationalPlasticity.convexLowerBoundG_le_condensedEnergy`,
  `VariationalPlasticity.condensedEnergy_eqOn_tildeY`,
  `VariationalPlasticity.tendsto_condensedEnergy_div_norm_atTop`.
* `VariationalPlasticity.rDP`, `VariationalPlasticity.isAdmissibleDissipation_rDP`,
  `VariationalPlasticity.conditionSmallb_rDP`.

## Source correspondence

Read against `Behr_ea_2022.tex` (`arXiv:2212.11783v1`):
* Section 4 (Eqs. (4.1)--(4.7)): `dispField1D`, `strain1D`, `freeEnergy1D`,
  `paperCondensedEnergy25`, `paperCondensedEnergy27`.
* Section 5 (lines 437--476, 502--506; Eqs. (5.3), (5.4), and (5.10)):
  `IsAdmissibleDissipation`, `rZero`, `ConditionSmallb`, `condensedEnergy`, `convexLowerBoundG`,
  `tildeY`, `regionY0`, `regionYPos`, `regionYNeg`, `condensedEnergy_mono_at`,
  `convexLowerBoundG_le_condensedEnergy`, `condensedEnergy_eqOn_tildeY`,
  `tendsto_condensedEnergy_div_norm_atTop`.
* Section 7.1 (lines 765--775): `yMinDP`, `yMaxDP`, `y0DP`, `rMaxDP`, `bDP`, `rDP`,
  `isAdmissibleDissipation_rDP`, `conditionSmallb_rDP`.

## Formalization Notes

* Under the paper's dimensionless scaling (Eq. (4.6): `y₂ = v'/2`) at `p_n = 0`,
  Eq. (4.5) has coefficient `2 * μ` on `(v'/2 - ε_{p,n})^2`, whereas Eq. (4.7)
  evaluates to coefficient `μ` on `(v'/2 - ε_{p,n})^2`; their difference is
  `μ * (v'/2 - ε_{p,n})^2` (`erratum2_eq25_ne_eq27`). Under the three-dimensional Frobenius
  dissipation distance `√2 * |ε_p - ε_{p,n}| ≤ p - p_n` (with `ε_{p,n} = 0` or `β = 0`, and
  `p_n = 0`), the exact infimum matches `2 * μ * condensedEnergy` under the rescaling
  `y₂ = v' / √2` and `z_n = √2 * ε_{p,n}` (`exactInfimum_freeEnergy1D_frob_eq_condensedEnergy`).
-/

public section

namespace Papers.arxiv_2212_11783.VariationalPlasticity

open Filter Set Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

private lemma convex_combo_shifted_sq {x y y₀ u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    (u * x + v * y - y₀) ^ 2 ≤ u * (x - y₀) ^ 2 + v * (y - y₀) ^ 2 := by
  have hdiff : u * (x - y₀) ^ 2 + v * (y - y₀) ^ 2 - (u * x + v * y - y₀) ^ 2 =
      u * v * (x - y) ^ 2 := by
    have hu' : u = 1 - v := by linarith
    rw [hu']; ring
  nlinarith [mul_nonneg hu hv, sq_nonneg (x - y)]

private lemma sqrt_div_mul_sqrt_div_cancel {K μ : ℝ} (hK : 0 < K) (hμ : 0 < μ) (u' : ℝ) :
    √(2 * μ / K) * (√(K / (2 * μ)) * u') = u' := by
  rw [← mul_assoc, ← Real.sqrt_mul (by positivity)]
  have h1 : (2 * μ / K) * (K / (2 * μ)) = 1 := by field_simp [hK.ne', hμ.ne']
  rw [h1, Real.sqrt_one, one_mul]

/-! ### 1. Euclidean Plane Coordinate and Topology API -/

section CoordFin2

/-- Linear equivalence between `ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coordEquiv : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else p.2)
  invFun y := (y 0, y 1)
  left_inv p := by ext <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp

theorem coordEquiv_def (p : ℝ × ℝ) :
    coordEquiv p = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else p.2) := by rfl

@[simp, grind =] theorem coordEquiv_apply_zero (p : ℝ × ℝ) : coordEquiv p 0 = p.1 := by rfl
@[simp, grind =] theorem coordEquiv_apply_one (p : ℝ × ℝ) : coordEquiv p 1 = p.2 := by rfl

@[simp, grind =]
theorem coordEquiv_symm_apply (y : EuclideanSpace ℝ (Fin 2)) :
    coordEquiv.symm y = (y 0, y 1) := by rfl

@[simp, grind =]
theorem coordEquiv_pair_coords (y : EuclideanSpace ℝ (Fin 2)) : coordEquiv (y 0, y 1) = y :=
  coordEquiv.apply_symm_apply y

theorem coordEquiv_add (p q : ℝ × ℝ) : coordEquiv (p + q) = coordEquiv p + coordEquiv q :=
  coordEquiv.map_add p q

theorem coordEquiv_sub (p q : ℝ × ℝ) : coordEquiv (p - q) = coordEquiv p - coordEquiv q :=
  coordEquiv.map_sub p q

theorem coordEquiv_smul (c : ℝ) (p : ℝ × ℝ) : coordEquiv (c • p) = c • coordEquiv p :=
  coordEquiv.map_smul c p

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from real coordinates `(x, y)`. -/
noncomputable def pair (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := coordEquiv (x, y)

theorem pair_def (x y : ℝ) : pair x y = coordEquiv (x, y) := by rfl
@[simp, grind =] theorem pair_apply_zero (x y : ℝ) : pair x y 0 = x := by rfl
@[simp, grind =] theorem pair_apply_one (x y : ℝ) : pair x y 1 = y := by rfl

@[simp, grind =]
theorem pair_coords_eq (y : EuclideanSpace ℝ (Fin 2)) : pair (y 0) (y 1) = y :=
  coordEquiv_pair_coords y

@[simp, grind =]
theorem pair_inj {x₁ y₁ x₂ y₂ : ℝ} : pair x₁ y₁ = pair x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun v ↦ v 0) h, by simpa using congrArg (fun v ↦ v 1) h⟩,
   fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

@[simp, grind =]
theorem pair_zero : pair 0 0 = 0 := by ext i; fin_cases i <;> simp

@[simp, grind =]
theorem pair_add (x₁ y₁ x₂ y₂ : ℝ) : pair x₁ y₁ + pair x₂ y₂ = pair (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem pair_sub (x₁ y₁ x₂ y₂ : ℝ) : pair x₁ y₁ - pair x₂ y₂ = pair (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem pair_neg (x y : ℝ) : -pair x y = pair (-x) (-y) := by ext i; fin_cases i <;> simp

@[simp, grind =]
theorem pair_smul (c x y : ℝ) : c • pair x y = pair (c * x) (c * y) := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem norm_sq_fin2 (y : EuclideanSpace ℝ (Fin 2)) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

@[grind =]
theorem norm_sq_coordEquiv (p : ℝ × ℝ) : ‖coordEquiv p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  simp [norm_sq_fin2]

@[grind =]
theorem norm_sq_pair (x y : ℝ) : ‖pair x y‖ ^ 2 = x ^ 2 + y ^ 2 := by simp [pair_def]

@[simp, grind =]
theorem inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

@[grind =]
theorem inner_coordEquiv (p q : ℝ × ℝ) :
    ⟪coordEquiv p, coordEquiv q⟫_ℝ = p.1 * q.1 + p.2 * q.2 := by
  simp [inner_fin2]

@[grind =]
theorem inner_pair (x₁ y₁ x₂ y₂ : ℝ) : ⟪pair x₁ y₁, pair x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  simp [pair_def]

/-- Continuity of the coordinate projection `y ↦ y i` on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop]
theorem continuous_apply_fin2 (i : Fin 2) :
    Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).continuous

/-- Continuity of `coordEquiv : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop]
theorem continuous_coordEquiv : Continuous (coordEquiv : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- Continuity of `coordEquiv.symm : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_coordEquiv_symm :
    Continuous (coordEquiv.symm : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) :=
  (continuous_apply_fin2 0).prodMk (continuous_apply_fin2 1)

/-- Continuity of `pair` composed with continuous real functions. -/
@[fun_prop]
theorem continuous_pair {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a ↦ pair (f a) (g a)) :=
  continuous_coordEquiv.comp (hf.prodMk hg)

/-- Continuous linear equivalence between `ℝ × ℝ` and `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coordCLE : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv := coordEquiv
  continuous_toFun := continuous_coordEquiv
  continuous_invFun := continuous_coordEquiv_symm

theorem coordCLE_def : (coordCLE : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)) = coordEquiv := by rfl
@[simp, grind =] theorem coordCLE_apply (p : ℝ × ℝ) : coordCLE p = coordEquiv p := by rfl
@[simp, grind =]
theorem coordCLE_symm_apply (y : EuclideanSpace ℝ (Fin 2)) :
    coordCLE.symm y = coordEquiv.symm y := by rfl
theorem coordCLE_toLinearEquiv : coordCLE.toLinearEquiv = coordEquiv := by rfl

end CoordFin2

/-! ### 2. One-Dimensional Ansatz Kinematics, Energies, and Frobenius Reconciliation -/

section OneDimAnsatz

/-- Displacement field of the one-dimensional fiber-supported sheet ansatz on `ℝ³`:
`(x, y, z) ↦ (u x, v x + y * u' x, z * u' x)`. -/
noncomputable def dispField1D (u v : ℝ → ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    match i with
    | 0 => u (X 0)
    | 1 => v (X 0) + X 1 * deriv u (X 0)
    | 2 => X 2 * deriv u (X 0)

theorem dispField1D_def (u v : ℝ → ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    dispField1D u v X = WithLp.toLp 2 fun i : Fin 3 ↦
      match i with
      | 0 => u (X 0)
      | 1 => v (X 0) + X 1 * deriv u (X 0)
      | 2 => X 2 * deriv u (X 0) := by rfl

@[simp, grind =]
theorem dispField1D_apply_zero (u v : ℝ → ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    dispField1D u v X 0 = u (X 0) := by rfl

@[simp, grind =]
theorem dispField1D_apply_one (u v : ℝ → ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    dispField1D u v X 1 = v (X 0) + X 1 * deriv u (X 0) := by rfl

@[simp, grind =]
theorem dispField1D_apply_two (u v : ℝ → ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    dispField1D u v X 2 = X 2 * deriv u (X 0) := by rfl

/-- Symmetric linearized strain matrix associated with axial slope `u'` and shear slope `v'`,
having diagonal `(u', u', u')` and off-diagonal `(0, 1)` and `(1, 0)` entries `v' / 2`. -/
noncomputable def strain1D (u' v' : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = j then u'
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then v' / 2
    else 0

theorem strain1D_def (u' v' : ℝ) :
    strain1D u' v' = Matrix.of fun i j : Fin 3 ↦
      if i = j then u'
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then v' / 2
      else 0 := by rfl

@[simp, grind =]
theorem strain1D_apply (u' v' : ℝ) (i j : Fin 3) :
    strain1D u' v' i j =
      if i = j then u' else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then v' / 2 else 0 := by rfl

/-- The 1D ansatz strain matrix `strain1D u' v'` is symmetric. -/
theorem isSymm_strain1D (u' v' : ℝ) : (strain1D u' v').IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The trace of `strain1D u' v'` equals `3 * u'`. -/
@[simp, grind =]
theorem trace_strain1D (u' v' : ℝ) : (strain1D u' v').trace = 3 * u' := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, strain1D_apply, ↓reduceIte]
  ring

/-- The deviatoric part of `strain1D u' v'` is the pure-shear tensor `strain1D 0 v'`. -/
@[simp, grind =]
theorem deviatoric_strain1D (u' v' : ℝ) :
    Elasticity.deviatoric (strain1D u' v') = strain1D 0 v' := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Elasticity.deviatoric_apply, trace_strain1D]

/-- Squared Frobenius norm of the deviatoric part of `strain1D u' v'`: equals `v' ^ 2 / 2`. -/
@[grind =]
theorem norm_sq_deviatoric_strain1D (u' v' : ℝ) :
    ‖Elasticity.deviatoric (strain1D u' v')‖ ^ 2 = v' ^ 2 / 2 := by
  rw [deviatoric_strain1D, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_three, strain1D_apply]
  norm_num; ring

/-- Frobenius norm of the deviatoric part of `strain1D u' v'`: equals `|v'| / √2`. -/
@[grind =]
theorem norm_deviatoric_strain1D (u' v' : ℝ) :
    ‖Elasticity.deviatoric (strain1D u' v')‖ = |v'| / √2 := by
  have h := congrArg Real.sqrt (norm_sq_deviatoric_strain1D u' v')
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg v'), Real.sqrt_sq_eq_abs] at h

/-- For linear profiles `u x = u' * x` and `v x = v' * x`, the infinitesimal strain of the
Jacobian matrix `Matrix.deformationMatrix` of `dispField1D u v` equals `strain1D u' v'`. -/
theorem infinitesimalStrain_deformationMatrix_dispField1D (u' v' : ℝ)
    (X : EuclideanSpace ℝ (Fin 3)) :
    Matrix.infinitesimalStrain
      (Matrix.deformationMatrix
        (dispField1D (fun x ↦ u' * x) (fun x ↦ v' * x)) X) = strain1D u' v' := by
  let H : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦ if i = j then u' else if i = 1 ∧ j = 0 then v' else 0
  have hderiv : ∀ x : ℝ, deriv (fun t ↦ u' * t) x = u' := fun x ↦ by
    refine HasDerivAt.deriv (hasDerivAt_iff_tendsto.mpr ?_)
    have hzero : (fun x' : ℝ ↦ ‖x' - x‖⁻¹ * ‖u' * x' - u' * x - (x' - x) • u'‖) = fun _ ↦ 0 := by
      ext x'
      have hsub : u' * x' - u' * x - (x' - x) • u' = 0 := by simp only [smul_eq_mul]; ring
      rw [hsub, norm_zero, mul_zero]
    rw [hzero]
    exact tendsto_const_nhds
  have hlin : dispField1D (fun x ↦ u' * x) (fun x ↦ v' * x) =
      fun Y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) H Y := by
    ext Y i
    fin_cases i <;>
      simp [H, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hderiv (Y 0), mul_comm]
  have hfderiv : HasFDerivAt (dispField1D (fun x ↦ u' * x) (fun x ↦ v' * x))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) H) X := by
    rw [hlin]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) H).hasFDerivAt
  rw [Matrix.deformationMatrix_eq_of_hasFDerivAt hfderiv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, Matrix.infinitesimalStrain_apply, strain1D_apply] <;> ring

/-- One-dimensional free energy `ψ(u', v', ε_p, p)` of the ansatz. -/
noncomputable def freeEnergy1D (K μ β : ℝ) (ρ : ℝ → ℝ) (u' v' ε_p p : ℝ) : ℝ :=
  (K / 2) * u' ^ 2 + 2 * μ * (v' / 2 - ε_p) ^ 2 + ρ u' * p + β * ε_p ^ 2

theorem freeEnergy1D_def (K μ β : ℝ) (ρ : ℝ → ℝ) (u' v' ε_p p : ℝ) :
    freeEnergy1D K μ β ρ u' v' ε_p p =
      (K / 2) * u' ^ 2 + 2 * μ * (v' / 2 - ε_p) ^ 2 + ρ u' * p + β * ε_p ^ 2 := by rfl

/-- `freeEnergy1D` coincides with the strain-component free energy evaluated on `strain1D u' v'`. -/
theorem freeEnergy1D_eq_strain1D (K μ β : ℝ) (ρ : ℝ → ℝ) (u' v' ε_p p : ℝ) :
    freeEnergy1D K μ β ρ u' v' ε_p p =
      (K / 2) * (strain1D u' v' 0 0) ^ 2 +
        μ * ((strain1D u' v' 1 0 - ε_p) ^ 2 + (strain1D u' v' 0 1 - ε_p) ^ 2) +
        ρ (strain1D u' v' 0 0) * p + β * ε_p ^ 2 := by
  simp only [freeEnergy1D_def, strain1D_apply]; norm_num; ring

/-- Representation of the shear and hardening terms of `freeEnergy1D` via the 3D Frobenius
norms of `deviatoric (strain1D u' v') - strain1D 0 (2 * ε_p)` and `strain1D 0 (2 * ε_p)`. -/
theorem freeEnergy1D_eq_deviatoric_frobenius (K μ β : ℝ) (ρ : ℝ → ℝ) (u' v' ε_p p : ℝ) :
    freeEnergy1D K μ β ρ u' v' ε_p p =
      (K / 2) * u' ^ 2 +
        μ * ‖Elasticity.deviatoric (strain1D u' v') - strain1D 0 (2 * ε_p)‖ ^ 2 +
        ρ u' * p + (β / 2) * ‖strain1D 0 (2 * ε_p)‖ ^ 2 := by
  have hdev : ‖Elasticity.deviatoric (strain1D u' v') - strain1D 0 (2 * ε_p)‖ ^ 2 =
      2 * (v' / 2 - ε_p) ^ 2 := by
    rw [deviatoric_strain1D, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_three, Matrix.sub_apply, strain1D_apply]; norm_num; ring
  have hp : ‖strain1D 0 (2 * ε_p)‖ ^ 2 = 2 * ε_p ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_three, strain1D_apply]; norm_num; ring
  rw [freeEnergy1D_def, hdev, hp]; ring

/-- Condensed energy formula written in terms of `(u', v', ε_{p,n}, p_n)` in Section 4. -/
noncomputable def paperCondensedEnergy25
    (K μ β : ℝ) (ρ : ℝ → ℝ) (u' v' ε_pn p_n : ℝ) : ℝ :=
  (K / 2) * u' ^ 2 + 2 * μ * (v' / 2 - ε_pn) ^ 2 + ρ u' * p_n -
    (1 / 2 : ℝ) * (1 / (2 * μ + β)) * (max 0 (2 * μ * |v' / 2 - ε_pn| - ρ u')) ^ 2

theorem paperCondensedEnergy25_def (K μ β : ℝ) (ρ : ℝ → ℝ) (u' v' ε_pn p_n : ℝ) :
    paperCondensedEnergy25 K μ β ρ u' v' ε_pn p_n =
      (K / 2) * u' ^ 2 + 2 * μ * (v' / 2 - ε_pn) ^ 2 + ρ u' * p_n -
        (1 / 2 : ℝ) * (1 / (2 * μ + β)) * (max 0 (2 * μ * |v' / 2 - ε_pn| - ρ u')) ^ 2 := by rfl

/-- Dimensionless condensed energy formula written in terms of `(y₁, y₂, ε_{p,n})`
(at `p_n = 0`) in Section 4. -/
noncomputable def paperCondensedEnergy27 (μ b : ℝ) (r : ℝ → ℝ) (y₁ y₂ ε_pn : ℝ) : ℝ :=
  2 * μ * ((1 / 2 : ℝ) * y₁ ^ 2 + (1 / 2 : ℝ) * (y₂ - ε_pn) ^ 2 -
    (1 / 2 : ℝ) * (1 / (b + 1)) * (max 0 (|y₂ - ε_pn| - r y₁)) ^ 2)

theorem paperCondensedEnergy27_def (μ b : ℝ) (r : ℝ → ℝ) (y₁ y₂ ε_pn : ℝ) :
    paperCondensedEnergy27 μ b r y₁ y₂ ε_pn =
      2 * μ * ((1 / 2 : ℝ) * y₁ ^ 2 + (1 / 2 : ℝ) * (y₂ - ε_pn) ^ 2 -
        (1 / 2 : ℝ) * (1 / (b + 1)) * (max 0 (|y₂ - ε_pn| - r y₁)) ^ 2) := by rfl

/-- Exact algebraic discrepancy between `paperCondensedEnergy25` at `p_n = 0` and
`paperCondensedEnergy27` under the paper's variable substitution `y₁ = √(K / (2μ)) u'`,
`y₂ = v' / 2`, `r(y₁) = ρ(u') / (2μ)`, `b = β / (2μ)`. -/
theorem paperCondensedEnergy25_sub_paperCondensedEnergy27
    {K μ β : ℝ} (hK : 0 < K) (hμ : 0 < μ) (hβ : 2 * μ + β ≠ 0)
    (ρ : ℝ → ℝ) (u' v' ε_pn : ℝ) :
    paperCondensedEnergy25 K μ β ρ u' v' ε_pn 0 -
      paperCondensedEnergy27 μ (β / (2 * μ))
        (fun y₁ ↦ ρ (√(2 * μ / K) * y₁) / (2 * μ))
        (√(K / (2 * μ)) * u') (v' / 2) ε_pn =
      μ * (v' / 2 - ε_pn) ^ 2 := by
  have hsqrt_inv := sqrt_div_mul_sqrt_div_cancel hK hμ u'
  have hsq1 : (√(K / (2 * μ)) * u') ^ 2 = (K / (2 * μ)) * u' ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hmax : 2 * μ * max 0 (|v' / 2 - ε_pn| - ρ u' / (2 * μ)) =
      max 0 (2 * μ * |v' / 2 - ε_pn| - ρ u') := by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, mul_sub,
      mul_div_cancel₀ _ (by positivity)]
  have hb1 : β / (2 * μ) + 1 = (2 * μ + β) / (2 * μ) := by field_simp [hμ.ne']; ring
  rw [paperCondensedEnergy25_def, paperCondensedEnergy27_def, hsqrt_inv, hsq1, hb1]
  have hterm3 : 2 * μ * ((1 / 2 : ℝ) * (1 / ((2 * μ + β) / (2 * μ))) *
      (max 0 (|v' / 2 - ε_pn| - ρ u' / (2 * μ))) ^ 2) =
      (1 / 2 : ℝ) * (1 / (2 * μ + β)) * (max 0 (2 * μ * |v' / 2 - ε_pn| - ρ u')) ^ 2 := by
    rw [← hmax, mul_pow]; field_simp [hμ.ne', hβ]
  have hterm1 : 2 * μ * ((1 / 2 : ℝ) * (K / (2 * μ) * u' ^ 2)) = (K / 2) * u' ^ 2 := by
    field_simp [hμ.ne']
  have hterm2 : 2 * μ * ((1 / 2 : ℝ) * (v' / 2 - ε_pn) ^ 2) = μ * (v' / 2 - ε_pn) ^ 2 := by ring
  rw [mul_sub, mul_add, hterm1, hterm2, hterm3]; ring

/-- Concrete counterexample showing `paperCondensedEnergy25` at `p_n = 0` differs from
`paperCondensedEnergy27` under the Section 4 variable substitution (`3 / 2 ≠ 1 / 2`). -/
theorem erratum2_eq25_ne_eq27 :
    let K : ℝ := 2
    let μ : ℝ := 1
    let β : ℝ := 2
    let ρ : ℝ → ℝ := fun _ ↦ 0
    let u' : ℝ := 0
    let v' : ℝ := 2
    let ε_pn : ℝ := 0
    paperCondensedEnergy25 K μ β ρ u' v' ε_pn 0 ≠
      paperCondensedEnergy27 μ (β / (2 * μ))
        (fun y₁ ↦ ρ (√(2 * μ / K) * y₁) / (2 * μ))
        (√(K / (2 * μ)) * u') (v' / 2) ε_pn := by
  dsimp only
  have h := paperCondensedEnergy25_sub_paperCondensedEnergy27 (K := 2) (μ := 1) (β := 2)
    (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ 0) 0 2 0
  intro heq; rw [heq, sub_self] at h; norm_num at h

/-- Effective thermodynamic shear force in the 1D Frobenius-norm dissipation problem:
`w_1d = 2 √2 μ (v' / 2 - ε_{p,n}) - √2 β ε_{p,n}`. -/
noncomputable def drivingForce1DFrob (μ β v' ε_pn : ℝ) : ℝ :=
  2 * √2 * μ * (v' / 2 - ε_pn) - √2 * β * ε_pn

theorem drivingForce1DFrob_def (μ β v' ε_pn : ℝ) :
    drivingForce1DFrob μ β v' ε_pn =
      2 * √2 * μ * (v' / 2 - ε_pn) - √2 * β * ε_pn := by rfl

/-- Exact infimum of `freeEnergy1D K μ β ρ u' v' ε_p p` over the three-dimensional Frobenius
dissipation cone `√2 * |ε_p - ε_{p,n}| ≤ p - p_n`. -/
theorem exactInfimum_freeEnergy1D_frob {K μ β : ℝ} (hμ : 0 < μ) (hβ : 0 ≤ β)
    (ρ : ℝ → ℝ) {u' v' ε_pn p_n : ℝ} (hρ : 0 ≤ ρ u') :
    IsLeast
      {E : ℝ | ∃ ε_p p : ℝ, √2 * |ε_p - ε_pn| ≤ p - p_n ∧
        E = freeEnergy1D K μ β ρ u' v' ε_p p}
      ((K / 2) * u' ^ 2 + 2 * μ * (v' / 2 - ε_pn) ^ 2 + ρ u' * p_n + β * ε_pn ^ 2 -
        (max 0 (|drivingForce1DFrob μ β v' ε_pn| - ρ u')) ^ 2 / (2 * (2 * μ + β))) := by
  set w : ℝ := drivingForce1DFrob μ β v' ε_pn
  set A : ℝ := 2 * μ + β
  have hA : 0 < A := by dsimp [A]; linarith
  have hsqrt2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hid : ∀ ε_p : ℝ,
      freeEnergy1D K μ β ρ u' v' ε_p (p_n + √2 * |ε_p - ε_pn|) =
        (K / 2) * u' ^ 2 + 2 * μ * (v' / 2 - ε_pn) ^ 2 + ρ u' * p_n + β * ε_pn ^ 2 +
          ((A / 2) * (√2 * (ε_p - ε_pn)) ^ 2 - w * (√2 * (ε_p - ε_pn)) +
            ρ u' * |√2 * (ε_p - ε_pn)|) := by
    intro ε_p
    have habs : |√2 * (ε_p - ε_pn)| = √2 * |ε_p - ε_pn| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    rw [habs, freeEnergy1D_def]
    have hquad : (A / 2) * (√2 * (ε_p - ε_pn)) ^ 2 - w * (√2 * (ε_p - ε_pn)) =
        (2 * μ + β) * (ε_p - ε_pn) ^ 2 -
          (4 * μ * (v' / 2 - ε_pn) - 2 * β * ε_pn) * (ε_p - ε_pn) := by
      dsimp [A, w, drivingForce1DFrob]
      calc ((2 * μ + β) / 2) * (√2 * (ε_p - ε_pn)) ^ 2 -
            (2 * √2 * μ * (v' / 2 - ε_pn) - √2 * β * ε_pn) * (√2 * (ε_p - ε_pn))
          = ((2 * μ + β) / 2) * ((√2) ^ 2 * (ε_p - ε_pn) ^ 2) -
            (2 * μ * (v' / 2 - ε_pn) - β * ε_pn) * ((√2) ^ 2 * (ε_p - ε_pn)) := by ring
        _ = ((2 * μ + β) / 2) * (2 * (ε_p - ε_pn) ^ 2) -
            (2 * μ * (v' / 2 - ε_pn) - β * ε_pn) * (2 * (ε_p - ε_pn)) := by rw [hsqrt2]
        _ = (2 * μ + β) * (ε_p - ε_pn) ^ 2 -
            (4 * μ * (v' / 2 - ε_pn) - 2 * β * ε_pn) * (ε_p - ε_pn) := by ring
    rw [hquad]; ring
  have hquad_lb : ∀ d : ℝ,
      -(max 0 (|w| - ρ u')) ^ 2 / (2 * A) ≤ (A / 2) * d ^ 2 - w * d + ρ u' * |d| := by
    intro d
    have hwd : w * d ≤ |w| * |d| := (le_abs_self _).trans (abs_mul w d).le
    have hd2 : d ^ 2 = |d| ^ 2 := (sq_abs d).symm
    rcases le_or_gt |w| (ρ u') with hle | hlt
    · have hmax0 : max 0 (|w| - ρ u') = 0 := max_eq_left (sub_nonpos.mpr hle)
      simp only [hmax0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_div]
      nlinarith [sq_nonneg d, abs_nonneg d]
    · have hmax : max 0 (|w| - ρ u') = |w| - ρ u' := max_eq_right (sub_nonneg.mpr hlt.le)
      rw [hmax, neg_div]
      have hsq_nonneg : 0 ≤ (A / 2) * (|d| - (|w| - ρ u') / A) ^ 2 := by positivity
      have hcomp : (A / 2) * |d| ^ 2 - (|w| - ρ u') * |d| =
          (A / 2) * (|d| - (|w| - ρ u') / A) ^ 2 - (|w| - ρ u') ^ 2 / (2 * A) := by
        field_simp [hA.ne']; ring
      rw [hd2]; linarith
  refine ⟨?_, ?_⟩
  · rcases le_or_gt |w| (ρ u') with hle | hlt
    · refine ⟨ε_pn, p_n, by simp, ?_⟩
      have hmax0 : max 0 (|w| - ρ u') = 0 := max_eq_left (sub_nonpos.mpr hle)
      simp only [hmax0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        sub_zero, freeEnergy1D_def]
    · set s : ℝ := if 0 ≤ w then 1 else -1
      have hs_sq : s ^ 2 = 1 := by by_cases hw : 0 ≤ w <;> simp [s, hw]
      have hs_abs : |s| = 1 := by by_cases hw : 0 ≤ w <;> simp [s, hw]
      have hs_mul : w * s = |w| := by
        by_cases hw : 0 ≤ w
        · simp [s, hw, abs_of_nonneg hw]
        · simp [s, hw, abs_of_neg (lt_of_not_ge hw)]
      set t : ℝ := (|w| - ρ u') / A
      have ht : 0 < t := div_pos (sub_pos.mpr hlt) hA
      set ε_p : ℝ := ε_pn + s * t / √2
      set p : ℝ := p_n + √2 * |ε_p - ε_pn|
      refine ⟨ε_p, p, by simp [p], ?_⟩
      rw [hid ε_p]
      have hd_eq : √2 * (ε_p - ε_pn) = s * t := by
        simp only [ε_p, add_sub_cancel_left]
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      rw [hd_eq, mul_pow, hs_sq, one_mul, abs_mul, hs_abs, one_mul, abs_of_pos ht,
        ← mul_assoc w s t, hs_mul, max_eq_right (sub_nonneg.mpr hlt.le)]
      dsimp [t]; field_simp [hA.ne']; ring
  · rintro E ⟨ε_p, p, hdisp, rfl⟩
    have hp_le : freeEnergy1D K μ β ρ u' v' ε_p (p_n + √2 * |ε_p - ε_pn|) ≤
        freeEnergy1D K μ β ρ u' v' ε_p p := by
      simp only [freeEnergy1D_def]
      nlinarith [mul_le_mul_of_nonneg_left (show p_n + √2 * |ε_p - ε_pn| ≤ p by linarith) hρ]
    have hlb := hquad_lb (√2 * (ε_p - ε_pn))
    rw [neg_div] at hlb
    rw [hid ε_p] at hp_le
    linarith

/-- When `ε_{p,n} = 0` or `β = 0`, the exact Frobenius infimum matches the condensed energy
formula with `2 √2 μ` inside the Macauley bracket. -/
theorem exactInfimum_freeEnergy1D_frob_eq_of_eq_zero
    {K μ β : ℝ} (hμ : 0 < μ) (ρ : ℝ → ℝ) (u' v' ε_pn p_n : ℝ)
    (hcase : ε_pn = 0 ∨ β = 0) :
    (K / 2) * u' ^ 2 + 2 * μ * (v' / 2 - ε_pn) ^ 2 + ρ u' * p_n + β * ε_pn ^ 2 -
        (max 0 (|drivingForce1DFrob μ β v' ε_pn| - ρ u')) ^ 2 / (2 * (2 * μ + β)) =
      (K / 2) * u' ^ 2 + 2 * μ * (v' / 2 - ε_pn) ^ 2 + ρ u' * p_n -
        (max 0 (2 * √2 * μ * |v' / 2 - ε_pn| - ρ u')) ^ 2 / (2 * (2 * μ + β)) := by
  rcases hcase with rfl | rfl <;>
    simp [drivingForce1DFrob_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2),
      abs_of_pos hμ, mul_assoc]

/-! ### 3. Section 5 Setup: Admissible Dissipation, Order Lemma, and Superlinearity -/

/-- Set of admissible pressure-dependent dissipation functions `r : ℝ → ℝ` on `[y_min, y_max]`:
continuous, globally nonnegative, with topological support `[y_min, y_max]`, and concave on
`[y_min, y_max]`. -/
def IsAdmissibleDissipation (y_min y_max : ℝ) (r : ℝ → ℝ) : Prop :=
  Continuous r ∧ (∀ y₁, 0 ≤ r y₁) ∧ tsupport r = Icc y_min y_max ∧ ConcaveOn ℝ (Icc y_min y_max) r

theorem isAdmissibleDissipation_def (y_min y_max : ℝ) (r : ℝ → ℝ) :
    IsAdmissibleDissipation y_min y_max r =
      (Continuous r ∧ (∀ y₁, 0 ≤ r y₁) ∧ tsupport r = Icc y_min y_max ∧
        ConcaveOn ℝ (Icc y_min y_max) r) := by rfl

@[simp, grind =]
theorem isAdmissibleDissipation_iff {y_min y_max : ℝ} {r : ℝ → ℝ} :
    IsAdmissibleDissipation y_min y_max r ↔
      Continuous r ∧ (∀ y₁, 0 ≤ r y₁) ∧ tsupport r = Icc y_min y_max ∧
        ConcaveOn ℝ (Icc y_min y_max) r := Iff.rfl

theorem IsAdmissibleDissipation.continuous {y_min y_max : ℝ} {r : ℝ → ℝ}
    (hr : IsAdmissibleDissipation y_min y_max r) : Continuous r := hr.1

theorem IsAdmissibleDissipation.nonneg {y_min y_max : ℝ} {r : ℝ → ℝ}
    (hr : IsAdmissibleDissipation y_min y_max r) : ∀ y₁, 0 ≤ r y₁ := hr.2.1

theorem IsAdmissibleDissipation.tsupport_eq {y_min y_max : ℝ} {r : ℝ → ℝ}
    (hr : IsAdmissibleDissipation y_min y_max r) : tsupport r = Icc y_min y_max := hr.2.2.1

theorem IsAdmissibleDissipation.concaveOn {y_min y_max : ℝ} {r : ℝ → ℝ}
    (hr : IsAdmissibleDissipation y_min y_max r) : ConcaveOn ℝ (Icc y_min y_max) r := hr.2.2.2

/-- An admissible dissipation function vanishes outside `[y_min, y_max]`. -/
theorem IsAdmissibleDissipation.eq_zero_of_notMem_Icc {y_min y_max : ℝ} {r : ℝ → ℝ}
    (hr : IsAdmissibleDissipation y_min y_max r) {y₁ : ℝ} (hy : y₁ ∉ Icc y_min y_max) :
    r y₁ = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  rwa [hr.tsupport_eq]

/-- By continuity from the left, an admissible dissipation function vanishes at `y_min`. -/
theorem IsAdmissibleDissipation.eq_zero_left {y_min y_max : ℝ} {r : ℝ → ℝ}
    (hr : IsAdmissibleDissipation y_min y_max r) : r y_min = 0 := by
  have hlim : Tendsto r (𝓝[<] y_min) (𝓝 (r y_min)) := hr.continuous.continuousWithinAt.tendsto
  have hzero : Tendsto r (𝓝[<] y_min) (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦
      (hr.eq_zero_of_notMem_Icc fun hmem ↦ not_lt_of_ge hmem.1 hx).symm)
  exact tendsto_nhds_unique hlim hzero

/-- By continuity from the right, an admissible dissipation function vanishes at `y_max`. -/
theorem IsAdmissibleDissipation.eq_zero_right {y_min y_max : ℝ} {r : ℝ → ℝ}
    (hr : IsAdmissibleDissipation y_min y_max r) : r y_max = 0 := by
  have hlim : Tendsto r (𝓝[>] y_max) (𝓝 (r y_max)) := hr.continuous.continuousWithinAt.tendsto
  have hzero : Tendsto r (𝓝[>] y_max) (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦
      (hr.eq_zero_of_notMem_Icc fun hmem ↦ not_lt_of_ge hmem.2 hx).symm)
  exact tendsto_nhds_unique hlim hzero

/-- For `y_min < y_max`, a concave nonnegative function supported on `[y_min, y_max]` is strictly
positive on the open interval `(y_min, y_max)`. -/
theorem IsAdmissibleDissipation.pos_of_mem_Ioo {y_min y_max : ℝ} {r : ℝ → ℝ}
    (hr : IsAdmissibleDissipation y_min y_max r) (hymm : y_min < y_max)
    {y₁ : ℝ} (hy : y₁ ∈ Ioo y_min y_max) : 0 < r y₁ := by
  by_contra hle
  push Not at hle
  have hy0 : r y₁ = 0 := le_antisymm hle (hr.nonneg y₁)
  have hzero_Icc : ∀ z ∈ Icc y_min y_max, r z = 0 := by
    intro z hz
    rcases lt_trichotomy z y₁ with hlt | rfl | hgt
    · have hyz : 0 < y_max - z := by linarith [hy.2]
      set t : ℝ := (y_max - y₁) / (y_max - z)
      have ht_pos : 0 < t := div_pos (sub_pos.mpr hy.2) hyz
      have ht_le : t ≤ 1 := (div_le_one hyz).mpr (by linarith)
      have hcomb : t * z + (1 - t) * y_max = y₁ := by
        dsimp [t]; field_simp [hyz.ne']; ring
      have hc := hr.concaveOn.2 hz (right_mem_Icc.mpr hymm.le) ht_pos.le (sub_nonneg.mpr ht_le)
        (add_sub_cancel t 1)
      simp only [smul_eq_mul, hcomb, hy0] at hc
      have htz : t * r z ≤ 0 := by nlinarith [hr.nonneg y_max, sub_nonneg.mpr ht_le]
      nlinarith [hr.nonneg z]
    · exact hy0
    · have hzy : 0 < z - y_min := by linarith [hy.1]
      set t : ℝ := (z - y₁) / (z - y_min)
      have ht_ge : 0 ≤ t := div_nonneg (sub_nonneg.mpr hgt.le) hzy.le
      have ht_lt : t < 1 := (div_lt_one hzy).mpr (by linarith [hy.1])
      have hcomb : t * y_min + (1 - t) * z = y₁ := by
        dsimp [t]; field_simp [hzy.ne']; ring
      have hc := hr.concaveOn.2 (left_mem_Icc.mpr hymm.le) hz ht_ge (sub_nonneg.mpr ht_lt.le)
        (add_sub_cancel t 1)
      simp only [smul_eq_mul, hcomb, hy0] at hc
      have htz : (1 - t) * r z ≤ 0 := by nlinarith [hr.nonneg y_min]
      nlinarith [hr.nonneg z, sub_pos.mpr ht_lt]
  have hr_eq_zero : r = 0 := funext fun z ↦
    if hz : z ∈ Icc y_min y_max then hzero_Icc z hz else hr.eq_zero_of_notMem_Icc hz
  have hts : tsupport r = ∅ := tsupport_eq_empty_iff.mpr hr_eq_zero
  rw [hr.tsupport_eq] at hts
  exact (hts ▸ left_mem_Icc.mpr hymm.le : y_min ∈ (∅ : Set ℝ))

/-- Midpoint `(y_min + y_max) / 2` of `[y_min, y_max]`. -/
noncomputable def yMid (y_min y_max : ℝ) : ℝ := (y_min + y_max) / 2

theorem yMid_def (y_min y_max : ℝ) : yMid y_min y_max = (y_min + y_max) / 2 := by rfl

/-- Half-width `(y_max - y_min) / 2` of `[y_min, y_max]`. -/
noncomputable def halfWidth (y_min y_max : ℝ) : ℝ := (y_max - y_min) / 2

theorem halfWidth_def (y_min y_max : ℝ) : halfWidth y_min y_max = (y_max - y_min) / 2 := by rfl

/-- Distance from `y_min` to `yMid` equals `halfWidth`. -/
theorem yMid_sub_left (y_min y_max : ℝ) :
    yMid y_min y_max - y_min = halfWidth y_min y_max := by rw [yMid_def, halfWidth_def]; ring

/-- Distance from `yMid` to `y_max` equals `halfWidth`. -/
theorem right_sub_yMid (y_min y_max : ℝ) :
    y_max - yMid y_min y_max = halfWidth y_min y_max := by rw [yMid_def, halfWidth_def]; ring

/-- When `y_min < y_max`, `yMid` lies in `(y_min, y_max)`. -/
theorem yMid_mem_Ioo {y_min y_max : ℝ} (hymm : y_min < y_max) :
    yMid y_min y_max ∈ Ioo y_min y_max := by rw [yMid_def]; exact ⟨by linarith, by linarith⟩

/-- When `y_min ≤ y_max`, `yMid` lies in `[y_min, y_max]`. -/
theorem yMid_mem_Icc {y_min y_max : ℝ} (hymm : y_min ≤ y_max) :
    yMid y_min y_max ∈ Icc y_min y_max := by rw [yMid_def]; exact ⟨by linarith, by linarith⟩

/-- When `y_min < y_max`, `halfWidth` is strictly positive. -/
theorem halfWidth_pos {y_min y_max : ℝ} (hymm : y_min < y_max) :
    0 < halfWidth y_min y_max := by rw [halfWidth_def]; linarith

/-- An admissible dissipation function is strictly positive at `yMid` when `y_min < y_max`. -/
theorem IsAdmissibleDissipation.pos_mid {y_min y_max : ℝ} {r : ℝ → ℝ}
    (hr : IsAdmissibleDissipation y_min y_max r) (hymm : y_min < y_max) :
    0 < r (yMid y_min y_max) :=
  hr.pos_of_mem_Ioo hymm (yMid_mem_Ioo hymm)

/-- Piecewise affine triangular dissipation function `r₀`:
`√b * ((y_max - y_min) / 2 - |y₁ - (y_min + y_max) / 2|)` on `[y_min, y_max]`, and `0` outside. -/
noncomputable def rZero (y_min y_max b y₁ : ℝ) : ℝ :=
  if y₁ ∈ Icc y_min y_max then
    √b * ((y_max - y_min) / 2 - |y₁ - (y_min + y_max) / 2|)
  else 0

theorem rZero_def (y_min y_max b y₁ : ℝ) :
    rZero y_min y_max b y₁ =
      if y₁ ∈ Icc y_min y_max then
        √b * ((y_max - y_min) / 2 - |y₁ - (y_min + y_max) / 2|)
      else 0 := by rfl

theorem rZero_of_mem_Icc {y_min y_max b y₁ : ℝ} (hy : y₁ ∈ Icc y_min y_max) :
    rZero y_min y_max b y₁ = √b * (halfWidth y_min y_max - |y₁ - yMid y_min y_max|) := by
  simp [rZero_def, hy, halfWidth_def, yMid_def]

@[simp, grind =]
theorem rZero_of_notMem_Icc {y_min y_max b y₁ : ℝ} (hy : y₁ ∉ Icc y_min y_max) :
    rZero y_min y_max b y₁ = 0 := by simp [rZero_def, hy]

/-- Left linear branch of `rZero` on `[y_min, yMid]`. -/
theorem rZero_eq_left {y_min y_max b y₁ : ℝ} (hy : y₁ ∈ Icc y_min (yMid y_min y_max)) :
    rZero y_min y_max b y₁ = √b * (y₁ - y_min) := by
  have hy_icc : y₁ ∈ Icc y_min y_max := ⟨hy.1, by linarith [hy.1, hy.2, yMid_def y_min y_max]⟩
  rw [rZero_of_mem_Icc hy_icc, abs_of_nonpos (sub_nonpos.mpr hy.2), halfWidth_def, yMid_def]; ring

/-- Right linear branch of `rZero` on `[yMid, y_max]`. -/
theorem rZero_eq_right {y_min y_max b y₁ : ℝ} (hy : y₁ ∈ Icc (yMid y_min y_max) y_max) :
    rZero y_min y_max b y₁ = √b * (y_max - y₁) := by
  have hy_icc : y₁ ∈ Icc y_min y_max := ⟨by linarith [hy.1, hy.2, yMid_def y_min y_max], hy.2⟩
  rw [rZero_of_mem_Icc hy_icc, abs_of_nonneg (sub_nonneg.mpr hy.1), halfWidth_def, yMid_def]; ring

@[simp, grind =]
theorem rZero_left {y_min y_max b : ℝ} (hymm : y_min ≤ y_max) :
    rZero y_min y_max b y_min = 0 := by
  rw [rZero_eq_left ⟨le_rfl, by rw [yMid_def]; linarith⟩, sub_self, mul_zero]

@[simp, grind =]
theorem rZero_right {y_min y_max b : ℝ} (hymm : y_min ≤ y_max) :
    rZero y_min y_max b y_max = 0 := by
  rw [rZero_eq_right ⟨by rw [yMid_def]; linarith, le_rfl⟩, sub_self, mul_zero]

@[simp, grind =]
theorem rZero_mid {y_min y_max b : ℝ} (hymm : y_min ≤ y_max) :
    rZero y_min y_max b (yMid y_min y_max) = √b * halfWidth y_min y_max := by
  rw [rZero_of_mem_Icc (yMid_mem_Icc hymm), sub_self, abs_zero, sub_zero]

/-- Global nonnegativity of `rZero`. -/
theorem rZero_nonneg (y_min y_max b y₁ : ℝ) : 0 ≤ rZero y_min y_max b y₁ := by
  by_cases hy : y₁ ∈ Icc y_min y_max
  · rw [rZero_of_mem_Icc hy]
    refine mul_nonneg (Real.sqrt_nonneg b) ?_
    rw [sub_nonneg, abs_le, halfWidth_def, yMid_def]
    constructor <;> linarith [hy.1, hy.2]
  · simp [hy]

/-- Representation of `rZero` as the positive part of the triangular hat function. -/
theorem rZero_eq_max (y_min y_max b y₁ : ℝ) :
    rZero y_min y_max b y₁ = max 0 (√b * (halfWidth y_min y_max - |y₁ - yMid y_min y_max|)) := by
  by_cases hy : y₁ ∈ Icc y_min y_max
  · rw [rZero_of_mem_Icc hy, max_eq_right]
    refine mul_nonneg (Real.sqrt_nonneg b) ?_
    rw [sub_nonneg, abs_le, halfWidth_def, yMid_def]
    constructor <;> linarith [hy.1, hy.2]
  · rw [rZero_of_notMem_Icc hy, max_eq_left]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg b) ?_
    rw [sub_nonpos, le_abs, halfWidth_def, yMid_def]
    rcases not_and_or.mp hy with hlt | hgt
    · right; linarith [not_le.mp hlt]
    · left; linarith [not_le.mp hgt]

/-- Continuity of `rZero y_min y_max b` on `ℝ`. -/
@[fun_prop]
theorem continuous_rZero (y_min y_max b : ℝ) : Continuous (rZero y_min y_max b) := by
  have heq : rZero y_min y_max b =
      fun y₁ ↦ max 0 (√b * (halfWidth y_min y_max - |y₁ - yMid y_min y_max|)) :=
    funext (rZero_eq_max y_min y_max b)
  rw [heq]
  exact continuous_const.max (continuous_const.mul
    (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const))))

/-- Concavity of `rZero y_min y_max b` on `[y_min, y_max]`. -/
theorem concaveOn_rZero (y_min y_max b : ℝ) :
    ConcaveOn ℝ (Icc y_min y_max) (rZero y_min y_max b) := by
  refine ⟨convex_Icc y_min y_max, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hcomb : u • x + v • y ∈ Icc y_min y_max := (convex_Icc y_min y_max) hx hy hu hv huv
  rw [rZero_of_mem_Icc hx, rZero_of_mem_Icc hy, rZero_of_mem_Icc hcomb]
  simp only [smul_eq_mul]
  have habs : |u * x + v * y - yMid y_min y_max| ≤
      u * |x - yMid y_min y_max| + v * |y - yMid y_min y_max| := by
    have hsplit : u * x + v * y - yMid y_min y_max =
        u * (x - yMid y_min y_max) + v * (y - yMid y_min y_max) := by
      calc u * x + v * y - yMid y_min y_max
          = u * x + v * y - (u + v) * yMid y_min y_max := by rw [huv, one_mul]
        _ = u * (x - yMid y_min y_max) + v * (y - yMid y_min y_max) := by ring
    rw [hsplit]
    calc |u * (x - yMid y_min y_max) + v * (y - yMid y_min y_max)|
        ≤ |u * (x - yMid y_min y_max)| + |v * (y - yMid y_min y_max)| := abs_add_le _ _
      _ = u * |x - yMid y_min y_max| + v * |y - yMid y_min y_max| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
  have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_left habs (halfWidth y_min y_max))
    (Real.sqrt_nonneg b)
  have hrhs : u * (√b * (halfWidth y_min y_max - |x - yMid y_min y_max|)) +
      v * (√b * (halfWidth y_min y_max - |y - yMid y_min y_max|)) =
      √b * (halfWidth y_min y_max - (u * |x - yMid y_min y_max| + v * |y - yMid y_min y_max|)) := by
    calc u * (√b * (halfWidth y_min y_max - |x - yMid y_min y_max|)) +
          v * (√b * (halfWidth y_min y_max - |y - yMid y_min y_max|))
        = √b * ((u + v) * halfWidth y_min y_max -
            (u * |x - yMid y_min y_max| + v * |y - yMid y_min y_max|)) := by ring
      _ = √b * (halfWidth y_min y_max -
            (u * |x - yMid y_min y_max| + v * |y - yMid y_min y_max|)) := by
          rw [huv, one_mul]
  exact hrhs ▸ h1

/-- For `y_min < y_max` and `0 < b`, `tsupport (rZero y_min y_max b) = [y_min, y_max]`. -/
theorem tsupport_rZero {y_min y_max b : ℝ} (hymm : y_min < y_max) (hb : 0 < b) :
    tsupport (rZero y_min y_max b) = Icc y_min y_max := by
  have hsupp : Function.support (rZero y_min y_max b) = Ioo y_min y_max := by
    ext y₁
    rw [Function.mem_support]
    constructor
    · intro hne; by_contra hnot
      have hy0 : rZero y_min y_max b y₁ = 0 := by
        by_cases hy_icc : y₁ ∈ Icc y_min y_max
        · rcases eq_or_lt_of_le hy_icc.1 with rfl | hlt
          · exact rZero_left hymm.le
          · have h2 : y₁ = y_max := le_antisymm hy_icc.2 (not_lt.mp fun h ↦ hnot ⟨hlt, h⟩)
            rw [h2]; exact rZero_right hymm.le
        · exact rZero_of_notMem_Icc hy_icc
      exact hne hy0
    · intro hy
      rw [rZero_of_mem_Icc (Ioo_subset_Icc_self hy)]
      have hdiff : 0 < halfWidth y_min y_max - |y₁ - yMid y_min y_max| := by
        rw [sub_pos, abs_lt, halfWidth_def, yMid_def]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact (mul_pos (Real.sqrt_pos.mpr hb) hdiff).ne'
  rw [tsupport, hsupp, closure_Ioo hymm.ne]

/-- For `y_min < y_max` and `0 < b`, `rZero y_min y_max b` is an admissible dissipation function. -/
theorem isAdmissibleDissipation_rZero {y_min y_max b : ℝ} (hymm : y_min < y_max) (hb : 0 < b) :
    IsAdmissibleDissipation y_min y_max (rZero y_min y_max b) :=
  ⟨continuous_rZero y_min y_max b, rZero_nonneg y_min y_max b,
    tsupport_rZero hymm hb, concaveOn_rZero y_min y_max b⟩

/-- Small-hardening condition relative to the yield function `r` at the midpoint:
`√b * (y_max - y_min) / 2 ≤ r ((y_min + y_max) / 2)`. -/
def ConditionSmallb (y_min y_max b : ℝ) (r : ℝ → ℝ) : Prop :=
  √b * ((y_max - y_min) / 2) ≤ r ((y_min + y_max) / 2)

theorem conditionSmallb_def (y_min y_max b : ℝ) (r : ℝ → ℝ) :
    ConditionSmallb y_min y_max b r = (√b * ((y_max - y_min) / 2) ≤ r ((y_min + y_max) / 2)) := by
  rfl

@[simp, grind =]
theorem conditionSmallb_iff {y_min y_max b : ℝ} {r : ℝ → ℝ} :
    ConditionSmallb y_min y_max b r ↔ √b * ((y_max - y_min) / 2) ≤ r ((y_min + y_max) / 2) :=
  Iff.rfl

/-- Under `ConditionSmallb`, admissibility and concavity of `r` imply `rZero ≤ r` everywhere. -/
theorem rZero_le_of_conditionSmallb {y_min y_max b : ℝ} {r : ℝ → ℝ}
    (hymm : y_min < y_max) (hb_pos : 0 < b) (hr : IsAdmissibleDissipation y_min y_max r)
    (hb : ConditionSmallb y_min y_max b r) :
    ∀ y₁, rZero y_min y_max b y₁ ≤ r y₁ := by
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb_pos
  have hw : 0 < halfWidth y_min y_max := halfWidth_pos hymm
  have hmid_eq := yMid_sub_left y_min y_max
  have hmid_eq2 := right_sub_yMid y_min y_max
  have hb' : √b * halfWidth y_min y_max ≤ r (yMid y_min y_max) := by
    simpa only [ConditionSmallb, halfWidth_def, yMid_def] using hb
  intro y₁
  by_cases hy : y₁ ∈ Icc y_min y_max
  · rcases le_total y₁ (yMid y_min y_max) with hleft | hright
    · rw [rZero_eq_left ⟨hy.1, hleft⟩]
      set t : ℝ := (y₁ - y_min) / halfWidth y_min y_max
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) hw.le
      have ht1 : t ≤ 1 := (div_le_one hw).mpr (by linarith [hleft, hmid_eq])
      have hcomb : (1 - t) * y_min + t * yMid y_min y_max = y₁ := by
        dsimp [t]; rw [← hmid_eq]
        field_simp [hw.ne', (show yMid y_min y_max - y_min ≠ 0 by linarith)]; ring
      have hconc := hr.concaveOn.2 (left_mem_Icc.mpr hymm.le) (yMid_mem_Icc hymm.le)
        (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
      simp only [smul_eq_mul, hcomb, hr.eq_zero_left, mul_zero, zero_add] at hconc
      have h1 : √b * (y₁ - y_min) = (√b * halfWidth y_min y_max) * t := by
        dsimp [t]; field_simp [hw.ne']
      rw [h1]
      exact (mul_le_mul_of_nonneg_right hb' ht0).trans (by rw [mul_comm]; exact hconc)
    · rw [rZero_eq_right ⟨hright, hy.2⟩]
      set t : ℝ := (y_max - y₁) / halfWidth y_min y_max
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.2) hw.le
      have ht1 : t ≤ 1 := (div_le_one hw).mpr (by linarith [hright, hmid_eq2])
      have hcomb : t * yMid y_min y_max + (1 - t) * y_max = y₁ := by
        dsimp [t]; rw [← hmid_eq2]
        field_simp [hw.ne', (show y_max - yMid y_min y_max ≠ 0 by linarith)]; ring
      have hconc := hr.concaveOn.2 (yMid_mem_Icc hymm.le) (right_mem_Icc.mpr hymm.le)
        ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
      simp only [smul_eq_mul, hcomb, hr.eq_zero_right, mul_zero, add_zero] at hconc
      have h1 : √b * (y_max - y₁) = (√b * halfWidth y_min y_max) * t := by
        dsimp [t]; field_simp [hw.ne']
      rw [h1]
      exact (mul_le_mul_of_nonneg_right hb' ht0).trans (by rw [mul_comm]; exact hconc)
  · rw [rZero_of_notMem_Icc hy]; exact hr.nonneg y₁

/-- Dimensionless condensed energy `f^{(r)}_{z_n}(y)` on `EuclideanSpace ℝ (Fin 2)`:
`(1 / 2) * (y₁^2 + (y₂ - z_n)^2) - [|y₂ - z_n| - r(y₁)]_+^2 / (2 * (b + 1))`. -/
noncomputable def condensedEnergy (b : ℝ) (r : ℝ → ℝ) (z_n : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (y 0 ^ 2 + (y 1 - z_n) ^ 2) -
    (max 0 (|y 1 - z_n| - r (y 0))) ^ 2 / (2 * (b + 1))

theorem condensedEnergy_def (b : ℝ) (r : ℝ → ℝ) (z_n : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    condensedEnergy b r z_n y =
      (1 / 2 : ℝ) * (y 0 ^ 2 + (y 1 - z_n) ^ 2) -
        (max 0 (|y 1 - z_n| - r (y 0))) ^ 2 / (2 * (b + 1)) := by rfl

@[simp, grind =]
theorem condensedEnergy_pair (b : ℝ) (r : ℝ → ℝ) (z_n y₁ y₂ : ℝ) :
    condensedEnergy b r z_n (pair y₁ y₂) =
      (1 / 2 : ℝ) * (y₁ ^ 2 + (y₂ - z_n) ^ 2) -
        (max 0 (|y₂ - z_n| - r y₁)) ^ 2 / (2 * (b + 1)) := by rfl

/-- Translation identity in `y₂`: `f^{(r)}_{z_n}(y) = f^{(r)}_0(y - (0, z_n))`. -/
theorem condensedEnergy_shift (b : ℝ) (r : ℝ → ℝ) (z_n : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    condensedEnergy b r z_n y = condensedEnergy b r 0 (y - pair 0 z_n) := by
  simp only [condensedEnergy_def, PiLp.sub_apply, pair_apply_zero, pair_apply_one, sub_zero]

/-- Translation identity in `y₂` in coordinate pair form. -/
theorem condensedEnergy_shift_pair (b : ℝ) (r : ℝ → ℝ) (z_n y₁ y₂ : ℝ) :
    condensedEnergy b r z_n (pair y₁ y₂) = condensedEnergy b r 0 (pair y₁ (y₂ - z_n)) := by simp

/-- Continuity of `condensedEnergy b r z_n` when `r` is continuous. -/
@[fun_prop]
theorem continuous_condensedEnergy {b : ℝ} {r : ℝ → ℝ} (hr : Continuous r) (z_n : ℝ) :
    Continuous (condensedEnergy b r z_n) := by
  have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) := continuous_apply_fin2 0
  have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) := continuous_apply_fin2 1
  have hquad : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * (y 0 ^ 2 + (y 1 - z_n) ^ 2)) :=
    continuous_const.mul ((h0.pow 2).add ((h1.sub continuous_const).pow 2))
  have hpen : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (max 0 (|y 1 - z_n| - r (y 0))) ^ 2 / (2 * (b + 1))) :=
    ((continuous_const.max ((continuous_abs.comp (h1.sub continuous_const)).sub
      (hr.comp h0))).pow 2).div_const _
  exact hquad.sub hpen

/-- Connection from the exact 1D Frobenius infimum (`ε_{p,n} = 0` or `β = 0`, `p_n = 0`)
to `2 * μ * condensedEnergy`: under `y₁ = √(K / (2μ)) u'`, `y₂ = v' / √2`, `z_n = √2 ε_{p,n}`,
`r(y₁) = ρ(u') / (2μ)`, `b = β / (2μ)`, the exact infimum equals
`2 * μ * condensedEnergy b r z_n (pair y₁ y₂)`. -/
theorem exactInfimum_freeEnergy1D_frob_eq_condensedEnergy
    {K μ β : ℝ} (hK : 0 < K) (hμ : 0 < μ) (hβ : 2 * μ + β ≠ 0)
    (ρ : ℝ → ℝ) (u' v' ε_pn : ℝ) :
    (K / 2) * u' ^ 2 + 2 * μ * (v' / 2 - ε_pn) ^ 2 -
        (max 0 (2 * √2 * μ * |v' / 2 - ε_pn| - ρ u')) ^ 2 / (2 * (2 * μ + β)) =
      2 * μ * condensedEnergy (β / (2 * μ))
        (fun y₁ ↦ ρ (√(2 * μ / K) * y₁) / (2 * μ)) (√2 * ε_pn)
        (pair (√(K / (2 * μ)) * u') (v' / √2)) := by
  have hsqrt2_ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrt2_sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_inv := sqrt_div_mul_sqrt_div_cancel hK hμ u'
  have hsq1 : (√(K / (2 * μ)) * u') ^ 2 = (K / (2 * μ)) * u' ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hdiff2 : v' / √2 - √2 * ε_pn = √2 * (v' / 2 - ε_pn) := by
    field_simp [hsqrt2_ne]; rw [hsqrt2_sq]; ring
  have habs2 : |v' / √2 - √2 * ε_pn| = √2 * |v' / 2 - ε_pn| := by
    rw [hdiff2, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have hmax : 2 * μ * max 0 (√2 * |v' / 2 - ε_pn| - ρ u' / (2 * μ)) =
      max 0 (2 * √2 * μ * |v' / 2 - ε_pn| - ρ u') := by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, mul_sub,
      mul_div_cancel₀ _ (by positivity)]
    ring_nf
  have hsq2 : (v' / √2 - √2 * ε_pn) ^ 2 = 2 * (v' / 2 - ε_pn) ^ 2 := by
    rw [hdiff2, mul_pow, hsqrt2_sq]
  rw [condensedEnergy_pair, hsqrt_inv, hsq1, habs2, hsq2]
  have hterm3 : 2 * μ * ((max 0 (√2 * |v' / 2 - ε_pn| - ρ u' / (2 * μ))) ^ 2 /
      (2 * (β / (2 * μ) + 1))) =
      (max 0 (2 * √2 * μ * |v' / 2 - ε_pn| - ρ u')) ^ 2 / (2 * (2 * μ + β)) := by
    rw [← hmax, mul_pow]
    have hb1 : β / (2 * μ) + 1 = (2 * μ + β) / (2 * μ) := by field_simp [hμ.ne']; ring
    rw [hb1]; field_simp [hμ.ne', hβ]
  rw [mul_sub, hterm3]; field_simp [hμ.ne']

/-- Global convex lower bound `g(y) = (1 / 2) * y₁^2 + (1 / 2) * (b / (b + 1)) * y₂^2` of
`condensedEnergy b r 0`. -/
noncomputable def convexLowerBoundG (b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * y 0 ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * y 1 ^ 2

theorem convexLowerBoundG_def (b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    convexLowerBoundG b y = (1 / 2 : ℝ) * y 0 ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * y 1 ^ 2 := by rfl

@[simp, grind =]
theorem convexLowerBoundG_pair (b y₁ y₂ : ℝ) :
    convexLowerBoundG b (pair y₁ y₂) =
      (1 / 2 : ℝ) * y₁ ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * y₂ ^ 2 := by rfl

/-- Continuity of `convexLowerBoundG b`. -/
@[fun_prop]
theorem continuous_convexLowerBoundG (b : ℝ) : Continuous (convexLowerBoundG b) := by
  have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) := continuous_apply_fin2 0
  have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) := continuous_apply_fin2 1
  exact (continuous_const.mul (h0.pow 2)).add (continuous_const.mul (h1.pow 2))

/-- For `0 ≤ b`, `convexLowerBoundG b` is globally convex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_convexLowerBoundG {b : ℝ} (hb : 0 ≤ b) :
    ConvexOn ℝ Set.univ (convexLowerBoundG b) := by
  have hcoef1 : (0 : ℝ) ≤ 1 / 2 := by positivity
  have hcoef2 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (b / (b + 1)) := by positivity
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [convexLowerBoundG_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have hsq0 : (u * x 0 + v * y 0) ^ 2 ≤ u * x 0 ^ 2 + v * y 0 ^ 2 := by
    simpa using convex_combo_shifted_sq (y₀ := 0) hu hv huv
  have hsq1 : (u * x 1 + v * y 1) ^ 2 ≤ u * x 1 ^ 2 + v * y 1 ^ 2 := by
    simpa using convex_combo_shifted_sq (y₀ := 0) hu hv huv
  nlinarith [mul_le_mul_of_nonneg_left hsq0 hcoef1, mul_le_mul_of_nonneg_left hsq1 hcoef2]

/-- Outer strip `Ỹ = {y ∈ ℝ² | y₁ ≤ y_min ∨ y_max ≤ y₁}` where `r` vanishes. -/
def tildeY (y_min y_max : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ≤ y_min ∨ y_max ≤ y 0}

theorem tildeY_def (y_min y_max : ℝ) :
    tildeY y_min y_max = {y : EuclideanSpace ℝ (Fin 2) | y 0 ≤ y_min ∨ y_max ≤ y 0} := by rfl

@[simp, grind =]
theorem mem_tildeY_iff {y_min y_max : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ tildeY y_min y_max ↔ y 0 ≤ y_min ∨ y_max ≤ y 0 := Iff.rfl

/-- Elastic core `Y₀ = {y ∈ ℝ² | y₁ ∈ (y_min, y_max) ∧ |y₂| < r(y₁)}`. -/
def regionY0 (y_min y_max : ℝ) (r : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Ioo y_min y_max ∧ |y 1| < r (y 0)}

theorem regionY0_def (y_min y_max : ℝ) (r : ℝ → ℝ) :
    regionY0 y_min y_max r =
      {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Ioo y_min y_max ∧ |y 1| < r (y 0)} := by rfl

@[simp, grind =]
theorem mem_regionY0_iff {y_min y_max : ℝ} {r : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ regionY0 y_min y_max r ↔ y 0 ∈ Ioo y_min y_max ∧ |y 1| < r (y 0) := Iff.rfl

/-- Upper plastic region `Y₊ = {y ∈ ℝ² | y₁ ∈ (y_min, y_max) ∧ r(y₁) ≤ y₂}`. -/
def regionYPos (y_min y_max : ℝ) (r : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Ioo y_min y_max ∧ r (y 0) ≤ y 1}

theorem regionYPos_def (y_min y_max : ℝ) (r : ℝ → ℝ) :
    regionYPos y_min y_max r =
      {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Ioo y_min y_max ∧ r (y 0) ≤ y 1} := by rfl

@[simp, grind =]
theorem mem_regionYPos_iff {y_min y_max : ℝ} {r : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ regionYPos y_min y_max r ↔ y 0 ∈ Ioo y_min y_max ∧ r (y 0) ≤ y 1 := Iff.rfl

/-- Lower plastic region `Y₋ = {y ∈ ℝ² | y₁ ∈ (y_min, y_max) ∧ r(y₁) ≤ -y₂}`. -/
def regionYNeg (y_min y_max : ℝ) (r : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Ioo y_min y_max ∧ r (y 0) ≤ -y 1}

theorem regionYNeg_def (y_min y_max : ℝ) (r : ℝ → ℝ) :
    regionYNeg y_min y_max r =
      {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Ioo y_min y_max ∧ r (y 0) ≤ -y 1} := by rfl

@[simp, grind =]
theorem mem_regionYNeg_iff {y_min y_max : ℝ} {r : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ regionYNeg y_min y_max r ↔ y 0 ∈ Ioo y_min y_max ∧ r (y 0) ≤ -y 1 := Iff.rfl

/-- The four phase-plane regions `Ỹ`, `Y₀`, `Y₊`, `Y₋` cover `EuclideanSpace ℝ (Fin 2)`. -/
theorem regions_union_eq_univ (y_min y_max : ℝ) (r : ℝ → ℝ) :
    tildeY y_min y_max ∪ regionY0 y_min y_max r ∪
      regionYPos y_min y_max r ∪ regionYNeg y_min y_max r = Set.univ := by
  ext y
  simp only [mem_union, mem_tildeY_iff, mem_regionY0_iff, mem_regionYPos_iff,
    mem_regionYNeg_iff, mem_univ, iff_true]
  rcases le_or_gt (y 0) y_min with hle | hlt
  · exact Or.inl (Or.inl (Or.inl (Or.inl hle)))
  · rcases le_or_gt y_max (y 0) with hge | hlt2
    · exact Or.inl (Or.inl (Or.inl (Or.inr hge)))
    · rcases lt_or_ge |y 1| (r (y 0)) with habs | habs
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hlt, hlt2⟩, habs⟩))
      · rcases le_total 0 (y 1) with hy1 | hy1
        · exact Or.inl (Or.inr ⟨⟨hlt, hlt2⟩, by rwa [abs_of_nonneg hy1] at habs⟩)
        · exact Or.inr ⟨⟨hlt, hlt2⟩, by rwa [abs_of_nonpos hy1] at habs⟩

/-- Under `IsAdmissibleDissipation` with `y_min < y_max`, the four phase-plane regions are
pairwise disjoint. -/
theorem regions_pairwiseDisjoint {y_min y_max : ℝ} {r : ℝ → ℝ}
    (hymm : y_min < y_max) (hr : IsAdmissibleDissipation y_min y_max r) :
    Set.Pairwise
      ({tildeY y_min y_max, regionY0 y_min y_max r,
        regionYPos y_min y_max r, regionYNeg y_min y_max r} :
          Set (Set (EuclideanSpace ℝ (Fin 2))))
      Disjoint := by
  have hpos : ∀ y₁ ∈ Ioo y_min y_max, 0 < r y₁ := fun y₁ hy ↦ hr.pos_of_mem_Ioo hymm hy
  intro A hA B hB hAB
  rw [Set.disjoint_left]
  intro y hyA hyB
  rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl
  all_goals first
    | exact hAB rfl
    | (simp only [mem_tildeY_iff, mem_regionY0_iff, mem_regionYPos_iff,
        mem_regionYNeg_iff] at hyA hyB
       rcases hyA with h1 | h1 <;> linarith [hyB.1.1, hyB.1.2])
    | (simp only [mem_tildeY_iff, mem_regionY0_iff, mem_regionYPos_iff,
        mem_regionYNeg_iff] at hyA hyB
       rcases hyB with h1 | h1 <;> linarith [hyA.1.1, hyA.1.2])
    | (simp only [mem_regionY0_iff, mem_regionYPos_iff, mem_regionYNeg_iff] at hyA hyB
       linarith [abs_lt.mp hyA.2, hyB.2])
    | (simp only [mem_regionY0_iff, mem_regionYPos_iff, mem_regionYNeg_iff] at hyA hyB
       linarith [abs_lt.mp hyB.2, hyA.2])
    | (simp only [mem_regionYPos_iff, mem_regionYNeg_iff] at hyA hyB
       linarith [hpos (y 0) hyA.1, hyA.2, hyB.2])

/-- Explicit formula for `condensedEnergy b r 0` on the elastic core `Y₀`. -/
theorem condensedEnergy_eq_of_mem_regionY0 (b : ℝ) {y_min y_max : ℝ} {r : ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ regionY0 y_min y_max r) :
    condensedEnergy b r 0 y = (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) := by
  rw [mem_regionY0_iff] at hy
  simp [condensedEnergy_def, hy.2.le]

/-- Explicit formula for `condensedEnergy b r 0` on `Y₊`. -/
theorem condensedEnergy_eq_of_mem_regionYPos (b : ℝ) {y_min y_max : ℝ} {r : ℝ → ℝ}
    (hr_nn : ∀ y₁, 0 ≤ r y₁) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ regionYPos y_min y_max r) :
    condensedEnergy b r 0 y =
      (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) - (y 1 - r (y 0)) ^ 2 / (2 * (b + 1)) := by
  rw [mem_regionYPos_iff] at hy
  have hy1 : 0 ≤ y 1 := (hr_nn (y 0)).trans hy.2
  have hmax : max 0 (|y 1| - r (y 0)) = y 1 - r (y 0) := by
    rw [abs_of_nonneg hy1]; exact max_eq_right (sub_nonneg.mpr hy.2)
  simp only [condensedEnergy_def, sub_zero, hmax]

/-- Explicit formula for `condensedEnergy b r 0` on `Y₋`. -/
theorem condensedEnergy_eq_of_mem_regionYNeg (b : ℝ) {y_min y_max : ℝ} {r : ℝ → ℝ}
    (hr_nn : ∀ y₁, 0 ≤ r y₁) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ regionYNeg y_min y_max r) :
    condensedEnergy b r 0 y =
      (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) - (-y 1 - r (y 0)) ^ 2 / (2 * (b + 1)) := by
  rw [mem_regionYNeg_iff] at hy
  have hy1 : y 1 ≤ 0 := by linarith [hr_nn (y 0), hy.2]
  have hmax : max 0 (|y 1| - r (y 0)) = -y 1 - r (y 0) := by
    rw [abs_of_nonpos hy1]; exact max_eq_right (sub_nonneg.mpr hy.2)
  simp only [condensedEnergy_def, sub_zero, hmax]

/-- Pointwise monotonicity of `condensedEnergy` in the yield radius `r` at fixed `y₁ = y 0`:
if `r (y 0) ≤ rbar (y 0)` and `-1 < b`, then `f^{(r)}_{z_n}(y) ≤ f^{(rbar)}_{z_n}(y)`. -/
theorem condensedEnergy_mono_at {b : ℝ} (hb : -1 < b) {r rbar : ℝ → ℝ} (z_n : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hr : r (y 0) ≤ rbar (y 0)) :
    condensedEnergy b r z_n y ≤ condensedEnergy b rbar z_n y := by
  have hb1 : 0 < 2 * (b + 1) := by linarith
  have hle : max 0 (|y 1 - z_n| - rbar (y 0)) ≤ max 0 (|y 1 - z_n| - r (y 0)) :=
    max_le_max le_rfl (sub_le_sub_left hr _)
  have hsq : (max 0 (|y 1 - z_n| - rbar (y 0))) ^ 2 ≤ (max 0 (|y 1 - z_n| - r (y 0))) ^ 2 :=
    pow_le_pow_left₀ (le_max_left _ _) hle 2
  have hdiv : (max 0 (|y 1 - z_n| - rbar (y 0))) ^ 2 / (2 * (b + 1)) ≤
      (max 0 (|y 1 - z_n| - r (y 0))) ^ 2 / (2 * (b + 1)) :=
    div_le_div_of_nonneg_right hsq hb1.le
  simp only [condensedEnergy_def]
  linarith

/-- Global monotonicity of `condensedEnergy` in the dissipation function:
`r ≤ rbar` implies `f^{(r)}_{z_n} ≤ f^{(rbar)}_{z_n}` when `-1 < b`. -/
theorem condensedEnergy_mono {b : ℝ} (hb : -1 < b) {r rbar : ℝ → ℝ} (z_n : ℝ)
    (hr : ∀ y₁, r y₁ ≤ rbar y₁) (y : EuclideanSpace ℝ (Fin 2)) :
    condensedEnergy b r z_n y ≤ condensedEnergy b rbar z_n y :=
  condensedEnergy_mono_at hb z_n (hr (y 0))

/-- For `-1 < b` and `0 ≤ r (y 0)`, `convexLowerBoundG b y ≤ condensedEnergy b r 0 y`. -/
theorem convexLowerBoundG_le_condensedEnergy {b : ℝ} (hb : -1 < b) {r : ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hr : 0 ≤ r (y 0)) :
    convexLowerBoundG b y ≤ condensedEnergy b r 0 y := by
  have hb1 : b + 1 ≠ 0 := by linarith
  have hzero := condensedEnergy_mono_at hb (r := fun _ ↦ 0) (rbar := r) 0 (y := y) hr
  have heq : condensedEnergy b (fun _ ↦ 0) 0 y = convexLowerBoundG b y := by
    simp only [condensedEnergy_def, convexLowerBoundG_def, sub_zero]
    rw [max_eq_right (abs_nonneg (y 1)), sq_abs]
    field_simp [hb1]; ring
  linarith

/-- Under `IsAdmissibleDissipation`, `condensedEnergy b r 0` coincides with `convexLowerBoundG b`
on the outer strip `tildeY y_min y_max`. -/
theorem condensedEnergy_eqOn_tildeY {b : ℝ} (hb : b + 1 ≠ 0) {y_min y_max : ℝ} {r : ℝ → ℝ}
    (hr : IsAdmissibleDissipation y_min y_max r) :
    Set.EqOn (condensedEnergy b r 0) (convexLowerBoundG b) (tildeY y_min y_max) := by
  intro y hy
  have hry0 : r (y 0) = 0 := by
    rcases mem_tildeY_iff.mp hy with hle | hge
    · rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]; exact hr.eq_zero_left
      · exact hr.eq_zero_of_notMem_Icc fun hmem ↦ not_lt_of_ge hmem.1 hlt
    · rcases eq_or_lt_of_le hge with heq | hlt
      · rw [← heq]; exact hr.eq_zero_right
      · exact hr.eq_zero_of_notMem_Icc fun hmem ↦ not_lt_of_ge hmem.2 hlt
  simp only [condensedEnergy_def, convexLowerBoundG_def, hry0, sub_zero]
  rw [max_eq_right (abs_nonneg (y 1)), sq_abs]
  field_simp [hb]; ring

/-- Superlinear growth of `condensedEnergy b r 0` as `‖y‖ → ∞` for `0 < b` and `0 ≤ r`. -/
theorem tendsto_condensedEnergy_div_norm_atTop {b : ℝ} (hb : 0 < b) {r : ℝ → ℝ}
    (hr : ∀ y₁, 0 ≤ r y₁) :
    Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ condensedEnergy b r 0 y / ‖y‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) atTop := by
  set c : ℝ := (1 / 2 : ℝ) * (b / (b + 1))
  have hc : 0 < c := by positivity
  have hcb : c ≤ 1 / 2 := by
    dsimp [c]
    have hlt : b / (b + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have htend : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ c * ‖y‖)
      (cocompact (EuclideanSpace ℝ (Fin 2))) atTop :=
    tendsto_norm_cocompact_atTop.const_mul_atTop hc
  refine tendsto_atTop_mono' _ ?_ htend
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (1 : ℝ)] with y hy
  have hnorm_pos : 0 < ‖y‖ := lt_of_lt_of_le zero_lt_one hy
  have hg_lb : c * ‖y‖ ^ 2 ≤ convexLowerBoundG b y := by
    rw [norm_sq_fin2, convexLowerBoundG_def, mul_add]
    have h0 : c * y 0 ^ 2 ≤ (1 / 2 : ℝ) * y 0 ^ 2 :=
      mul_le_mul_of_nonneg_right hcb (sq_nonneg _)
    have h1 : c * y 1 ^ 2 = (1 / 2 : ℝ) * (b / (b + 1)) * y 1 ^ 2 := by rfl
    linarith
  have hf_lb : c * ‖y‖ ^ 2 ≤ condensedEnergy b r 0 y :=
    hg_lb.trans (convexLowerBoundG_le_condensedEnergy (by linarith) (hr (y 0)))
  rw [le_div_iff₀ hnorm_pos]
  calc (c * ‖y‖) * ‖y‖ = c * ‖y‖ ^ 2 := by ring
    _ ≤ condensedEnergy b r 0 y := hf_lb

end OneDimAnsatz

/-! ### 4. Section 7.1 Drucker--Prager Benchmark -/

section DruckerPragerBenchmark

/-- Lower bound `y_min = -0.058` of the Drucker--Prager yield support. -/
def yMinDP : ℝ := -0.058

/-- Upper bound `y_max = 0.00107` of the Drucker--Prager yield support. -/
def yMaxDP : ℝ := 0.00107

/-- Peak location `y₀ = -0.0385` of the Drucker--Prager yield function. -/
def y0DP : ℝ := -0.0385

/-- Peak value `r_max = 0.016` of the Drucker--Prager yield function. -/
def rMaxDP : ℝ := 0.016

/-- Hardening parameter `b = 0.095` of the Drucker--Prager benchmark. -/
def bDP : ℝ := 0.095

theorem yMinDP_def : yMinDP = -0.058 := by rfl
theorem yMaxDP_def : yMaxDP = 0.00107 := by rfl
theorem y0DP_def : y0DP = -0.0385 := by rfl
theorem rMaxDP_def : rMaxDP = 0.016 := by rfl
theorem bDP_def : bDP = 0.095 := by rfl

/-- Piecewise quadratic capped Drucker--Prager yield function `r_DP : ℝ → ℝ`. -/
noncomputable def rDP (y₁ : ℝ) : ℝ :=
  if y₁ ∈ Icc yMinDP y0DP then
    rMaxDP * (1 - (y₁ - y0DP) ^ 2 / (y0DP - yMinDP) ^ 2)
  else if y₁ ∈ Icc y0DP yMaxDP then
    rMaxDP * (1 - (y₁ - y0DP) ^ 2 / (yMaxDP - y0DP) ^ 2)
  else 0

theorem rDP_def (y₁ : ℝ) :
    rDP y₁ =
      if y₁ ∈ Icc yMinDP y0DP then rMaxDP * (1 - (y₁ - y0DP) ^ 2 / (y0DP - yMinDP) ^ 2)
      else if y₁ ∈ Icc y0DP yMaxDP then rMaxDP * (1 - (y₁ - y0DP) ^ 2 / (yMaxDP - y0DP) ^ 2)
      else 0 := by rfl

@[simp, grind =]
theorem rDP_yMin : rDP yMinDP = 0 := by
  have hy : yMinDP ∈ Icc yMinDP y0DP := ⟨le_rfl, by norm_num [yMinDP, y0DP]⟩
  simp only [rDP_def, hy, ↓reduceIte]
  norm_num [yMinDP, y0DP, rMaxDP]

@[simp, grind =]
theorem rDP_y0 : rDP y0DP = rMaxDP := by
  have hy : y0DP ∈ Icc yMinDP y0DP := ⟨by norm_num [yMinDP, y0DP], le_rfl⟩
  simp only [rDP_def, hy, ↓reduceIte]
  norm_num [y0DP, rMaxDP]

/-- Evaluation of `rDP` on the left quadratic branch `[yMinDP, y0DP]`. -/
theorem rDP_of_mem_left {y₁ : ℝ} (hy : y₁ ∈ Icc yMinDP y0DP) :
    rDP y₁ = rMaxDP * (1 - (y₁ - y0DP) ^ 2 / (y0DP - yMinDP) ^ 2) := by
  simp [rDP_def, hy]

/-- Evaluation of `rDP` on the right quadratic branch `[y0DP, yMaxDP]`. -/
theorem rDP_of_mem_right {y₁ : ℝ} (hy : y₁ ∈ Icc y0DP yMaxDP) :
    rDP y₁ = rMaxDP * (1 - (y₁ - y0DP) ^ 2 / (yMaxDP - y0DP) ^ 2) := by
  rcases eq_or_lt_of_le hy.1 with rfl | hgt
  · rw [rDP_y0]; norm_num [y0DP, rMaxDP]
  · have hnot : y₁ ∉ Icc yMinDP y0DP := fun h ↦ not_lt_of_ge h.2 hgt
    simp [rDP_def, hnot, hy]

@[simp, grind =]
theorem rDP_yMax : rDP yMaxDP = 0 := by
  rw [rDP_of_mem_right ⟨by norm_num [y0DP, yMaxDP], le_rfl⟩]
  norm_num [y0DP, yMaxDP, rMaxDP]

@[simp, grind =]
theorem rDP_of_notMem_Icc {y₁ : ℝ} (hy : y₁ ∉ Icc yMinDP yMaxDP) : rDP y₁ = 0 := by
  have h1 : y₁ ∉ Icc yMinDP y0DP := fun h ↦ hy ⟨h.1, h.2.trans (by norm_num [y0DP, yMaxDP])⟩
  have h2 : y₁ ∉ Icc y0DP yMaxDP :=
    fun h ↦ hy ⟨(by norm_num [yMinDP, y0DP] : yMinDP ≤ y0DP).trans h.1, h.2⟩
  simp [rDP_def, h1, h2]

/-- Global nonnegativity of `rDP`. -/
theorem rDP_nonneg (y₁ : ℝ) : 0 ≤ rDP y₁ := by
  by_cases hy : y₁ ∈ Icc yMinDP yMaxDP
  · rcases le_total y₁ y0DP with hle | hge
    · rw [rDP_of_mem_left ⟨hy.1, hle⟩]
      have hsq : (y₁ - y0DP) ^ 2 ≤ (y0DP - yMinDP) ^ 2 := by
        nlinarith [hy.1, hle, (by norm_num [yMinDP, y0DP] : yMinDP < y0DP)]
      have hle1 := (div_le_one (by norm_num [y0DP, yMinDP] : 0 < (y0DP - yMinDP) ^ 2)).mpr hsq
      have hr0 : 0 ≤ rMaxDP := by norm_num [rMaxDP]
      nlinarith
    · rw [rDP_of_mem_right ⟨hge, hy.2⟩]
      have hsq : (y₁ - y0DP) ^ 2 ≤ (yMaxDP - y0DP) ^ 2 := by
        nlinarith [hge, hy.2, (by norm_num [y0DP, yMaxDP] : y0DP < yMaxDP)]
      have hle1 := (div_le_one (by norm_num [yMaxDP, y0DP] : 0 < (yMaxDP - y0DP) ^ 2)).mpr hsq
      have hr0 : 0 ≤ rMaxDP := by norm_num [rMaxDP]
      nlinarith
  · rw [rDP_of_notMem_Icc hy]

/-- Continuity of `rDP` on `ℝ`. -/
@[fun_prop]
theorem continuous_rDP : Continuous rDP := by
  rw [← continuousOn_univ]
  have hc_left_out : ContinuousOn rDP (Iic yMinDP) := continuousOn_const.congr fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact rDP_yMin
    · exact rDP_of_notMem_Icc fun h ↦ not_lt_of_ge h.1 hlt
  have hc_left : ContinuousOn rDP (Icc yMinDP y0DP) :=
    (Continuous.continuousOn (by fun_prop)).congr fun x hx ↦ rDP_of_mem_left hx
  have hc_right : ContinuousOn rDP (Icc y0DP yMaxDP) :=
    (Continuous.continuousOn (by fun_prop)).congr fun x hx ↦ rDP_of_mem_right hx
  have hc_right_out : ContinuousOn rDP (Ici yMaxDP) := continuousOn_const.congr fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact rDP_yMax
    · exact rDP_of_notMem_Icc fun h ↦ not_lt_of_ge h.2 hlt
  have hc1 := hc_left_out.union_of_isClosed hc_left isClosed_Iic isClosed_Icc
  have hc2 := hc_right.union_of_isClosed hc_right_out isClosed_Icc isClosed_Ici
  have hc_all := hc1.union_of_isClosed hc2
    (isClosed_Iic.union isClosed_Icc) (isClosed_Icc.union isClosed_Ici)
  refine hc_all.mono fun x _ ↦ ?_
  rcases le_or_gt x yMinDP with h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases le_or_gt x y0DP with h2 | h2
    · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
    · rcases le_or_gt x yMaxDP with h3 | h3
      · exact Or.inr (Or.inl ⟨h2.le, h3⟩)
      · exact Or.inr (Or.inr h3.le)

/-- Topological support of `rDP` equals `[yMinDP, yMaxDP]`. -/
theorem tsupport_rDP : tsupport rDP = Icc yMinDP yMaxDP := by
  have hsupp : Function.support rDP = Ioo yMinDP yMaxDP := by
    ext x
    rw [Function.mem_support]
    constructor
    · intro hne; by_contra hnot
      have h0 : rDP x = 0 := by
        by_cases hx : x ∈ Icc yMinDP yMaxDP
        · rcases eq_or_lt_of_le hx.1 with rfl | h1
          · exact rDP_yMin
          · have hx2 : x = yMaxDP := le_antisymm hx.2 (not_lt.mp fun h2 ↦ hnot ⟨h1, h2⟩)
            rw [hx2]; exact rDP_yMax
        · exact rDP_of_notMem_Icc hx
      exact hne h0
    · intro hx; apply ne_of_gt
      rcases le_total x y0DP with hle | hge
      · rw [rDP_of_mem_left ⟨hx.1.le, hle⟩]
        have hsq : (x - y0DP) ^ 2 < (y0DP - yMinDP) ^ 2 := by
          nlinarith [hx.1, hle, (by norm_num [yMinDP, y0DP] : yMinDP < y0DP)]
        have hlt1 := (div_lt_one (by norm_num [y0DP, yMinDP] : 0 < (y0DP - yMinDP) ^ 2)).mpr hsq
        have hr0 : 0 < rMaxDP := by norm_num [rMaxDP]
        nlinarith
      · rw [rDP_of_mem_right ⟨hge, hx.2.le⟩]
        have hsq : (x - y0DP) ^ 2 < (yMaxDP - y0DP) ^ 2 := by
          nlinarith [hge, hx.2, (by norm_num [y0DP, yMaxDP] : y0DP < yMaxDP)]
        have hlt1 := (div_lt_one (by norm_num [yMaxDP, y0DP] : 0 < (yMaxDP - y0DP) ^ 2)).mpr hsq
        have hr0 : 0 < rMaxDP := by norm_num [rMaxDP]
        nlinarith
  rw [tsupport, hsupp, closure_Ioo (by norm_num [yMinDP, yMaxDP])]

private lemma convexOn_shifted_sq_mul {c y₀ d : ℝ} (hc : 0 ≤ c) (s : Set ℝ) (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun x : ℝ ↦ c * (x - y₀) ^ 2 + d) := by
  refine ⟨hs, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsq := convex_combo_shifted_sq (x := x) (y := y) (y₀ := y₀) hu hv huv
  have hcd : u * d + v * d = d := by rw [← add_mul, huv, one_mul]
  have hmul := mul_le_mul_of_nonneg_left hsq hc
  linarith

private lemma hasDerivWithinAt_shifted_sq_at_center (c y₀ d : ℝ) (s : Set ℝ) :
    HasDerivWithinAt (fun x : ℝ ↦ c * (x - y₀) ^ 2 + d) 0 s y₀ := by
  rw [hasDerivWithinAt_iff_tendsto]
  have hle : ∀ x' : ℝ,
      ‖x' - y₀‖⁻¹ * ‖(c * (x' - y₀) ^ 2 + d) - (c * (y₀ - y₀) ^ 2 + d) - (x' - y₀) • (0 : ℝ)‖ ≤
        |c| * |x' - y₀| := by
    intro x'
    have hsim : (c * (x' - y₀) ^ 2 + d) - (c * (y₀ - y₀) ^ 2 + d) - (x' - y₀) • (0 : ℝ) =
        c * (x' - y₀) ^ 2 := by simp only [smul_zero, sub_zero]; ring
    rw [hsim, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow]
    by_cases h0 : |x' - y₀| = 0
    · simp [h0]
    · exact le_of_eq <| by
        calc |x' - y₀|⁻¹ * (|c| * |x' - y₀| ^ 2)
            = |c| * (|x' - y₀|⁻¹ * |x' - y₀|) * |x' - y₀| := by ring
          _ = |c| * |x' - y₀| := by rw [inv_mul_cancel₀ h0, mul_one]
  have hcont : Continuous (fun x' : ℝ ↦ |c| * |x' - y₀|) := by fun_prop
  have hlim : Tendsto (fun x' : ℝ ↦ |c| * |x' - y₀|) (𝓝[s] y₀) (𝓝 (0 : ℝ)) := by
    simpa using (hcont.tendsto y₀).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun x' ↦ by positivity) hle

/-- Concavity of `rDP` on `[yMinDP, yMaxDP]`, proved via `-rDP` using
`Convex.convexOn_Icc_of_convexOn_Icc_split` at `y0DP`. -/
theorem concaveOn_rDP : ConcaveOn ℝ (Icc yMinDP yMaxDP) rDP := by
  rw [← neg_convexOn_iff]
  set c₁ : ℝ := rMaxDP / (y0DP - yMinDP) ^ 2
  set c₂ : ℝ := rMaxDP / (yMaxDP - y0DP) ^ 2
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; norm_num [rMaxDP, y0DP, yMinDP]
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; norm_num [rMaxDP, yMaxDP, y0DP]
  have heq₁ : ∀ x ∈ Icc yMinDP y0DP, (-rDP) x = c₁ * (x - y0DP) ^ 2 - rMaxDP := fun x hx ↦ by
    simp only [Pi.neg_apply, rDP_of_mem_left hx, c₁]; ring
  have heq₂ : ∀ x ∈ Icc y0DP yMaxDP, (-rDP) x = c₂ * (x - y0DP) ^ 2 - rMaxDP := fun x hx ↦ by
    simp only [Pi.neg_apply, rDP_of_mem_right hx, c₂]; ring
  have hl : ConvexOn ℝ (Icc yMinDP y0DP) (-rDP) :=
    (convexOn_shifted_sq_mul hc₁ (Icc yMinDP y0DP) (convex_Icc _ _)).congr
      fun x hx ↦ (heq₁ x hx).symm
  have hr : ConvexOn ℝ (Icc y0DP yMaxDP) (-rDP) :=
    (convexOn_shifted_sq_mul hc₂ (Icc y0DP yMaxDP) (convex_Icc _ _)).congr
      fun x hx ↦ (heq₂ x hx).symm
  have hy0L : y0DP ∈ Icc yMinDP y0DP := right_mem_Icc.mpr (by norm_num [yMinDP, y0DP])
  have hy0R : y0DP ∈ Icc y0DP yMaxDP := left_mem_Icc.mpr (by norm_num [y0DP, yMaxDP])
  have hl' : HasDerivWithinAt (-rDP) 0 (Icc yMinDP y0DP) y0DP :=
    (hasDerivWithinAt_shifted_sq_at_center c₁ y0DP (-rMaxDP) (Icc yMinDP y0DP)).congr
      (fun x hx ↦ heq₁ x hx) (heq₁ y0DP hy0L)
  have hr' : HasDerivWithinAt (-rDP) 0 (Icc y0DP yMaxDP) y0DP :=
    (hasDerivWithinAt_shifted_sq_at_center c₂ y0DP (-rMaxDP) (Icc y0DP yMaxDP)).congr
      (fun x hx ↦ heq₂ x hx) (heq₂ y0DP hy0R)
  exact Convex.convexOn_Icc_of_convexOn_Icc_split
    (by norm_num [yMinDP, y0DP]) (by norm_num [y0DP, yMaxDP]) hl hr hl' hr' le_rfl

/-- The Drucker--Prager yield function `rDP` is admissible on `[yMinDP, yMaxDP]`. -/
theorem isAdmissibleDissipation_rDP : IsAdmissibleDissipation yMinDP yMaxDP rDP :=
  ⟨continuous_rDP, rDP_nonneg, tsupport_rDP, concaveOn_rDP⟩

/-- The Drucker--Prager parameters satisfy `ConditionSmallb`. -/
theorem conditionSmallb_rDP : ConditionSmallb yMinDP yMaxDP bDP rDP := by
  rw [conditionSmallb_iff]
  have hmid_mem : (yMinDP + yMaxDP) / 2 ∈ Icc y0DP yMaxDP := by norm_num [yMinDP, yMaxDP, y0DP]
  rw [rDP_of_mem_right hmid_mem]
  have hw : (0 : ℝ) ≤ (yMaxDP - yMinDP) / 2 := by norm_num [yMinDP, yMaxDP]
  have hb0 : (0 : ℝ) ≤ bDP := by norm_num [bDP]
  have hr0 : 0 ≤ rMaxDP * (1 - ((yMinDP + yMaxDP) / 2 - y0DP) ^ 2 / (yMaxDP - y0DP) ^ 2) := by
    norm_num [yMinDP, yMaxDP, y0DP, rMaxDP]
  refine (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg bDP) hw) hr0).mp ?_
  rw [mul_pow, Real.sq_sqrt hb0]
  norm_num [yMinDP, yMaxDP, y0DP, rMaxDP, bDP]

end DruckerPragerBenchmark

end Papers.arxiv_2212_11783.VariationalPlasticity
