module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Anahory Simoes, Leonardo Colombo,
   "Variational problems on Riemannian manifolds with constrained accelerations",
   arXiv:2202.11600, https://arxiv.org/abs/2202.11600. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11600.PlanarRigidBody

/-!
# Planar Rigid Body Obstacle Avoidance Example (Section 4 Example 2 & Erratum)

Formalizes Example 2 of A. Anahory Simoes and L. Colombo,
*Variational problems on Riemannian manifolds with constrained accelerations* (`arXiv:2202.11600v1`,
`samplepaper.tex` lines 413–432) under standard Lean axioms:

- **Circular obstacle potential**: `obstaclePotential τ r q = τ / (x² + y² - r²)` and its `C^∞`
  smoothness `contMDiffOn_obstaclePotential` on `{q | r² < x² + y²}`.
- **Riemannian gradient (`half_mgradient_obstaclePotential`)**: computes
  `(1 / 2) grad_{g_{m,J}} V = -(τ x / (m (x² + y² - r²)²)) ∂_x - (τ y / (m (x² + y² - r²)²)) ∂_y`,
  restoring the inverse-mass factor `1 / m` from `g_{m,J}⁻¹` omitted in `samplepaper.tex:418-419`.
- **Repaired normal extremal equations (`planarExample2EulerLagrange_eq_zero_iff`)**: coordinate
  equivalence along `c(t) = (x(t) e_x + y(t) e_y, Circle.exp (θ(t)))`.
- **Counterexample (`example2_unscaled_potential_counterexample`)**: explicit witness at
  `q₀ = ((1, 0), Circle.exp 0)` with `m = 2, J = 1, τ = 1, r = 1/2, σ = 0, λ = 0` showing
  `-8/9 ≠ -16/9`.

## Main declarations
* `Papers.«arxiv-2202.11600».obstaclePotential`: artificial circular obstacle potential
  `V(x, y, θ) = τ / (x² + y² - r²)`.
* `Papers.«arxiv-2202.11600».half_mgradient_obstaclePotential`: repaired `(1/2) grad_{g_{m,J}} V`.
* `Papers.«arxiv-2202.11600».planarExample2EulerLagrange`,
  `Papers.«arxiv-2202.11600».planarExample2EulerLagrange_planarCurve`,
  `Papers.«arxiv-2202.11600».planarExample2EulerLagrange_eq_zero_iff`: intrinsic and coordinate
  Euler–Lagrange equations for Example 2.
* `Papers.«arxiv-2202.11600».example2_unscaled_potential_counterexample`: counterexample to the
  unscaled `1 / m`-omitted potential term in `samplepaper.tex:418-419`.

## Source correspondence
* `samplepaper.tex` lines 413–432 (Section 4 Example 2):
  `obstaclePotential`, `half_mgradient_obstaclePotential`,
  `planarExample2EulerLagrange_eq_zero_iff`, `example2_unscaled_potential_counterexample`.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Module Set
  TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2202_11600

private theorem mvfderiv_const_smul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (c : ℝ) (hf : MDiffAt f x) :
    mvfderiv I (fun p ↦ c • f p) x = c • mvfderiv I f x := by
  ext v; change mvfderiv I ((c • ContinuousLinearMap.id ℝ ℝ) ∘ f) x v = _
  rw [(c • ContinuousLinearMap.id ℝ ℝ).mvfderiv_comp_apply hf]; rfl

section Example2

/-- Artificial circular obstacle avoidance potential `V(x, y, θ) = τ / (x² + y² - r²)`
(`samplepaper.tex:415`). -/
def obstaclePotential (τ r : ℝ) (q : PlanarRigidBodyConfig) : ℝ :=
  τ / ((q.1 0) ^ 2 + (q.1 1) ^ 2 - r ^ 2)

/-- Smoothness (`C^∞`) of `obstaclePotential τ r` on `{q | r² < x² + y²}`. -/
theorem contMDiffOn_obstaclePotential (τ r : ℝ) :
    ContMDiffOn planarRigidBodyModel 𝓘(ℝ) ∞ (obstaclePotential τ r)
      {q : PlanarRigidBodyConfig | r ^ 2 < (q.1 0) ^ 2 + (q.1 1) ^ 2} := by
  have hden : ContMDiff planarRigidBodyModel 𝓘(ℝ) ∞
      (fun q : PlanarRigidBodyConfig ↦ (q.1 0) ^ 2 + (q.1 1) ^ 2 - r ^ 2) :=
    ((planarCoordX.contMDiff.pow 2).add (planarCoordY.contMDiff.pow 2)).sub contMDiff_const
  exact (contMDiff_const (c := τ)).contMDiffOn.mul (hden.contMDiffOn.inv₀ fun q hq ↦ by
      change r ^ 2 < (q.1 0) ^ 2 + (q.1 1) ^ 2 at hq; linarith)

/-- Directional derivative of `obstaclePotential τ r` when `(q.1 0)² + (q.1 1)² - r² ≠ 0`. -/
theorem mvfderiv_obstaclePotential (τ r : ℝ) {q : PlanarRigidBodyConfig}
    (hq : (q.1 0) ^ 2 + (q.1 1) ^ 2 - r ^ 2 ≠ 0) (u_x u_y u_θ : ℝ) :
    mvfderiv planarRigidBodyModel (obstaclePotential τ r) q (planarTangentVec q u_x u_y u_θ) =
      -(2 * τ * (q.1 0 * u_x + q.1 1 * u_y) / ((q.1 0) ^ 2 + (q.1 1) ^ 2 - r ^ 2) ^ 2) := by
  let g : PlanarRigidBodyConfig → ℝ := fun p ↦ (p.1 0) ^ 2 + (p.1 1) ^ 2 - r ^ 2
  have hgq : g q ≠ 0 := hq
  have hx_diff := planarCoordX.mdifferentiable q; have hy_diff := planarCoordY.mdifferentiable q
  have hg_diff : MDifferentiableAt planarRigidBodyModel 𝓘(ℝ) g q :=
    (((planarCoordX.contMDiff.pow 2).add (planarCoordY.contMDiff.pow 2)).sub
      contMDiff_const).mdifferentiable (by simp) q
  have hinv : mvfderiv planarRigidBodyModel (fun y ↦ (g y)⁻¹) q =
      (-((g q) ^ 2)⁻¹) • mvfderiv planarRigidBodyModel g q := by
    have hd : HasDerivAt Inv.inv (-(g q ^ 2)⁻¹) (g q) := hasDerivAt_inv hgq
    change mvfderiv planarRigidBodyModel (Inv.inv ∘ g) q = _
    rw [mvfderiv_comp q hd.differentiableAt.mdifferentiableAt hg_diff]; ext v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_apply]
    let dv : ℝ := mfderiv planarRigidBodyModel 𝓘(ℝ) g q v
    change dv * -(g q ^ 2)⁻¹ = -(g q ^ 2)⁻¹ • dv; rw [smul_eq_mul, mul_comm]
  have hsq0 : mvfderiv planarRigidBodyModel (fun p : PlanarRigidBodyConfig ↦ (p.1 0) ^ 2) q =
      (2 * q.1 0) • mvfderiv planarRigidBodyModel planarCoordX q := by
    rw [show (fun p : PlanarRigidBodyConfig ↦ (p.1 0) ^ 2) = fun p ↦ planarCoordX p * planarCoordX p
        from funext fun p ↦ sq (p.1 0), mvfderiv_fun_mul hx_diff hx_diff]
    ext v; simp only [add_apply, smul_apply, smul_eq_mul]
    change q.1 0 * mvfderiv planarRigidBodyModel planarCoordX q v +
      q.1 0 * mvfderiv planarRigidBodyModel planarCoordX q v = _; ring
  have hsq1 : mvfderiv planarRigidBodyModel (fun p : PlanarRigidBodyConfig ↦ (p.1 1) ^ 2) q =
      (2 * q.1 1) • mvfderiv planarRigidBodyModel planarCoordY q := by
    rw [show (fun p : PlanarRigidBodyConfig ↦ (p.1 1) ^ 2) = fun p ↦ planarCoordY p * planarCoordY p
        from funext fun p ↦ sq (p.1 1), mvfderiv_fun_mul hy_diff hy_diff]
    ext v; simp only [add_apply, smul_apply, smul_eq_mul]
    change q.1 1 * mvfderiv planarRigidBodyModel planarCoordY q v +
      q.1 1 * mvfderiv planarRigidBodyModel planarCoordY q v = _; ring
  have hd_den : mvfderiv planarRigidBodyModel g q (planarTangentVec q u_x u_y u_θ) =
      2 * (q.1 0 * u_x + q.1 1 * u_y) := by
    rw [show g = fun p : PlanarRigidBodyConfig ↦
          ((p.1 0) ^ 2 + (p.1 1) ^ 2) - (fun _ : PlanarRigidBodyConfig ↦ r ^ 2) p from rfl,
      mvfderiv_fun_sub
      (g := fun p : PlanarRigidBodyConfig ↦ (p.1 0) ^ 2 + (p.1 1) ^ 2)
        (g' := fun _ : PlanarRigidBodyConfig ↦ r ^ 2)
        ((hx_diff.pow 2).add (hy_diff.pow 2)) mdifferentiableAt_const,
      mvfderiv_const, sub_zero,
      mvfderiv_fun_add
      (g := fun p : PlanarRigidBodyConfig ↦ (p.1 0) ^ 2)
        (g' := fun p : PlanarRigidBodyConfig ↦ (p.1 1) ^ 2)
        (hx_diff.pow 2) (hy_diff.pow 2),
      hsq0, hsq1]; simp only [add_apply, smul_apply, smul_eq_mul]
    have hpx : mvfderiv planarRigidBodyModel planarCoordX q (planarTangentVec q u_x u_y u_θ) =
        u_x := by
      change mvfderiv planarRigidBodyModel (fun p ↦ p.1 0) q _ = u_x
      rw [mvfderiv_planarCoord]; simp
    have hpy : mvfderiv planarRigidBodyModel planarCoordY q (planarTangentVec q u_x u_y u_θ) =
        u_y := by
      change mvfderiv planarRigidBodyModel (fun p ↦ p.1 1) q _ = u_y
      rw [mvfderiv_planarCoord]; simp
    rw [hpx, hpy]; ring
  rw [show obstaclePotential τ r = fun y ↦ τ • (g y)⁻¹ from funext fun y ↦ div_eq_mul_inv τ (g y),
    mvfderiv_const_smul_real (f := fun y : PlanarRigidBodyConfig ↦ (g y)⁻¹) τ (hg_diff.inv hgq),
    hinv]; simp only [smul_apply, hd_den, smul_eq_mul, g]; ring

/-- **Riemannian gradient of `V` (`samplepaper.tex:415-419` repaired)**:
`(1 / 2) grad_{g_{m,J}} V = -(τ x / (m (x² + y² - r²)²)) ∂_x - (τ y / (m (x² + y² - r²)²)) ∂_y`
(restoring the factor `1 / m` from `g_{m,J}⁻¹` omitted in `samplepaper.tex:418-419`). -/
theorem half_mgradient_obstaclePotential (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    (τ r : ℝ) {q : PlanarRigidBodyConfig} (hq : (q.1 0) ^ 2 + (q.1 1) ^ 2 - r ^ 2 ≠ 0) :
    let _ := planarRigidBodyRiemannianBundle m J hm hJ
    (1 / 2 : ℝ) • mgradient planarRigidBodyModel (obstaclePotential τ r) q =
      -(τ * q.1 0 / (m * ((q.1 0) ^ 2 + (q.1 1) ^ 2 - r ^ 2) ^ 2)) • partialX q -
        (τ * q.1 1 / (m * ((q.1 0) ^ 2 + (q.1 1) ^ 2 - r ^ 2) ^ 2)) • partialY q := by
  dsimp only; let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  apply ext_inner_right ℝ; intro v
  rw [real_inner_smul_left, inner_mgradient (f := obstaclePotential τ r) v, eq_planarTangentVec q v,
    mvfderiv_obstaclePotential τ r hq,
    show -(τ * q.1 0 / (m * ((q.1 0) ^ 2 + (q.1 1) ^ 2 - r ^ 2) ^ 2)) • partialX q -
        (τ * q.1 1 / (m * ((q.1 0) ^ 2 + (q.1 1) ^ 2 - r ^ 2) ^ 2)) • partialY q =
      planarTangentVec q
        (-(τ * q.1 0 / (m * ((q.1 0) ^ 2 + (q.1 1) ^ 2 - r ^ 2) ^ 2)))
        (-(τ * q.1 1 / (m * ((q.1 0) ^ 2 + (q.1 1) ^ 2 - r ^ 2) ^ 2))) 0 by
      rw [planarTangentVec_eq_linComb]; simp [sub_eq_add_neg, neg_smul],
    inner_planarTangentVec]; field_simp [hm.ne', hq]; ring

/-- Intrinsic normal extremal Euler–Lagrange vector field for Example 2
(`samplepaper.tex:392-393`). -/
def planarExample2EulerLagrange (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    (τ r σ : ℝ) (c : ℝ → PlanarRigidBodyConfig) (lam : ℝ → ℝ) (t : ℝ) :
    TangentSpace planarRigidBodyModel (c t) :=
  let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  let _ : IsContMDiffRiemannianBundle planarRigidBodyModel ω PlanarRigidBodyModelVec
      PlanarTangent := instPlanarBundleOmega m J hm hJ
  let _ : IsContMDiffRiemannianBundle planarRigidBodyModel 1 PlanarRigidBodyModelVec
      PlanarTangent := instPlanarBundleOne m J hm hJ
  let cov := leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
  planarExample1EulerLagrange m J hm hJ c lam t - σ • acceleration cov c t +
    (1 / 2 : ℝ) • mgradient planarRigidBodyModel (obstaclePotential τ r) (c t)

private theorem planarExample2EulerLagrange_apply (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    (τ r σ : ℝ) (c : ℝ → PlanarRigidBodyConfig) (lam : ℝ → ℝ) (t : ℝ) :
    planarExample2EulerLagrange m J hm hJ τ r σ c lam t =
      let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
      let _ : IsContMDiffRiemannianBundle planarRigidBodyModel ω PlanarRigidBodyModelVec
          PlanarTangent := instPlanarBundleOmega m J hm hJ
      let _ : IsContMDiffRiemannianBundle planarRigidBodyModel 1 PlanarRigidBodyModelVec
          PlanarTangent := instPlanarBundleOne m J hm hJ
      let cov := leviCivitaConnection planarRigidBodyModel PlanarRigidBodyConfig
      planarExample1EulerLagrange m J hm hJ c lam t - σ • acceleration cov c t +
        (1 / 2 : ℝ) • mgradient planarRigidBodyModel (obstaclePotential τ r) (c t) :=
  rfl

attribute [local irreducible] planarExample2EulerLagrange

/-- **Repaired Example 2 Normal Extremal Equations (`samplepaper.tex:418-420` repaired)**:
vector-field evaluation along `c(t) = (x(t) e_x + y(t) e_y, Circle.exp (θ(t)))` with `1 / m`. -/
theorem planarExample2EulerLagrange_planarCurve (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    (τ r σ : ℝ) {x y θ lam : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 4 x t) (hy : ContDiffAt ℝ 4 y t) (hθ : ContDiffAt ℝ 4 θ t)
    (hobs : (x t) ^ 2 + (y t) ^ 2 - r ^ 2 ≠ 0) :
    let d : ℝ := (x t) ^ 2 + (y t) ^ 2 - r ^ 2
    planarExample2EulerLagrange m J hm hJ τ r σ (planarCurve x y θ) lam t =
      planarTangentVec (planarCurve x y θ t)
        (deriv^[4] x t - σ * deriv^[2] x t + (deriv^[2] lam t / m) * Real.sin (θ t) +
          2 * (deriv lam t / m) * deriv θ t * Real.cos (θ t) +
          (lam t / m) * (deriv^[2] θ t * Real.cos (θ t) - deriv θ t ^ 2 * Real.sin (θ t)) -
          τ * x t / (m * d ^ 2))
        (deriv^[4] y t - σ * deriv^[2] y t - (deriv^[2] lam t / m) * Real.cos (θ t) +
          2 * (deriv lam t / m) * deriv θ t * Real.sin (θ t) +
          (lam t / m) * (deriv^[2] θ t * Real.sin (θ t) + deriv θ t ^ 2 * Real.cos (θ t)) -
          τ * y t / (m * d ^ 2))
          (deriv^[4] θ t - σ * deriv^[2] θ t + (lam t / J) *
          (Real.cos (θ t) * deriv^[2] x t + Real.sin (θ t) * deriv^[2] y t)) := by
  dsimp only; let _ : PlanarBundle := planarRigidBodyRiemannianBundle m J hm hJ
  have hΩ := instPlanarBundleOmega m J hm hJ; have h1 := instPlanarBundleOne m J hm hJ
  dsimp only at hΩ h1; let _ := hΩ; let _ := h1
  have hobs' : ((planarCurve x y θ t).1 0) ^ 2 + ((planarCurve x y θ t).1 1) ^ 2 - r ^ 2 ≠ 0 := by
    rwa [planarCurve_fst_zero, planarCurve_fst_one]
  have hacc := acceleration_planarCurve m J hm hJ (hx.of_le (by norm_num))
    (hy.of_le (by norm_num)) (hθ.of_le (by norm_num))
  have hgrad := half_mgradient_obstaclePotential m J hm hJ τ r hobs'
  dsimp only at hacc hgrad; rw [planarCurve_fst_zero, planarCurve_fst_one] at hgrad
  rw [planarExample2EulerLagrange_apply]; dsimp only
  rw [planarExample1EulerLagrange_planarCurve m J hm hJ hx hy hθ, hacc, hgrad,
    show -(τ * x t / (m * (x t ^ 2 + y t ^ 2 - r ^ 2) ^ 2)) • partialX (planarCurve x y θ t) -
        (τ * y t / (m * (x t ^ 2 + y t ^ 2 - r ^ 2) ^ 2)) • partialY (planarCurve x y θ t) =
      planarTangentVec (planarCurve x y θ t)
        (-(τ * x t / (m * (x t ^ 2 + y t ^ 2 - r ^ 2) ^ 2)))
        (-(τ * y t / (m * (x t ^ 2 + y t ^ 2 - r ^ 2) ^ 2))) 0 by
      rw [planarTangentVec_eq_linComb]; simp [sub_eq_add_neg, neg_smul],
    sub_eq_add_neg, smul_planarTangentVec, neg_planarTangentVec]
  rw [planarTangentVec_add, planarTangentVec_add]; congr 1 <;> ring

/-- **Repaired Example 2 Normal Extremal Equations (`samplepaper.tex:418-420` repaired)**:
coordinate equivalence along `c(t) = (x(t) e_x + y(t) e_y, Circle.exp (θ(t)))` with `1 / m`. -/
theorem planarExample2EulerLagrange_eq_zero_iff (m J : ℝ) (hm : 0 < m) (hJ : 0 < J)
    (τ r σ : ℝ) {x y θ lam : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 4 x t) (hy : ContDiffAt ℝ 4 y t) (hθ : ContDiffAt ℝ 4 θ t)
    (hobs : (x t) ^ 2 + (y t) ^ 2 - r ^ 2 ≠ 0) :
    let d : ℝ := (x t) ^ 2 + (y t) ^ 2 - r ^ 2
    planarExample2EulerLagrange m J hm hJ τ r σ (planarCurve x y θ) lam t =
        planarTangentVec (planarCurve x y θ t) 0 0 0 ↔
      (deriv^[4] x t - σ * deriv^[2] x t + (deriv^[2] lam t / m) * Real.sin (θ t) +
          2 * (deriv lam t / m) * deriv θ t * Real.cos (θ t) +
          (lam t / m) * (deriv^[2] θ t * Real.cos (θ t) - deriv θ t ^ 2 * Real.sin (θ t)) -
          τ * x t / (m * d ^ 2) = 0) ∧
        (deriv^[4] y t - σ * deriv^[2] y t - (deriv^[2] lam t / m) * Real.cos (θ t) +
          2 * (deriv lam t / m) * deriv θ t * Real.sin (θ t) +
          (lam t / m) * (deriv^[2] θ t * Real.sin (θ t) + deriv θ t ^ 2 * Real.cos (θ t)) -
          τ * y t / (m * d ^ 2) = 0) ∧
          (deriv^[4] θ t - σ * deriv^[2] θ t + (lam t / J) *
          (Real.cos (θ t) * deriv^[2] x t + Real.sin (θ t) * deriv^[2] y t) = 0) := by
  dsimp only
  have hEL2 := planarExample2EulerLagrange_planarCurve m J hm hJ τ r σ (lam := lam) hx hy hθ hobs
  dsimp only at hEL2; refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  · have h' := hEL2.symm.trans h
    have hx0 := congrArg (tangentX (planarCurve x y θ t)) h'
    have hy0 := congrArg (tangentY (planarCurve x y θ t)) h'
    have hθ0 := congrArg (tangentTheta (planarCurve x y θ t)) h'
    simp only [tangentX_planarTangentVec, tangentY_planarTangentVec,
      tangentTheta_planarTangentVec] at hx0 hy0 hθ0
    exact ⟨hx0, hy0, hθ0⟩
  · exact hEL2.trans (by rw [h1, h2, h3])

/-- **Erratum Counterexample (`samplepaper.tex:418-419`)**: at `q₀ = ((1, 0), Circle.exp 0)`
with `m = 2, J = 1, τ = 1, r = 1/2, σ = 0, λ = 0`, `(1 / 2) grad_{g_{m,J}} V(q₀)` has
`x`-component `-8/9 ≠ -16/9`, violating the unscaled `x`-equation of `samplepaper.tex:418`. -/
theorem example2_unscaled_potential_counterexample : let hm : (0 : ℝ) < 2 := by norm_num
    let hJ : (0 : ℝ) < 1 := by norm_num
    let q₀ : PlanarRigidBodyConfig := (EuclideanSpace.single 0 1, Circle.exp 0)
    let _ : PlanarBundle := planarRigidBodyRiemannianBundle 2 1 hm hJ
    ((1 / 2 : ℝ) ^ 2 < (q₀.1 0) ^ 2 + (q₀.1 1) ^ 2) ∧ (tangentX q₀
          ((1 / 2 : ℝ) • mgradient planarRigidBodyModel (obstaclePotential 1 (1 / 2)) q₀) =
        -8 / 9) ∧
        (-(1 * q₀.1 0 / ((q₀.1 0) ^ 2 + (q₀.1 1) ^ 2 - (1 / 2) ^ 2) ^ 2) = -16 / 9) ∧
      ((-8 / 9 : ℝ) ≠ -16 / 9) ∧
      (∀ {x y θ : ℝ → ℝ},
        ContDiffAt ℝ 4 x 0 → ContDiffAt ℝ 4 y 0 → ContDiffAt ℝ 4 θ 0 →
        x 0 = 1 → y 0 = 0 → θ 0 = 0 →
        planarExample2EulerLagrange 2 1 hm hJ 1 (1 / 2) 0 (planarCurve x y θ) (fun _ ↦ 0) 0 =
          planarTangentVec (planarCurve x y θ 0) 0 0 0 →
          deriv^[4] x 0 - 0 * deriv^[2] x 0 +
          (deriv^[2] (fun _ : ℝ ↦ (0 : ℝ)) 0 / 2) * Real.sin (θ 0) +
          2 * (deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 / 2) * deriv θ 0 * Real.cos (θ 0) +
          ((0 : ℝ) / 2) * (deriv^[2] θ 0 * Real.cos (θ 0) - deriv θ 0 ^ 2 * Real.sin (θ 0)) -
          1 * x 0 / ((x 0) ^ 2 + (y 0) ^ 2 - (1 / 2) ^ 2) ^ 2 ≠ 0) := by
  intro hm hJ q₀; let _ : PlanarBundle := planarRigidBodyRiemannianBundle 2 1 hm hJ
  have hq0 : q₀.1 0 = 1 := by simp [q₀]
  have hq1 : q₀.1 1 = 0 := by simp [q₀]
  have hobs : (q₀.1 0) ^ 2 + (q₀.1 1) ^ 2 - (1 / 2 : ℝ) ^ 2 ≠ 0 := by rw [hq0, hq1]; norm_num
  have hgrad := half_mgradient_obstaclePotential 2 1 hm hJ 1 (1 / 2) hobs
  dsimp only at hgrad; have hgrad_x : tangentX q₀
      ((1 / 2 : ℝ) • mgradient planarRigidBodyModel (obstaclePotential 1 (1 / 2)) q₀) = -8 / 9 := by
    rw [hgrad, hq0, hq1,
      show -(1 * 1 / (2 * (1 ^ 2 + 0 ^ 2 - (1 / 2 : ℝ) ^ 2) ^ 2)) • partialX q₀ -
          (1 * 0 / (2 * (1 ^ 2 + 0 ^ 2 - (1 / 2 : ℝ) ^ 2) ^ 2)) • partialY q₀ =
        planarTangentVec q₀
        (-(1 * 1 / (2 * (1 ^ 2 + 0 ^ 2 - (1 / 2 : ℝ) ^ 2) ^ 2)))
          (-(1 * 0 / (2 * (1 ^ 2 + 0 ^ 2 - (1 / 2 : ℝ) ^ 2) ^ 2))) 0 by
        rw [planarTangentVec_eq_linComb]; simp [sub_eq_add_neg, neg_smul],
      tangentX_planarTangentVec]; norm_num
  refine ⟨by rw [hq0, hq1]; norm_num, hgrad_x, by rw [hq0, hq1]; norm_num, by norm_num, ?_⟩
  intro x y θ hx hy hθ hx0 hy0 hθ0 hEL
  have hobs0 : (x 0) ^ 2 + (y 0) ^ 2 - (1 / 2 : ℝ) ^ 2 ≠ 0 := by rw [hx0, hy0]; norm_num
  obtain ⟨hELx, _, _⟩ :=
    (planarExample2EulerLagrange_eq_zero_iff 2 1 hm hJ 1 (1 / 2) 0 hx hy hθ hobs0).mp hEL
  rw [hx0, hy0, hθ0] at hELx ⊢
  simp only [deriv_const', Function.iterate_succ_apply', Function.iterate_zero_apply,
    Real.sin_zero, Real.cos_zero] at hELx ⊢; linarith

end Example2

end Papers.arxiv_2202_11600
