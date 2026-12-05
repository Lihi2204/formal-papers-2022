module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Kaszás, Tiemo Pedergnana, George
   Haller, "The Objective Deformation Component of a Velocity Field", arXiv:2212.06617 (v1),
   https://arxiv.org/abs/2212.06617, DOI: https://doi.org/10.1016/j.euromechflu.2022.12.007.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06617.Defs
public import Papers.arxiv_2212_06617.Optimization
public import Papers.arxiv_2212_06617.Objectivization
public import Papers.arxiv_2212_06617.SobolevExtension
public import Papers.arxiv_2212_06617.Examples2D
public import Papers.arxiv_2212_06617.Examples3D
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Formal Counterexamples and Sharp Repairs for Source Discrepancies

This module formalizes counterexamples and sharp repairs under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for five mathematical discrepancies in
`main.tex` (`arXiv:2212.06617v1`).

## Main declarations

- `errata_eq2dsystem_omega_ne_neg_two`, `errata_eq2dsystem_omega_at_thirty`,
  `errata_eq2dsystem_repair`: Counterexample and symmetric cubic repair for Example 1
  (`eq:2dsystem`, `main.tex:757` and `771`).
- `unscaledInertiaTensorAlpha`, `unscaledOptimalAngularVelAlpha`,
  `errata_appendixG_unscaled_not_minimizer`, `errata_appendixG_repair`: Unit-cube counterexample
  and mass-scaled repair for the regularized inertia tensor $\boldsymbol{\Theta}_\alpha$ in
  Appendix G (`eq:omegaalpha`, `main.tex:1338`).
- `errata_beltrami_helicity_ne_two_energy`, `errata_beltrami_helicity_eq_four_energy_sq`:
  Counterexample on the Beltrami ABC flow and exact identity $H = 4E^2$ for Section 4.2
  (`main.tex:991–992` vs. `eq:objectivized scalars`, `main.tex:654`).
- `errata_abc_vd_printed_ne`, `errata_abc_vd_repair`: Counterexample at $A = B = C = 1$,
  $\mathbf{x} = (0, 1, 0)^T$ and sharp sign repair for the ABC deformation velocity
  (`main.tex:973–982`).
- `errata_appendixF_plus_ne`, `errata_appendixF_repair`: Counterexample at
  $\mathbf{x} = (1, 0, 0)^T$, $\bar{\mathbf{x}} = \mathbf{0}$, $\mathbf{p} = (1, 0, 0)^T$ and
  exact BAC-CAB identity for Appendix F (`eq:rigidbody omega`, `main.tex:1292–1298`).

## Source correspondence

- Example 1 (`eq:2dsystem`, lines 746–771), Section 3.3 (`eq:objectivized scalars`, line 654),
  Section 4.2 (`eq:abc`–`eq:abcomega`, lines 953–992), Appendix F (`eq:linear velocity`–
  `eq:rigidbody omega`, lines 1282–1313), and Appendix G (`eq:alphanorm`–`eq:omegaalpha`,
  lines 1315–1348) in `main.tex` (`arXiv:2212.06617v1`).

## Formalization Notes

- Discrepancy 1 (`eq:2dsystem`, `main.tex:757` & `771`): the printed second component has cubic
  term $-0.005\,x(3x^2 - y^2)$, yielding $\omega_d = -2 - \frac{11}{3000}a^2$ on $[-a, a]^2$
  (matching Figure 1(d) at $a = 30$, $\omega_d = -5.3$), whereas replacing it with
  $-0.005\,y(3x^2 - y^2)$ restores $\omega_d = -2$ for all $a > 0$.
- Discrepancy 2 (`eq:omegaalpha`, `main.tex:1338`): the modified inertia tensor for the
  mass-normalized $H^1$ objective (`eq:alphanorm`) is printed as $\boldsymbol{\Theta}_\alpha =
  \boldsymbol{\Theta}_0 + 2\alpha\mathbf{I}$ instead of $\boldsymbol{\Theta}_\alpha =
  \boldsymbol{\Theta}_0 + 2M\alpha\mathbf{I}$, which fails to minimize the objective whenever
  $M \neq 1$ and $\alpha > 0$.
- Discrepancy 3 (`main.tex:991–992` vs. `main.tex:654`): with $H = |\mathbf{v} \cdot
  (\nabla \times \mathbf{v})|^2$, a Beltrami field $\nabla \times \mathbf{v} = \mathbf{v}$
  satisfies $H = |\mathbf{v}|^4 = 4E^2$ rather than $H = 2E$.
- Discrepancy 4 (`main.tex:973–982`): the printed ABC deformation velocity subtracts
  $\frac{3}{2\pi^2}(B x_2 - A x_3,\, C x_3 - B x_1,\, A x_1 - C x_2)^T =
  -\boldsymbol{\omega} \times \mathbf{x}$, reversing the sign of
  $\boldsymbol{\omega} \times \mathbf{x}$; replacing the subtraction with addition restores
  $\mathbf{v}_d = \mathbf{v} - \boldsymbol{\omega} \times \mathbf{x}$.
- Discrepancy 5 (Appendix F, `main.tex:1293` & `eq:rigidbody omega`, `main.tex:1297`): the
  vector triple product $(\mathbf{x} - \bar{\mathbf{x}}) \times (\mathbf{p} \times
  (\mathbf{x} - \bar{\mathbf{x}}))$ is printed as $|\mathbf{x} - \bar{\mathbf{x}}|^2 \mathbf{p} +
  (\mathbf{x} - \bar{\mathbf{x}}) \otimes (\mathbf{x} - \bar{\mathbf{x}})\mathbf{p}$ with `+`
  instead of `-`, whereas the BAC-CAB identity yields $|\mathbf{x} - \bar{\mathbf{x}}|^2
  \mathbf{p} - (\mathbf{x} - \bar{\mathbf{x}}) \otimes (\mathbf{x} - \bar{\mathbf{x}})
  \mathbf{p} = \mathrm{inertiaIntegrand}(\mathbf{x}, \bar{\mathbf{x}})\,\mathbf{p}$, needed for
  $\boldsymbol{\Theta}^{-1}\boldsymbol{\Theta}\mathbf{p} = \mathbf{p}$ (`main.tex:1298`).
-/

public section

namespace Papers.arxiv_2212_06617

open MeasureTheory
open scoped Matrix

/-! ### 1. Erratum 1: Planar System Example 1 (`eq:2dsystem`, `main.tex:757` & `771`) -/

/-- For the velocity field `vel2DExample1` printed in `eq:2dsystem` (`main.tex:757`) on
$[-a, a]^2 \times [-1, 1]$ with $a > 0$, the third component of the optimal angular velocity is
$\omega_d = -2 - \frac{11}{3000}a^2 \neq -2$, refuting the claim $\omega_d = -2$ at
`main.tex:771`. -/
theorem errata_eq2dsystem_omega_ne_neg_two {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (optimalAngularVel (planarSlabMeasure (boxDomain2D a))
      (planarExtendVel (vel2DExample1 t))) 2 = -2 - (11 / 3000 : ℝ) * a ^ 2 ∧
    (optimalAngularVel (planarSlabMeasure (boxDomain2D a))
      (planarExtendVel (vel2DExample1 t))) 2 ≠ -2 := by
  have hω := congr_fun (optimalAngularVel_vel2DExample1 ha t) 2
  simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hω
  refine ⟨hω, ?_⟩
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  linarith

/-- At half-width $a = 30$, the printed velocity field `vel2DExample1` yields $\omega_d = -5.3$
(contrasting with the saddle plotted in Figure 1(d) of `arXiv:2212.06617v1` from the symmetric
field). -/
theorem errata_eq2dsystem_omega_at_thirty (t : ℝ) :
    (optimalAngularVel (planarSlabMeasure (boxDomain2D 30))
      (planarExtendVel (vel2DExample1 t))) 2 = -5.3 := by
  have hω := (errata_eq2dsystem_omega_ne_neg_two (by norm_num : (0 : ℝ) < 30) t).1
  linarith

/-- Sharp repair for `eq:2dsystem`: replacing the cubic term $-0.005\,x(3x^2 - y^2)$ by
$-0.005\,y(3x^2 - y^2)$ (`vel2DExample1Symmetric`) yields $\omega_d = -2$ on
$[-a, a]^2 \times [-1, 1]$ for every $a > 0$ and $t \in \mathbb{R}$. -/
theorem errata_eq2dsystem_repair {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (optimalAngularVel (planarSlabMeasure (boxDomain2D a))
      (planarExtendVel (vel2DExample1Symmetric t))) 2 = -2 := by
  have hω := congr_fun (optimalAngularVel_vel2DExample1Symmetric ha t) 2
  simpa using hω

/-- For the printed velocity field `vel2DExample1` at $t = 0$, the planar Jacobian determinant of
$\mathbf{v}_d$ at the origin equals $\left(\frac{11}{3000}a^2\right)^2 - 1$, which is negative
(hyperbolic saddle) at $a = 1$ but strictly positive (elliptic center) at $a = 30$ (where
$\omega_d = -5.3$, contrasting with the saddle in Figure 1(d) from the symmetric field). -/
theorem errata_eq2dsystem_origin_jacobian_det {a : ℝ} (ha : 0 < a) :
    let μ := planarSlabMeasure (boxDomain2D a)
    let v := planarExtendVel (vel2DExample1 0)
    velGrad (deformationVel μ v) 0 0 0 * velGrad (deformationVel μ v) 0 1 1 -
      velGrad (deformationVel μ v) 0 0 1 * velGrad (deformationVel μ v) 0 1 0 =
      ((11 / 3000 : ℝ) * a ^ 2) ^ 2 - 1 := by
  dsimp only
  let μ := planarSlabMeasure (boxDomain2D a)
  let v := planarExtendVel (vel2DExample1 0)
  have hv0 : ∀ y : Vec3, v y 0 = 3 * y 1 + 0.005 * (y 0 * (y 0 ^ 2 - 3 * y 1 ^ 2)) := by
    intro y
    have hvdef :
        v y = ![(vel2DExample1 0 (y 0) (y 1)).1, (vel2DExample1 0 (y 0) (y 1)).2, 0] :=
      planarExtendVel_def (vel2DExample1 0) y
    have hvel : vel2DExample1 0 (y 0) (y 1) =
        (Real.sin (4 * 0) * y 0 + (Real.cos (4 * 0) + 2) * y 1 +
            0.005 * (y 0 * (y 0 ^ 2 - 3 * y 1 ^ 2)),
          (Real.cos (4 * 0) - 2) * y 0 - Real.sin (4 * 0) * y 1 -
            0.005 * (y 0 * (3 * y 0 ^ 2 - y 1 ^ 2))) := rfl
    rw [hvdef, hvel]
    simp only [Matrix.cons_val_zero, mul_zero, Real.sin_zero, Real.cos_zero]
    ring
  have hv1 : ∀ y : Vec3, v y 1 = -y 0 - 0.005 * (y 0 * (3 * y 0 ^ 2 - y 1 ^ 2)) := by
    intro y
    have hvdef :
        v y = ![(vel2DExample1 0 (y 0) (y 1)).1, (vel2DExample1 0 (y 0) (y 1)).2, 0] :=
      planarExtendVel_def (vel2DExample1 0) y
    have hvel : vel2DExample1 0 (y 0) (y 1) =
        (Real.sin (4 * 0) * y 0 + (Real.cos (4 * 0) + 2) * y 1 +
            0.005 * (y 0 * (y 0 ^ 2 - 3 * y 1 ^ 2)),
          (Real.cos (4 * 0) - 2) * y 0 - Real.sin (4 * 0) * y 1 -
            0.005 * (y 0 * (3 * y 0 ^ 2 - y 1 ^ 2))) := rfl
    rw [hvdef, hvel]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, Real.sin_zero, Real.cos_zero]
    ring
  have hv_diff : DifferentiableAt ℝ v 0 := differentiableAt_pi.mpr fun i ↦ by
    fin_cases i
    · change DifferentiableAt ℝ (fun y ↦ v y 0) 0; simp_rw [hv0]; fun_prop
    · change DifferentiableAt ℝ (fun y ↦ v y 1) 0; simp_rw [hv1]; fun_prop
    · exact differentiableAt_const _
  have hline : ∀ {j : Fin 3} {i : Fin 3} {d : ℝ},
      HasDerivAt (fun s : ℝ ↦ v (s • Pi.single j (1 : ℝ)) i) d 0 → velGrad v 0 i j = d := by
    intro j i d hd
    rw [velGrad_apply]
    have hdiff_i : DifferentiableAt ℝ (fun y ↦ v y i) 0 := (differentiableAt_pi.mp hv_diff) i
    have hpath : HasDerivAt (fun s : ℝ ↦ s • (Pi.single j (1 : ℝ) : Vec3))
        (Pi.single j (1 : ℝ) : Vec3) 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Vec3)
    have hdiff0 : HasFDerivAt (fun y ↦ v y i) (fderiv ℝ (fun y ↦ v y i) 0)
        ((0 : ℝ) • (Pi.single j (1 : ℝ) : Vec3)) := by
      rw [zero_smul]; exact hdiff_i.hasFDerivAt
    have hline : HasDerivAt ((fun y ↦ v y i) ∘ fun s : ℝ ↦ s • (Pi.single j (1 : ℝ) : Vec3))
        (fderiv ℝ (fun y ↦ v y i) 0 (Pi.single j (1 : ℝ))) (0 : ℝ) :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hdiff0 hpath
    exact hline.unique hd
  have h00 : velGrad v 0 0 0 = 0 := hline <| by
    rw [show (fun s : ℝ ↦ v (s • Pi.single 0 (1 : ℝ)) 0) = fun s ↦ 0.005 * s ^ 3 by
      ext s; simp only [hv0, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ite_true,
        ite_false]; ring]
    convert (hasDerivAt_pow 3 (0 : ℝ)).const_mul (0.005 : ℝ) using 1; norm_num
  have h01 : velGrad v 0 0 1 = 3 := hline <| by
    rw [show (fun s : ℝ ↦ v (s • Pi.single 1 (1 : ℝ)) 0) = fun s ↦ 3 * s by
      ext s; simp only [hv0, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ite_true,
        ite_false]; ring]
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (3 : ℝ)
  have h10 : velGrad v 0 1 0 = -1 := hline <| by
    rw [show (fun s : ℝ ↦ v (s • Pi.single 0 (1 : ℝ)) 1) = fun s ↦ -s - 0.015 * s ^ 3 by
      ext s; simp only [hv1, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ite_true,
        ite_false]; ring]
    convert ((hasDerivAt_id' (0 : ℝ)).neg).sub ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (0.015 : ℝ))
      using 1; norm_num
  have h11 : velGrad v 0 1 1 = 0 := hline <| by
    rw [show (fun s : ℝ ↦ v (s • Pi.single 1 (1 : ℝ)) 1) = fun _ ↦ 0 by
      ext s; simp only [hv1, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq, ite_true,
        ite_false]; ring]
    exact hasDerivAt_const (0 : ℝ) _
  rw [velGrad_deformationVel μ hv_diff, optimalAngularVel_vel2DExample1 ha 0]
  simp only [Matrix.sub_apply, TauCeti.crossProductMatrix_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, h00, h01, h10, h11]
  norm_num
  ring

/-! ### 2. Erratum 2: Regularized Inertia Tensor in Appendix G (`eq:omegaalpha`, `main.tex:1338`) -/

/-- Unscaled regularized inertia tensor $\boldsymbol{\Theta}_0 + 2\alpha\mathbf{I}$ printed in
`eq:omegaalpha` (`main.tex:1338`), missing the total-mass factor $M = \mu(\mathbb{R}^3)$. -/
@[expose] noncomputable def unscaledInertiaTensorAlpha (μ : Measure Vec3) (α : ℝ) : Mat3 :=
  inertiaTensor μ + (2 * α) • (1 : Mat3)

/-- Unfolding lemma for `unscaledInertiaTensorAlpha`. -/
lemma unscaledInertiaTensorAlpha_def (μ : Measure Vec3) (α : ℝ) :
    unscaledInertiaTensorAlpha μ α = inertiaTensor μ + (2 * α) • (1 : Mat3) := rfl

@[simp]
lemma unscaledInertiaTensorAlpha_apply (μ : Measure Vec3) (α : ℝ) (i j : Fin 3) :
    unscaledInertiaTensorAlpha μ α i j =
      inertiaTensor μ i j + (2 * α) * (1 : Mat3) i j := rfl

/-- Angular velocity formula obtained when using the unscaled tensor
`unscaledInertiaTensorAlpha` from `eq:omegaalpha` (`main.tex:1338`). -/
@[expose] noncomputable def unscaledOptimalAngularVelAlpha (μ : Measure Vec3) (α : ℝ)
    (v : Vec3 → Vec3) : Vec3 :=
  (μ.real Set.univ) •
    ((unscaledInertiaTensorAlpha μ α)⁻¹ *ᵥ
      massAvg μ (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v) + α • vecCurl v x))

/-- Unfolding lemma for `unscaledOptimalAngularVelAlpha`. -/
lemma unscaledOptimalAngularVelAlpha_def (μ : Measure Vec3) (α : ℝ) (v : Vec3 → Vec3) :
    unscaledOptimalAngularVelAlpha μ α v =
      (μ.real Set.univ) •
        ((unscaledInertiaTensorAlpha μ α)⁻¹ *ᵥ
          massAvg μ (fun x ↦
            (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v) + α • vecCurl v x)) := rfl

private noncomputable def unitCubeMeasure : Measure Vec3 :=
  planarSlabMeasure (boxDomain2D 1)

private lemma unitCubeSet_mem_iff (x : Vec3) :
    x ∈ planarSlabSet (boxDomain2D 1) ↔
      (x 0, x 1) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ∧ x 2 ∈ Set.Icc (-1 : ℝ) 1 :=
  Iff.rfl

private lemma unitCubeMeasure_eq_restrict :
    unitCubeMeasure = volume.restrict (planarSlabSet (boxDomain2D 1)) := by
  change massMeasure (planarSlabSet (boxDomain2D 1)) (fun _ ↦ 1) =
    volume.restrict (planarSlabSet (boxDomain2D 1))
  rw [massMeasure_def]
  simp only [ENNReal.ofReal_one]
  exact MeasureTheory.withDensity_one

private lemma unitCubeSet_eq_pi :
    planarSlabSet (boxDomain2D 1) = Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1 := by
  ext x
  rw [unitCubeSet_mem_iff]
  simp only [Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
  · intro h
    exact ⟨⟨h 0, h 1⟩, h 2⟩

private lemma unitCubeSet_isCompact : IsCompact (planarSlabSet (boxDomain2D 1)) := by
  rw [unitCubeSet_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma integral_unitCube_prod (f₀ f₁ f₂ : ℝ → ℝ) :
    ∫ x in planarSlabSet (boxDomain2D 1), f₀ (x 0) * f₁ (x 1) * f₂ (x 2) =
      (∫ t in (-1 : ℝ)..1, f₀ t) * (∫ t in (-1 : ℝ)..1, f₁ t) *
        (∫ t in (-1 : ℝ)..1, f₂ t) := by
  let s : Fin 3 → Set ℝ := fun _ ↦ Set.Icc (-1 : ℝ) 1
  let g : Fin 3 → ℝ → ℝ := fun i ↦ (s i).indicator fun t ↦
    match i with
    | 0 => f₀ t
    | 1 => f₁ t
    | 2 => f₂ t
  have hs_meas : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [unitCubeSet_eq_pi, ← MeasureTheory.integral_indicator hs_meas]
  have hind : (Set.univ.pi s).indicator (fun x : Vec3 ↦ f₀ (x 0) * f₁ (x 1) * f₂ (x 2)) =
      fun x : Vec3 ↦ ∏ i : Fin 3, g i (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · simp [Set.indicator_of_mem hx, Fin.prod_univ_three, g,
        Set.indicator_of_mem (hx 0 (Set.mem_univ 0)),
        Set.indicator_of_mem (hx 1 (Set.mem_univ 1)),
        Set.indicator_of_mem (hx 2 (Set.mem_univ 2))]
    · simp only [Set.indicator_of_notMem hx, Fin.prod_univ_three, g]
      by_cases hx0 : x 0 ∈ s 0
      · by_cases hx1 : x 1 ∈ s 1
        · have hx2 : x 2 ∉ s 2 := fun h2 ↦ hx fun i _ ↦ by fin_cases i <;> assumption
          simp [Set.indicator_of_notMem hx2]
        · simp [Set.indicator_of_notMem hx1]
      · simp [Set.indicator_of_notMem hx0]
  rw [hind, MeasureTheory.integral_fin_nat_prod_volume_eq_prod g]
  simp only [Fin.prod_univ_three, g, s, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma unitCubeMeasure_real_univ : unitCubeMeasure.real Set.univ = 8 := by
  have h1 : (volume.restrict (planarSlabSet (boxDomain2D 1))).real Set.univ =
      ∫ x in planarSlabSet (boxDomain2D 1), (1 : ℝ) := by
    simp [Measure.real]
  have hprod : ∫ x in planarSlabSet (boxDomain2D 1), (1 : ℝ) =
      (∫ _ in (-1 : ℝ)..1, (1 : ℝ)) * (∫ _ in (-1 : ℝ)..1, (1 : ℝ)) *
        (∫ _ in (-1 : ℝ)..1, (1 : ℝ)) := by
    simpa using integral_unitCube_prod (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
  rw [unitCubeMeasure_eq_restrict, h1, hprod]
  simp
  norm_num

private lemma integral_unitCube_coord (i : Fin 3) :
    ∫ x in planarSlabSet (boxDomain2D 1), x i = 0 := by
  match i with
  | 0 =>
    have h : (fun x : Vec3 ↦ x 0) =
        fun x ↦ (fun t ↦ t) (x 0) * (fun _ ↦ (1 : ℝ)) (x 1) *
          (fun _ ↦ (1 : ℝ)) (x 2) := by
      ext x; ring
    rw [h, integral_unitCube_prod (fun t ↦ t) (fun _ ↦ 1) (fun _ ↦ 1)]; simp
  | 1 =>
    have h : (fun x : Vec3 ↦ x 1) =
        fun x ↦ (fun _ ↦ (1 : ℝ)) (x 0) * (fun t ↦ t) (x 1) *
          (fun _ ↦ (1 : ℝ)) (x 2) := by
      ext x; ring
    rw [h, integral_unitCube_prod (fun _ ↦ 1) (fun t ↦ t) (fun _ ↦ 1)]; simp
  | 2 =>
    have h : (fun x : Vec3 ↦ x 2) =
        fun x ↦ (fun _ ↦ (1 : ℝ)) (x 0) * (fun _ ↦ (1 : ℝ)) (x 1) *
          (fun t ↦ t) (x 2) := by
      ext x; ring
    rw [h, integral_unitCube_prod (fun _ ↦ 1) (fun _ ↦ 1) (fun t ↦ t)]; simp

private lemma integral_unitCube_coord_sq (i : Fin 3) :
    ∫ x in planarSlabSet (boxDomain2D 1), x i * x i = 8 / 3 := by
  match i with
  | 0 =>
    have h : (fun x : Vec3 ↦ x 0 * x 0) =
        fun x ↦ (fun t ↦ t ^ 2) (x 0) * (fun _ ↦ (1 : ℝ)) (x 1) *
          (fun _ ↦ (1 : ℝ)) (x 2) := by
      ext x; ring
    rw [h, integral_unitCube_prod (fun t ↦ t ^ 2) (fun _ ↦ 1) (fun _ ↦ 1), integral_pow]
    simp; norm_num
  | 1 =>
    have h : (fun x : Vec3 ↦ x 1 * x 1) =
        fun x ↦ (fun _ ↦ (1 : ℝ)) (x 0) * (fun t ↦ t ^ 2) (x 1) *
          (fun _ ↦ (1 : ℝ)) (x 2) := by
      ext x; ring
    rw [h, integral_unitCube_prod (fun _ ↦ 1) (fun t ↦ t ^ 2) (fun _ ↦ 1), integral_pow]
    simp; norm_num
  | 2 =>
    have h : (fun x : Vec3 ↦ x 2 * x 2) =
        fun x ↦ (fun _ ↦ (1 : ℝ)) (x 0) * (fun _ ↦ (1 : ℝ)) (x 1) *
          (fun t ↦ t ^ 2) (x 2) := by
      ext x; ring
    rw [h, integral_unitCube_prod (fun _ ↦ 1) (fun _ ↦ 1) (fun t ↦ t ^ 2), integral_pow]
    simp; norm_num

private lemma integral_unitCube_coord_mul_ne {i j : Fin 3} (hij : i ≠ j) :
    ∫ x in planarSlabSet (boxDomain2D 1), x i * x j = 0 := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
  | 0, 1 =>
    have h : (fun x : Vec3 ↦ x 0 * x 1) =
        fun x ↦ (fun t ↦ t) (x 0) * (fun t ↦ t) (x 1) * (fun _ ↦ (1 : ℝ)) (x 2) := by
      ext x; ring
    rw [h, integral_unitCube_prod (fun t ↦ t) (fun t ↦ t) (fun _ ↦ 1)]; simp
  | 0, 2 =>
    have h : (fun x : Vec3 ↦ x 0 * x 2) =
        fun x ↦ (fun t ↦ t) (x 0) * (fun _ ↦ (1 : ℝ)) (x 1) * (fun t ↦ t) (x 2) := by
      ext x; ring
    rw [h, integral_unitCube_prod (fun t ↦ t) (fun _ ↦ 1) (fun t ↦ t)]; simp
  | 1, 0 =>
    have h : (fun x : Vec3 ↦ x 1 * x 0) =
        fun x ↦ (fun t ↦ t) (x 0) * (fun t ↦ t) (x 1) * (fun _ ↦ (1 : ℝ)) (x 2) := by
      ext x; ring
    rw [h, integral_unitCube_prod (fun t ↦ t) (fun t ↦ t) (fun _ ↦ 1)]; simp
  | 1, 2 =>
    have h : (fun x : Vec3 ↦ x 1 * x 2) =
        fun x ↦ (fun _ ↦ (1 : ℝ)) (x 0) * (fun t ↦ t) (x 1) * (fun t ↦ t) (x 2) := by
      ext x; ring
    rw [h, integral_unitCube_prod (fun _ ↦ 1) (fun t ↦ t) (fun t ↦ t)]; simp
  | 2, 0 =>
    have h : (fun x : Vec3 ↦ x 2 * x 0) =
        fun x ↦ (fun t ↦ t) (x 0) * (fun _ ↦ (1 : ℝ)) (x 1) * (fun t ↦ t) (x 2) := by
      ext x; ring
    rw [h, integral_unitCube_prod (fun t ↦ t) (fun _ ↦ 1) (fun t ↦ t)]; simp
  | 2, 1 =>
    have h : (fun x : Vec3 ↦ x 2 * x 1) =
        fun x ↦ (fun _ ↦ (1 : ℝ)) (x 0) * (fun t ↦ t) (x 1) * (fun t ↦ t) (x 2) := by
      ext x; ring
    rw [h, integral_unitCube_prod (fun _ ↦ 1) (fun t ↦ t) (fun t ↦ t)]; simp

private lemma integrableOn_unitCube_coord_mul (i j : Fin 3) :
    IntegrableOn (fun x : Vec3 ↦ x i * x j) (planarSlabSet (boxDomain2D 1)) volume :=
  ((continuous_apply i).mul (continuous_apply j)).continuousOn.integrableOn_compact
    unitCubeSet_isCompact

private lemma unitCubeMeasure_centerOfMass : centerOfMass unitCubeMeasure = 0 := by
  have hx : Integrable (fun x : Vec3 ↦ x) unitCubeMeasure := by
    rw [unitCubeMeasure_eq_restrict]
    exact continuous_id.continuousOn.integrableOn_compact unitCubeSet_isCompact
  ext j
  change (unitCubeMeasure.real Set.univ)⁻¹ *
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)
      (∫ x, x ∂unitCubeMeasure) = 0
  rw [← ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) hx,
    unitCubeMeasure_eq_restrict]
  simp only [ContinuousLinearMap.proj_apply, integral_unitCube_coord, mul_zero]

private lemma unitCubeMeasure_inertiaTensor :
    inertiaTensor unitCubeMeasure = (16 / 3 : ℝ) • (1 : Mat3) := by
  have hM : 0 < unitCubeMeasure.real Set.univ := by rw [unitCubeMeasure_real_univ]; norm_num
  ext i j
  rw [inertiaTensor_apply_eq_integral hM, unitCubeMeasure_centerOfMass,
    unitCubeMeasure_eq_restrict]
  match i, j with
  | 0, 0 =>
    have h : (fun x : Vec3 ↦ inertiaIntegrand x 0 0 0) =
        fun x ↦ x 1 * x 1 + x 2 * x 2 := by
      ext x
      simp [inertiaIntegrand_def, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]
      ring
    rw [h, integral_add (integrableOn_unitCube_coord_mul 1 1)
        (integrableOn_unitCube_coord_mul 2 2),
      integral_unitCube_coord_sq 1, integral_unitCube_coord_sq 2]
    simp; norm_num
  | 0, 1 =>
    have h : (fun x : Vec3 ↦ inertiaIntegrand x 0 0 1) = fun x ↦ -(x 0 * x 1) := by
      ext x; simp [inertiaIntegrand_def, Matrix.vecMulVec_apply]
    rw [h, integral_neg, integral_unitCube_coord_mul_ne (by decide)]; simp
  | 0, 2 =>
    have h : (fun x : Vec3 ↦ inertiaIntegrand x 0 0 2) = fun x ↦ -(x 0 * x 2) := by
      ext x; simp [inertiaIntegrand_def, Matrix.vecMulVec_apply]
    rw [h, integral_neg, integral_unitCube_coord_mul_ne (by decide)]; simp
  | 1, 0 =>
    have h : (fun x : Vec3 ↦ inertiaIntegrand x 0 1 0) = fun x ↦ -(x 1 * x 0) := by
      ext x; simp [inertiaIntegrand_def, Matrix.vecMulVec_apply]
    rw [h, integral_neg, integral_unitCube_coord_mul_ne (by decide)]; simp
  | 1, 1 =>
    have h : (fun x : Vec3 ↦ inertiaIntegrand x 0 1 1) =
        fun x ↦ x 0 * x 0 + x 2 * x 2 := by
      ext x
      simp [inertiaIntegrand_def, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]
      ring
    rw [h, integral_add (integrableOn_unitCube_coord_mul 0 0)
        (integrableOn_unitCube_coord_mul 2 2),
      integral_unitCube_coord_sq 0, integral_unitCube_coord_sq 2]
    simp; norm_num
  | 1, 2 =>
    have h : (fun x : Vec3 ↦ inertiaIntegrand x 0 1 2) = fun x ↦ -(x 1 * x 2) := by
      ext x; simp [inertiaIntegrand_def, Matrix.vecMulVec_apply]
    rw [h, integral_neg, integral_unitCube_coord_mul_ne (by decide)]; simp
  | 2, 0 =>
    have h : (fun x : Vec3 ↦ inertiaIntegrand x 0 2 0) = fun x ↦ -(x 2 * x 0) := by
      ext x; simp [inertiaIntegrand_def, Matrix.vecMulVec_apply]
    rw [h, integral_neg, integral_unitCube_coord_mul_ne (by decide)]; simp
  | 2, 1 =>
    have h : (fun x : Vec3 ↦ inertiaIntegrand x 0 2 1) = fun x ↦ -(x 2 * x 1) := by
      ext x; simp [inertiaIntegrand_def, Matrix.vecMulVec_apply]
    rw [h, integral_neg, integral_unitCube_coord_mul_ne (by decide)]; simp
  | 2, 2 =>
    have h : (fun x : Vec3 ↦ inertiaIntegrand x 0 2 2) =
        fun x ↦ x 0 * x 0 + x 1 * x 1 := by
      ext x
      simp [inertiaIntegrand_def, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]
    rw [h, integral_add (integrableOn_unitCube_coord_mul 0 0)
        (integrableOn_unitCube_coord_mul 1 1),
      integral_unitCube_coord_sq 0, integral_unitCube_coord_sq 1]
    simp; norm_num

private lemma inv_smul_one_mat3 {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Mat3))⁻¹ = c⁻¹ • (1 : Mat3) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Counterexample to `eq:omegaalpha` (`main.tex:1338`): on the unit cube
$\mu = \mathrm{planarSlabMeasure}(\mathrm{boxDomain2D}\ 1)$ of mass $M = 8 \neq 1$ with
$\alpha = 1$ and solid-rotation field $\mathbf{v}(\mathbf{x}) = (0, 0, 1) \times \mathbf{x}$, the
unscaled formula yields $\boldsymbol{\omega}_{\mathrm{unscaled}} = (0, 0, \frac{32}{11}) \neq
(0, 0, 1) = \boldsymbol{\omega}_1$, which fails to minimize the $H^1$ objective. -/
theorem errata_appendixG_unscaled_not_minimizer :
    let μ := planarSlabMeasure (boxDomain2D 1)
    let v : Vec3 → Vec3 := fun x ↦ ![0, 0, 1] ⨯₃ x
    unscaledOptimalAngularVelAlpha μ 1 v ≠ optimalAngularVelAlpha μ 1 v ∧
    sobolevNormSq μ 1 (fun _ ↦ 0) 1
      (fun x ↦ v x - rigidBodyVel (centerOfMass μ) (meanVel μ v)
        (optimalAngularVelAlpha μ 1 v) x) <
    sobolevNormSq μ 1 (fun _ ↦ 0) 1
      (fun x ↦ v x - rigidBodyVel (centerOfMass μ) (meanVel μ v)
        (unscaledOptimalAngularVelAlpha μ 1 v) x) := by
  dsimp only
  rw [show planarSlabMeasure (boxDomain2D 1) = unitCubeMeasure from rfl]
  let μ := unitCubeMeasure
  let v : Vec3 → Vec3 := fun x ↦ ![0, 0, 1] ⨯₃ x
  have hM_val : μ.real Set.univ = 8 := unitCubeMeasure_real_univ
  have hM : 0 < μ.real Set.univ := by rw [hM_val]; norm_num
  have hxbar : centerOfMass μ = 0 := unitCubeMeasure_centerOfMass
  have hTheta_val : inertiaTensor μ = (16 / 3 : ℝ) • (1 : Mat3) := unitCubeMeasure_inertiaTensor
  have hμ_eq : μ = volume.restrict (planarSlabSet (boxDomain2D 1)) := unitCubeMeasure_eq_restrict
  have : IsFiniteMeasure μ := ⟨by
    rw [hμ_eq, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact unitCubeSet_isCompact.measure_lt_top⟩
  have hv_eq_rb : v = rigidBodyVel 0 0 ![0, 0, 1] := by
    ext x i; simp [v, rigidBodyVel_def]
  have hv_smooth : ContDiff ℝ (max 1 1) v := by
    rw [hv_eq_rb]; exact contDiff_rigidBodyVel 0 0 ![0, 0, 1]
  have hv_cont : Continuous v := hv_smooth.continuous
  have hvInt : Integrable v μ := by
    rw [hμ_eq]; exact hv_cont.continuousOn.integrableOn_compact unitCubeSet_isCompact
  have hvbar : meanVel μ v = 0 := by
    ext j
    change (μ.real Set.univ)⁻¹ *
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) (∫ x, v x ∂μ) = 0
    rw [← ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) hvInt, hμ_eq]
    simp only [ContinuousLinearMap.proj_apply]
    have hz : ∫ x in planarSlabSet (boxDomain2D 1), v x j = 0 := by
      match j with
      | 0 =>
        have h0 : (fun x : Vec3 ↦ v x 0) = fun x ↦ -x 1 := by
          ext x; simp [v, cross_apply]
        rw [h0, integral_neg, integral_unitCube_coord, neg_zero]
      | 1 =>
        have h1 : (fun x : Vec3 ↦ v x 1) = fun x ↦ x 0 := by
          ext x; simp [v, cross_apply]
        rw [h1, integral_unitCube_coord]
      | 2 =>
        have h2 : (fun x : Vec3 ↦ v x 2) = fun _ ↦ 0 := by
          ext x; simp [v, cross_apply]
        rw [h2, integral_zero]
    rw [hz, mul_zero]
  have hCurl : vecCurl v = fun _ ↦ ![0, 0, 2] := by
    ext x i
    rw [hv_eq_rb, vecCurl_rigidBodyVel]
    match i with
    | 0 | 1 | 2 => simp
  have hRHS : massAvg μ (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v) +
      (1 : ℝ) • vecCurl v x) = ![0, 0, 8 / 3] := by
    have hfun : (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v) +
        (1 : ℝ) • vecCurl v x) =
        fun x ↦ inertiaIntegrand x (centerOfMass μ) *ᵥ ![0, 0, 1] + (![0, 0, 2] : Vec3) := by
      ext x i
      rw [hxbar, hvbar, hCurl, inertiaIntegrand_mulVec]
      simp [v]
    rw [hfun]
    have hp0 : Integrable
        (fun x : Vec3 ↦ inertiaIntegrand x (centerOfMass μ) *ᵥ ![0, 0, 1]) μ := by
      rw [hxbar, hμ_eq]
      have hsimp : (fun x : Vec3 ↦ inertiaIntegrand x 0 *ᵥ ![0, 0, 1]) =
          fun x ↦ ![-(x 0 * x 2), -(x 1 * x 2), x 0 * x 0 + x 1 * x 1] := by
        ext x k
        match k with
        | 0 => simp [inertiaIntegrand_def, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
            Fin.sum_univ_three]
        | 1 => simp [inertiaIntegrand_def, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
            Fin.sum_univ_three]
        | 2 => simp [inertiaIntegrand_def, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
            Fin.sum_univ_three]
      rw [hsimp]
      have hc : Continuous
          (fun x : Vec3 ↦ ![-(x 0 * x 2), -(x 1 * x 2), x 0 * x 0 + x 1 * x 1]) := by
        rw [continuous_pi_iff]
        intro k
        match k with
        | 0 => change Continuous (fun x : Vec3 ↦ -(x 0 * x 2)); fun_prop
        | 1 => change Continuous (fun x : Vec3 ↦ -(x 1 * x 2)); fun_prop
        | 2 => change Continuous (fun x : Vec3 ↦ x 0 * x 0 + x 1 * x 1); fun_prop
      exact hc.continuousOn.integrableOn_compact unitCubeSet_isCompact
    have h_int_vec : Integrable (fun x : Vec3 ↦
        inertiaIntegrand x (centerOfMass μ) *ᵥ ![0, 0, 1] + (![0, 0, 2] : Vec3)) μ :=
      hp0.add (integrable_const _)
    ext i
    change (μ.real Set.univ)⁻¹ *
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)
        (∫ x, (inertiaIntegrand x (centerOfMass μ) *ᵥ ![0, 0, 1] +
          (![0, 0, 2] : Vec3)) ∂μ) =
      (![0, 0, 8 / 3] : Vec3) i
    rw [← ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) h_int_vec]
    simp only [ContinuousLinearMap.proj_apply, Pi.add_apply]
    have hp1 : Integrable (fun x ↦ (inertiaIntegrand x (centerOfMass μ) *ᵥ ![0, 0, 1]) i) μ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).integrable_comp hp0
    rw [integral_add hp1 (integrable_const _), integral_const]
    have hmul : (fun x : Vec3 ↦ (inertiaIntegrand x (centerOfMass μ) *ᵥ ![0, 0, 1]) i) =
        fun x ↦ inertiaIntegrand x (centerOfMass μ) i 2 := by
      ext x
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hmul, ← inertiaTensor_apply_eq_integral hM, hTheta_val, hM_val]
    match i with
    | 0 | 1 => simp
    | 2 => simp; norm_num
  have hOpt : optimalAngularVelAlpha μ 1 v = ![0, 0, 1] := by
    rw [optimalAngularVelAlpha_def, hRHS, inertiaTensorAlpha_def, hTheta_val, hM_val]
    have hmat : (16 / 3 : ℝ) • (1 : Mat3) + (2 * 8 * 1 : ℝ) • (1 : Mat3) =
        (64 / 3 : ℝ) • (1 : Mat3) := by
      rw [← add_smul]; norm_num
    rw [hmat, inv_smul_one_mat3 (by norm_num)]
    ext i
    match i with
    | 0 | 1 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    | 2 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hUnscaled : unscaledOptimalAngularVelAlpha μ 1 v = ![0, 0, 32 / 11] := by
    rw [unscaledOptimalAngularVelAlpha_def, hRHS, unscaledInertiaTensorAlpha_def, hTheta_val,
      hM_val]
    have hmat : (16 / 3 : ℝ) • (1 : Mat3) + (2 * 1 : ℝ) • (1 : Mat3) =
        (22 / 3 : ℝ) • (1 : Mat3) := by
      rw [← add_smul]; norm_num
    rw [hmat, inv_smul_one_mat3 (by norm_num)]
    ext i
    match i with
    | 0 | 1 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    | 2 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hne : unscaledOptimalAngularVelAlpha μ 1 v ≠ optimalAngularVelAlpha μ 1 v := by
    rw [hUnscaled, hOpt]
    intro heq
    have h2 := congr_fun heq 2
    simp at h2
    norm_num at h2
  have hThetaPos : (inertiaTensor μ).PosDef := by
    rw [hTheta_val]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun ω hω ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      refine mul_pos (by norm_num : (0 : ℝ) < 16 / 3) ?_
      simp only [dotProduct, Fin.sum_univ_three]
      by_contra hle
      push Not at hle
      apply hω
      ext i
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1), sq_nonneg (ω 2)]
  have hx : Integrable (fun x : Vec3 ↦ x) μ := by
    rw [hμ_eq]; exact continuous_id.continuousOn.integrableOn_compact unitCubeSet_isCompact
  have hvSq : Integrable (fun x ↦ v x ⬝ᵥ v x) μ := by
    rw [hμ_eq]
    exact (hv_cont.dotProduct hv_cont).continuousOn.integrableOn_compact unitCubeSet_isCompact
  have hThetaInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ := by
    intro i j
    rw [hxbar, hμ_eq]
    have hsimp : (fun x : Vec3 ↦ inertiaIntegrand x 0 i j) =
        fun x ↦ (if i = j then x 0 * x 0 + x 1 * x 1 + x 2 * x 2 else 0) - x i * x j := by
      ext x
      simp [inertiaIntegrand_def, dotProduct, Fin.sum_univ_three, Matrix.vecMulVec_apply,
        Matrix.one_apply]
    rw [hsimp]
    refine Integrable.sub ?_ (integrableOn_unitCube_coord_mul i j)
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact ((integrableOn_unitCube_coord_mul 0 0).add (integrableOn_unitCube_coord_mul 1 1)).add
        (integrableOn_unitCube_coord_mul 2 2)
    · simp only [hij, ↓reduceIte]
      exact integrableOn_zero
  have hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ := by
    rw [hxbar, hvbar, hμ_eq]
    have hsimp : (fun x : Vec3 ↦ (x - 0) ⨯₃ (v x - 0)) =
        fun x ↦ ![-(x 0 * x 2), -(x 1 * x 2), x 0 * x 0 + x 1 * x 1] := by
      ext x i
      match i with
      | 0 | 1 => simp [v, cross_apply]; ring
      | 2 => simp [v, cross_apply]
    rw [hsimp]
    have hc : Continuous (fun x : Vec3 ↦ ![-(x 0 * x 2), -(x 1 * x 2), x 0 * x 0 + x 1 * x 1]) := by
      rw [continuous_pi_iff]
      intro i
      match i with
      | 0 => change Continuous (fun x : Vec3 ↦ -(x 0 * x 2)); fun_prop
      | 1 => change Continuous (fun x : Vec3 ↦ -(x 1 * x 2)); fun_prop
      | 2 => change Continuous (fun x : Vec3 ↦ x 0 * x 0 + x 1 * x 1); fun_prop
    exact hc.continuousOn.integrableOn_compact unitCubeSet_isCompact
  have hGradSq : Integrable (fun x ↦ frobeniusNormSq (velGrad v x)) μ := by
    have hvg : (fun x ↦ frobeniusNormSq (velGrad v x)) =
        fun _ ↦ frobeniusNormSq (TauCeti.crossProductMatrix ℝ ![0, 0, 1]) := by
      ext x; rw [hv_eq_rb, velGrad_rigidBodyVel]
    rw [hvg]
    exact integrable_const _
  have hCurlInt : Integrable (vecCurl v) μ := by
    rw [hCurl]
    exact integrable_const _
  refine ⟨hne, lt_of_le_of_ne ?_ ?_⟩
  · exact sobolevNormSq_sub_rigidBodyVel_min hM (by norm_num : (0 : ℝ) ≤ 1) (fun _ ↦ 0) 1
      hThetaPos hx hvInt hvSq hThetaInt hCrossInt hGradSq hCurlInt hv_smooth
      (centerOfMass μ) (meanVel μ v) (unscaledOptimalAngularVelAlpha μ 1 v)
  · intro heq
    have hiff := (sobolevNormSq_sub_rigidBodyVel_eq_min_iff hM (by norm_num : (0 : ℝ) ≤ 1)
      (fun _ ↦ 0) 1 hThetaPos hx hvInt hvSq hThetaInt hCrossInt hGradSq hCurlInt hv_smooth
      (centerOfMass μ) (meanVel μ v) (unscaledOptimalAngularVelAlpha μ 1 v)).mp heq.symm
    exact hne hiff.1

/-- Sharp repair for Appendix G (`eq:omegaalpha`): with the mass-scaled regularized inertia tensor
$\boldsymbol{\Theta}_\alpha = \boldsymbol{\Theta} + 2M\alpha\mathbf{I}$ (`inertiaTensorAlpha`),
`optimalAngularVelAlpha μ α v` achieves the unique global minimum of the generalized $H^k$
Sobolev objective `sobolevNormSq μ α β k` for all $M > 0$, $\alpha \ge 0$, and $k \ge 1$. -/
theorem errata_appendixG_repair {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    {α : ℝ} (hα : 0 ≤ α) (β : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (hTheta : (inertiaTensor μ).PosDef)
    (hx : Integrable (fun x : Vec3 ↦ x) μ) {v : Vec3 → Vec3}
    (hvInt : Integrable v μ) (hvSq : Integrable (fun x ↦ v x ⬝ᵥ v x) μ)
    (hThetaInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hGradSq : Integrable (fun x ↦ frobeniusNormSq (velGrad v x)) μ)
    (hCurlInt : Integrable (vecCurl v) μ)
    (hvSmooth : ContDiff ℝ k v) :
    inertiaTensorAlpha μ α = inertiaTensor μ + (2 * μ.real Set.univ * α) • (1 : Mat3) ∧
    (∀ xA uA ω : Vec3,
      sobolevNormSq μ α β k (fun x ↦ v x -
        rigidBodyVel (centerOfMass μ) (meanVel μ v) (optimalAngularVelAlpha μ α v) x) ≤
      sobolevNormSq μ α β k (fun x ↦ v x - rigidBodyVel xA uA ω x)) ∧
    (∀ xA uA ω : Vec3,
      sobolevNormSq μ α β k (fun x ↦ v x - rigidBodyVel xA uA ω x) =
        sobolevNormSq μ α β k (fun x ↦ v x -
          rigidBodyVel (centerOfMass μ) (meanVel μ v) (optimalAngularVelAlpha μ α v) x) ↔
        ω = optimalAngularVelAlpha μ α v ∧
          rigidBodyVel xA uA ω =
            rigidBodyVel (centerOfMass μ) (meanVel μ v) (optimalAngularVelAlpha μ α v)) := by
  have hvSmooth' : ContDiff ℝ (max 1 k) v := by
    rwa [show max (1 : WithTop ℕ∞) k = k from max_eq_right (by exact_mod_cast hk)]
  exact ⟨inertiaTensorAlpha_def μ α,
    sobolevNormSq_sub_rigidBodyVel_min hM hα β k hTheta hx hvInt hvSq hThetaInt hCrossInt
      hGradSq hCurlInt hvSmooth',
    sobolevNormSq_sub_rigidBodyVel_eq_min_iff hM hα β k hTheta hx hvInt hvSq hThetaInt hCrossInt
      hGradSq hCurlInt hvSmooth'⟩

/-! ### 3. Erratum 3: Beltrami ABC Flow Helicity Identity (`main.tex:991–992`) -/

/-- Counterexample to the ABC-flow helicity claim in Section 4.2 (`main.tex:991–992`): for the
Beltrami ABC flow with $A = B = C = 1$ at $\mathbf{x} = \mathbf{0}$, one has
$\nabla \times \mathbf{v}(\mathbf{0}) = \mathbf{v}(\mathbf{0}) = (1, 1, 1)$, so
$E(\mathbf{0}) = \frac{3}{2}$ and $H(\mathbf{0}) = 9 \neq 3 = 2E(\mathbf{0})$. -/
theorem errata_beltrami_helicity_ne_two_energy :
    let v : Vec3 → Vec3 := fun x ↦
      ![Real.sin (x 2) + Real.cos (x 1),
        Real.sin (x 0) + Real.cos (x 2),
        Real.sin (x 1) + Real.cos (x 0)]
    vecCurl v 0 = v 0 ∧
    kineticEnergy v 0 = 3 / 2 ∧
    helicity v 0 = 9 ∧
    helicity v 0 ≠ 2 * kineticEnergy v 0 := by
  dsimp only
  let v : Vec3 → Vec3 := fun x ↦
    ![Real.sin (x 2) + Real.cos (x 1),
      Real.sin (x 0) + Real.cos (x 2),
      Real.sin (x 1) + Real.cos (x 0)]
  have hv : v = abcVel 1 1 1 := by
    ext x i
    match i with
    | 0 | 1 | 2 => simp [v]
  have hCurl : vecCurl v 0 = v 0 := by
    rw [hv, vecCurl_abcVel]
  have hE : kineticEnergy v 0 = 3 / 2 := by
    simp only [kineticEnergy_apply, v, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val, Pi.zero_apply, Real.sin_zero, Real.cos_zero]
    norm_num
  have hH : helicity v 0 = 9 := by
    rw [helicity_apply, hCurl]
    simp only [v, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val, Pi.zero_apply, Real.sin_zero, Real.cos_zero]
    norm_num
  refine ⟨hCurl, hE, hH, ?_⟩
  rw [hH, hE]
  norm_num

/-- Sharp repair for Section 4.2 (`main.tex:991–992`): with $H = |\mathbf{v} \cdot
(\nabla \times \mathbf{v})|^2$ (`eq:objectivized scalars`), any Beltrami field satisfying
$\nabla \times \mathbf{v}(\mathbf{x}) = \mathbf{v}(\mathbf{x})$ satisfies
$H(\mathbf{x}) = 4 E(\mathbf{x})^2$ (while $\mathcal{E}(\mathbf{x}) = 2 E(\mathbf{x})$). -/
theorem errata_beltrami_helicity_eq_four_energy_sq (v : Vec3 → Vec3) (x : Vec3)
    (hCurl : vecCurl v x = v x) :
    helicity v x = 4 * kineticEnergy v x ^ 2 := by
  simp only [helicity_apply, kineticEnergy_apply, hCurl]
  ring

/-! ### 4. Erratum 4: ABC Flow Deformation Velocity Sign Reversal (`main.tex:973–982`) -/

/-- Counterexample to the printed ABC deformation velocity formula (`main.tex:974–981`): for
$A = B = C = 1$ at $\mathbf{x} = (0, 1, 0)^T$, subtracting
$\frac{3}{2\pi^2}(B x_2 - A x_3,\, C x_3 - B x_1,\, A x_1 - C x_2)^T$ (using 1-indexed
coordinates $x_1, x_2, x_3$) reverses the sign of $\boldsymbol{\omega} \times \mathbf{x}$ and
therefore disagrees with `deformationVel cubeMeasure3D (abcVel 1 1 1) x`. -/
theorem errata_abc_vd_printed_ne :
    let x : Vec3 := ![0, 1, 0]
    abcVel 1 1 1 x -
        (3 / (2 * Real.pi ^ 2)) •
          ![1 * x 1 - 1 * x 2, 1 * x 2 - 1 * x 0, 1 * x 0 - 1 * x 1] ≠
      deformationVel cubeMeasure3D (abcVel 1 1 1) x := by
  dsimp only
  rw [deformationVel_abcVel]
  intro heq
  have h0 := congr_fun heq 0
  simp only [abcVel_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0
  have hinv : 0 < 3 / (2 * Real.pi ^ 2) := by
    have := Real.pi_pos
    positivity
  linarith

/-- Sharp repair for the ABC deformation velocity (`main.tex:973–982`): reversing the subtraction
sign to addition restores the exact identity
$\mathbf{v}_d = \mathbf{v} - \boldsymbol{\omega} \times \mathbf{x}$ on $U = [-\pi, \pi]^3$ for
all $A, B, C \in \mathbb{R}$ and $\mathbf{x} \in \mathbb{R}^3$. -/
theorem errata_abc_vd_repair (A B C : ℝ) (x : Vec3) :
    deformationVel cubeMeasure3D (abcVel A B C) x =
      abcVel A B C x +
        (3 / (2 * Real.pi ^ 2)) •
          ![B * x 1 - A * x 2, C * x 2 - B * x 0, A * x 0 - C * x 1] := by
  rw [deformationVel_abcVel]
  ext i
  match i with
  | 0 | 1 | 2 => simp [abcVel_def]; ring

/-! ### 5. Erratum 5: Appendix F Vector Triple Product Sign (`main.tex:1292–1298`) -/

/-- Counterexample to the printed `+` sign in Appendix F (`main.tex:1293` and
`eq:rigidbody omega`, `main.tex:1297`): at $\mathbf{x} = (1, 0, 0)^T$, $\bar{\mathbf{x}} =
\mathbf{0}$, and $\mathbf{p} = (1, 0, 0)^T$, the printed `+` form evaluates to $(2, 0, 0)^T$
whereas $(\mathbf{x} - \bar{\mathbf{x}}) \times (\mathbf{p} \times (\mathbf{x} - \bar{\mathbf{x}}))
= \mathbf{0}$. -/
theorem errata_appendixF_plus_ne :
    let x : Vec3 := ![1, 0, 0]
    let xBar : Vec3 := 0
    let p : Vec3 := ![1, 0, 0]
    ((x - xBar) ⬝ᵥ (x - xBar)) • p + Matrix.vecMulVec (x - xBar) (x - xBar) *ᵥ p ≠
      (x - xBar) ⨯₃ (p ⨯₃ (x - xBar)) := by
  dsimp only
  intro heq
  have h0 := congr_fun heq 0
  simp only [sub_zero, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0
  norm_num at h0

/-- Sharp repair for Appendix F (`main.tex:1292–1298`): by the BAC-CAB identity, the triple
product carries a `-` sign and equals `inertiaIntegrand x xBar *ᵥ p`, giving
$\boldsymbol{\Theta}^{-1}\boldsymbol{\Theta}\mathbf{p} = \mathbf{p}$ on line 1298. -/
theorem errata_appendixF_repair (x xBar p : Vec3) :
    (x - xBar) ⨯₃ (p ⨯₃ (x - xBar)) =
      ((x - xBar) ⬝ᵥ (x - xBar)) • p - Matrix.vecMulVec (x - xBar) (x - xBar) *ᵥ p ∧
    (x - xBar) ⨯₃ (p ⨯₃ (x - xBar)) = inertiaIntegrand x xBar *ᵥ p := by
  refine ⟨?_, (inertiaIntegrand_mulVec x xBar p).symm⟩
  rw [← inertiaIntegrand_mulVec, inertiaIntegrand_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]

end Papers.arxiv_2212_06617
