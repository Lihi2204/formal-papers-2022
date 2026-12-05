module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Samuel, "Born-Oppenheimer and the
   Geometry of Ray Space", arXiv:2208.03001 (v1), https://arxiv.org/abs/2208.03001v1, DOI:
   https://doi.org/10.1088/1751-8121/aca63b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2208_03001.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Isolating Geometric Effects, Earnshaw's Theorem, Wing's Theorem, and Scaling Laws

This module formalizes Section 5 and the general no-go and scaling theory of Section 7 of
Joseph Samuel, *Born-Oppenheimer and the Geometry of Ray Space: an application to cold atoms*
(`arXiv:2208.03001v1`).

## Main declarations

* `Papers.arxiv_2208_03001.slowmode_sign_discrepancy`: exhibits the sign discrepancy between
  `(\nabla_i - A_i)^2` in eq. `(slowmodehamiltonian)` and `(\nabla_i + A_i)^2` in eq. `(first)`.
* `Papers.arxiv_2208_03001.unitVec_unidirectional`,
  `Papers.arxiv_2208_03001.geomScalarPotentialBloch_unidirectional`,
  `Papers.arxiv_2208_03001.exists_const_groundState_unidirectional`: Section 5 Example 1
  (unidirectional magnetic field isolating `V_dyn`).
* `Papers.arxiv_2208_03001.ex2Field`, `ex2GroundState`, `norm_ex2Field`, `divergence_ex2Field`,
  `geomScalarPotentialBloch_ex2Field`, `pauliHam_ex2GroundState`, `berryConnection_ex2GroundState`,
  `berryPhase_ex2GroundState`, `berryPhase_ex2GroundState_nonzero`,
  `berryCurvature_ex2GroundState_zero`: Section 5 Example 2 (helical field isolating `A_geom`,
  with vanishing local curvature `F = dA = 0` on `ℝ³` and nonzero `2π`-periodic Berry holonomy).
* `Papers.arxiv_2208_03001.ex3_literal_pauli_mismatch`,
  `Papers.arxiv_2208_03001.ex3_literal_ket_is_excited_state`, `ex3RepairedField`,
  `ex3GroundState`, `ex3_repaired_field`: Section 5 Example 3 (axis-swap and ground-state
  corrections isolating `V_geom = (ħ² / (8m)) (a'(y))² ≥ 0`).
* `Papers.arxiv_2208_03001.earnshaw_no_strictLocalMin`, `earnshaw_no_strictLocalMax`,
  `laplacian_norm_harmonic_eq`, `wing_laplacian_dynPotential_nonpos`, `wing_no_strictLocalMin`:
  Section 7 Earnshaw's and Wing's no-trapping theorems.
* `Papers.arxiv_2208_03001.scaling_spatial_dynPotential`,
  `Papers.arxiv_2208_03001.scaling_spatial_geomPotentialBloch`,
  `Papers.arxiv_2208_03001.scaling_field_magnitude`: Section 7 spatial and amplitude scaling
  laws (`1 / f²` vs `c`).

## Source correspondence

Corresponds to Section 5 (`mainclean.tex:382-435`) and Section 7 (`mainclean.tex:513-529`,
`583-588`).

## Formalization Notes

Documents and resolves the sign discrepancy in eq. `(slowmodehamiltonian)` (`mainclean.tex:386`
vs `273`) and the Pauli-component swap and excited-state sign in Section 5 Example 3
(`mainclean.tex:415-432`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_03001

open Complex InnerProductSpace Laplacian Matrix
open scoped ComplexConjugate Gradient InnerProductSpace Topology

section Helpers

private lemma partialDeriv_const {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (c : F) (R : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun _ ↦ c) R = 0 := by
  simp [partialDeriv_def]

private lemma partialDeriv_congr_nhds {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : EuclideanSpace ℝ (Fin d) → F} (i : Fin d)
    {R : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[𝓝 R] g) :
    partialDeriv i f R = partialDeriv i g R := by
  rw [partialDeriv_def, partialDeriv_def, h.fderiv_eq]

private lemma partialDeriv_comp_coord {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {g' : F} (k i : Fin d) {R : EuclideanSpace ℝ (Fin d)}
    (hg : HasDerivAt g g' (R k)) :
    partialDeriv i (fun x ↦ g (x k)) R = if i = k then g' else 0 := by
  have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ x k)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) k) R :=
    PiLp.hasFDerivAt_apply 2 R k
  have hcomp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ g (x k))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g').comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) k)) R :=
    hg.hasFDerivAt.comp R hproj
  rw [partialDeriv_def, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik, Ne.symm hik]

private lemma partialDeriv_comp_coord_ne {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : ℝ → F) {k i : Fin d} (hik : i ≠ k)
    (R : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun x ↦ g (x k)) R = 0 := by
  by_cases hf : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ g (x k)) R
  · have hb : HasDerivAt (fun t : ℝ ↦ R + t • EuclideanSpace.basisFun (Fin d) ℝ i)
        (EuclideanSpace.basisFun (Fin d) ℝ i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.basisFun (Fin d) ℝ i)).const_add R
    have hR : R + (0 : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i = R := by simp
    have hcomp := (hR.symm ▸ hf.hasFDerivAt).comp_hasDerivAt 0 hb
    dsimp only [Function.comp_def] at hcomp
    have hconst : (fun t : ℝ ↦ g ((R + t • EuclideanSpace.basisFun (Fin d) ℝ i) k)) =
        fun _ ↦ g (R k) := funext fun t ↦ by simp [EuclideanSpace.basisFun_apply, hik.symm]
    rw [partialDeriv_def]; rw [hconst] at hcomp; rw [hR] at hcomp
    exact hcomp.unique (hasDerivAt_const 0 (g (R k)))
  · rw [partialDeriv_def, fderiv_zero_of_not_differentiableAt hf, zero_apply]

private lemma hasDerivAt_toLp_fin2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₀ f₁ : ℝ → F} {f₀' f₁' : F} {y : ℝ}
    (h₀ : HasDerivAt f₀ f₀' y) (h₁ : HasDerivAt f₁ f₁' y) :
    HasDerivAt (fun t : ℝ ↦ !₂[f₀ t, f₁ t]) !₂[f₀', f₁'] y := by
  have hpi : HasDerivAt (fun t : ℝ ↦ ![f₀ t, f₁ t]) ![f₀', f₁'] y := by
    rw [hasDerivAt_pi]; intro j; fin_cases j <;> simpa using ‹_›
  exact (PiLp.hasFDerivAt_toLp 2 ![f₀ y, f₁ y]).comp_hasDerivAt y hpi

private lemma hasDerivAt_toLp_fin3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₀ f₁ f₂ : ℝ → F} {f₀' f₁' f₂' : F} {y : ℝ}
    (h₀ : HasDerivAt f₀ f₀' y) (h₁ : HasDerivAt f₁ f₁' y) (h₂ : HasDerivAt f₂ f₂' y) :
    HasDerivAt (fun t : ℝ ↦ !₂[f₀ t, f₁ t, f₂ t]) !₂[f₀', f₁', f₂'] y := by
  have hpi : HasDerivAt (fun t : ℝ ↦ ![f₀ t, f₁ t, f₂ t]) ![f₀', f₁', f₂'] y := by
    rw [hasDerivAt_pi]; intro j; fin_cases j <;> simpa using ‹_›
  exact (PiLp.hasFDerivAt_toLp 2 ![f₀ y, f₁ y, f₂ y]).comp_hasDerivAt y hpi

private lemma norm_eq_of_norm_sq {E : Type*} [SeminormedAddCommGroup E] {x : E} {r : ℝ}
    (hr : 0 ≤ r) (h : ‖x‖ ^ 2 = r ^ 2) : ‖x‖ = r := by nlinarith [norm_nonneg x]

private lemma norm_fin3_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_fin2_complex_sq (u : EuclideanSpace ℂ (Fin 2)) :
    ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

end Helpers

section SlowModeSignDiscrepancy

/-- **Section 5 equation `(slowmodehamiltonian)` sign discrepancy (`mainclean.tex:386` vs `273`)**:
Because the Berry connection `Aᵢ = ⟨e₊ | ∂ᵢ e₊⟩` is purely imaginary (anti-Hermitian), the
minimal-coupling operator `(∂ᵢ - Aᵢ)²` written at line 386 does not coincide with `(∂ᵢ + Aᵢ)²`
derived at line 273. We exhibit a smooth wave function `ξ` and a purely imaginary connection `A`
for which both the `i = 1` component and the full spatial sum differ at the origin. -/
theorem slowmode_sign_discrepancy :
    ∃ (ξ : EuclideanSpace ℝ (Fin 3) → ℂ) (A : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) ξ ∧
      (∀ i R, (A i R).re = 0) ∧
      ∃ R : EuclideanSpace ℝ (Fin 3),
        (partialDeriv 1 (fun x ↦ partialDeriv 1 ξ x - A 1 x * ξ x) R -
          A 1 R * (partialDeriv 1 ξ R - A 1 R * ξ R)) ≠
        (partialDeriv 1 (fun x ↦ partialDeriv 1 ξ x + A 1 x * ξ x) R +
          A 1 R * (partialDeriv 1 ξ R + A 1 R * ξ R)) ∧
        (∑ i : Fin 3,
          (partialDeriv i (fun x ↦ partialDeriv i ξ x - A i x * ξ x) R -
            A i R * (partialDeriv i ξ R - A i R * ξ R))) ≠
        (∑ i : Fin 3,
          (partialDeriv i (fun x ↦ partialDeriv i ξ x + A i x * ξ x) R +
            A i R * (partialDeriv i ξ R + A i R * ξ R))) := by
  let ξ : EuclideanSpace ℝ (Fin 3) → ℂ := fun R ↦ Complex.exp (Complex.I * (R 1 : ℂ))
  let A : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ := fun i _ ↦ if i = 1 then Complex.I else 0
  have hξ : ContDiff ℝ (⊤ : ℕ∞) ξ := Complex.contDiff_exp.comp (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).contDiff))
  have hA : ∀ i R, (A i R).re = 0 := fun i R ↦ by fin_cases i <;> simp [A]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := fun t ↦ by
    simpa [mul_comm] using ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).cexp
  have hd : ∀ i R, partialDeriv i ξ R = if i = 1 then Complex.I * ξ R else 0 :=
    fun i R ↦ partialDeriv_comp_coord 1 i (hderiv (R 1))
  have hsub : ∀ R, partialDeriv 1 ξ R - A 1 R * ξ R = 0 := fun R ↦ by simp [hd, A]
  have hadd : ∀ R, partialDeriv 1 ξ R + A 1 R * ξ R = 2 * Complex.I * ξ R := fun R ↦ by
    simp only [hd, ↓reduceIte, A]; ring
  have hlhs1 : partialDeriv 1 (fun x ↦ partialDeriv 1 ξ x - A 1 x * ξ x) 0 -
      A 1 0 * (partialDeriv 1 ξ 0 - A 1 0 * ξ 0) = 0 := by
    simp_rw [hsub]; rw [partialDeriv_const, mul_zero, sub_zero]
  have hrhs1 : partialDeriv 1 (fun x ↦ partialDeriv 1 ξ x + A 1 x * ξ x) 0 +
      A 1 0 * (partialDeriv 1 ξ 0 + A 1 0 * ξ 0) = -4 := by
    simp_rw [hadd]
    have h0 : ((0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 := rfl
    have hpd := partialDeriv_comp_coord 1 1 (h0 ▸ (hderiv 0).const_mul (2 * Complex.I))
    simp only [↓reduceIte, h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hpd
    rw [hpd]; simp only [A, ↓reduceIte, ξ, PiLp.zero_apply, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one]
    linear_combination 4 * Complex.I_sq
  have hother : ∀ s : Fin 3, s ≠ 1 →
      (partialDeriv s (fun x ↦ partialDeriv s ξ x - A s x * ξ x) 0 -
        A s 0 * (partialDeriv s ξ 0 - A s 0 * ξ 0)) = 0 ∧
      (partialDeriv s (fun x ↦ partialDeriv s ξ x + A s x * ξ x) 0 +
        A s 0 * (partialDeriv s ξ 0 + A s 0 * ξ 0)) = 0 := fun s hs ↦ by
    have h1 : ∀ x, partialDeriv s ξ x - A s x * ξ x = 0 := fun x ↦ by simp [hd, A, hs]
    have h2 : ∀ x, partialDeriv s ξ x + A s x * ξ x = 0 := fun x ↦ by simp [hd, A, hs]
    simp_rw [h1, h2]; simp [partialDeriv_const, A, hs]
  refine ⟨ξ, A, hξ, hA, 0, by rw [hlhs1, hrhs1]; norm_num, ?_⟩
  rw [Fin.sum_univ_three, Fin.sum_univ_three, (hother 0 (by decide)).1,
    (hother 2 (by decide)).1, (hother 0 (by decide)).2, (hother 2 (by decide)).2, hlhs1, hrhs1]
  norm_num

end SlowModeSignDiscrepancy

section Example1Unidirectional

/-- **Section 5 Example 1**: For a unidirectional field `B(R) = b(R) • e₀` with `b(R) > 0`
and unit direction `‖e₀‖ = 1`, the Bloch unit direction is constant: `unitVec (B R) = e₀`. -/
theorem unitVec_unidirectional {b : EuclideanSpace ℝ (Fin 3) → ℝ}
    {e₀ R : EuclideanSpace ℝ (Fin 3)} (he₀ : ‖e₀‖ = 1) (hb : 0 < b R) :
    unitVec (b R • e₀) = e₀ := by
  rw [unitVec_def, norm_smul, Real.norm_of_nonneg hb.le, he₀, mul_one, smul_smul,
    inv_mul_cancel₀ hb.ne', one_smul]

/-- **Section 5 Example 1**: The dynamical potential of `B(R) = b(R) • e₀` (`b(R) ≥ 0`, `‖e₀‖ = 1`)
is `V_dyn(R) = -μ * b(R)`. -/
theorem dynPotential_unidirectional (μ : ℝ) {b : EuclideanSpace ℝ (Fin 3) → ℝ}
    {e₀ R : EuclideanSpace ℝ (Fin 3)} (he₀ : ‖e₀‖ = 1) (hb : 0 ≤ b R) :
    dynPotential μ (fun x ↦ b x • e₀) R = -μ * b R := by
  rw [dynPotential_def, norm_smul, Real.norm_of_nonneg hb, he₀, mul_one]

/-- **Section 5 Example 1**: If `b > 0` in a neighborhood of `R`, then `B(x) = b(x) • e₀` has
constant unit direction near `R`, so `geomScalarPotentialBloch coeff (b • e₀) R = 0`. -/
theorem geomScalarPotentialBloch_unidirectional (coeff : ℝ)
    {b : EuclideanSpace ℝ (Fin 3) → ℝ} {e₀ R : EuclideanSpace ℝ (Fin 3)}
    (he₀ : ‖e₀‖ = 1) (hb : ∀ᶠ x in 𝓝 R, 0 < b x) :
    geomScalarPotentialBloch coeff (fun x ↦ b x • e₀) R = 0 := by
  rw [geomScalarPotentialBloch_def]
  have hconst : (fun x ↦ unitVec (b x • e₀)) =ᶠ[𝓝 R] (fun _ ↦ e₀) :=
    hb.mono fun x hx ↦ unitVec_unidirectional he₀ hx
  have hsum : ∑ i : Fin 3, ‖partialDeriv i (fun x ↦ unitVec (b x • e₀)) R‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [partialDeriv_congr_nhds i hconst, partialDeriv_const]; simp
  rw [hsum, mul_zero]

/-- Any constant normalized state has identically zero Berry connection. -/
theorem berryConnection_const {d n : ℕ} (v : EuclideanSpace ℂ (Fin n)) (i : Fin d)
    (R : EuclideanSpace ℝ (Fin d)) :
    berryConnection (fun _ ↦ v) i R = 0 := by
  rw [berryConnection_def, partialDeriv_const, inner_zero_right]

/-- A constant state has vanishing Berry curvature `Fᵢⱼ = 0`. -/
theorem berryCurvature_const {d n : ℕ} (v : EuclideanSpace ℂ (Fin n)) (i j : Fin d)
    (R : EuclideanSpace ℝ (Fin d)) :
    berryCurvatureFromConn (berryConnection (fun _ ↦ v)) i j R = 0 := by
  rw [berryCurvatureFromConn_def]
  have hzero : ∀ k : Fin d,
      berryConnection (fun _ : EuclideanSpace ℝ (Fin d) ↦ v) k = fun _ ↦ (0 : ℂ) :=
    fun k ↦ funext fun x ↦ berryConnection_const v k x
  rw [hzero i, hzero j, partialDeriv_const, partialDeriv_const, sub_zero]

/-- A constant state has vanishing geometric scalar potential `V_geom = 0`. -/
theorem geomScalarPotential_const {d n : ℕ} (coeff : ℝ) (v : EuclideanSpace ℂ (Fin n))
    (R : EuclideanSpace ℝ (Fin d)) :
    geomScalarPotential coeff (fun _ ↦ v) R = 0 := by
  rw [geomScalarPotential_def]; simp [partialDeriv_const]

/-- **Section 5 Example 1**: For any fixed unit direction `e₀ : ℝ³` (`‖e₀‖ = 1`), the
unidirectional field `B(x) = b(x) • e₀` admits a constant normalized eigenstate `v` satisfying
`H_f(R) v = V_dyn(R) v` wherever `0 ≤ b R`, with vanishing Berry connection, Berry curvature,
and geometric scalar potential. -/
theorem exists_const_groundState_unidirectional {e₀ : EuclideanSpace ℝ (Fin 3)}
    (he₀ : ‖e₀‖ = 1) :
    ∃ v : EuclideanSpace ℂ (Fin 2), ‖v‖ = 1 ∧
      (∀ (μ : ℝ) (b : EuclideanSpace ℝ (Fin 3) → ℝ) (R : EuclideanSpace ℝ (Fin 3)),
        0 ≤ b R →
        (pauliHam μ (fun x ↦ b x • e₀) R).toEuclideanLin v =
          (dynPotential μ (fun x ↦ b x • e₀) R : ℂ) • v) ∧
      (∀ (i : Fin 3) (R : EuclideanSpace ℝ (Fin 3)),
        berryConnection (fun _ : EuclideanSpace ℝ (Fin 3) ↦ v) i R = 0) ∧
      (∀ (i j : Fin 3) (R : EuclideanSpace ℝ (Fin 3)),
        berryCurvatureFromConn (berryConnection (fun _ : EuclideanSpace ℝ (Fin 3) ↦ v)) i j R =
          0) ∧
      (∀ (coeff : ℝ) (R : EuclideanSpace ℝ (Fin 3)),
        geomScalarPotential coeff (fun _ : EuclideanSpace ℝ (Fin 3) ↦ v) R = 0) := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := 1 + TauCeti.pauli e₀.ofLp
  have hP_ne : P ≠ 0 := by
    intro h0
    have htr : P.trace = 0 := by rw [h0, trace_zero]
    have htr2 : P.trace = 2 := by
      simp only [P, trace_add, trace_one, Fintype.card_fin, Nat.cast_ofNat,
        TauCeti.trace_pauli, add_zero]
    norm_num [htr2] at htr
  have hcol : ∃ j : Fin 2, (WithLp.toLp 2 (fun i ↦ P i j)) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hP_ne (Matrix.ext fun i j ↦ congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u i) (hall j))
  obtain ⟨j, hj⟩ := hcol
  let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun i ↦ P i j)
  let v : EuclideanSpace ℂ (Fin 2) := ((‖w‖ : ℂ)⁻¹) • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hj)]
  have hdot : e₀.ofLp ⬝ᵥ e₀.ofLp = 1 := by
    have h := EuclideanSpace.norm_sq_eq e₀
    rw [he₀, one_pow, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs, dotProduct, Fin.sum_univ_three, sq] using h.symm
  have hpauli_sq : TauCeti.pauli e₀.ofLp * TauCeti.pauli e₀.ofLp = 1 := by
    rw [TauCeti.pauli_mul_self, hdot, Complex.ofReal_one, one_smul]
  have hPw : TauCeti.pauli e₀.ofLp *ᵥ w.ofLp = w.ofLp := by
    ext i
    have hmul : TauCeti.pauli e₀.ofLp * P = P := by
      simp only [P, mul_add, mul_one, hpauli_sq, add_comm]
    simpa [Matrix.mul_apply, mulVec, dotProduct, w] using congrFun₂ hmul i j
  have hPv : (TauCeti.pauli e₀.ofLp).toEuclideanLin v = v := by
    apply WithLp.ofLp_injective 2
    change TauCeti.pauli e₀.ofLp *ᵥ (((‖w‖ : ℂ)⁻¹) • w.ofLp) = ((‖w‖ : ℂ)⁻¹) • w.ofLp
    rw [mulVec_smul, hPw]
  refine ⟨v, hv_norm, ?_, fun i R ↦ berryConnection_const v i R,
    fun i j R ↦ berryCurvature_const v i j R, fun coeff R ↦ geomScalarPotential_const coeff v R⟩
  intro μ b R hb
  rw [pauliHam_def, dynPotential_unidirectional μ he₀ hb, WithLp.ofLp_smul, TauCeti.pauli.map_smul]
  apply WithLp.ofLp_injective 2
  have hPv' : TauCeti.pauli e₀.ofLp *ᵥ v.ofLp = v.ofLp := congrArg WithLp.ofLp hPv
  ext i
  change ((((-μ : ℝ) : ℂ) • (b R • TauCeti.pauli e₀.ofLp)) *ᵥ v.ofLp) i =
    (((-μ * b R : ℝ) : ℂ) • v.ofLp) i
  rw [smul_mulVec, smul_mulVec, hPv']
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg,
    Complex.ofReal_mul]
  ring

end Example1Unidirectional

section Example2Helical

/-- The Section 5 Example 2 constant-magnitude helical magnetic field
`B(x, y, z) = B₀ (cos y, 1, sin y)` (`mainclean.tex:400-402`). -/
noncomputable def ex2Field (B₀ : ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  B₀ • !₂[Real.cos (R 1), 1, Real.sin (R 1)]

theorem ex2Field_def (B₀ : ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ex2Field B₀ R = B₀ • !₂[Real.cos (R 1), 1, Real.sin (R 1)] := by rfl

@[simp]
theorem ex2Field_apply_zero (B₀ : ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ex2Field B₀ R 0 = B₀ * Real.cos (R 1) := by simp [ex2Field_def]

@[simp]
theorem ex2Field_apply_one (B₀ : ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ex2Field B₀ R 1 = B₀ := by simp [ex2Field_def]

@[simp]
theorem ex2Field_apply_two (B₀ : ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ex2Field B₀ R 2 = B₀ * Real.sin (R 1) := by simp [ex2Field_def]

/-- **Section 5 Example 2**: `‖ex2Field B₀ R‖ = √2 * B₀` (for `B₀ ≥ 0`). -/
theorem norm_ex2Field {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (R : EuclideanSpace ℝ (Fin 3)) :
    ‖ex2Field B₀ R‖ = Real.sqrt 2 * B₀ := by
  refine norm_eq_of_norm_sq (by positivity) ?_
  rw [norm_fin3_sq, ex2Field_apply_zero, ex2Field_apply_one, ex2Field_apply_two]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination B₀ ^ 2 * Real.cos_sq_add_sin_sq (R 1) - B₀ ^ 2 * hsq

/-- **Section 5 Example 2**: The dynamical scalar potential is constant: `-μ * √2 * B₀`. -/
theorem dynPotential_ex2Field (μ : ℝ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (R : EuclideanSpace ℝ (Fin 3)) :
    dynPotential μ (ex2Field B₀) R = -μ * (Real.sqrt 2 * B₀) := by
  rw [dynPotential_def, norm_ex2Field hB₀]

/-- **Section 5 Example 2**: `ex2Field B₀` is divergence-free: `∑ i, ∂ᵢ Bᵢ(R) = 0`. -/
theorem divergence_ex2Field (B₀ : ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, partialDeriv i (ex2Field B₀) R i = 0 := by
  have hg : HasDerivAt (fun y : ℝ ↦ B₀ • !₂[Real.cos y, 1, Real.sin y])
      (B₀ • !₂[-Real.sin (R 1), 0, Real.cos (R 1)]) (R 1) :=
    (hasDerivAt_toLp_fin3 (Real.hasDerivAt_cos (R 1)) (hasDerivAt_const (R 1) 1)
      (Real.hasDerivAt_sin (R 1))).const_smul B₀
  have hpd : ∀ i : Fin 3, partialDeriv i (ex2Field B₀) R =
      if i = 1 then B₀ • !₂[-Real.sin (R 1), 0, Real.cos (R 1)] else 0 := fun i ↦ by
    have hex : ex2Field B₀ = fun x ↦ B₀ • !₂[Real.cos (x 1), 1, Real.sin (x 1)] :=
      funext (ex2Field_def B₀)
    rw [hex]; exact partialDeriv_comp_coord 1 i hg
  rw [Fin.sum_univ_three, hpd 0, hpd 1, hpd 2]; simp

private lemma unitVec_ex2Field {B₀ : ℝ} (hB₀ : 0 < B₀) (x : EuclideanSpace ℝ (Fin 3)) :
    unitVec (ex2Field B₀ x) = (Real.sqrt 2)⁻¹ • !₂[Real.cos (x 1), 1, Real.sin (x 1)] := by
  rw [unitVec_def, norm_ex2Field hB₀.le, ex2Field_def, smul_smul, mul_inv, mul_assoc,
    inv_mul_cancel₀ hB₀.ne', mul_one]

/-- **Section 5 Example 2**: The Bloch-sphere geometric scalar potential of `ex2Field B₀` is
`coeff / 8` (`B₀ > 0`). -/
theorem geomScalarPotentialBloch_ex2Field (coeff : ℝ) {B₀ : ℝ} (hB₀ : 0 < B₀)
    (R : EuclideanSpace ℝ (Fin 3)) :
    geomScalarPotentialBloch coeff (ex2Field B₀) R = coeff / 8 := by
  rw [geomScalarPotentialBloch_def]
  simp_rw [unitVec_ex2Field hB₀]
  have hg : HasDerivAt (fun y : ℝ ↦ (Real.sqrt 2)⁻¹ • !₂[Real.cos y, 1, Real.sin y])
      ((Real.sqrt 2)⁻¹ • !₂[-Real.sin (R 1), 0, Real.cos (R 1)]) (R 1) :=
    (hasDerivAt_toLp_fin3 (Real.hasDerivAt_cos (R 1)) (hasDerivAt_const (R 1) 1)
      (Real.hasDerivAt_sin (R 1))).const_smul (Real.sqrt 2)⁻¹
  have hpd : ∀ i : Fin 3,
      partialDeriv i (fun x ↦ (Real.sqrt 2)⁻¹ • !₂[Real.cos (x 1), 1, Real.sin (x 1)]) R =
        if i = 1 then (Real.sqrt 2)⁻¹ • !₂[-Real.sin (R 1), 0, Real.cos (R 1)] else 0 :=
    fun i ↦ partialDeriv_comp_coord 1 i hg
  rw [Fin.sum_univ_three, hpd 0, hpd 1, hpd 2]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, norm_zero, zero_pow two_ne_zero, zero_add,
    add_zero]
  have hnorm : ‖(Real.sqrt 2)⁻¹ • !₂[-Real.sin (R 1), 0, Real.cos (R 1)]‖ ^ 2 = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num), norm_fin3_sq]
    have hcs := Real.cos_sq_add_sin_sq (R 1)
    change 2⁻¹ * ((-Real.sin (R 1)) ^ 2 + 0 ^ 2 + Real.cos (R 1) ^ 2) = 1 / 2
    linear_combination 2⁻¹ * hcs
  rw [hnorm]; ring

private lemma ex2Denom_pos (y : ℝ) : 0 < 2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin y) := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsub : 0 < Real.sqrt 2 - Real.sin y := by linarith [Real.sin_le_one y]
  positivity

private noncomputable def ex2State1D (y : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  (((Real.sqrt (2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin y)))⁻¹ : ℝ) : ℂ) •
    !₂[(Real.cos y : ℂ) - Complex.I, ((Real.sqrt 2 - Real.sin y : ℝ) : ℂ)]

/-- The globally smooth, `2π`-periodic normalized ground state of `pauliHam μ (ex2Field B₀)`. -/
noncomputable def ex2GroundState (R : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 2) :=
  ex2State1D (R 1)

theorem ex2GroundState_def (R : EuclideanSpace ℝ (Fin 3)) :
    ex2GroundState R =
      (((Real.sqrt (2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin (R 1))))⁻¹ : ℝ) : ℂ) •
        !₂[(Real.cos (R 1) : ℂ) - Complex.I, ((Real.sqrt 2 - Real.sin (R 1) : ℝ) : ℂ)] := by rfl

@[simp]
theorem ex2GroundState_apply_zero (R : EuclideanSpace ℝ (Fin 3)) :
    ex2GroundState R 0 =
      (((Real.sqrt (2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin (R 1))))⁻¹ : ℝ) : ℂ) *
        ((Real.cos (R 1) : ℂ) - Complex.I) := by simp [ex2GroundState_def]

@[simp]
theorem ex2GroundState_apply_one (R : EuclideanSpace ℝ (Fin 3)) :
    ex2GroundState R 1 =
      (((Real.sqrt (2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin (R 1))))⁻¹ : ℝ) : ℂ) *
        ((Real.sqrt 2 - Real.sin (R 1) : ℝ) : ℂ) := by simp [ex2GroundState_def]

/-- Equivalent `rpow` normalization formula for `ex2GroundState`. -/
theorem ex2GroundState_eq_rpow (R : EuclideanSpace ℝ (Fin 3)) :
    ex2GroundState R =
      (((2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin (R 1))) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        !₂[(Real.cos (R 1) : ℂ) - Complex.I, ((Real.sqrt 2 - Real.sin (R 1) : ℝ) : ℂ)] := by
  rw [ex2GroundState_def, Real.rpow_neg (ex2Denom_pos (R 1)).le, Real.sqrt_eq_rpow]

/-- `ex2GroundState R` has unit norm everywhere on `ℝ³`. -/
theorem norm_ex2GroundState (R : EuclideanSpace ℝ (Fin 3)) : ‖ex2GroundState R‖ = 1 := by
  refine norm_eq_of_norm_sq zero_le_one ?_
  rw [one_pow, norm_fin2_complex_sq, ex2GroundState_apply_zero, ex2GroundState_apply_one]
  set d : ℝ := 2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin (R 1))
  have hd_pos : 0 < d := ex2Denom_pos (R 1)
  have hc_sq : ‖(((Real.sqrt d)⁻¹ : ℝ) : ℂ)‖ ^ 2 = d⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hd_pos.le]
  have h0 : ‖(Real.cos (R 1) : ℂ) - Complex.I‖ ^ 2 = Real.cos (R 1) ^ 2 + 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero, Complex.sub_im,
      Complex.ofReal_im, Complex.I_im, zero_sub]
    ring
  have h1 : ‖((Real.sqrt 2 - Real.sin (R 1) : ℝ) : ℂ)‖ ^ 2 =
      (Real.sqrt 2 - Real.sin (R 1)) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [norm_mul, mul_pow, hc_sq, norm_mul, mul_pow, hc_sq, h0, h1]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcs := Real.cos_sq_add_sin_sq (R 1)
  have hnum : (Real.cos (R 1) ^ 2 + 1) + (Real.sqrt 2 - Real.sin (R 1)) ^ 2 = d := by
    dsimp only [d]; linear_combination hcs - hsq2
  rw [← mul_add, hnum, inv_mul_cancel₀ hd_pos.ne']

/-- `ex2GroundState` is `2π`-periodic in the `y`-coordinate (`R 1`). -/
theorem ex2GroundState_periodic (R : EuclideanSpace ℝ (Fin 3)) :
    ex2GroundState (R + (2 * Real.pi) • EuclideanSpace.basisFun (Fin 3) ℝ 1) =
      ex2GroundState R := by
  have hy : (R + (2 * Real.pi) • EuclideanSpace.basisFun (Fin 3) ℝ 1) 1 = R 1 + 2 * Real.pi := by
    simp [EuclideanSpace.basisFun_apply]
  simp only [ex2GroundState_def, hy, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- `ex2GroundState` is globally `C^∞` on `ℝ³`. -/
theorem contDiff_ex2GroundState : ContDiff ℝ (⊤ : ℕ∞) ex2GroundState := by
  have h1D : ContDiff ℝ (⊤ : ℕ∞) ex2State1D := by
    have hd : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : ℝ ↦ 2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin y)) :=
      contDiff_const.mul (contDiff_const.sub Real.contDiff_sin)
    have hc : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : ℝ ↦ (((Real.sqrt (2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin y)))⁻¹ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((hd.sqrt fun y ↦ (ex2Denom_pos y).ne').inv
        fun y ↦ (Real.sqrt_pos.mpr (ex2Denom_pos y)).ne')
    have hpi : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : ℝ ↦ ![(Real.cos y : ℂ) - Complex.I, ((Real.sqrt 2 - Real.sin y : ℝ) : ℂ)]) := by
      rw [contDiff_pi]
      intro i; fin_cases i
      · exact (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).sub contDiff_const
      · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.sub Real.contDiff_sin)
    exact hc.smul ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℂ)).symm.contDiff.comp hpi)
  exact h1D.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).contDiff

/-- **Section 5 Example 2**: `ex2GroundState R` is an exact eigenstate of `pauliHam μ (ex2Field B₀)`
with eigenvalue `V_dyn(R) = -μ * √2 * B₀`. -/
theorem pauliHam_ex2GroundState (μ : ℝ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (R : EuclideanSpace ℝ (Fin 3)) :
    (pauliHam μ (ex2Field B₀) R).toEuclideanLin (ex2GroundState R) =
      (dynPotential μ (ex2Field B₀) R : ℂ) • ex2GroundState R := by
  apply WithLp.ofLp_injective 2
  rw [dynPotential_ex2Field μ hB₀]
  set c : ℂ :=
    (((Real.sqrt (2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin (R 1))))⁻¹ : ℝ) : ℂ)
  have hcs : ((Real.cos (R 1) : ℂ) ^ 2 + (Real.sin (R 1) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (R 1)
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext i
  fin_cases i
  · change (pauliHam μ (ex2Field B₀) R *ᵥ (ex2GroundState R).ofLp) 0 =
      (((-μ * (Real.sqrt 2 * B₀) : ℝ) : ℂ) • ex2GroundState R) 0
    simp only [mulVec, dotProduct, Fin.sum_univ_two, pauliHam_apply, TauCeti.pauli_apply,
      ex2Field_apply_zero, ex2Field_apply_one, ex2Field_apply_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
      PiLp.smul_apply, smul_eq_mul, ex2GroundState_apply_zero, ex2GroundState_apply_one,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub]
    ring
  · change (pauliHam μ (ex2Field B₀) R *ᵥ (ex2GroundState R).ofLp) 1 =
      (((-μ * (Real.sqrt 2 * B₀) : ℝ) : ℂ) • ex2GroundState R) 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, pauliHam_apply, TauCeti.pauli_apply,
      ex2Field_apply_zero, ex2Field_apply_one, ex2Field_apply_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
      PiLp.smul_apply, smul_eq_mul, ex2GroundState_apply_zero, ex2GroundState_apply_one,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub]
    change (-(μ : ℂ)) * ((B₀ : ℂ) * (Real.cos (R 1) : ℂ) + (B₀ : ℂ) * Complex.I) *
        (c * ((Real.cos (R 1) : ℂ) - Complex.I)) +
      (-(μ : ℂ)) * -((B₀ : ℂ) * (Real.sin (R 1) : ℂ)) *
        (c * ((Real.sqrt 2 : ℂ) - (Real.sin (R 1) : ℂ))) =
      (-(μ : ℂ) * ((Real.sqrt 2 : ℂ) * (B₀ : ℂ))) *
        (c * ((Real.sqrt 2 : ℂ) - (Real.sin (R 1) : ℂ)))
    linear_combination (-(μ : ℂ) * (B₀ : ℂ) * c) * hcs +
      ((μ : ℂ) * (B₀ : ℂ) * c) * hsq2 + ((μ : ℂ) * (B₀ : ℂ) * c) * Complex.I_sq

private lemma hasDerivAt_ex2State1D (y : ℝ) :
    let d : ℝ := 2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin y)
    let c : ℝ := (Real.sqrt d)⁻¹
    let c' : ℝ := Real.sqrt 2 * Real.cos y * c / d
    HasDerivAt ex2State1D
      ((c : ℂ) • !₂[(-Real.sin y : ℂ), (-Real.cos y : ℂ)] +
        (c' : ℂ) • !₂[(Real.cos y : ℂ) - Complex.I, ((Real.sqrt 2 - Real.sin y : ℝ) : ℂ)]) y := by
  intro d c c'
  have hd_pos : 0 < d := ex2Denom_pos y
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hd_deriv : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin t))
      (2 * Real.sqrt 2 * (0 - Real.cos y)) y :=
    ((hasDerivAt_const y (Real.sqrt 2)).sub (Real.hasDerivAt_sin y)).const_mul (2 * Real.sqrt 2)
  have hc_deriv_real : HasDerivAt
      (fun t : ℝ ↦ (Real.sqrt (2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin t)))⁻¹) c' y := by
    have hinv := (hd_deriv.sqrt hd_pos.ne').inv hsqrt_pos.ne'
    have hval : -(2 * Real.sqrt 2 * (0 - Real.cos y) / (2 * Real.sqrt d)) / (Real.sqrt d) ^ 2 =
        c' := by
      rw [Real.sq_sqrt hd_pos.le]; dsimp only [c', c]; field_simp [hd_pos.ne', hsqrt_pos.ne']; ring
    exact hval ▸ hinv
  have hw0 : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ) - Complex.I) (-Real.sin y : ℂ) y := by
    simpa using (Real.hasDerivAt_cos y).ofReal_comp.sub_const Complex.I
  have hw1 : HasDerivAt (fun t : ℝ ↦ ((Real.sqrt 2 - Real.sin t : ℝ) : ℂ)) (-Real.cos y : ℂ) y := by
    simpa using ((hasDerivAt_const y (Real.sqrt 2)).sub (Real.hasDerivAt_sin y)).ofReal_comp
  exact hc_deriv_real.ofReal_comp.smul (hasDerivAt_toLp_fin2 hw0 hw1)

private lemma partialDeriv_ex2GroundState (i : Fin 3) (R : EuclideanSpace ℝ (Fin 3)) :
    let d : ℝ := 2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin (R 1))
    let c : ℝ := (Real.sqrt d)⁻¹
    let c' : ℝ := Real.sqrt 2 * Real.cos (R 1) * c / d
    partialDeriv i ex2GroundState R =
      if i = 1 then
        (c' : ℂ) • !₂[(Real.cos (R 1) : ℂ) - Complex.I, ((Real.sqrt 2 - Real.sin (R 1) : ℝ) : ℂ)] +
        (c : ℂ) • !₂[(-Real.sin (R 1) : ℂ), (-Real.cos (R 1) : ℂ)]
      else 0 := by
  have hex : ex2GroundState = fun x : EuclideanSpace ℝ (Fin 3) ↦ ex2State1D (x 1) := rfl
  rw [hex, partialDeriv_comp_coord 1 i (hasDerivAt_ex2State1D (R 1))]
  by_cases hi : i = 1
  · subst hi; simp [add_comm]
  · simp [hi]

/-- **Section 5 Example 2**: The `x`- and `z`-components of the Berry connection vanish, while
the `y`-component is `A₁(R) = -i sin(y) / (2 √2 (√2 - sin(y)))`. -/
theorem berryConnection_ex2GroundState (R : EuclideanSpace ℝ (Fin 3)) :
    berryConnection ex2GroundState 0 R = 0 ∧
    berryConnection ex2GroundState 2 R = 0 ∧
    berryConnection ex2GroundState 1 R =
      -Complex.I * (Real.sin (R 1) : ℂ) /
        ((2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin (R 1)) : ℝ) : ℂ) := by
  refine ⟨by rw [berryConnection_def, partialDeriv_ex2GroundState 0 R]; simp,
    by rw [berryConnection_def, partialDeriv_ex2GroundState 2 R]; simp, ?_⟩
  rw [berryConnection_def, partialDeriv_ex2GroundState 1 R]
  simp only [↓reduceIte, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two,
    ex2GroundState_apply_zero, ex2GroundState_apply_one, PiLp.add_apply, PiLp.smul_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  set d : ℝ := 2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin (R 1))
  have hd_pos : 0 < d := ex2Denom_pos (R 1)
  have hd_c : ((d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hsd_ne : (Real.sqrt d : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd_pos).ne'
  have hsq_d : (Real.sqrt d : ℂ) ^ 2 = (d : ℂ) := by exact_mod_cast Real.sq_sqrt hd_pos.le
  have hcs : ((Real.cos (R 1) : ℂ) ^ 2 + (Real.sin (R 1) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (R 1)
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hd_id : (d : ℂ) = 4 - 2 * (Real.sqrt 2 : ℂ) * (Real.sin (R 1) : ℂ) := by
    dsimp only [d]; simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat]
    linear_combination 2 * hsq2
  simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, sub_neg_eq_add]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_inv]
  field_simp [hd_c, hsd_ne]
  linear_combination
    (Real.sqrt 2 : ℂ) * (Real.cos (R 1) : ℂ) * (hcs - Complex.I_sq + hsq2 - hd_id) +
      Complex.I * (Real.sin (R 1) : ℂ) * hsq_d

/-- `berryConnection ex2GroundState 1 R` is nonzero whenever `sin (R 1) ≠ 0`. -/
theorem berryConnection_ex2GroundState_one_ne_zero {R : EuclideanSpace ℝ (Fin 3)}
    (hsin : Real.sin (R 1) ≠ 0) :
    berryConnection ex2GroundState 1 R ≠ 0 := by
  rw [(berryConnection_ex2GroundState R).2.2]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hsin)) (Complex.ofReal_ne_zero.mpr (ex2Denom_pos (R 1)).ne')

/-- **Section 5 Example 2**: The geometric scalar potential of `ex2GroundState` equals
`coeff / 8`. -/
theorem geomScalarPotential_ex2GroundState (coeff : ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    geomScalarPotential coeff ex2GroundState R = coeff / 8 := by
  rw [geomScalarPotential_def, Fin.sum_univ_three,
    partialDeriv_ex2GroundState 0 R, partialDeriv_ex2GroundState 2 R]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, norm_zero, zero_pow two_ne_zero,
    inner_zero_right, sub_self, zero_add, add_zero]
  rw [← berryConnection_def, (berryConnection_ex2GroundState R).2.2,
    partialDeriv_ex2GroundState 1 R]
  simp only [↓reduceIte]
  set d : ℝ := 2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin (R 1))
  have hd_pos : 0 < d := ex2Denom_pos (R 1)
  set c : ℝ := (Real.sqrt d)⁻¹
  set c' : ℝ := Real.sqrt 2 * Real.cos (R 1) * c / d
  have hc_sq : c ^ 2 = d⁻¹ := by dsimp only [c]; rw [inv_pow, Real.sq_sqrt hd_pos.le]
  let v := (c' : ℂ) •
      !₂[(Real.cos (R 1) : ℂ) - Complex.I, ((Real.sqrt 2 - Real.sin (R 1) : ℝ) : ℂ)] +
    (c : ℂ) • !₂[(-Real.sin (R 1) : ℂ), (-Real.cos (R 1) : ℂ)]
  have hv0 : ‖v 0‖ ^ 2 = (c' * Real.cos (R 1) - c * Real.sin (R 1)) ^ 2 + c' ^ 2 := by
    have hv0_eq : v 0 = Complex.mk (c' * Real.cos (R 1) - c * Real.sin (R 1)) (-c') := by
      apply Complex.ext <;> simp only [v, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.I_re, Complex.add_im, Complex.mul_im, Complex.sub_im,
        Complex.I_im, Complex.neg_re, Complex.neg_im] <;> ring
    rw [hv0_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hv1 : ‖v 1‖ ^ 2 = (c' * (Real.sqrt 2 - Real.sin (R 1)) - c * Real.cos (R 1)) ^ 2 := by
    have hv1_eq : v 1 =
        ((c' * (Real.sqrt 2 - Real.sin (R 1)) - c * Real.cos (R 1) : ℝ) : ℂ) := by
      simp only [v, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sub]
      ring
    rw [hv1_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hberry_norm : ‖-Complex.I * (Real.sin (R 1) : ℂ) / ((d : ℝ) : ℂ)‖ ^ 2 =
      Real.sin (R 1) ^ 2 / d ^ 2 := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, div_pow, sq_abs, sq_abs]
  change coeff * (‖v‖ ^ 2 - ‖-Complex.I * (Real.sin (R 1) : ℂ) / ((d : ℝ) : ℂ)‖ ^ 2) = coeff / 8
  rw [norm_fin2_complex_sq, hv0, hv1, hberry_norm]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcs := Real.cos_sq_add_sin_sq (R 1)
  have hd_simp : d = 4 - 2 * Real.sqrt 2 * Real.sin (R 1) := by
    dsimp only [d]; linear_combination 2 * hsq2
  have hdiff :
      ((c' * Real.cos (R 1) - c * Real.sin (R 1)) ^ 2 + c' ^ 2 +
        (c' * (Real.sqrt 2 - Real.sin (R 1)) - c * Real.cos (R 1)) ^ 2) -
        Real.sin (R 1) ^ 2 / d ^ 2 = 1 / 8 := by
    have key :
        c ^ 2 * ((Real.sqrt 2 * Real.cos (R 1) / d * Real.cos (R 1) - Real.sin (R 1)) ^ 2 +
          (Real.sqrt 2 * Real.cos (R 1) / d) ^ 2 +
          (Real.sqrt 2 * Real.cos (R 1) / d * (Real.sqrt 2 - Real.sin (R 1)) -
            Real.cos (R 1)) ^ 2) - Real.sin (R 1) ^ 2 / d ^ 2 =
        ((c' * Real.cos (R 1) - c * Real.sin (R 1)) ^ 2 + c' ^ 2 +
          (c' * (Real.sqrt 2 - Real.sin (R 1)) - c * Real.cos (R 1)) ^ 2) -
          Real.sin (R 1) ^ 2 / d ^ 2 := by dsimp only [c']; ring
    rw [← key, hc_sq]
    have hcos2 : Real.cos (R 1) ^ 2 = 1 - Real.sin (R 1) ^ 2 := by linarith
    have hmid : Real.sqrt 2 * (Real.sqrt 2 - Real.sin (R 1)) - d = -(d / 2) := by
      rw [hd_simp]; linear_combination hsq2
    set s := Real.sin (R 1)
    have hA : (Real.sqrt 2 * (1 - s ^ 2) - (4 - 2 * Real.sqrt 2 * s) * s) ^ 2 =
        2 * (1 + s ^ 2) ^ 2 - 8 * Real.sqrt 2 * s * (1 + s ^ 2) + 16 * s ^ 2 := by
      linear_combination (1 + s ^ 2) ^ 2 * hsq2
    have hB : Real.sqrt 2 ^ 2 * (1 - s ^ 2) = 2 * (1 - s ^ 2) := by rw [hsq2]
    have hC : (1 - s ^ 2) * (-((4 - 2 * Real.sqrt 2 * s) / 2)) ^ 2 =
        (1 - s ^ 2) * (4 - 4 * Real.sqrt 2 * s + 2 * s ^ 2) := by
      linear_combination (s ^ 2 * (1 - s ^ 2)) * hsq2
    have hD : (4 - 2 * Real.sqrt 2 * s) ^ 3 =
        8 * (8 - 12 * Real.sqrt 2 * s + 12 * s ^ 2 - 2 * Real.sqrt 2 * s ^ 3) := by
      linear_combination (48 * s ^ 2 - 8 * Real.sqrt 2 * s ^ 3) * hsq2
    have hpoly :
        8 * ((Real.sqrt 2 * Real.cos (R 1) ^ 2 - d * s) ^ 2 +
          (Real.sqrt 2 * Real.cos (R 1)) ^ 2 +
          (Real.sqrt 2 * Real.cos (R 1) * (Real.sqrt 2 - s) - d * Real.cos (R 1)) ^ 2 -
          s ^ 2 * d) - d ^ 3 = 0 := by
      have hfactor :
          8 * ((Real.sqrt 2 * Real.cos (R 1) ^ 2 - d * s) ^ 2 +
            (Real.sqrt 2 * Real.cos (R 1)) ^ 2 +
            (Real.sqrt 2 * Real.cos (R 1) * (Real.sqrt 2 - s) - d * Real.cos (R 1)) ^ 2 -
            s ^ 2 * d) - d ^ 3 =
          8 * ((Real.sqrt 2 * (1 - s ^ 2) - d * s) ^ 2 +
            Real.sqrt 2 ^ 2 * (1 - s ^ 2) +
            (1 - s ^ 2) * (-(d / 2)) ^ 2 - s ^ 2 * d) - d ^ 3 := by
        rw [← hmid, ← hcos2]; ring
      rw [hfactor, hd_simp, hA, hB, hC, hD]; ring
    field_simp [hd_pos.ne']; linarith [hpoly]
  rw [hdiff]; ring

/-- **Section 5 Example 2**: The local Berry curvature `Fᵢⱼ = ∂ᵢ Aⱼ - ∂ⱼ Aᵢ` vanishes everywhere on
`ℝ³` because `A` depends only on `y = R 1`. -/
theorem berryCurvature_ex2GroundState_zero (i j : Fin 3) (R : EuclideanSpace ℝ (Fin 3)) :
    berryCurvatureFromConn (berryConnection ex2GroundState) i j R = 0 := by
  rw [berryCurvatureFromConn_def]
  have hA0 : berryConnection ex2GroundState 0 = fun _ ↦ (0 : ℂ) :=
    funext fun x ↦ (berryConnection_ex2GroundState x).1
  have hA2 : berryConnection ex2GroundState 2 = fun _ ↦ (0 : ℂ) :=
    funext fun x ↦ (berryConnection_ex2GroundState x).2.1
  let g1 : ℝ → ℂ := fun y ↦
    -Complex.I * (Real.sin y : ℂ) / ((2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin y) : ℝ) : ℂ)
  have hA1 : berryConnection ex2GroundState 1 = fun x ↦ g1 (x 1) :=
    funext fun x ↦ (berryConnection_ex2GroundState x).2.2
  have hterm : ∀ k : Fin 3, k ≠ 1 → partialDeriv k (berryConnection ex2GroundState 1) R = 0 :=
    fun k hk ↦ by rw [hA1]; exact partialDeriv_comp_coord_ne g1 hk R
  have hzero : ∀ k : Fin 3, k ≠ 1 → berryConnection ex2GroundState k = fun _ ↦ 0 :=
    fun k hk ↦ by fin_cases k <;> [exact hA0; exact absurd rfl hk; exact hA2]
  by_cases hi : i = 1 <;> by_cases hj : j = 1
  · subst hi; subst hj; exact sub_self _
  · subst hi; rw [hzero j hj, partialDeriv_const, hterm j hj, zero_sub, neg_zero]
  · subst hj; rw [hzero i hi, partialDeriv_const, hterm i hi, sub_zero]
  · rw [hzero i hi, hzero j hj, partialDeriv_const, partialDeriv_const, sub_zero]

private lemma ex2CosDenom_pos (y : ℝ) : 0 < Real.sqrt 2 * Real.cos y ^ 2 + Real.sin y ^ 2 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hcs := Real.cos_sq_add_sin_sq y
  nlinarith [sq_nonneg (Real.cos y)]

private lemma integral_inv_one_add_cos_sq :
    ∫ y in (0 : ℝ)..Real.pi, 1 / (1 + Real.cos y ^ 2) = Real.pi / Real.sqrt 2 := by
  let u : ℝ → ℝ := fun y ↦ (1 - Real.sqrt 2) * Real.sin y * Real.cos y
  let v : ℝ → ℝ := fun y ↦ Real.sqrt 2 * Real.cos y ^ 2 + Real.sin y ^ 2
  let F : ℝ → ℝ := fun y ↦ (Real.sqrt 2)⁻¹ * (y + Real.arctan (u y / v y))
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F (1 / (1 + Real.cos y ^ 2)) y := by
    intro y _
    have hv_pos : 0 < v y := ex2CosDenom_pos y
    have hcs := Real.cos_sq_add_sin_sq y
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    let u' : ℝ := (1 - Real.sqrt 2) * (Real.cos y ^ 2 - Real.sin y ^ 2)
    let v' : ℝ := 2 * (1 - Real.sqrt 2) * Real.sin y * Real.cos y
    have hu_deriv : HasDerivAt u u' y := by
      have hsc := (Real.hasDerivAt_sin y).mul (Real.hasDerivAt_cos y)
      simpa [u, u', sq, sub_eq_add_neg, mul_assoc] using hsc.const_mul (1 - Real.sqrt 2)
    have hv_deriv : HasDerivAt v v' y := by
      have hv_eq : Real.sqrt 2 * (2 * Real.cos y ^ 1 * -Real.sin y) +
          2 * Real.sin y ^ 1 * Real.cos y = v' := by dsimp only [v']; ring
      exact hv_eq ▸ (((Real.hasDerivAt_cos y).pow 2).const_mul (Real.sqrt 2)).add
        ((Real.hasDerivAt_sin y).pow 2)
    have hF_deriv := ((hasDerivAt_id y).add ((hu_deriv.div hv_deriv hv_pos.ne').arctan)).const_mul
      (Real.sqrt 2)⁻¹
    have hden1 : v y ^ 2 + u y ^ 2 =
        (2 * Real.cos y ^ 2 + Real.sin y ^ 2) * (Real.cos y ^ 2 + Real.sin y ^ 2) := by
      dsimp only [u, v]
      linear_combination (Real.cos y ^ 4 + Real.sin y ^ 2 * Real.cos y ^ 2) * hsq2
    have hden_sum : v y ^ 2 + u y ^ 2 = 1 + Real.cos y ^ 2 := by
      rw [hden1, hcs, mul_one]; linear_combination hcs
    have hnum1 : u' * v y - u y * v' =
        Real.sqrt 2 * (Real.cos y ^ 2 + Real.sin y ^ 2) ^ 2 -
          (2 * Real.cos y ^ 2 + Real.sin y ^ 2) * (Real.cos y ^ 2 + Real.sin y ^ 2) := by
      dsimp only [u, v, u', v']
      linear_combination -(Real.cos y ^ 4 + Real.cos y ^ 2 * Real.sin y ^ 2) * hsq2
    have hnum_sum : (v y ^ 2 + u y ^ 2) + (u' * v y - u y * v') = Real.sqrt 2 := by
      rw [hden_sum, hnum1, hcs]; linarith [hcs]
    have h1cos : 0 < 1 + Real.cos y ^ 2 := by positivity
    have hval : (Real.sqrt 2)⁻¹ *
        (1 + 1 / (1 + (u / v) y ^ 2) * ((u' * v y - u y * v') / v y ^ 2)) =
        1 / (1 + Real.cos y ^ 2) := by
      have hv2 : v y ^ 2 + u y ^ 2 ≠ 0 := by rw [hden_sum]; exact h1cos.ne'
      have hq : 1 / (1 + (u / v) y ^ 2) * ((u' * v y - u y * v') / v y ^ 2) =
          (u' * v y - u y * v') / (v y ^ 2 + u y ^ 2) := by
        change 1 / (1 + (u y / v y) ^ 2) * ((u' * v y - u y * v') / v y ^ 2) = _
        field_simp [hv_pos.ne', hv2]
      rw [hq, one_add_div hv2, hnum_sum, hden_sum]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', h1cos.ne']
    exact hF_deriv.congr_deriv hval
  have hcont : Continuous (fun y : ℝ ↦ 1 / (1 + Real.cos y ^ 2)) :=
    continuous_const.div (continuous_const.add (Real.continuous_cos.pow 2))
      fun y ↦ (by positivity : 1 + Real.cos y ^ 2 ≠ 0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 Real.pi)]
  simp [F, u, Real.sin_zero, Real.sin_pi, div_eq_inv_mul, mul_comm]

/-- **Section 5 Example 2**: Exact `2π`-periodic Berry holonomy around `y ∈ [0, 2π]`:
`∫ y in 0..2π, A₁(0, y, 0) = -i π (1 - 1 / √2)`. -/
theorem berryPhase_ex2GroundState :
    ∫ y in (0 : ℝ)..(2 * Real.pi), berryConnection ex2GroundState 1 !₂[0, y, 0] =
      -Complex.I * (Real.pi : ℂ) * (1 - 1 / (Real.sqrt 2 : ℂ)) := by
  have hconn : ∀ y : ℝ, berryConnection ex2GroundState 1 !₂[0, y, 0] =
      -Complex.I * ((Real.sin y / (2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin y)) : ℝ) : ℂ) := by
    intro y
    have hy : (!₂[(0 : ℝ), y, 0] : EuclideanSpace ℝ (Fin 3)) 1 = y := rfl
    rw [(berryConnection_ex2GroundState !₂[0, y, 0]).2.2, hy, mul_div_assoc]
    simp only [Complex.ofReal_div, Complex.ofReal_mul]
  let f : ℝ → ℝ := fun y ↦ Real.sin y / (2 * Real.sqrt 2 * (Real.sqrt 2 - Real.sin y))
  simp_rw [hconn, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_ofReal (μ := MeasureTheory.volume)]
  have hf_cont : Continuous f :=
    Real.continuous_sin.div (continuous_const.mul (continuous_const.sub Real.continuous_sin))
      fun y ↦ (ex2Denom_pos y).ne'
  have hint1 : IntervalIntegrable f MeasureTheory.volume 0 Real.pi :=
    hf_cont.intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable f MeasureTheory.volume Real.pi (2 * Real.pi) :=
    hf_cont.intervalIntegrable Real.pi (2 * Real.pi)
  have hsplit : ∫ y in (0 : ℝ)..(2 * Real.pi), f y =
      (∫ y in (0 : ℝ)..Real.pi, f y) + (∫ y in Real.pi..(2 * Real.pi), f y) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hshift : ∫ y in Real.pi..(2 * Real.pi), f y =
      ∫ y in (0 : ℝ)..Real.pi, f (y + Real.pi) := by
    simp [two_mul]
  have hcomb : (∫ y in (0 : ℝ)..Real.pi, f y) + (∫ y in (0 : ℝ)..Real.pi, f (y + Real.pi)) =
      ∫ y in (0 : ℝ)..Real.pi, (f y + f (y + Real.pi)) :=
    (intervalIntegral.integral_add hint1
      ((hf_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 Real.pi)).symm
  have hpt : ∀ y : ℝ, f y + f (y + Real.pi) =
      (2 * Real.sqrt 2)⁻¹ * (4 * (1 / (1 + Real.cos y ^ 2)) - 2) := by
    intro y; dsimp only [f]; rw [Real.sin_add_pi]
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h1 : Real.sqrt 2 - Real.sin y ≠ 0 := by linarith [Real.sin_le_one y]
    have h2 : Real.sqrt 2 + Real.sin y ≠ 0 := by linarith [Real.neg_one_le_sin y]
    have h3 : (1 : ℝ) + Real.cos y ^ 2 ≠ 0 := by positivity
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsin2 : Real.sin y ^ 2 = 1 - Real.cos y ^ 2 := by linarith [Real.cos_sq_add_sin_sq y]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [h1, h2, h3, hsqrt2]
    linear_combination 4 * hsin2 - (4 - 2 * (1 + Real.cos y ^ 2)) * hsq2
  have hreal_int : ∫ y in (0 : ℝ)..(2 * Real.pi), f y = Real.pi * (1 - 1 / Real.sqrt 2) := by
    rw [hsplit, hshift, hcomb]; simp_rw [hpt, intervalIntegral.integral_const_mul]
    have hg1 : IntervalIntegrable (fun y : ℝ ↦ 4 * (1 / (1 + Real.cos y ^ 2)))
        MeasureTheory.volume 0 Real.pi :=
      (continuous_const.mul (continuous_const.div (continuous_const.add (Real.continuous_cos.pow 2))
        fun y ↦ (by positivity : 1 + Real.cos y ^ 2 ≠ 0))).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_sub hg1 (continuous_const.intervalIntegrable 0 Real.pi),
      intervalIntegral.integral_const_mul, integral_inv_one_add_cos_sq,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith [hsq2]
  change -Complex.I * ((∫ y in (0 : ℝ)..(2 * Real.pi), f y : ℝ) : ℂ) =
    -Complex.I * (Real.pi : ℂ) * (1 - 1 / (Real.sqrt 2 : ℂ))
  rw [hreal_int]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]; ring

/-- **Section 5 Example 2**: Even though `Fᵢⱼ = 0` everywhere on `ℝ³`, the `2π`-periodic Berry
phase integral around `y ∈ [0, 2π]` is strictly nonzero. -/
theorem berryPhase_ex2GroundState_nonzero :
    ∫ y in (0 : ℝ)..(2 * Real.pi), berryConnection ex2GroundState 1 !₂[0, y, 0] ≠ 0 := by
  rw [berryPhase_ex2GroundState]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hfac_r : (1 : ℝ) - 1 / Real.sqrt 2 ≠ 0 := by
    have : 1 / Real.sqrt 2 < 1 := (div_lt_one (by linarith)).2 h1
    linarith
  have hfac : (1 : ℂ) - 1 / (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (1 : ℂ) - 1 / (Real.sqrt 2 : ℂ) = ((1 - 1 / Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
    exact this ▸ Complex.ofReal_ne_zero.mpr hfac_r
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hfac

end Example2Helical

section Example3IsolatingVGeom

/-- The literal magnetic field written in `mainclean.tex:415`:
`B(x, y, z) = B₀ (cos a(y), 0, sin a(y))`. -/
noncomputable def ex3LiteralField (B₀ : ℝ) (a : ℝ → ℝ)
    (R : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  B₀ • !₂[Real.cos (a (R 1)), 0, Real.sin (a (R 1))]

theorem ex3LiteralField_def (B₀ : ℝ) (a : ℝ → ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ex3LiteralField B₀ a R = B₀ • !₂[Real.cos (a (R 1)), 0, Real.sin (a (R 1))] := by rfl

@[simp]
theorem ex3LiteralField_apply_zero (B₀ : ℝ) (a : ℝ → ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ex3LiteralField B₀ a R 0 = B₀ * Real.cos (a (R 1)) := by simp [ex3LiteralField_def]

@[simp]
theorem ex3LiteralField_apply_one (B₀ : ℝ) (a : ℝ → ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ex3LiteralField B₀ a R 1 = 0 := by simp [ex3LiteralField_def]

@[simp]
theorem ex3LiteralField_apply_two (B₀ : ℝ) (a : ℝ → ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ex3LiteralField B₀ a R 2 = B₀ * Real.sin (a (R 1)) := by simp [ex3LiteralField_def]

/-- **Section 5 Example 3 (Case-1 Counterexample 1, `mainclean.tex:415-417`)**:
The literal field `B₀ (cos a(y) î + sin a(y) k̂)` gives `B₀ (cos a(y) σ₁ + sin a(y) σ₃)`, which
does not equal `B₀ (cos a(y) σ₃ + sin a(y) σ₁)` whenever `B₀ ≠ 0` and `sin a(y) ≠ cos a(y)`. -/
theorem ex3_literal_pauli_mismatch {B₀ : ℝ} {a : ℝ → ℝ} {R : EuclideanSpace ℝ (Fin 3)}
    (hB₀ : B₀ ≠ 0) (hsc : Real.sin (a (R 1)) ≠ Real.cos (a (R 1))) :
    TauCeti.pauli (ex3LiteralField B₀ a R).ofLp ≠
      B₀ • (Real.cos (a (R 1)) • sigma3 + Real.sin (a (R 1)) • sigma1) := by
  intro h
  have h00 := congrFun₂ h 0 0
  simp only [TauCeti.pauli_apply, ex3LiteralField_apply_zero, ex3LiteralField_apply_one,
    ex3LiteralField_apply_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.smul_apply, Matrix.add_apply, sigma3_apply, sigma1_apply, Matrix.cons_val_fin_one,
    mul_one, mul_zero, add_zero, Complex.real_smul] at h00
  exact hsc (mul_left_cancel₀ hB₀ (by exact_mod_cast h00))

/-- The literal ket written in `mainclean.tex:427-431`: `(sin(θ/2), -cos(θ/2))`. -/
noncomputable def ex3LiteralKet (θ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[(Real.sin (θ / 2) : ℂ), -(Real.cos (θ / 2) : ℂ)]

theorem ex3LiteralKet_def (θ : ℝ) :
    ex3LiteralKet θ = !₂[(Real.sin (θ / 2) : ℂ), -(Real.cos (θ / 2) : ℂ)] := by rfl

@[simp]
theorem ex3LiteralKet_apply_zero (θ : ℝ) :
    ex3LiteralKet θ 0 = (Real.sin (θ / 2) : ℂ) := by simp [ex3LiteralKet_def]

@[simp]
theorem ex3LiteralKet_apply_one (θ : ℝ) :
    ex3LiteralKet θ 1 = -(Real.cos (θ / 2) : ℂ) := by simp [ex3LiteralKet_def]

theorem norm_ex3LiteralKet (θ : ℝ) : ‖ex3LiteralKet θ‖ = 1 := by
  refine norm_eq_of_norm_sq zero_le_one ?_
  rw [one_pow, norm_fin2_complex_sq, ex3LiteralKet_apply_zero, ex3LiteralKet_apply_one,
    norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Real.sin_sq_add_cos_sq]

/-- **Section 5 Example 3 (Case-1 Counterexample 2, `mainclean.tex:417-432`)**:
For `H = -μ B₀ (cos θ σ₃ + sin θ σ₁)`, the ket `(sin(θ/2), -cos(θ/2))` is the excited
eigenvector with eigenvalue `+μ B₀ ≠ -μ B₀`, rather than the ground state. -/
theorem ex3_literal_ket_is_excited_state (μ B₀ θ : ℝ) :
    let H : Matrix (Fin 2) (Fin 2) ℂ :=
      ((-μ * B₀ : ℝ) : ℂ) • (Real.cos θ • sigma3 + Real.sin θ • sigma1)
    H.toEuclideanLin (ex3LiteralKet θ) = ((μ * B₀ : ℝ) : ℂ) • ex3LiteralKet θ := by
  intro H
  apply WithLp.ofLp_injective 2
  have hsin : (Real.cos θ : ℂ) * (Real.sin (θ / 2) : ℂ) -
      (Real.sin θ : ℂ) * (Real.cos (θ / 2) : ℂ) = -(Real.sin (θ / 2) : ℂ) := by
    exact_mod_cast (by have hs := Real.sin_sub (θ / 2) θ
                       rw [show θ / 2 - θ = -(θ / 2) by ring, Real.sin_neg] at hs; linarith)
  have hcos : (Real.sin θ : ℂ) * (Real.sin (θ / 2) : ℂ) +
      (Real.cos θ : ℂ) * (Real.cos (θ / 2) : ℂ) = (Real.cos (θ / 2) : ℂ) := by
    exact_mod_cast (by have hc := Real.cos_sub θ (θ / 2)
                       rw [show θ - θ / 2 = θ / 2 by ring] at hc; linarith)
  ext i; fin_cases i
  · change (H *ᵥ (ex3LiteralKet θ).ofLp) 0 = (((μ * B₀ : ℝ) : ℂ) • ex3LiteralKet θ) 0
    simp only [H, mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply,
      sigma3_apply, sigma1_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Complex.real_smul,
      smul_eq_mul, ex3LiteralKet_apply_zero, ex3LiteralKet_apply_one, PiLp.smul_apply,
      Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination (-(μ : ℂ) * (B₀ : ℂ)) * hsin
  · change (H *ᵥ (ex3LiteralKet θ).ofLp) 1 = (((μ * B₀ : ℝ) : ℂ) • ex3LiteralKet θ) 1
    simp only [H, mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply,
      sigma3_apply, sigma1_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Complex.real_smul,
      smul_eq_mul, ex3LiteralKet_apply_zero, ex3LiteralKet_apply_one, PiLp.smul_apply,
      Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination (-(μ : ℂ) * (B₀ : ℂ)) * hcos

/-- The repaired Section 5 Example 3 magnetic field `B_rep(x, y, z) = B₀ (sin a(y), 0, cos a(y))`,
whose Pauli Hamiltonian is `-μ B₀ (cos a(y) σ₃ + sin a(y) σ₁)`. -/
noncomputable def ex3RepairedField (B₀ : ℝ) (a : ℝ → ℝ)
    (R : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  B₀ • !₂[Real.sin (a (R 1)), 0, Real.cos (a (R 1))]

theorem ex3RepairedField_def (B₀ : ℝ) (a : ℝ → ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ex3RepairedField B₀ a R = B₀ • !₂[Real.sin (a (R 1)), 0, Real.cos (a (R 1))] := by rfl

@[simp]
theorem ex3RepairedField_apply_zero (B₀ : ℝ) (a : ℝ → ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ex3RepairedField B₀ a R 0 = B₀ * Real.sin (a (R 1)) := by simp [ex3RepairedField_def]

@[simp]
theorem ex3RepairedField_apply_one (B₀ : ℝ) (a : ℝ → ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ex3RepairedField B₀ a R 1 = 0 := by simp [ex3RepairedField_def]

@[simp]
theorem ex3RepairedField_apply_two (B₀ : ℝ) (a : ℝ → ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ex3RepairedField B₀ a R 2 = B₀ * Real.cos (a (R 1)) := by simp [ex3RepairedField_def]

private lemma norm_ex3RepairedField {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (a : ℝ → ℝ)
    (R : EuclideanSpace ℝ (Fin 3)) : ‖ex3RepairedField B₀ a R‖ = B₀ := by
  refine norm_eq_of_norm_sq hB₀ ?_
  rw [norm_fin3_sq, ex3RepairedField_apply_zero, ex3RepairedField_apply_one,
    ex3RepairedField_apply_two]
  linear_combination B₀ ^ 2 * Real.sin_sq_add_cos_sq (a (R 1))

/-- The corrected normalized ground state `(cos(a(y)/2), sin(a(y)/2))` of
`pauliHam μ (ex3RepairedField B₀ a)`. -/
noncomputable def ex3GroundState (a : ℝ → ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℂ (Fin 2) :=
  !₂[(Real.cos (a (R 1) / 2) : ℂ), (Real.sin (a (R 1) / 2) : ℂ)]

theorem ex3GroundState_def (a : ℝ → ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ex3GroundState a R = !₂[(Real.cos (a (R 1) / 2) : ℂ), (Real.sin (a (R 1) / 2) : ℂ)] := by rfl

@[simp]
theorem ex3GroundState_apply_zero (a : ℝ → ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ex3GroundState a R 0 = (Real.cos (a (R 1) / 2) : ℂ) := by simp [ex3GroundState_def]

@[simp]
theorem ex3GroundState_apply_one (a : ℝ → ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ex3GroundState a R 1 = (Real.sin (a (R 1) / 2) : ℂ) := by simp [ex3GroundState_def]

theorem norm_ex3GroundState (a : ℝ → ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    ‖ex3GroundState a R‖ = 1 := by
  refine norm_eq_of_norm_sq zero_le_one ?_
  rw [one_pow, norm_fin2_complex_sq, ex3GroundState_apply_zero, ex3GroundState_apply_one,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.cos_sq_add_sin_sq]

theorem pauliHam_ex3RepairedField (μ B₀ : ℝ) (a : ℝ → ℝ) (R : EuclideanSpace ℝ (Fin 3)) :
    pauliHam μ (ex3RepairedField B₀ a) R =
      ((-μ * B₀ : ℝ) : ℂ) • (Real.cos (a (R 1)) • sigma3 + Real.sin (a (R 1)) • sigma1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliHam_apply, TauCeti.pauli_apply, ex3RepairedField_apply_zero,
      ex3RepairedField_apply_one, ex3RepairedField_apply_two, Complex.real_smul] <;>
    ring

theorem dynPotential_ex3RepairedField (μ : ℝ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (a : ℝ → ℝ)
    (R : EuclideanSpace ℝ (Fin 3)) :
    dynPotential μ (ex3RepairedField B₀ a) R = -μ * B₀ := by
  rw [dynPotential_def, norm_ex3RepairedField hB₀]

theorem divergence_ex3RepairedField (B₀ : ℝ) {a : ℝ → ℝ} {R : EuclideanSpace ℝ (Fin 3)}
    (ha : DifferentiableAt ℝ a (R 1)) :
    ∑ i : Fin 3, partialDeriv i (ex3RepairedField B₀ a) R i = 0 := by
  have ha' := ha.hasDerivAt
  have h0 : HasDerivAt (fun y ↦ Real.sin (a y)) (Real.cos (a (R 1)) * deriv a (R 1)) (R 1) := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (a (R 1))).comp (R 1) ha'
  have h2 : HasDerivAt (fun y ↦ Real.cos (a y)) (-Real.sin (a (R 1)) * deriv a (R 1)) (R 1) := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (a (R 1))).comp (R 1) ha'
  have hg := (hasDerivAt_toLp_fin3 h0 (hasDerivAt_const (R 1) 0) h2).const_smul B₀
  have hpd : ∀ i : Fin 3, partialDeriv i (ex3RepairedField B₀ a) R =
      if i = 1 then
        B₀ • !₂[Real.cos (a (R 1)) * deriv a (R 1), 0, -Real.sin (a (R 1)) * deriv a (R 1)]
      else 0 := fun i ↦ by
    have hex : ex3RepairedField B₀ a =
        fun x ↦ B₀ • !₂[Real.sin (a (x 1)), 0, Real.cos (a (x 1))] :=
      funext (ex3RepairedField_def B₀ a)
    rw [hex]; exact partialDeriv_comp_coord 1 i hg
  rw [Fin.sum_univ_three, hpd 0, hpd 1, hpd 2]; simp

private lemma partialDeriv_ex3GroundState {a : ℝ → ℝ} (i : Fin 3)
    {R : EuclideanSpace ℝ (Fin 3)} (ha : DifferentiableAt ℝ a (R 1)) :
    partialDeriv i (ex3GroundState a) R =
      if i = 1 then
        ((deriv a (R 1) / 2 : ℝ) : ℂ) •
          !₂[-(Real.sin (a (R 1) / 2) : ℂ), (Real.cos (a (R 1) / 2) : ℂ)]
      else 0 := by
  have ha' : HasDerivAt (fun y : ℝ ↦ a y / 2) (deriv a (R 1) / 2) (R 1) := ha.hasDerivAt.div_const 2
  have h0 : HasDerivAt (fun y : ℝ ↦ (Real.cos (a y / 2) : ℂ))
      (((-Real.sin (a (R 1) / 2) * (deriv a (R 1) / 2)) : ℝ) : ℂ) (R 1) := by
    simpa [Function.comp_def] using
      ((Real.hasDerivAt_cos (a (R 1) / 2)).comp (R 1) ha').ofReal_comp
  have h1 : HasDerivAt (fun y : ℝ ↦ (Real.sin (a y / 2) : ℂ))
      (((Real.cos (a (R 1) / 2) * (deriv a (R 1) / 2)) : ℝ) : ℂ) (R 1) := by
    simpa [Function.comp_def] using
      ((Real.hasDerivAt_sin (a (R 1) / 2)).comp (R 1) ha').ofReal_comp
  have hex : ex3GroundState a =
      fun x : EuclideanSpace ℝ (Fin 3) ↦
        !₂[(Real.cos (a (x 1) / 2) : ℂ), (Real.sin (a (x 1) / 2) : ℂ)] :=
    funext (ex3GroundState_def a)
  rw [hex, partialDeriv_comp_coord 1 i (hasDerivAt_toLp_fin2 h0 h1)]
  by_cases hi : i = 1
  · subst hi; simp only [↓reduceIte]
    apply WithLp.ofLp_injective 2
    ext j; fin_cases j <;> simp [PiLp.smul_apply, Complex.ofReal_mul, Complex.ofReal_div] <;> ring
  · simp [hi]

/-- **Section 5 Example 3 (Repaired Ground State, Bloch, & Berry/Scalar Potentials)**:
For `B_rep(x, y, z) = B₀ (sin a(y), 0, cos a(y))` (`B₀ > 0`) and `a` differentiable at `y`:
1. `pauliHam μ B_rep R = (-μ * B₀) • (cos a(y) σ₃ + sin a(y) σ₁)`
2. `∑ i, ∂ᵢ B_rep R i = 0` and `V_dyn(R) = -μ * B₀`
3. `e_rep(R) = (cos(a(y)/2), sin(a(y)/2))` is a unit ground eigenvector (`H_f e_rep = V_dyn e_rep`)
4. `berryConnection e_rep i R = 0` identically
5. `V_geom(e_rep) = V_geom^Bloch(B_rep) = (coeff / 4) * (a'(y))²`. -/
theorem ex3_repaired_field (μ : ℝ) {B₀ : ℝ} (hB₀ : 0 < B₀) (coeff : ℝ) {a : ℝ → ℝ}
    (R : EuclideanSpace ℝ (Fin 3)) (ha : DifferentiableAt ℝ a (R 1)) :
    pauliHam μ (ex3RepairedField B₀ a) R =
      ((-μ * B₀ : ℝ) : ℂ) • (Real.cos (a (R 1)) • sigma3 + Real.sin (a (R 1)) • sigma1) ∧
    (∑ i : Fin 3, partialDeriv i (ex3RepairedField B₀ a) R i = 0) ∧
    dynPotential μ (ex3RepairedField B₀ a) R = -μ * B₀ ∧
    ‖ex3GroundState a R‖ = 1 ∧
    (pauliHam μ (ex3RepairedField B₀ a) R).toEuclideanLin (ex3GroundState a R) =
      (dynPotential μ (ex3RepairedField B₀ a) R : ℂ) • ex3GroundState a R ∧
    (∀ i : Fin 3, berryConnection (ex3GroundState a) i R = 0) ∧
    geomScalarPotential coeff (ex3GroundState a) R = (coeff / 4) * deriv a (R 1) ^ 2 ∧
    geomScalarPotentialBloch coeff (ex3RepairedField B₀ a) R = (coeff / 4) * deriv a (R 1) ^ 2 := by
  have hham := pauliHam_ex3RepairedField μ B₀ a R
  have hdiv := divergence_ex3RepairedField B₀ ha
  have hdyn := dynPotential_ex3RepairedField μ hB₀.le a R
  have hnorm := norm_ex3GroundState a R
  have heig : (pauliHam μ (ex3RepairedField B₀ a) R).toEuclideanLin (ex3GroundState a R) =
      (dynPotential μ (ex3RepairedField B₀ a) R : ℂ) • ex3GroundState a R := by
    apply WithLp.ofLp_injective 2; rw [hham, hdyn]
    have hcos : (Real.cos (a (R 1)) : ℂ) * (Real.cos (a (R 1) / 2) : ℂ) +
        (Real.sin (a (R 1)) : ℂ) * (Real.sin (a (R 1) / 2) : ℂ) =
        (Real.cos (a (R 1) / 2) : ℂ) := by
      exact_mod_cast (by have hc := Real.cos_sub (a (R 1)) (a (R 1) / 2)
                         rw [show a (R 1) - a (R 1) / 2 = a (R 1) / 2 by ring] at hc; linarith)
    have hsin : (Real.sin (a (R 1)) : ℂ) * (Real.cos (a (R 1) / 2) : ℂ) -
        (Real.cos (a (R 1)) : ℂ) * (Real.sin (a (R 1) / 2) : ℂ) =
        (Real.sin (a (R 1) / 2) : ℂ) := by
      exact_mod_cast (by have hs := Real.sin_sub (a (R 1)) (a (R 1) / 2)
                         rw [show a (R 1) - a (R 1) / 2 = a (R 1) / 2 by ring] at hs; linarith)
    set H := ((-μ * B₀ : ℝ) : ℂ) • (Real.cos (a (R 1)) • sigma3 + Real.sin (a (R 1)) • sigma1)
    ext i; fin_cases i
    · change (H *ᵥ (ex3GroundState a R).ofLp) 0 = (((-μ * B₀ : ℝ) : ℂ) • ex3GroundState a R) 0
      simp only [H, mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply,
        sigma3_apply, sigma1_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Complex.real_smul,
        smul_eq_mul, ex3GroundState_apply_zero, ex3GroundState_apply_one, PiLp.smul_apply]
      linear_combination ((-μ * B₀ : ℝ) : ℂ) * hcos
    · change (H *ᵥ (ex3GroundState a R).ofLp) 1 = (((-μ * B₀ : ℝ) : ℂ) • ex3GroundState a R) 1
      simp only [H, mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply,
        sigma3_apply, sigma1_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Complex.real_smul,
        smul_eq_mul, ex3GroundState_apply_zero, ex3GroundState_apply_one, PiLp.smul_apply]
      linear_combination ((-μ * B₀ : ℝ) : ℂ) * hsin
  have hberry : ∀ i : Fin 3, berryConnection (ex3GroundState a) i R = 0 := fun i ↦ by
    rw [berryConnection_def, partialDeriv_ex3GroundState i ha]
    by_cases hi : i = 1
    · subst hi
      simp only [↓reduceIte, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two,
        ex3GroundState_apply_zero, ex3GroundState_apply_one, PiLp.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Complex.conj_ofReal]
      ring
    · simp [hi]
  have hvgeom_e :
      geomScalarPotential coeff (ex3GroundState a) R = (coeff / 4) * deriv a (R 1) ^ 2 := by
    rw [geomScalarPotential_def, Fin.sum_univ_three]
    have h0 : partialDeriv 0 (ex3GroundState a) R = 0 := by
      rw [partialDeriv_ex3GroundState 0 ha]; simp
    have h2 : partialDeriv 2 (ex3GroundState a) R = 0 := by
      rw [partialDeriv_ex3GroundState 2 ha]; simp
    rw [h0, h2]
    simp only [norm_zero, zero_pow two_ne_zero, inner_zero_right, sub_self, zero_add, add_zero]
    rw [← berryConnection_def, hberry 1, norm_zero, zero_pow two_ne_zero, sub_zero,
      partialDeriv_ex3GroundState 1 ha]
    simp only [↓reduceIte]
    have hnorm_v : ‖((deriv a (R 1) / 2 : ℝ) : ℂ) •
        !₂[-(Real.sin (a (R 1) / 2) : ℂ), (Real.cos (a (R 1) / 2) : ℂ)]‖ ^ 2 =
        (deriv a (R 1) / 2) ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, norm_fin2_complex_sq]
      change (deriv a (R 1) / 2) ^ 2 *
          (‖-(Real.sin (a (R 1) / 2) : ℂ)‖ ^ 2 + ‖(Real.cos (a (R 1) / 2) : ℂ)‖ ^ 2) =
        (deriv a (R 1) / 2) ^ 2
      rw [norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, Real.sin_sq_add_cos_sq, mul_one]
    rw [hnorm_v]; ring
  have hvgeom_bloch : geomScalarPotentialBloch coeff (ex3RepairedField B₀ a) R =
      (coeff / 4) * deriv a (R 1) ^ 2 := by
    rw [geomScalarPotentialBloch_def]
    have hunit : ∀ x : EuclideanSpace ℝ (Fin 3),
        unitVec (ex3RepairedField B₀ a x) = !₂[Real.sin (a (x 1)), 0, Real.cos (a (x 1))] :=
      fun x ↦ by
        rw [unitVec_def, norm_ex3RepairedField hB₀.le, ex3RepairedField_def, smul_smul,
          inv_mul_cancel₀ hB₀.ne', one_smul]
    simp_rw [hunit]
    have ha' := ha.hasDerivAt
    have hsin_d : HasDerivAt (fun y : ℝ ↦ Real.sin (a y))
        (Real.cos (a (R 1)) * deriv a (R 1)) (R 1) := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (a (R 1))).comp (R 1) ha'
    have hcos_d : HasDerivAt (fun y : ℝ ↦ Real.cos (a y))
        (-Real.sin (a (R 1)) * deriv a (R 1)) (R 1) := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (a (R 1))).comp (R 1) ha'
    have hg := hasDerivAt_toLp_fin3 hsin_d (hasDerivAt_const (R 1) 0) hcos_d
    let w : EuclideanSpace ℝ (Fin 3) :=
      !₂[Real.cos (a (R 1)) * deriv a (R 1), 0, -Real.sin (a (R 1)) * deriv a (R 1)]
    have hpd : ∀ i : Fin 3,
        partialDeriv i (fun x : EuclideanSpace ℝ (Fin 3) ↦
          !₂[Real.sin (a (x 1)), 0, Real.cos (a (x 1))]) R = if i = 1 then w else 0 :=
      fun i ↦ partialDeriv_comp_coord 1 i hg
    rw [Fin.sum_univ_three, hpd 0, hpd 1, hpd 2]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, norm_zero, zero_pow two_ne_zero, zero_add,
      add_zero, norm_fin3_sq]
    have hnorm3 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = deriv a (R 1) ^ 2 := by
      change (Real.cos (a (R 1)) * deriv a (R 1)) ^ 2 + 0 ^ 2 +
          (-Real.sin (a (R 1)) * deriv a (R 1)) ^ 2 = deriv a (R 1) ^ 2
      linear_combination deriv a (R 1) ^ 2 * Real.cos_sq_add_sin_sq (a (R 1))
    rw [hnorm3]
  exact ⟨hham, hdiv, hdyn, hnorm, heig, hberry, hvgeom_e, hvgeom_bloch⟩

/-- `Fᵢⱼ = 0` curvature and `V_geom = (ħ² / (8m)) (a'(y))² ≥ 0` in Section 5 Example 3
(`mainclean.tex:434-435`). -/
theorem ex3_repaired_berryCurvature_zero_and_nonneg {a : ℝ → ℝ}
    (ha : Differentiable ℝ a) (hbar m : ℝ) (hm : 0 < m)
    (i j : Fin 3) (R : EuclideanSpace ℝ (Fin 3)) :
    berryCurvatureFromConn (berryConnection (ex3GroundState a)) i j R = 0 ∧
    geomScalarPotential (hbar ^ 2 / (2 * m)) (ex3GroundState a) R =
      (hbar ^ 2 / (8 * m)) * deriv a (R 1) ^ 2 ∧
    0 ≤ geomScalarPotential (hbar ^ 2 / (2 * m)) (ex3GroundState a) R := by
  have hzero : ∀ k : Fin 3, berryConnection (ex3GroundState a) k = fun _ ↦ (0 : ℂ) := fun k ↦
    funext fun x ↦ (ex3_repaired_field 1 zero_lt_one 0 x (ha (x 1))).2.2.2.2.2.1 k
  have hcurv : berryCurvatureFromConn (berryConnection (ex3GroundState a)) i j R = 0 := by
    rw [berryCurvatureFromConn_def, hzero i, hzero j, partialDeriv_const, partialDeriv_const,
      sub_zero]
  have hv := (ex3_repaired_field 1 zero_lt_one (hbar ^ 2 / (2 * m)) R (ha (R 1))).2.2.2.2.2.2.1
  have hval : geomScalarPotential (hbar ^ 2 / (2 * m)) (ex3GroundState a) R =
      (hbar ^ 2 / (8 * m)) * deriv a (R 1) ^ 2 := by rw [hv]; ring
  refine ⟨hcurv, hval, ?_⟩
  rw [hval]; positivity

end Example3IsolatingVGeom

section EarnshawAndWing

/-- **Section 7 Earnshaw's Theorem (`mainclean.tex:513-517`)**:
A harmonic scalar potential `V : ℝ³ → ℝ` cannot have a strict local minimum at any point `x`. -/
theorem earnshaw_no_strictLocalMin {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hV : HarmonicAt V x) :
    ¬ (∀ᶠ y in 𝓝[≠] x, V x < V y) := by
  intro hstrict
  have hmin : IsLocalMin V x := by
    change ∀ᶠ y in 𝓝 x, V x ≤ V y
    filter_upwards [eventually_nhdsWithin_iff.mp hstrict] with y hy
    rcases eq_or_ne y x with rfl | hne <;> [exact le_rfl; exact (hy hne).le]
  have heq : ∀ᶠ y in 𝓝 x, V y = V x :=
    TauCeti.eventually_eq_of_laplacian_nonpos_of_isLocalMin hV.1 (hV.2.mono fun y hy ↦ hy.le) hmin
  have hcontra : ∀ᶠ y in 𝓝[≠] x, False :=
    (eventually_nhdsWithin_of_eventually_nhds heq).and hstrict |>.mono fun y hy ↦
      (lt_irrefl (V x)) (hy.1 ▸ hy.2)
  exact hcontra.exists.choose_spec

/-- Dual form of Earnshaw's theorem: a harmonic scalar potential `V : ℝ³ → ℝ` cannot have a
strict local maximum at any point `x`. -/
theorem earnshaw_no_strictLocalMax {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hV : HarmonicAt V x) :
    ¬ (∀ᶠ y in 𝓝[≠] x, V y < V x) := by
  simpa only [Pi.neg_apply, neg_lt_neg_iff] using earnshaw_no_strictLocalMin hV.neg

/-- **Section 7 Wing's identity (`mainclean.tex:527`)**:
If `B : ℝ³ → ℝ³` is `C²` at `x` with `Δ B x = 0` and `B x ≠ 0`, then
`Δ (fun y ↦ ‖B y‖) x = ‖B x‖ * ∑ i : Fin 3, ‖∂ᵢ B̂(x)‖²`. -/
theorem laplacian_norm_harmonic_eq {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hB : ContDiffAt ℝ 2 B x) (hΔ : Δ B x = 0) (hBx : B x ≠ 0) :
    Δ (fun y ↦ ‖B y‖) x =
      ‖B x‖ * ∑ i : Fin 3, ‖partialDeriv i (fun y ↦ unitVec (B y)) x‖ ^ 2 := by
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖B y‖ ^ 2
  have hq : ContDiffAt ℝ 2 q x := hB.norm_sq ℝ
  have hnorm_pos : 0 < ‖B x‖ := norm_pos_iff.mpr hBx
  have hq_pos : 0 < q x := pow_pos hnorm_pos 2
  have hcomp_fun : (Real.sqrt ∘ q) = (fun y ↦ ‖B y‖) :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg (B y))
  have hlap_comp := (Real.contDiffAt_sqrt hq_pos.ne').laplacian_comp hq
  rw [hcomp_fun] at hlap_comp
  have hderiv_sqrt : deriv Real.sqrt (q x) = (2 * ‖B x‖)⁻¹ := by
    simpa [q, Real.sqrt_sq hnorm_pos.le] using (Real.hasDerivAt_sqrt hq_pos.ne').deriv
  have hderiv2_sqrt : deriv (deriv Real.sqrt) (q x) = -(4 * ‖B x‖ ^ 3)⁻¹ := by
    have hev : deriv Real.sqrt =ᶠ[𝓝 (q x)] fun t : ℝ ↦ (2 * Real.sqrt t)⁻¹ := by
      filter_upwards [Ioi_mem_nhds hq_pos] with t ht
      simpa [one_div] using (Real.hasDerivAt_sqrt ht.ne').deriv
    have hden_ne : 2 * Real.sqrt (q x) ≠ 0 := by rw [Real.sqrt_sq hnorm_pos.le]; positivity
    have hd_inv : HasDerivAt (fun t : ℝ ↦ (2 * Real.sqrt t)⁻¹)
        (-(2 * (1 / (2 * Real.sqrt (q x)))) / (2 * Real.sqrt (q x)) ^ 2) (q x) :=
      ((Real.hasDerivAt_sqrt hq_pos.ne').const_mul 2).inv hden_ne
    rw [hev.deriv_eq, hd_inv.deriv]
    dsimp only [q]; rw [Real.sqrt_sq hnorm_pos.le]; field_simp [hnorm_pos.ne']; ring
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hBd : DifferentiableAt ℝ B x := hB.differentiableAt (by norm_num)
  have hqf_deriv : HasFDerivAt q (2 • (innerSL ℝ (B x)).comp (fderiv ℝ B x)) x :=
    hBd.hasFDerivAt.norm_sq
  have hgrad_sq : ‖∇ q x‖ ^ 2 = 4 * ∑ i : Fin 3, ⟪B x, partialDeriv i B x⟫_ℝ ^ 2 := by
    rw [← b.sum_sq_inner_left (∇ q x)]
    have hterm : ∀ i : Fin 3, ⟪∇ q x, b i⟫_ℝ ^ 2 = 4 * ⟪B x, partialDeriv i B x⟫_ℝ ^ 2 := fun i ↦ by
      rw [inner_gradient_left, hqf_deriv.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
        Nat.cast_ofNat]
      dsimp only [b]; rw [← partialDeriv_def]; ring
    simp_rw [hterm, ← Finset.mul_sum]
  have hlap_q : Δ q x = 2 * ∑ i : Fin 3, ‖partialDeriv i B x‖ ^ 2 := by
    have hnq := hB.laplacian_norm_sq b
    change Δ q x = 2 * ∑ i : Fin 3, ‖fderiv ℝ B x (b i)‖ ^ 2 + 2 * ⟪B x, Δ B x⟫_ℝ at hnq
    rw [hΔ, inner_zero_right, mul_zero, add_zero] at hnq
    dsimp only [b] at hnq; simp_rw [← partialDeriv_def] at hnq; exact hnq
  have hinv_norm_deriv : HasFDerivAt (fun y ↦ ‖B y‖⁻¹)
      ((-(‖B x‖ ^ 3)⁻¹) • (innerSL ℝ (B x)).comp (fderiv ℝ B x)) x := by
    have hcomp : HasFDerivAt (fun y ↦ (Real.sqrt (q y))⁻¹)
        ((-(2 * Real.sqrt (q x) * Real.sqrt (q x) ^ 2)⁻¹) •
          (2 • (innerSL ℝ (B x)).comp (fderiv ℝ B x))) x := by
      have hd1 := (Real.hasDerivAt_sqrt hq_pos.ne').inv (Real.sqrt_pos.mpr hq_pos).ne'
      have hval : -(1 / (2 * Real.sqrt (q x))) / Real.sqrt (q x) ^ 2 =
          -(2 * Real.sqrt (q x) * Real.sqrt (q x) ^ 2)⁻¹ := by
        field_simp [(Real.sqrt_pos.mpr hq_pos).ne']
      exact (hval ▸ hd1).comp_hasFDerivAt x hqf_deriv
    have hfn : (fun y ↦ (Real.sqrt (q y))⁻¹) = (fun y ↦ ‖B y‖⁻¹) :=
      funext fun y ↦ by simp only [q, Real.sqrt_sq (norm_nonneg (B y))]
    have hsc : (-(2 * Real.sqrt (q x) * Real.sqrt (q x) ^ 2)⁻¹) •
          (2 • (innerSL ℝ (B x)).comp (fderiv ℝ B x)) =
        (-(‖B x‖ ^ 3)⁻¹) • (innerSL ℝ (B x)).comp (fderiv ℝ B x) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]; congr 1
      dsimp only [q]; rw [Real.sqrt_sq hnorm_pos.le]; field_simp [hnorm_pos.ne']; ring
    exact hfn ▸ hsc ▸ hcomp
  have hunit_deriv : HasFDerivAt (fun y ↦ unitVec (B y))
      (‖B x‖⁻¹ • fderiv ℝ B x + ContinuousLinearMap.smulRight
        ((-(‖B x‖ ^ 3)⁻¹) • (innerSL ℝ (B x)).comp (fderiv ℝ B x)) (B x)) x := by
    have hfn : (fun y ↦ unitVec (B y)) = (fun y ↦ ‖B y‖⁻¹ • B y) := funext fun y ↦ unitVec_def (B y)
    rw [hfn]; exact hinv_norm_deriv.smul hBd.hasFDerivAt
  have hterm_unit : ∀ i : Fin 3,
      ‖B x‖ * ‖partialDeriv i (fun y ↦ unitVec (B y)) x‖ ^ 2 =
        ‖B x‖⁻¹ * ‖partialDeriv i B x‖ ^ 2 -
          (‖B x‖ ^ 3)⁻¹ * ⟪B x, partialDeriv i B x⟫_ℝ ^ 2 := by
    intro i; rw [partialDeriv_def, hunit_deriv.fderiv]
    set dB := partialDeriv i B x
    have hdB : fderiv ℝ B x (b i) = dB := (partialDeriv_def i B x).symm
    have hvec : (‖B x‖⁻¹ • fderiv ℝ B x + ContinuousLinearMap.smulRight
          ((-(‖B x‖ ^ 3)⁻¹) • (innerSL ℝ (B x)).comp (fderiv ℝ B x)) (B x)) (b i) =
        ‖B x‖⁻¹ • dB + (-(‖B x‖ ^ 3)⁻¹ * ⟪B x, dB⟫_ℝ) • B x := by simp [hdB, smul_eq_mul]
    rw [show b i = (EuclideanSpace.basisFun (Fin 3) ℝ) i from rfl] at hvec
    rw [hvec, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm dB (B x)]
    field_simp [hnorm_pos.ne']; ring
  have hrhs : ‖B x‖ * ∑ i : Fin 3, ‖partialDeriv i (fun y ↦ unitVec (B y)) x‖ ^ 2 =
      ‖B x‖⁻¹ * ∑ i : Fin 3, ‖partialDeriv i B x‖ ^ 2 -
        (‖B x‖ ^ 3)⁻¹ * ∑ i : Fin 3, ⟪B x, partialDeriv i B x⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hterm_unit i, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hlap_comp, hderiv2_sqrt, hgrad_sq, hderiv_sqrt, hlap_q, hrhs]
  field_simp [hnorm_pos.ne']; ring

/-- `Δ ‖B‖ x ≥ 0` whenever `B` is `C²` at `x` with `Δ B x = 0` and `B x ≠ 0`. -/
theorem laplacian_norm_harmonic_nonneg
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hB : ContDiffAt ℝ 2 B x) (hΔ : Δ B x = 0) (hBx : B x ≠ 0) :
    0 ≤ Δ (fun y ↦ ‖B y‖) x := by
  rw [laplacian_norm_harmonic_eq hB hΔ hBx]
  exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Section 7 Wing's Laplacian inequality (`mainclean.tex:527`)**:
For `μ ≥ 0` and `B` harmonic (`Δ B x = 0`) with `B x ≠ 0`, `Δ V_dyn(x) ≤ 0`. -/
theorem wing_laplacian_dynPotential_nonpos {μ : ℝ} (hμ : 0 ≤ μ)
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hB : ContDiffAt ℝ 2 B x) (hΔ : Δ B x = 0) (hBx : B x ≠ 0) :
    Δ (dynPotential μ B) x ≤ 0 := by
  have hfun : dynPotential μ B = (-μ) • fun y ↦ ‖B y‖ := by funext y; simp [dynPotential_def]
  rw [hfun, laplacian_smul (-μ) (hB.norm ℝ hBx), smul_eq_mul]
  nlinarith [laplacian_norm_harmonic_nonneg hB hΔ hBx]

/-- Equivalent `-Δ V_dyn(x) ≥ 0` form of Wing's inequality (`mainclean.tex:527`). -/
theorem wing_neg_laplacian_dynPotential_nonneg {μ : ℝ} (hμ : 0 ≤ μ)
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hB : ContDiffAt ℝ 2 B x) (hΔ : Δ B x = 0) (hBx : B x ≠ 0) :
    0 ≤ -Δ (dynPotential μ B) x :=
  neg_nonneg.mpr (wing_laplacian_dynPotential_nonpos hμ hB hΔ hBx)

/-- **Section 7 Wing's Theorem (local at `x`, `mainclean.tex:526-529`)**:
If `B : ℝ³ → ℝ³` is harmonic at `x` and `μ > 0`, then `V_dyn = -μ ‖B‖` cannot have a strict
local minimum at `x` (covering both `B x ≠ 0` and `B x = 0`). -/
theorem wing_no_strictLocalMin_at {μ : ℝ} (hμ : 0 < μ)
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hB : HarmonicAt B x) :
    ¬ (∀ᶠ y in 𝓝[≠] x, dynPotential μ B x < dynPotential μ B y) := by
  intro hstrict
  by_cases hBx : B x = 0
  · have hx0 : dynPotential μ B x = 0 := by rw [dynPotential_def, hBx, norm_zero, mul_zero]
    have hle : ∀ y, dynPotential μ B y ≤ 0 := fun y ↦ by
      rw [dynPotential_def]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (norm_nonneg _)
    have hcontra : ∀ᶠ y in 𝓝[≠] x, False := hstrict.mono fun y hy ↦ by linarith [hx0, hle y]
    exact hcontra.exists.choose_spec
  · have hmin : IsLocalMin (dynPotential μ B) x := by
      change ∀ᶠ y in 𝓝 x, dynPotential μ B x ≤ dynPotential μ B y
      filter_upwards [eventually_nhdsWithin_iff.mp hstrict] with y hy
      rcases eq_or_ne y x with rfl | hne <;> [exact le_rfl; exact (hy hne).le]
    have hlap : ∀ᶠ y in 𝓝 x, Δ (dynPotential μ B) y ≤ 0 :=
      ((hB.1.eventually (by simp)).and (hB.2.and (hB.1.continuousAt.eventually_ne hBx))).mono
        fun y ⟨hcy, hΔy, hney⟩ ↦ wing_laplacian_dynPotential_nonpos hμ.le hcy hΔy hney
    have hvdyn_cd : ContDiffAt ℝ 2 (dynPotential μ B) x := by
      have hfun : dynPotential μ B = fun y ↦ (-μ) * ‖B y‖ := by funext y; simp [dynPotential_def]
      rw [hfun]; exact contDiffAt_const.mul (hB.1.norm ℝ hBx)
    have heq : ∀ᶠ y in 𝓝 x, dynPotential μ B y = dynPotential μ B x :=
      TauCeti.eventually_eq_of_laplacian_nonpos_of_isLocalMin hvdyn_cd hlap hmin
    have hcontra : ∀ᶠ y in 𝓝[≠] x, False :=
      (eventually_nhdsWithin_of_eventually_nhds heq).and hstrict |>.mono fun y hy ↦
        (lt_irrefl (dynPotential μ B x)) (hy.1 ▸ hy.2)
    exact hcontra.exists.choose_spec

/-- **Section 7 Wing's Theorem on an open domain `Ω` (`mainclean.tex:526-529`)**:
If `B : ℝ³ → ℝ³` is harmonic on an open set `Ω ⊆ ℝ³` and `μ > 0`, then `V_dyn = -μ ‖B‖` has no
strict local minimum at any `x ∈ Ω`. -/
theorem wing_no_strictLocalMin {μ : ℝ} (hμ : 0 < μ)
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hB : HarmonicOnNhd B Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) :
    ¬ (∀ᶠ y in 𝓝[≠] x, dynPotential μ B x < dynPotential μ B y) :=
  wing_no_strictLocalMin_at hμ (hB x hx)

end EarnshawAndWing

section ScalingLaws

/-- **Section 7 Spatial Scaling Law for `V_dyn` (`mainclean.tex:583-585`)**:
Rescaling trap geometry by `B_f(x) = B(f⁻¹ • x)` leaves `V_dyn` pointwise invariant. -/
theorem scaling_spatial_dynPotential (μ f : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    dynPotential μ (fun y ↦ B (f⁻¹ • y)) x = dynPotential μ B (f⁻¹ • x) := by
  simp [dynPotential_def]

/-- **Section 7 Spatial Scaling Law for `V_geom` (`mainclean.tex:583-585`)**:
Rescaling trap geometry by `f > 0` (`B_f(x) = B(f⁻¹ • x)`) scales `V_geom` by `f⁻¹ ^ 2`. -/
theorem scaling_spatial_geomPotentialBloch (coeff : ℝ) {f : ℝ} (hf : 0 < f)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    geomScalarPotentialBloch coeff (fun y ↦ B (f⁻¹ • y)) x =
      f⁻¹ ^ 2 * geomScalarPotentialBloch coeff B (f⁻¹ • x) := by
  let l : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 f⁻¹ (inv_ne_zero hf.ne'))
  have hl : ⇑l = fun y : EuclideanSpace ℝ (Fin 3) ↦ f⁻¹ • y := funext fun y ↦ by simp [l]
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z ↦ unitVec (B z)
  have hcomp : (fun y ↦ unitVec (B (f⁻¹ • y))) = g ∘ l := funext fun y ↦ by simp [g, hl]
  have hfderiv : fderiv ℝ (g ∘ l) x =
      (fderiv ℝ g (l x)).comp (l : EuclideanSpace ℝ (Fin 3) →L[ℝ] _) := by
    by_cases hg : DifferentiableAt ℝ g (l x)
    · exact (hg.hasFDerivAt.comp x l.hasFDerivAt).fderiv
    · have hnot : ¬ DifferentiableAt ℝ (g ∘ l) x := by
        intro h
        have heq : (g ∘ l) ∘ l.symm = g := funext fun z ↦ by simp
        have hlx : l.symm (l x) = x := l.symm_apply_apply x
        have hcomp_d : DifferentiableAt ℝ ((g ∘ l) ∘ l.symm) (l x) :=
          (hlx.symm ▸ h).comp (l x) l.symm.differentiableAt
        rw [heq] at hcomp_d; exact hg hcomp_d
      rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hg,
        ContinuousLinearMap.zero_comp]
  have hderiv : ∀ i : Fin 3,
      partialDeriv i (fun y ↦ unitVec (B (f⁻¹ • y))) x =
        f⁻¹ • partialDeriv i (fun z ↦ unitVec (B z)) (f⁻¹ • x) := fun i ↦ by
    rw [partialDeriv_def, partialDeriv_def, hcomp, hfderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hl, g]
    rw [ContinuousLinearMap.map_smul]
  rw [geomScalarPotentialBloch_def, geomScalarPotentialBloch_def]
  simp_rw [hderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf.le), mul_pow, ← Finset.mul_sum]
  ring

/-- When `0 < f < 1`, miniaturizing a trap by factor `f` strictly amplifies a nonzero
geometric scalar potential (`1 < f⁻¹ ^ 2`). -/
theorem scaling_spatial_geomPotentialBloch_lt_one {coeff f : ℝ} (hf0 : 0 < f) (hf1 : f < 1)
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hpos : 0 < geomScalarPotentialBloch coeff B (f⁻¹ • x)) :
    geomScalarPotentialBloch coeff B (f⁻¹ • x) <
      geomScalarPotentialBloch coeff (fun y ↦ B (f⁻¹ • y)) x := by
  rw [scaling_spatial_geomPotentialBloch coeff hf0]
  have hinv : 1 < f⁻¹ := (one_lt_inv₀ hf0).mpr hf1
  have hinv2 : 1 < f⁻¹ ^ 2 := one_lt_pow₀ hinv two_ne_zero
  nlinarith

/-- **Section 7 Magnetic-Field Magnitude Scaling Laws (`mainclean.tex:586`)**:
Rescaling the magnetic field amplitude by `c > 0` (`B_c(x) = c • B(x)`) scales `V_dyn` linearly
by `c` while leaving `V_geom` completely unchanged. -/
theorem scaling_field_magnitude (μ coeff : ℝ) {c : ℝ} (hc : 0 < c)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    dynPotential μ (fun y ↦ c • B y) x = c * dynPotential μ B x ∧
    geomScalarPotentialBloch coeff (fun y ↦ c • B y) x = geomScalarPotentialBloch coeff B x := by
  refine ⟨?_, ?_⟩
  · rw [dynPotential_def, dynPotential_def, norm_smul, Real.norm_of_nonneg hc.le]; ring
  · have hunit : (fun y ↦ unitVec (c • B y)) = (fun y ↦ unitVec (B y)) := by
      funext y
      rw [unitVec_def, unitVec_def, norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul,
        mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
    rw [geomScalarPotentialBloch_def, geomScalarPotentialBloch_def, hunit]

end ScalingLaws

end Papers.arxiv_2208_03001
