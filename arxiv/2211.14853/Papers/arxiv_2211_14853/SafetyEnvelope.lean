module

/- Source paper attribution (adapted work):
   Creators: Jean Pierre Allamaa, Panagiotis Patrinos, Herman Van der Auweraer, Tong Duy Son.
   Title: Safety Envelope for Orthogonal Collocation Methods in Embedded Optimal Control.
   Source: arXiv:2211.14853 (v2) (https://arxiv.org/abs/2211.14853).
   Copyright: Copyright (c) 2022 Jean Pierre Allamaa, Panagiotis Patrinos,
     Herman Van der Auweraer, Tong Duy Son.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
     legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Warranty disclaimer: The source is provided as-is without warranties (CC BY 4.0 Section 5).
   Modifications: This Lean 4 module is an AI-generated formalization adapted from the source.
   Non-endorsement: No endorsement by the original authors or arXiv is implied. -/

public import Papers.arxiv_2211_14853.AcademicExample
public import Papers.arxiv_2211_14853.Collocation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Legendre-Spline Safety Envelope, SOCSE NLP, and Section 4.1 Formalization Notes

Formalizes Section 4.1 and the SOCSE feasibility witness of Section 4.2 of Jean Pierre Allamaa,
Panagiotis Patrinos, Herman Van der Auweraer, and Tong Duy Son, *Safety Envelope for Orthogonal
Collocation Methods in Embedded Optimal Control* (`arXiv:2211.14853v2`), under standard Lean axioms
(analytical Pontryagin optimality and uniqueness for Section 4.2 live in
`Papers.arxiv_2211_14853.AcademicExample`):

1. **Vector-valued Legendre-spline safety envelope and SOCSE NLP (Section 4.1)**: linear
   Legendre-to-Bernstein envelope map `safetyEnvelopeCoeffs`, Bernstein enclosure, box constraint
   `SatisfiesEnvelopeBox`, continuous-time box safety on `[-1, 1]` and `[t₀, t_f]`, convexity,
   Cargo–Shisha endpoint exactness, SOCSE NLP cost `socseNLPCost` (`lglQuadrature` and
   `bolzaObjective` bridges), feasibility `IsSOCSEFeasible`, smooth continuous-time safety
   (`isSOCSEFeasible_continuous_safety`), and a 3-node LGL nodal-unsafety separation witness
   (`exists_nodal_safe_continuously_unsafe`).
2. **Constrained academic OCP SOCSE witness (Section 4.2)**: exact rational degree-`2` SOCSE
   feasible witness (`exists_academic_socse_feasible_witness`).
3. **Section 4.1 formalization notes**: Eq. (9a) (`ecc23_safetyenvelopecollocation.tex:227`,
   `printedBernsteinCoeff_one_ne_eval`), `\mathcal{E}` triangularity
   (`ecc23_safetyenvelopecollocation.tex:239-243`, `not_isUpperTriangular_affineUnitToSymmMatrix`),
   and Eq. (13) terminal-cost bracketing (`ecc23_safetyenvelopecollocation.tex:258-259`,
   `socseNLPCost_ne_bracketed_terminal`).

## Main declarations (`namespace Papers.arxiv_2211_14853`)

- Safety envelope:
  `safetyEnvelopeCoeffs`, `safetyEnvelopeCoeffs_col`,
  `sum_mul_legendre_two_mul_sub_one_eq_envelope`, `inf'_safetyEnvelopeCoeffs_le`,
  `le_sup'_safetyEnvelopeCoeffs`, `SatisfiesEnvelopeBox`, `continuous_box_safety_of_envelope`,
  `continuous_box_safety_physical_horizon`, `convex_setOf_satisfiesEnvelopeBox`,
  `safety_envelope_min_exact_iff`, `safety_envelope_max_exact_iff`.
- SOCSE NLP & academic witness:
  `socseNLPCost`, `socseNLPCost_eq_lglQuadrature`, `socseNLPCost_eq_bolzaObjective_of_poly`,
  `IsSOCSEFeasible`, `IsSOCSEFeasible.satisfiesCollocationDynamics`,
  `isSOCSEFeasible_continuous_safety`, `exists_nodal_safe_continuously_unsafe`,
  `exists_academic_socse_feasible_witness`.
- Section 4.1 formalization notes (`arXiv:2211.14853v2`): `printedBernsteinCoeff`,
  `printedBernsteinCoeff_one_ne_eval` (`a_j` typo in Eq. (9a)),
  `not_isUpperTriangular_affineUnitToSymmMatrix` (`\mathcal{E}` is lower triangular), and
  `socseNLPCost_ne_bracketed_terminal` (`\phi` unscaled vs. bracketed in Eq. (13)).
-/

public section

namespace Papers.arxiv_2211_14853

noncomputable section

open Matrix MeasureTheory NumericalAnalysis.DiscontinuousGalerkin
  NumericalAnalysis.SummationByParts Set
open scoped Polynomial

/-! ### 1. Vector-Valued Legendre-Spline Safety Envelope and SOCSE NLP -/

section SafetyEnvelope

/-- Bernstein safety-envelope coefficient matrix `C_M * α ∈ ℝ^{(M+1) × d}` obtained by multiplying
Legendre-spline coefficients `α` on the left by `Polynomial.legendreToBernsteinMatrix M`. -/
def safetyEnvelopeCoeffs (M d : ℕ) (α : Matrix (Fin (M + 1)) (Fin d) ℝ) :
    Matrix (Fin (M + 1)) (Fin d) ℝ :=
  Polynomial.legendreToBernsteinMatrix M * α

lemma safetyEnvelopeCoeffs_def (M d : ℕ) (α : Matrix (Fin (M + 1)) (Fin d) ℝ) :
    safetyEnvelopeCoeffs M d α = Polynomial.legendreToBernsteinMatrix M * α := by
  unfold safetyEnvelopeCoeffs; rfl

@[simp, grind =]
lemma safetyEnvelopeCoeffs_apply (M d : ℕ) (α : Matrix (Fin (M + 1)) (Fin d) ℝ)
    (j : Fin (M + 1)) (r : Fin d) :
    safetyEnvelopeCoeffs M d α j r =
      (Polynomial.legendreToBernsteinMatrix M *ᵥ fun k ↦ α k r) j := by
  unfold safetyEnvelopeCoeffs; rfl

/-- Each column `r` of `safetyEnvelopeCoeffs M d α` equals the matrix-vector product of
`Polynomial.legendreToBernsteinMatrix M` with column `r` of `α`. -/
theorem safetyEnvelopeCoeffs_col (M d : ℕ) (α : Matrix (Fin (M + 1)) (Fin d) ℝ) (r : Fin d) :
    (fun j ↦ safetyEnvelopeCoeffs M d α j r) =
      Polynomial.legendreToBernsteinMatrix M *ᵥ fun k ↦ α k r := by
  funext j; exact safetyEnvelopeCoeffs_apply M d α j r

/-- Componentwise Legendre-to-Bernstein identity under `τ = 2 τ_* - 1` mapping `[0, 1]` onto
`[-1, 1]`. -/
theorem sum_mul_legendre_two_mul_sub_one_eq_envelope (M d : ℕ)
    (α : Matrix (Fin (M + 1)) (Fin d) ℝ) (τ_star : ℝ) (r : Fin d) :
    ∑ j : Fin (M + 1), α j r * (Polynomial.legendre j).eval (2 * τ_star - 1) =
      ∑ j : Fin (M + 1), safetyEnvelopeCoeffs M d α j r *
        (bernsteinPolynomial ℝ M j).eval τ_star := by
  simpa only [safetyEnvelopeCoeffs_apply] using
    Polynomial.sum_mul_legendre_eval_two_mul_sub_one M (fun k ↦ α k r) τ_star

/-- Lower Bernstein safety-envelope bound on `[-1, 1]` for component `r` of a degree-`M`
Legendre spline. -/
theorem inf'_safetyEnvelopeCoeffs_le (M d : ℕ) (α : Matrix (Fin (M + 1)) (Fin d) ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (r : Fin d) :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ safetyEnvelopeCoeffs M d α j r) ≤
      ∑ j : Fin (M + 1), α j r * (Polynomial.legendre j).eval τ := by
  rw [safetyEnvelopeCoeffs_col]
  exact Polynomial.inf'_le_sum_mul_legendre_eval_of_mem_Icc M (fun k ↦ α k r) hτ

/-- Upper Bernstein safety-envelope bound on `[-1, 1]` for component `r` of a degree-`M`
Legendre spline. -/
theorem le_sup'_safetyEnvelopeCoeffs (M d : ℕ) (α : Matrix (Fin (M + 1)) (Fin d) ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (r : Fin d) :
    ∑ j : Fin (M + 1), α j r * (Polynomial.legendre j).eval τ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ safetyEnvelopeCoeffs M d α j r) := by
  rw [safetyEnvelopeCoeffs_col]
  exact Polynomial.sum_mul_legendre_eval_le_sup'_of_mem_Icc M (fun k ↦ α k r) hτ

/-- Linear Bernstein safety-envelope box constraint requiring every coefficient `(C_M α)_{j, r}` to
lie within `[lo r, hi r]`. -/
def SatisfiesEnvelopeBox (M d : ℕ) (lo hi : Fin d → ℝ)
    (α : Matrix (Fin (M + 1)) (Fin d) ℝ) : Prop :=
  ∀ j : Fin (M + 1), ∀ r : Fin d,
    lo r ≤ safetyEnvelopeCoeffs M d α j r ∧ safetyEnvelopeCoeffs M d α j r ≤ hi r

lemma satisfiesEnvelopeBox_def (M d : ℕ) (lo hi : Fin d → ℝ)
    (α : Matrix (Fin (M + 1)) (Fin d) ℝ) :
    SatisfiesEnvelopeBox M d lo hi α =
      ∀ j : Fin (M + 1), ∀ r : Fin d,
        lo r ≤ safetyEnvelopeCoeffs M d α j r ∧ safetyEnvelopeCoeffs M d α j r ≤ hi r := by
  unfold SatisfiesEnvelopeBox; rfl

@[simp, grind =]
lemma satisfiesEnvelopeBox_iff (M d : ℕ) (lo hi : Fin d → ℝ)
    (α : Matrix (Fin (M + 1)) (Fin d) ℝ) :
    SatisfiesEnvelopeBox M d lo hi α ↔
      ∀ j : Fin (M + 1), ∀ r : Fin d,
        lo r ≤ safetyEnvelopeCoeffs M d α j r ∧ safetyEnvelopeCoeffs M d α j r ≤ hi r := by
  rw [satisfiesEnvelopeBox_def]

/-- **Continuous-time box safety on `[-1, 1]`**: if `α` satisfies `SatisfiesEnvelopeBox M d lo hi`,
then every component `r` of the Legendre spline remains inside `[lo r, hi r]` for all
`τ ∈ [-1, 1]`. -/
theorem continuous_box_safety_of_envelope {M d : ℕ} {lo hi : Fin d → ℝ}
    {α : Matrix (Fin (M + 1)) (Fin d) ℝ}
    (h : SatisfiesEnvelopeBox M d lo hi α) {τ : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (r : Fin d) :
    lo r ≤ ∑ j : Fin (M + 1), α j r * (Polynomial.legendre j).eval τ ∧
      ∑ j : Fin (M + 1), α j r * (Polynomial.legendre j).eval τ ≤ hi r := by
  rw [satisfiesEnvelopeBox_iff] at h
  exact Polynomial.box_bounds_of_legendreToBernstein_box
    (fun j ↦ by simpa only [safetyEnvelopeCoeffs_apply] using h j r) τ hτ

/-- **Continuous-time box safety on any physical horizon `[t₀, t_f]` (`t₀ < t_f`)**: pulling back
via `τ = (2 t - (t_f + t₀)) / (t_f - t₀)` preserves box safety everywhere on `[t₀, t_f]`. -/
theorem continuous_box_safety_physical_horizon {M d : ℕ} {lo hi : Fin d → ℝ}
    {α : Matrix (Fin (M + 1)) (Fin d) ℝ}
    (h : SatisfiesEnvelopeBox M d lo hi α) {t₀ t_f t : ℝ} (ht₀f : t₀ < t_f)
    (ht : t ∈ Set.Icc t₀ t_f) (r : Fin d) :
    lo r ≤ ∑ j : Fin (M + 1), α j r *
        (Polynomial.legendre j).eval ((2 * t - (t_f + t₀)) / (t_f - t₀)) ∧
      ∑ j : Fin (M + 1), α j r *
        (Polynomial.legendre j).eval ((2 * t - (t_f + t₀)) / (t_f - t₀)) ≤ hi r := by
  have hpos : 0 < t_f - t₀ := sub_pos.mpr ht₀f
  exact continuous_box_safety_of_envelope h
    ⟨(le_div_iff₀ hpos).mpr (by linarith [ht.1]), (div_le_iff₀ hpos).mpr (by linarith [ht.2])⟩ r

/-- **Convexity of the safety-envelope feasible coefficient set** in `ℝ^{(M+1) × d}`. -/
theorem convex_setOf_satisfiesEnvelopeBox (M d : ℕ) (lo hi : Fin d → ℝ) :
    Convex ℝ {α : Matrix (Fin (M + 1)) (Fin d) ℝ | SatisfiesEnvelopeBox M d lo hi α} := by
  intro α hα β hβ a b ha hb hab
  rw [Set.mem_ofPred_eq, satisfiesEnvelopeBox_iff] at hα hβ ⊢
  intro j r
  have hconv := Polynomial.convex_setOf_legendreToBernstein_box M (lo r) (hi r)
    (fun k ↦ by simpa only [safetyEnvelopeCoeffs_apply] using hα k r)
    (fun k ↦ by simpa only [safetyEnvelopeCoeffs_apply] using hβ k r) ha hb hab j
  have hcol : (fun k ↦ (a • α + b • β) k r) = a • (fun k ↦ α k r) + b • (fun k ↦ β k r) := rfl
  simpa only [safetyEnvelopeCoeffs_apply, hcol] using hconv

/-- **Cargo–Shisha lower-extremum exactness criterion** for component `r` on `[-1, 1]`. -/
theorem safety_envelope_min_exact_iff (M d : ℕ)
    (α : Matrix (Fin (M + 1)) (Fin d) ℝ) (r : Fin d) :
    sInf ((fun τ ↦ ∑ j : Fin (M + 1), α j r * (Polynomial.legendre j).eval τ) ''
        Set.Icc (-1 : ℝ) 1) =
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ safetyEnvelopeCoeffs M d α j r) ↔
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ safetyEnvelopeCoeffs M d α j r) =
          safetyEnvelopeCoeffs M d α 0 r ∨
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ safetyEnvelopeCoeffs M d α j r) =
          safetyEnvelopeCoeffs M d α (Fin.last M) r := by
  simpa only [safetyEnvelopeCoeffs_col, safetyEnvelopeCoeffs_apply] using
    Polynomial.sInf_image_legendre_eq_inf'_iff M (fun k ↦ α k r)

/-- **Cargo–Shisha upper-extremum exactness criterion** for component `r` on `[-1, 1]`. -/
theorem safety_envelope_max_exact_iff (M d : ℕ)
    (α : Matrix (Fin (M + 1)) (Fin d) ℝ) (r : Fin d) :
    sSup ((fun τ ↦ ∑ j : Fin (M + 1), α j r * (Polynomial.legendre j).eval τ) ''
        Set.Icc (-1 : ℝ) 1) =
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ safetyEnvelopeCoeffs M d α j r) ↔
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ safetyEnvelopeCoeffs M d α j r) =
          safetyEnvelopeCoeffs M d α 0 r ∨
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ safetyEnvelopeCoeffs M d α j r) =
          safetyEnvelopeCoeffs M d α (Fin.last M) r := by
  simpa only [safetyEnvelopeCoeffs_col, safetyEnvelopeCoeffs_apply] using
    Polynomial.sSup_image_legendre_eq_sup'_iff M (fun k ↦ α k r)

section SOCSENLP

variable (M P Nx Nu N_f : ℕ)

/-- SOCSE NLP Bolza objective combining terminal cost `φ(x̃(1))` with `(P + 1)`-point LGL
quadrature of the stage cost `l` over `[t₀, t_f]`. -/
def socseNLPCost (φ : (Fin Nx → ℝ) → ℝ) (l : (Fin Nx → ℝ) → (Fin Nu → ℝ) → ℝ) (t₀ t_f : ℝ)
    (α_x : Matrix (Fin (M + 1)) (Fin Nx) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin Nu) ℝ) : ℝ :=
  φ (legendreSpline M Nx α_x 1) +
    ((t_f - t₀) / 2) * ∑ i : Fin (P + 1),
      gllRefWeights P i *
        l (legendreSpline M Nx α_x (gllRefNodes P i))
          (legendreSpline M Nu α_u (gllRefNodes P i))

lemma socseNLPCost_def (φ : (Fin Nx → ℝ) → ℝ) (l : (Fin Nx → ℝ) → (Fin Nu → ℝ) → ℝ) (t₀ t_f : ℝ)
    (α_x : Matrix (Fin (M + 1)) (Fin Nx) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin Nu) ℝ) :
    socseNLPCost M P Nx Nu φ l t₀ t_f α_x α_u =
      φ (legendreSpline M Nx α_x 1) +
        ((t_f - t₀) / 2) * ∑ i : Fin (P + 1),
          gllRefWeights P i *
            l (legendreSpline M Nx α_x (gllRefNodes P i))
              (legendreSpline M Nu α_u (gllRefNodes P i)) := by
  unfold socseNLPCost; rfl

@[simp, grind =]
lemma socseNLPCost_apply (φ : (Fin Nx → ℝ) → ℝ) (l : (Fin Nx → ℝ) → (Fin Nu → ℝ) → ℝ)
    (t₀ t_f : ℝ) (α_x : Matrix (Fin (M + 1)) (Fin Nx) ℝ)
    (α_u : Matrix (Fin (M + 1)) (Fin Nu) ℝ) :
    socseNLPCost M P Nx Nu φ l t₀ t_f α_x α_u =
      φ (legendreSpline M Nx α_x 1) +
        ((t_f - t₀) / 2) * ∑ i : Fin (P + 1),
          gllRefWeights P i *
            l (legendreSpline M Nx α_x (gllRefNodes P i))
              (legendreSpline M Nu α_u (gllRefNodes P i)) := by
  unfold socseNLPCost; rfl

/-- Expression of `socseNLPCost` in terms of `lglQuadrature`. -/
theorem socseNLPCost_eq_lglQuadrature (φ : (Fin Nx → ℝ) → ℝ)
    (l : (Fin Nx → ℝ) → (Fin Nu → ℝ) → ℝ) (t₀ t_f : ℝ)
    (α_x : Matrix (Fin (M + 1)) (Fin Nx) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin Nu) ℝ) :
    socseNLPCost M P Nx Nu φ l t₀ t_f α_x α_u =
      φ (legendreSpline M Nx α_x 1) +
        ((t_f - t₀) / 2) * lglQuadrature P (fun τ ↦
          l (legendreSpline M Nx α_x τ) (legendreSpline M Nu α_u τ)) := by
  simp only [socseNLPCost_apply, lglQuadrature_apply]

/-- **Exactness of `socseNLPCost` vs `bolzaObjective`** when the running Lagrangian along the
physical-time spline agrees with a polynomial `p` of degree at most `2 * P - 1` (`1 ≤ P`,
`t₀ ≠ t_f`). -/
theorem socseNLPCost_eq_bolzaObjective_of_poly {M P Nx Nu : ℕ} (hP : 1 ≤ P)
    (φ : (Fin Nx → ℝ) → ℝ) (l : (Fin Nx → ℝ) → (Fin Nu → ℝ) → ℝ)
    {t₀ t_f : ℝ} (hne : t₀ ≠ t_f)
    (α_x : Matrix (Fin (M + 1)) (Fin Nx) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin Nu) ℝ)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2 * P - 1)
    (hl : ∀ t : ℝ,
      l (legendreSpline M Nx α_x (invAffineTime t₀ t_f t))
          (legendreSpline M Nu α_u (invAffineTime t₀ t_f t)) = p.eval t) :
    socseNLPCost M P Nx Nu φ l t₀ t_f α_x α_u =
      bolzaObjective φ l t₀ t_f
        (fun t ↦ legendreSpline M Nx α_x (invAffineTime t₀ t_f t))
        (fun t ↦ legendreSpline M Nu α_u (invAffineTime t₀ t_f t)) := by
  have hsub : t_f - t₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  have h1 : invAffineTime t₀ t_f t_f = 1 := by
    rw [invAffineTime_apply]; field_simp [hsub]; ring
  have hquad : ∀ τ : ℝ, l (legendreSpline M Nx α_x τ) (legendreSpline M Nu α_u τ) =
      p.eval (affineTime t₀ t_f τ) := fun τ ↦ by
    simpa only [invAffineTime_affineTime hne τ] using hl (affineTime t₀ t_f τ)
  rw [socseNLPCost_eq_lglQuadrature, bolzaObjective_apply, h1]
  congr 1
  calc ((t_f - t₀) / 2) * lglQuadrature P
        (fun τ ↦ l (legendreSpline M Nx α_x τ) (legendreSpline M Nu α_u τ))
      = ((t_f - t₀) / 2) * lglQuadrature P (fun τ ↦ p.eval (affineTime t₀ t_f τ)) := by
          simp_rw [hquad]
    _ = ∫ t in t₀..t_f, p.eval t := lglQuadrature_affineTime_exact_poly hP t₀ t_f hp
    _ = ∫ t in t₀..t_f,
          l (legendreSpline M Nx α_x (invAffineTime t₀ t_f t))
            (legendreSpline M Nu α_u (invAffineTime t₀ t_f t)) := by simp_rw [hl]

/-- Feasibility predicate for the full SOCSE NLP: initial condition at `τ = -1`, LGL collocation
dynamics at all `P + 1` nodes `gllRefNodes P i`, Bernstein safety-envelope state and control box
constraints, and terminal inequality constraints `g_f (x̃(1)) ≤ 0`. -/
def IsSOCSEFeasible (f : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ))
    (g_f : (Fin Nx → ℝ) → (Fin N_f → ℝ)) (t₀ t_f : ℝ) (x_bar : Fin Nx → ℝ)
    (x_lo x_hi : Fin Nx → ℝ) (u_lo u_hi : Fin Nu → ℝ)
    (α_x : Matrix (Fin (M + 1)) (Fin Nx) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin Nu) ℝ) : Prop :=
  legendreSpline M Nx α_x (-1) = x_bar ∧
    (∀ i : Fin (P + 1),
      legendreSplineDeriv M Nx α_x (gllRefNodes P i) =
        ((t_f - t₀) / 2) • f (legendreSpline M Nx α_x (gllRefNodes P i))
          (legendreSpline M Nu α_u (gllRefNodes P i))) ∧
    SatisfiesEnvelopeBox M Nx x_lo x_hi α_x ∧
    SatisfiesEnvelopeBox M Nu u_lo u_hi α_u ∧
    ∀ q : Fin N_f, g_f (legendreSpline M Nx α_x 1) q ≤ 0

lemma isSOCSEFeasible_def (f : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ))
    (g_f : (Fin Nx → ℝ) → (Fin N_f → ℝ)) (t₀ t_f : ℝ) (x_bar : Fin Nx → ℝ)
    (x_lo x_hi : Fin Nx → ℝ) (u_lo u_hi : Fin Nu → ℝ)
    (α_x : Matrix (Fin (M + 1)) (Fin Nx) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin Nu) ℝ) :
    IsSOCSEFeasible M P Nx Nu N_f f g_f t₀ t_f x_bar x_lo x_hi u_lo u_hi α_x α_u =
      (legendreSpline M Nx α_x (-1) = x_bar ∧
        (∀ i : Fin (P + 1),
          legendreSplineDeriv M Nx α_x (gllRefNodes P i) =
            ((t_f - t₀) / 2) • f (legendreSpline M Nx α_x (gllRefNodes P i))
              (legendreSpline M Nu α_u (gllRefNodes P i))) ∧
        SatisfiesEnvelopeBox M Nx x_lo x_hi α_x ∧
        SatisfiesEnvelopeBox M Nu u_lo u_hi α_u ∧
        ∀ q : Fin N_f, g_f (legendreSpline M Nx α_x 1) q ≤ 0) := by
  unfold IsSOCSEFeasible; rfl

@[simp, grind =]
lemma isSOCSEFeasible_iff (f : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ))
    (g_f : (Fin Nx → ℝ) → (Fin N_f → ℝ)) (t₀ t_f : ℝ) (x_bar : Fin Nx → ℝ)
    (x_lo x_hi : Fin Nx → ℝ) (u_lo u_hi : Fin Nu → ℝ)
    (α_x : Matrix (Fin (M + 1)) (Fin Nx) ℝ) (α_u : Matrix (Fin (M + 1)) (Fin Nu) ℝ) :
    IsSOCSEFeasible M P Nx Nu N_f f g_f t₀ t_f x_bar x_lo x_hi u_lo u_hi α_x α_u ↔
      legendreSpline M Nx α_x (-1) = x_bar ∧
        (∀ i : Fin (P + 1),
          legendreSplineDeriv M Nx α_x (gllRefNodes P i) =
            ((t_f - t₀) / 2) • f (legendreSpline M Nx α_x (gllRefNodes P i))
              (legendreSpline M Nu α_u (gllRefNodes P i))) ∧
        SatisfiesEnvelopeBox M Nx x_lo x_hi α_x ∧
        SatisfiesEnvelopeBox M Nu u_lo u_hi α_u ∧
        ∀ q : Fin N_f, g_f (legendreSpline M Nx α_x 1) q ≤ 0 := by
  rw [isSOCSEFeasible_def]

end SOCSENLP

/-- Every SOCSE-feasible coefficient pair satisfies `SatisfiesCollocationDynamics` at the
`(P + 1)`-point LGL grid `gllRefNodes P`. -/
theorem IsSOCSEFeasible.satisfiesCollocationDynamics {M P Nx Nu N_f : ℕ}
    {f : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ)}
    {g_f : (Fin Nx → ℝ) → (Fin N_f → ℝ)} {t₀ t_f : ℝ} {x_bar : Fin Nx → ℝ}
    {x_lo x_hi : Fin Nx → ℝ} {u_lo u_hi : Fin Nu → ℝ}
    {α_x : Matrix (Fin (M + 1)) (Fin Nx) ℝ} {α_u : Matrix (Fin (M + 1)) (Fin Nu) ℝ}
    (hfeas : IsSOCSEFeasible M P Nx Nu N_f f g_f t₀ t_f x_bar x_lo x_hi u_lo u_hi α_x α_u) :
    SatisfiesCollocationDynamics f t₀ t_f (gllRefNodes P) α_x α_u := by
  rw [isSOCSEFeasible_iff] at hfeas
  rw [satisfiesCollocationDynamics_iff]
  exact hfeas.2.1

/-- **Main continuous-time safety theorem for SOCSE**: every SOCSE-feasible coefficient pair
`(α_x, α_u)` induces `C^∞` physical-time trajectories `(x_phys, u_phys)` on `[t₀, t_f]` (`t₀ < t_f`)
satisfying the initial condition at `t₀`, terminal inequalities at `t_f`, exact ODE collocation at
all `P + 1` physical LGL times, and continuous state/control box bounds at every `t ∈ [t₀, t_f]`.
-/
theorem isSOCSEFeasible_continuous_safety {M P Nx Nu N_f : ℕ}
    {f : (Fin Nx → ℝ) → (Fin Nu → ℝ) → (Fin Nx → ℝ)}
    {g_f : (Fin Nx → ℝ) → (Fin N_f → ℝ)}
    {t₀ t_f : ℝ} (ht₀f : t₀ < t_f)
    {x_bar : Fin Nx → ℝ} {x_lo x_hi : Fin Nx → ℝ} {u_lo u_hi : Fin Nu → ℝ}
    {α_x : Matrix (Fin (M + 1)) (Fin Nx) ℝ} {α_u : Matrix (Fin (M + 1)) (Fin Nu) ℝ}
    (hfeas : IsSOCSEFeasible M P Nx Nu N_f f g_f t₀ t_f x_bar x_lo x_hi u_lo u_hi α_x α_u) :
    let x_phys : ℝ → Fin Nx → ℝ :=
      fun t ↦ legendreSpline M Nx α_x (invAffineTime t₀ t_f t)
    let u_phys : ℝ → Fin Nu → ℝ :=
      fun t ↦ legendreSpline M Nu α_u (invAffineTime t₀ t_f t)
    ContDiff ℝ (⊤ : ℕ∞) x_phys ∧
      ContDiff ℝ (⊤ : ℕ∞) u_phys ∧
      x_phys t₀ = x_bar ∧
      (∀ q : Fin N_f, g_f (x_phys t_f) q ≤ 0) ∧
      (∀ i : Fin (P + 1),
        let t_i : ℝ := affineTime t₀ t_f (gllRefNodes P i)
        t_i ∈ Set.Icc t₀ t_f ∧ HasDerivAt x_phys (f (x_phys t_i) (u_phys t_i)) t_i) ∧
      (∀ t ∈ Set.Icc t₀ t_f,
        (∀ r : Fin Nx, x_lo r ≤ x_phys t r ∧ x_phys t r ≤ x_hi r) ∧
        (∀ r : Fin Nu, u_lo r ≤ u_phys t r ∧ u_phys t r ≤ u_hi r)) := by
  have hcoll := hfeas.satisfiesCollocationDynamics
  obtain ⟨hinit, -, hbox_x, hbox_u, hterm⟩ := (isSOCSEFeasible_iff ..).mp hfeas
  have hne : t₀ ≠ t_f := ht₀f.ne
  have hsub : t_f - t₀ ≠ 0 := (sub_pos.mpr ht₀f).ne'
  have hτ_smooth : ContDiff ℝ (⊤ : ℕ∞) (invAffineTime t₀ t_f) := by
    have hinv : invAffineTime t₀ t_f = fun t : ℝ ↦ (2 * t - (t_f + t₀)) / (t_f - t₀) := by
      ext t; exact invAffineTime_apply t₀ t_f t
    rw [hinv]
    exact ((contDiff_const.mul contDiff_id).sub contDiff_const).div_const (t_f - t₀)
  refine ⟨(contDiff_legendreSpline M Nx α_x).comp hτ_smooth,
    (contDiff_legendreSpline M Nu α_u).comp hτ_smooth, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [show invAffineTime t₀ t_f t₀ = -1 by rw [invAffineTime_apply]; field_simp [hsub]; ring]
    exact hinit
  · intro q; dsimp only
    rw [show invAffineTime t₀ t_f t_f = 1 by rw [invAffineTime_apply]; field_simp [hsub]; ring]
    exact hterm q
  · intro i
    refine ⟨affineTime_mem_Icc ht₀f.le (gllRefNodes_mem_Icc P i), ?_⟩
    exact (satisfiesCollocationDynamics_iff_hasDerivAt_physical hne (gllRefNodes P) α_x α_u).mp
      hcoll i
  · intro t ht
    refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
    · dsimp only; rw [legendreSpline_apply, invAffineTime_apply]
      exact continuous_box_safety_physical_horizon hbox_x ht₀f ht r
    · dsimp only; rw [legendreSpline_apply, invAffineTime_apply]
      exact continuous_box_safety_physical_horizon hbox_u ht₀f ht r

/-- **Nodal collocation unsafety separation theorem**: there exists a degree-`2` Legendre spline
whose values at all `3` LGL collocation nodes `gllRefNodes 2` (`{-1, 0, 1}`) lie in `[-1, 1]`,
yet which strictly exceeds `1` at an interior time `τ ∈ (-1, 1)` (and hence fails
`SatisfiesEnvelopeBox`). -/
theorem exists_nodal_safe_continuously_unsafe :
    ∃ α : Matrix (Fin 3) (Fin 1) ℝ,
      (∀ i : Fin 3,
        (-1 : ℝ) ≤ legendreSpline 2 1 α (gllRefNodes 2 i) 0 ∧
          legendreSpline 2 1 α (gllRefNodes 2 i) 0 ≤ 1) ∧
      (∃ τ ∈ Set.Ioo (-1 : ℝ) 1, 1 < legendreSpline 2 1 α τ 0) ∧
      ¬ SatisfiesEnvelopeBox 2 1 (fun _ ↦ -1) (fun _ ↦ 1) α := by
  let α : Matrix (Fin 3) (Fin 1) ℝ :=
    Matrix.of fun j _ ↦ (![5 / 6, 1 / 2, -1 / 3] : Fin 3 → ℝ) j
  have heval : ∀ τ : ℝ, legendreSpline 2 1 α τ 0 = 1 + (1 / 2 : ℝ) * τ - (1 / 2 : ℝ) * τ ^ 2 :=
    fun τ ↦ by
      rw [legendreSpline_apply, Fin.sum_univ_three]
      change (5 / 6 : ℝ) * (Polynomial.legendre 0).eval τ +
          (1 / 2 : ℝ) * (Polynomial.legendre 1).eval τ +
          (-1 / 3 : ℝ) * (Polynomial.legendre 2).eval τ = _
      rw [Polynomial.legendre_zero, Polynomial.legendre_one, Polynomial.legendre_two]
      simp only [Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow]
      ring
  refine ⟨α, ?_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, fun hbox ↦ ?_⟩
  · intro i; simp only [heval]
    have h0 : gllRefNodes 2 0 = -1 := gllRefNodes_zero 2
    have h1 : gllRefNodes 2 1 = 0 := gllRefNodes_two_one
    have h2 : gllRefNodes 2 2 = 1 := gllRefNodes_last (P := 2) (by decide)
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, h0]; norm_num
    · simp only [Fin.mk_one, Fin.isValue, h1]; norm_num
    · simp only [Fin.reduceFinMk, h2]; norm_num
  · rw [heval]; norm_num
  · have hbound := (continuous_box_safety_of_envelope hbox
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) 0).2
    rw [← legendreSpline_apply, heval] at hbound; norm_num at hbound

end SafetyEnvelope

/-! ### 2. Academic OCP SOCSE Feasibility Witness (Section 4.2) -/

section AcademicWitness

private lemma legendreToBernsteinMatrix_two_mulVec (a₀ a₁ a₂ : ℝ) :
    Polynomial.legendreToBernsteinMatrix 2 *ᵥ (![a₀, a₁, a₂] : Fin 3 → ℝ) =
      ![a₀ - a₁ + a₂, a₀ - 2 * a₂, a₀ + a₁ + a₂] := by
  set α : Fin 3 → ℝ := ![a₀, a₁, a₂]
  have h0 : (Polynomial.legendreToBernsteinMatrix 2 *ᵥ α) 0 = a₀ - a₁ + a₂ := by
    rw [Polynomial.legendreToBernsteinMatrix_mulVec_zero, Fin.sum_univ_three]
    change (-1 : ℝ) ^ (0 : ℕ) * a₀ + (-1 : ℝ) ^ (1 : ℕ) * a₁ + (-1 : ℝ) ^ (2 : ℕ) * a₂ = _
    ring
  have h2 : (Polynomial.legendreToBernsteinMatrix 2 *ᵥ α) 2 = a₀ + a₁ + a₂ := by
    have hlast := Polynomial.legendreToBernsteinMatrix_mulVec_last 2 α
    change (Polynomial.legendreToBernsteinMatrix 2 *ᵥ α) 2 = ∑ j : Fin 3, α j at hlast
    rw [hlast, Fin.sum_univ_three]; rfl
  have hmid := Polynomial.sum_mul_legendre_eval_two_mul_sub_one 2 α (1 / 2)
  rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, Fin.sum_univ_three, Fin.sum_univ_three] at hmid
  change a₀ * (Polynomial.legendre 0).eval 0 + a₁ * (Polynomial.legendre 1).eval 0 +
      a₂ * (Polynomial.legendre 2).eval 0 =
      (Polynomial.legendreToBernsteinMatrix 2 *ᵥ α) 0 * (bernsteinPolynomial ℝ 2 0).eval (1 / 2) +
      (Polynomial.legendreToBernsteinMatrix 2 *ᵥ α) 1 * (bernsteinPolynomial ℝ 2 1).eval (1 / 2) +
      (Polynomial.legendreToBernsteinMatrix 2 *ᵥ α) 2 * (bernsteinPolynomial ℝ 2 2).eval (1 / 2)
    at hmid
  rw [Polynomial.legendre_zero, Polynomial.legendre_one, Polynomial.legendre_two] at hmid
  simp only [Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, bernsteinPolynomial, Polynomial.eval_natCast,
    Nat.choose, Nat.sub_zero, Nat.sub_self] at hmid
  rw [h0, h2] at hmid
  have h1 : (Polynomial.legendreToBernsteinMatrix 2 *ᵥ α) 1 = a₀ - 2 * a₂ := by
    norm_num at hmid; linarith
  ext j; fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-- **Exact rational SOCSE feasibility witness** for the constrained academic OCP at spline degree
`M = 2` on `P = 1` (`2` LGL nodes `{-1, 1}`): `α_x = (8/15, -2/5, 1/15)` (Bernstein envelope
`[1, 2/5, 1/5] ⊆ [1/5, 1]`) and `α_u = (-1/5, 0, 0)` (Bernstein envelope
`[-1/5, -1/5, -1/5] ⊆ [-3/10, -1/10]`). -/
theorem exists_academic_socse_feasible_witness :
    ∃ (α_x α_u : Matrix (Fin 3) (Fin 1) ℝ),
      IsSOCSEFeasible 2 1 1 1 0
        (fun x u _ ↦ academicDyn (x 0) (u 0))
        (fun _ ↦ Fin.elim0)
        0 1 (fun _ ↦ 1) (fun _ ↦ 1 / 5) (fun _ ↦ 1)
        (fun _ ↦ -3 / 10) (fun _ ↦ -1 / 10) α_x α_u := by
  let α_x : Matrix (Fin 3) (Fin 1) ℝ :=
    Matrix.of fun j _ ↦ (![8 / 15, -2 / 5, 1 / 15] : Fin 3 → ℝ) j
  let α_u : Matrix (Fin 3) (Fin 1) ℝ :=
    Matrix.of fun j _ ↦ (![-1 / 5, 0, 0] : Fin 3 → ℝ) j
  have hx_eval : ∀ τ : ℝ, legendreSpline 2 1 α_x τ 0 =
      1 / 2 - (2 / 5 : ℝ) * τ + (1 / 10 : ℝ) * τ ^ 2 := fun τ ↦ by
    rw [legendreSpline_apply, Fin.sum_univ_three]
    change (8 / 15 : ℝ) * (Polynomial.legendre 0).eval τ +
        (-2 / 5 : ℝ) * (Polynomial.legendre 1).eval τ +
        (1 / 15 : ℝ) * (Polynomial.legendre 2).eval τ = _
    rw [Polynomial.legendre_zero, Polynomial.legendre_one, Polynomial.legendre_two]
    simp only [Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow]
    ring
  have hx_deriv : ∀ τ : ℝ, legendreSplineDeriv 2 1 α_x τ 0 = -2 / 5 + (1 / 5 : ℝ) * τ :=
    fun τ ↦ by
      rw [legendreSplineDeriv_eq_sum_derivative, Fin.sum_univ_three]
      change (8 / 15 : ℝ) * (Polynomial.legendre 0).derivative.eval τ +
          (-2 / 5 : ℝ) * (Polynomial.legendre 1).derivative.eval τ +
          (1 / 15 : ℝ) * (Polynomial.legendre 2).derivative.eval τ = _
      rw [Polynomial.legendre_zero, Polynomial.legendre_one, Polynomial.legendre_two]
      simp only [Polynomial.derivative_one, Polynomial.derivative_X, Polynomial.derivative_sub,
        Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X_pow,
        Polynomial.eval_zero, Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
  have hu_eval : ∀ τ : ℝ, legendreSpline 2 1 α_u τ 0 = -1 / 5 := fun τ ↦ by
    rw [legendreSpline_apply, Fin.sum_univ_three]
    change (-1 / 5 : ℝ) * (Polynomial.legendre 0).eval τ +
        0 * (Polynomial.legendre 1).eval τ + 0 * (Polynomial.legendre 2).eval τ = _
    rw [Polynomial.legendre_zero]; simp
  refine ⟨α_x, α_u, ?_⟩
  rw [isSOCSEFeasible_iff, satisfiesEnvelopeBox_iff, satisfiesEnvelopeBox_iff]
  refine ⟨?_, ?_, ?_, ?_, fun q ↦ Fin.elim0 q⟩
  · ext r; obtain rfl : r = 0 := Subsingleton.elim r 0; rw [hx_eval]; norm_num
  · intro i; ext r; obtain rfl : r = 0 := Subsingleton.elim r 0
    simp only [Pi.smul_apply, smul_eq_mul, academicDyn_apply]
    fin_cases i
    · change legendreSplineDeriv 2 1 α_x (gllRefNodes 1 0) 0 = _
      rw [gllRefNodes_one_eq]; change legendreSplineDeriv 2 1 α_x (-1) 0 = _
      rw [hx_deriv, hx_eval, hu_eval]; norm_num
    · change legendreSplineDeriv 2 1 α_x (gllRefNodes 1 1) 0 = _
      rw [gllRefNodes_one_eq]; change legendreSplineDeriv 2 1 α_x 1 0 = _
      rw [hx_deriv, hx_eval, hu_eval]; norm_num
  · intro j r; obtain rfl : r = 0 := Subsingleton.elim r 0
    have hbx : (fun k ↦ α_x k 0) = ![8 / 15, -2 / 5, 1 / 15] := by ext k; fin_cases k <;> rfl
    rw [safetyEnvelopeCoeffs_apply, hbx, legendreToBernsteinMatrix_two_mulVec]
    fin_cases j <;> norm_num
  · intro j r; obtain rfl : r = 0 := Subsingleton.elim r 0
    have hbu : (fun k ↦ α_u k 0) = ![-1 / 5, 0, 0] := by ext k; fin_cases k <;> rfl
    rw [safetyEnvelopeCoeffs_apply, hbu, legendreToBernsteinMatrix_two_mulVec]
    fin_cases j <;> norm_num

end AcademicWitness

/-! ### 3. Section 4.1 Formalization Note Counterexamples -/

section Section4FormalizationNotes

/-- Literal Bernstein coefficient formula printed in Eq. (9a)
(`ecc23_safetyenvelopecollocation.tex:227`) with `a_j` in place of the summation variable `a_k`:
$b_j^{\mathrm{prt}} = \sum_{k = 0}^M a_j \binom{j}{k} / \binom{M}{k}$. -/
def printedBernsteinCoeff (M : ℕ) (a : Fin (M + 1) → ℝ) (j : Fin (M + 1)) : ℝ :=
  ∑ k : Fin (M + 1), a j * (((j : ℕ).choose (k : ℕ) : ℝ) / (M.choose (k : ℕ) : ℝ))

lemma printedBernsteinCoeff_def (M : ℕ) (a : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
    printedBernsteinCoeff M a j =
      ∑ k : Fin (M + 1), a j * (((j : ℕ).choose (k : ℕ) : ℝ) / (M.choose (k : ℕ) : ℝ)) := by
  unfold printedBernsteinCoeff; rfl

@[simp, grind =] lemma printedBernsteinCoeff_apply (M : ℕ) (a : Fin (M + 1) → ℝ)
    (j : Fin (M + 1)) :
    printedBernsteinCoeff M a j =
      ∑ k : Fin (M + 1), a j * (((j : ℕ).choose (k : ℕ) : ℝ) / (M.choose (k : ℕ) : ℝ)) := by
  unfold printedBernsteinCoeff; rfl

/-- **Counterexample to the `a_j` typo in Eq. (9a) (`ecc23_safetyenvelopecollocation.tex:227`)**:
for `M = 1`, `a = ![0, 1]` (representing $P(t) = t$ on $[0, 1]$ with $\max_{[0, 1]} P = 1$), the
printed formula evaluates to `2` at `j = 1`, violating both endpoint interpolation ($P(1) = 1$)
and the Cargo–Shisha envelope bound, whereas the true Bernstein vector
`monomialToBernsteinMatrix 1 *ᵥ a` equals `![0, 1]`. -/
theorem printedBernsteinCoeff_one_ne_eval :
    let a : Fin 2 → ℝ := ![0, 1]
    printedBernsteinCoeff 1 a 1 = 2 ∧
      (Polynomial.monomialToBernsteinMatrix 1 *ᵥ a) 1 = 1 ∧
      sSup ((fun t ↦ a ⬝ᵥ Polynomial.monomialVec 1 t) '' Set.Icc 0 1) <
        printedBernsteinCoeff 1 a 1 := by
  intro a
  have hprt : printedBernsteinCoeff 1 a 1 = 2 := by
    rw [printedBernsteinCoeff_apply, Fin.sum_univ_two]
    simp [a]
    norm_num
  have htrue : (Polynomial.monomialToBernsteinMatrix 1 *ᵥ a) 1 = 1 := by
    change (Polynomial.monomialToBernsteinMatrix 1 *ᵥ a) (Fin.last 1) = 1
    rw [Polynomial.monomialToBernsteinMatrix_mulVec_last, Fin.sum_univ_two]
    simp [a]
  have hsup : sSup ((fun t ↦ a ⬝ᵥ Polynomial.monomialVec 1 t) '' Set.Icc 0 1) ≤ 1 := by
    refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [dotProduct, Polynomial.monomialVec_apply, Fin.sum_univ_two, Fin.val_zero,
      Fin.val_one, pow_zero, pow_one, a, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
      one_mul, zero_add]
    exact ht.2
  exact ⟨hprt, htrue, lt_of_le_of_lt hsup (by linarith)⟩

/-- **Counterexample to upper-triangularity of $\mathcal{E}$**: for every $M \ge 1$, the strictly
lower-triangular entry $(1, 0)$ of `Polynomial.affineUnitToSymmMatrix M` equals $-1 \ne 0$, so
$\mathcal{E}$ is not upper triangular (it is lower triangular). -/
theorem not_isUpperTriangular_affineUnitToSymmMatrix {M : ℕ} (hM : 1 ≤ M) :
    (Polynomial.affineUnitToSymmMatrix M) ⟨1, by omega⟩ ⟨0, by omega⟩ = -1 ∧
      ¬ (Polynomial.affineUnitToSymmMatrix M).IsUpperTriangular := by
  have hentry : (Polynomial.affineUnitToSymmMatrix M) ⟨1, by omega⟩ ⟨0, by omega⟩ = -1 := by
    simp [Polynomial.affineUnitToSymmMatrix_apply]
  refine ⟨hentry, fun hup ↦ ?_⟩
  have hzero := hup (Fin.mk_lt_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin (M + 1)) < ⟨1, by omega⟩)
  rw [hentry] at hzero
  norm_num at hzero

/-- **Counterexample to scaling the Mayer terminal cost inside `(t_f - t_0) / 2`**: on the
unit horizon `[0, 1]` with terminal cost `φ ≡ 1` and zero stage cost `l ≡ 0`, the true Bolza
and SOCSE NLP cost `socseNLPCost` equals `1`, whereas placing `φ` inside `((t_f - t₀) / 2) * [...]`
(as literally bracketed in Eq. (13), `ecc23_safetyenvelopecollocation.tex:258-259`) yields
`1 / 2 ≠ 1`. -/
theorem socseNLPCost_ne_bracketed_terminal :
    let φ : (Fin 1 → ℝ) → ℝ := fun _ ↦ 1
    let l : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
    socseNLPCost 0 1 1 1 φ l 0 1 0 0 = 1 ∧
      ((1 - 0 : ℝ) / 2) * (φ (legendreSpline 0 1 0 1) +
        ∑ i : Fin 2, gllRefWeights 1 i *
          l (legendreSpline 0 1 0 (gllRefNodes 1 i))
            (legendreSpline 0 1 0 (gllRefNodes 1 i))) = 1 / 2 ∧
      socseNLPCost 0 1 1 1 φ l 0 1 0 0 ≠
        ((1 - 0 : ℝ) / 2) * (φ (legendreSpline 0 1 0 1) +
          ∑ i : Fin 2, gllRefWeights 1 i *
            l (legendreSpline 0 1 0 (gllRefNodes 1 i))
              (legendreSpline 0 1 0 (gllRefNodes 1 i))) := by
  intro φ l
  have h1 : socseNLPCost 0 1 1 1 φ l 0 1 0 0 = 1 := by simp [socseNLPCost_apply, φ, l]
  have h2 : ((1 - 0 : ℝ) / 2) * (φ (legendreSpline 0 1 0 1) +
      ∑ i : Fin 2, gllRefWeights 1 i *
        l (legendreSpline 0 1 0 (gllRefNodes 1 i))
          (legendreSpline 0 1 0 (gllRefNodes 1 i))) = 1 / 2 := by
    simp [φ, l]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

end Section4FormalizationNotes

end

end Papers.arxiv_2211_14853
