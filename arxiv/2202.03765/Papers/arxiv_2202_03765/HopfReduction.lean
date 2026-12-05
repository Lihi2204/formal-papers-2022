/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadiusz Bochniak, "Towards modified
   bimetric theories within non-product spectral geometry", arXiv:2202.03765,
   https://arxiv.org/abs/2202.03765, DOI: https://doi.org/10.1088/1751-8121/ac9438. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.SphereRescaling

/-!
# The Doubled Hopf Model: Toroidal Reduction and Auxiliary Integrals

Formalizes the first half of Section 3 ("The Hopf model") of
`main.tex` (Bochniak, 2022), establishing the specialization
of the four-dimensional doubled-geometry
spectral potential to diagonal Hopf metrics
$g_i = b_i^2(dx_0^2 + dx_1^2) + a_i^2(dx_2^2 + dx_3^2)$,
the determinant-trace decomposition, Hopf toroidal coordinate reductions, symmetry relations
among the auxiliary integrals $I_{\mu,c}$ and $I_{\mu,s}$, the simplex integral representation of
$\widehat{V}(g_1, g_2)$, and compiling disproofs of the display and symmetry errata in
Eqs. (3.1)–(3.7).

## Main declarations

- `Papers.arxiv_2202_03765.hopfScale`, `Papers.arxiv_2202_03765.hopfMetricQuadForm`,
  `Papers.arxiv_2202_03765.hopfPrincipalInvEntry`,
  `Papers.arxiv_2202_03765.hopfPrincipalDet`, `Papers.arxiv_2202_03765.hopfPrincipalTrace`,
  `Papers.arxiv_2202_03765.hopfPotential`:
  Hopf metric scales, inverse symbol diagonal entries $(\mathfrak{b}_0)^i_{\ i}$,
  determinant, trace, and interaction potential $\widehat{V}(g_1, g_2)$.
- `Papers.arxiv_2202_03765.hopfPrincipalInvEntry_eq_div`,
  `Papers.arxiv_2202_03765.not_hopfPrincipalInvEntry_literal_typo`,
  `Papers.arxiv_2202_03765.hopfPotential_eq_det_trace_integral`,
  `Papers.arxiv_2202_03765.not_hopfPotential_literal_denom_typo`:
  repaired Eqs. (3.1)–(3.2) and disproofs of their printed typos.
- `Papers.arxiv_2202_03765.hopfPrincipalDet_mul_trace_hopfSphereMap`,
  `Papers.arxiv_2202_03765.not_hopfPrincipalDet_mul_trace_hopfSphereMap_literal_typo`,
  `Papers.arxiv_2202_03765.hopfIntegralCos`, `Papers.arxiv_2202_03765.hopfIntegralSin`,
  `Papers.arxiv_2202_03765.hopfIntegralCos_eq_hopfSphereMap_integral`,
  `Papers.arxiv_2202_03765.hopfIntegralSin_eq_hopfSphereMap_integral`,
  `Papers.arxiv_2202_03765.hopfIntegralCos_symm`,
  `Papers.arxiv_2202_03765.hopfIntegralCos_two_three_eq_sin`,
  `Papers.arxiv_2202_03765.hopfIntegralSin_symm`,
  `Papers.arxiv_2202_03765.not_hopfIntegralCos_zero_eq_two`,
  `Papers.arxiv_2202_03765.hopfPotential_eq_simplex_integral`,
  `Papers.arxiv_2202_03765.hopfPotential_eq_hopfIntegral`:
  Hopf coordinate Eqs. (3.3)–(3.8), symmetry identities, simplex reduction, and Erratum 2a
  disproof.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\section{The Hopf model}`,
lines 725–770):

- Lines 726–729, Eq. (3.1): `hopfScale`, `hopfMetricQuadForm`, `hopfPrincipalInvEntry`,
  `hopfPrincipalInvEntry_eq_div`, `not_hopfPrincipalInvEntry_literal_typo`.
- Lines 730–736, Eq. (3.2): `hopfPotential`, `hopfPrincipalDet`, `hopfPrincipalTrace`,
  `hopfPotential_eq_det_trace_integral`, `not_hopfPotential_literal_denom_typo`.
- Lines 738–750, Eqs. (3.3)–(3.4): `hopfPrincipalDet_mul_trace_hopfSphereMap`,
  `not_hopfPrincipalDet_mul_trace_hopfSphereMap_literal_typo`.
- Lines 751–769, Eqs. (3.5)–(3.8): `hopfIntegralCos`, `hopfIntegralSin`,
  `hopfIntegralCos_eq_hopfSphereMap_integral`, `hopfIntegralSin_eq_hopfSphereMap_integral`,
  `hopfIntegralCos_symm`, `hopfIntegralCos_two_three_eq_sin`, `hopfIntegralSin_symm`,
  `not_hopfIntegralCos_zero_eq_two`, `hopfPotential_eq_simplex_integral`,
  `hopfPotential_eq_hopfIntegral`.

## Formalization Notes

- **Eq. (3.1) (line 728)**: the denominator prints $b_i(\xi_2^2 + \xi_3^2)$ without squaring $b_i$;
  disproved in `Papers.arxiv_2202_03765.not_hopfPrincipalInvEntry_literal_typo`.
- **Eq. (3.2) (lines 733–734)**: the denominators print $b_1^2 b_1^2$ and $a_1^2 a_1^2$ instead of
  $b_1^2 b_2^2$ and $a_1^2 a_2^2$; disproved in
  `Papers.arxiv_2202_03765.not_hopfPotential_literal_denom_typo`.
- **Eqs. (3.4)–(3.6) (lines 748, 753, 757)**: the denominators print spurious factors
  $\cos^2\varphi \cdots \sin^2\varphi$ (and missing outer $a_i^2\cos^2\theta + b_i^2\sin^2\theta$
  powers relative to Eq. (3.8)); disproved in
  `Papers.arxiv_2202_03765.not_hopfPrincipalDet_mul_trace_hopfSphereMap_literal_typo`.
- **Eq. (3.7) (line 761, Erratum 2a)**: falsely claims $I_{0,c} = I_{1,c} = I_{2,c} = I_{3,c}$;
  in fact $I_{0,c} = I_{1,c}$ and $I_{2,c} = I_{3,c} = I_{0,s} = I_{1,s}$, while
  $I_{0,c} \ne I_{2,c}$ in general (disproved at $a_1 = a_2 = b_1 = b_2 = 1$ in
  `Papers.arxiv_2202_03765.not_hopfIntegralCos_zero_eq_two`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2202_03765

/-! ### Section 1: Hopf Scales, Inverse Symbol Entries, and Potential Definition -/

section Definitions

/-- Hopf diagonal metric scale vector `(b, b, a, a)` on `Fin 4`. -/
def hopfScale (b a : ℝ) (j : Fin 4) : ℝ :=
  match j with
  | 0 | 1 => b
  | 2 | 3 => a

/-- Definitional unfolding of `hopfScale`. -/
theorem hopfScale_def (b a : ℝ) (j : Fin 4) :
    hopfScale b a j = match j with | 0 | 1 => b | 2 | 3 => a := rfl

@[simp, grind =]
theorem hopfScale_zero (b a : ℝ) : hopfScale b a 0 = b := rfl

@[simp, grind =]
theorem hopfScale_one (b a : ℝ) : hopfScale b a 1 = b := rfl

@[simp, grind =]
theorem hopfScale_two (b a : ℝ) : hopfScale b a 2 = a := rfl

@[simp, grind =]
theorem hopfScale_three (b a : ℝ) : hopfScale b a 3 = a := rfl

/-- Quadratic form of the inverse principal symbol on a single Hopf sheet:
$\sum_{j=0}^3 (\mathrm{hopfScale}\,b\,a\,j)^{-2} \xi_j^2$. -/
def hopfMetricQuadForm (b a : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ j : Fin 4, (hopfScale b a j)⁻¹ ^ 2 * ξ j ^ 2

/-- Definitional unfolding of `hopfMetricQuadForm`. -/
theorem hopfMetricQuadForm_def (b a : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    hopfMetricQuadForm b a ξ = ∑ j : Fin 4, (hopfScale b a j)⁻¹ ^ 2 * ξ j ^ 2 := rfl

@[simp, grind =]
theorem hopfMetricQuadForm_apply (b a : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    hopfMetricQuadForm b a ξ =
      b⁻¹ ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) + a⁻¹ ^ 2 * (ξ 2 ^ 2 + ξ 3 ^ 2) := by
  rw [hopfMetricQuadForm_def, Fin.sum_univ_four, hopfScale_zero, hopfScale_one,
    hopfScale_two, hopfScale_three]
  ring

/-- The diagonal entry $(\mathfrak{b}_0)^i_{\ i} = (\mathrm{hopfMetricQuadForm}\,b\,a\,\xi)^{-1}$
of the inverse Laplace principal symbol for a Hopf sheet with scales $(b, a)$. -/
def hopfPrincipalInvEntry (b a : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (hopfMetricQuadForm b a ξ)⁻¹

/-- Definitional unfolding of `hopfPrincipalInvEntry`. -/
theorem hopfPrincipalInvEntry_def (b a : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    hopfPrincipalInvEntry b a ξ = (hopfMetricQuadForm b a ξ)⁻¹ := rfl

@[simp, grind =]
theorem hopfPrincipalInvEntry_apply (b a : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    hopfPrincipalInvEntry b a ξ =
      (b⁻¹ ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) + a⁻¹ ^ 2 * (ξ 2 ^ 2 + ξ 3 ^ 2))⁻¹ := by
  rw [hopfPrincipalInvEntry_def, hopfMetricQuadForm_apply]

/-- Determinant $\det(\mathfrak{b}_0) = (\mathfrak{b}_0)^1_{\ 1} (\mathfrak{b}_0)^2_{\ 2}$
of the inverse principal symbol on the two-sheeted Hopf geometry. -/
def hopfPrincipalDet (a₁ a₂ b₁ b₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  hopfPrincipalInvEntry b₁ a₁ ξ * hopfPrincipalInvEntry b₂ a₂ ξ

/-- Definitional unfolding of `hopfPrincipalDet`. -/
theorem hopfPrincipalDet_def (a₁ a₂ b₁ b₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    hopfPrincipalDet a₁ a₂ b₁ b₂ ξ =
      hopfPrincipalInvEntry b₁ a₁ ξ * hopfPrincipalInvEntry b₂ a₂ ξ := rfl

@[simp, grind =]
theorem hopfPrincipalDet_apply (a₁ a₂ b₁ b₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    hopfPrincipalDet a₁ a₂ b₁ b₂ ξ =
      (hopfMetricQuadForm b₁ a₁ ξ)⁻¹ * (hopfMetricQuadForm b₂ a₂ ξ)⁻¹ := rfl

/-- Trace $\mathrm{Tr}(\mathfrak{b}_0) = (\mathfrak{b}_0)^1_{\ 1} + (\mathfrak{b}_0)^2_{\ 2}$
of the inverse principal symbol on the two-sheeted Hopf geometry. -/
def hopfPrincipalTrace (a₁ a₂ b₁ b₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  hopfPrincipalInvEntry b₁ a₁ ξ + hopfPrincipalInvEntry b₂ a₂ ξ

/-- Definitional unfolding of `hopfPrincipalTrace`. -/
theorem hopfPrincipalTrace_def (a₁ a₂ b₁ b₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    hopfPrincipalTrace a₁ a₂ b₁ b₂ ξ =
      hopfPrincipalInvEntry b₁ a₁ ξ + hopfPrincipalInvEntry b₂ a₂ ξ := rfl

@[simp, grind =]
theorem hopfPrincipalTrace_apply (a₁ a₂ b₁ b₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    hopfPrincipalTrace a₁ a₂ b₁ b₂ ξ =
      (hopfMetricQuadForm b₁ a₁ ξ)⁻¹ + (hopfMetricQuadForm b₂ a₂ ξ)⁻¹ := rfl

/-- The spectral interaction potential $\widehat{V}(g_1, g_2)$ specialized from the diagonal model
to Hopf scales $(b_1, a_1)$ and $(b_2, a_2)$ via integration over $S^3 \subset \mathbb{R}^4$
against `volume.toSphere`. -/
def hopfPotential (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  ∑ j : Fin 4, ∑ k : Fin 4,
    ((hopfScale b₂ a₂ j)⁻¹ - (hopfScale b₁ a₁ j)⁻¹) ^ 2 *
      ((hopfScale b₁ a₁ k)⁻¹ ^ 2 + (hopfScale b₂ a₂ k)⁻¹ ^ 2) *
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2 /
          (hopfMetricQuadForm b₁ a₁ ξ ^ 2 * hopfMetricQuadForm b₂ a₂ ξ ^ 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere

/-- Definitional unfolding of `hopfPotential`. -/
theorem hopfPotential_def (a₁ a₂ b₁ b₂ : ℝ) :
    hopfPotential a₁ a₂ b₁ b₂ =
      ∑ j : Fin 4, ∑ k : Fin 4,
        ((hopfScale b₂ a₂ j)⁻¹ - (hopfScale b₁ a₁ j)⁻¹) ^ 2 *
          ((hopfScale b₁ a₁ k)⁻¹ ^ 2 + (hopfScale b₂ a₂ k)⁻¹ ^ 2) *
          ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
            (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2 /
              (hopfMetricQuadForm b₁ a₁ ξ ^ 2 * hopfMetricQuadForm b₂ a₂ ξ ^ 2)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := rfl

end Definitions

/-! ### Section 2: Continuity, Positivity Helpers, and Repaired Eqs. (3.1)–(3.2) -/

section DeterminantTrace

/-- Strict positivity of a convex combination $a^2 u_1 + b^2 u_2$ on the 1-simplex when
$a \ne 0$ and $b \ne 0$. -/
theorem hopfLinear_pos_of_mem_simplex {a b u₁ u₂ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hsum : u₁ + u₂ = 1) :
    0 < a ^ 2 * u₁ + b ^ 2 * u₂ := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  rcases eq_or_lt_of_le hu₁ with h0 | hpos
  · have hu2_pos : 0 < u₂ := by linarith
    have h2 : 0 < b ^ 2 * u₂ := mul_pos hb2 hu2_pos
    nlinarith
  · have h1 : 0 < a ^ 2 * u₁ := mul_pos ha2 hpos
    have h2 : 0 ≤ b ^ 2 * u₂ := mul_nonneg hb2.le hu₂
    linarith

/-- Continuity and nonvanishing of the Hopf simplex denominator
$(a_1^2 p_1 + b_1^2 p_2)^2 (a_2^2 p_1 + b_2^2 p_2)^2$ on the 1-simplex. -/
theorem hopfToricDenom_continuousOn {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ ↦
        (a₁ ^ 2 * p.1 + b₁ ^ 2 * p.2) ^ 2 * (a₂ ^ 2 * p.1 + b₂ ^ 2 * p.2) ^ 2)
      {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1} ∧
      ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1},
        (a₁ ^ 2 * p.1 + b₁ ^ 2 * p.2) ^ 2 * (a₂ ^ 2 * p.1 + b₂ ^ 2 * p.2) ^ 2 ≠ 0 := by
  refine ⟨by fun_prop, fun p hp ↦ ?_⟩
  exact mul_ne_zero
    (pow_ne_zero 2 (hopfLinear_pos_of_mem_simplex ha₁ hb₁ hp.1.1 hp.2.1.1 hp.2.2).ne')
    (pow_ne_zero 2 (hopfLinear_pos_of_mem_simplex ha₂ hb₂ hp.1.1 hp.2.1.1 hp.2.2).ne')

private lemma hopfMetricQuadForm_pos_of_sphere {b a : ℝ} (hb : b ≠ 0) (ha : a ≠ 0)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    0 < hopfMetricQuadForm b a ξ := by
  have hnorm := congrArg (· ^ 2) (norm_eq_of_mem_sphere ξ)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, one_pow] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm
  have hu₁ : 0 ≤ (ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 := by
    positivity
  have hu₂ : 0 ≤ (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := by
    positivity
  have hsum : ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
      ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) = 1 := by
    linarith
  rw [hopfMetricQuadForm_apply]
  exact hopfLinear_pos_of_mem_simplex (inv_ne_zero hb) (inv_ne_zero ha) hu₁ hu₂ hsum

private lemma continuous_hopfMetricQuadForm (b a : ℝ) :
    Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      hopfMetricQuadForm b a ξ) := by
  have hc (i : Fin 4) : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (ξ : EuclideanSpace ℝ (Fin 4)) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).comp continuous_subtype_val
  simp_rw [hopfMetricQuadForm_apply]
  fun_prop

private lemma continuous_hopf_sphere_integrand {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (j k : Fin 4) :
    Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2 /
        (hopfMetricQuadForm b₁ a₁ ξ ^ 2 * hopfMetricQuadForm b₂ a₂ ξ ^ 2)) := by
  have hc (i : Fin 4) : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (ξ : EuclideanSpace ℝ (Fin 4)) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).comp continuous_subtype_val
  refine ((hc j).pow 2 |>.mul ((hc k).pow 2)).div
    (((continuous_hopfMetricQuadForm b₁ a₁).pow 2).mul
      ((continuous_hopfMetricQuadForm b₂ a₂).pow 2)) fun ξ ↦ mul_ne_zero
    (pow_ne_zero 2 (hopfMetricQuadForm_pos_of_sphere hb₁ ha₁ ξ).ne')
    (pow_ne_zero 2 (hopfMetricQuadForm_pos_of_sphere hb₂ ha₂ ξ).ne')

private lemma continuous_hopf_det_trace {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      hopfPrincipalDet a₁ a₂ b₁ b₂ ξ * hopfPrincipalTrace a₁ a₂ b₁ b₂ ξ) := by
  simp_rw [hopfPrincipalDet_apply, hopfPrincipalTrace_apply]
  have h1 : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (hopfMetricQuadForm b₁ a₁ ξ)⁻¹) :=
    (continuous_hopfMetricQuadForm b₁ a₁).inv₀ fun ξ ↦
      (hopfMetricQuadForm_pos_of_sphere hb₁ ha₁ ξ).ne'
  have h2 : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (hopfMetricQuadForm b₂ a₂ ξ)⁻¹) :=
    (continuous_hopfMetricQuadForm b₂ a₂).inv₀ fun ξ ↦
      (hopfMetricQuadForm_pos_of_sphere hb₂ ha₂ ξ).ne'
  exact (h1.mul h2).mul (h1.add h2)

/-- **Repaired Eq. (3.1)**: for `a ≠ 0` and `b ≠ 0`, the inverse principal symbol diagonal entry
equals $a^2 b^2 / (a^2(\xi_0^2 + \xi_1^2) + b^2(\xi_2^2 + \xi_3^2))$. -/
theorem hopfPrincipalInvEntry_eq_div {b a : ℝ} (hb : b ≠ 0) (ha : a ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin 4)) :
    hopfPrincipalInvEntry b a ξ =
      a ^ 2 * b ^ 2 / (a ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) + b ^ 2 * (ξ 2 ^ 2 + ξ 3 ^ 2)) := by
  rw [hopfPrincipalInvEntry_apply]
  have heq : b⁻¹ ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) + a⁻¹ ^ 2 * (ξ 2 ^ 2 + ξ 3 ^ 2) =
      (a ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) + b ^ 2 * (ξ 2 ^ 2 + ξ 3 ^ 2)) / (a ^ 2 * b ^ 2) := by
    field_simp [ha, hb]
  rw [heq, inv_div]

/-- **Disproof of the literal display typo in Eq. (3.1)**: the paper printed $b_i$ instead of
$b_i^2$ in the denominator $a_i^2(\xi_0^2 + \xi_1^2) + b_i(\xi_2^2 + \xi_3^2)$. At $a = 1$,
$b = 2$, and $\xi = (0, 0, 1, 0) \in S^3$, the true inverse entry equals $4$ while the literal
printed expression gives $2$. -/
theorem not_hopfPrincipalInvEntry_literal_typo :
    ∃ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      hopfPrincipalInvEntry 2 1 ξ ≠
        1 ^ 2 * 2 ^ 2 /
          (1 ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
            2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) := by
  refine ⟨hopfSphereMap (Real.pi / 2) 0 0, ?_⟩
  rw [hopfPrincipalInvEntry_apply, hopfSphereMap_apply_zero, hopfSphereMap_apply_one,
    hopfSphereMap_apply_two, hopfSphereMap_apply_three, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_zero, Real.sin_zero]
  norm_num

/-- **Repaired Eq. (3.2)**: for nonzero Hopf scales `a₁, a₂, b₁, b₂`, the potential
`hopfPotential a₁ a₂ b₁ b₂` factors through $\det(\mathfrak{b}_0)\,\mathrm{Tr}(\mathfrak{b}_0)$
with denominators $b_1^2 b_2^2$ and $a_1^2 a_2^2$. -/
theorem hopfPotential_eq_det_trace_integral {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    hopfPotential a₁ a₂ b₁ b₂ =
      (b₁ - b₂) ^ 2 / (b₁ ^ 2 * b₂ ^ 2) *
          ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
            ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) *
              (hopfPrincipalDet a₁ a₂ b₁ b₂ ξ * hopfPrincipalTrace a₁ a₂ b₁ b₂ ξ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere +
        (a₁ - a₂) ^ 2 / (a₁ ^ 2 * a₂ ^ 2) *
          ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
            ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) *
              (hopfPrincipalDet a₁ a₂ b₁ b₂ ξ * hopfPrincipalTrace a₁ a₂ b₁ b₂ ξ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := by
  let μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere
  have hint_jk (j k : Fin 4) : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2 /
        (hopfMetricQuadForm b₁ a₁ ξ ^ 2 * hopfMetricQuadForm b₂ a₂ ξ ^ 2)) μ :=
    (continuous_hopf_sphere_integrand ha₁ ha₂ hb₁ hb₂ j k).integrable_toSphere
  have hint_term (j k : Fin 4) : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      ((hopfScale b₂ a₂ j)⁻¹ - (hopfScale b₁ a₁ j)⁻¹) ^ 2 *
        ((hopfScale b₁ a₁ k)⁻¹ ^ 2 + (hopfScale b₂ a₂ k)⁻¹ ^ 2) *
        ((ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2 /
          (hopfMetricQuadForm b₁ a₁ ξ ^ 2 * hopfMetricQuadForm b₂ a₂ ξ ^ 2))) μ :=
    (hint_jk j k).const_mul _
  have hint_k (j : Fin 4) : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      ∑ k : Fin 4, ((hopfScale b₂ a₂ j)⁻¹ - (hopfScale b₁ a₁ j)⁻¹) ^ 2 *
        ((hopfScale b₁ a₁ k)⁻¹ ^ 2 + (hopfScale b₂ a₂ k)⁻¹ ^ 2) *
        ((ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2 /
          (hopfMetricQuadForm b₁ a₁ ξ ^ 2 * hopfMetricQuadForm b₂ a₂ ξ ^ 2))) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦ hint_term j k
  rw [hopfPotential_def]
  have hpull : (∑ j : Fin 4, ∑ k : Fin 4,
      ((hopfScale b₂ a₂ j)⁻¹ - (hopfScale b₁ a₁ j)⁻¹) ^ 2 *
        ((hopfScale b₁ a₁ k)⁻¹ ^ 2 + (hopfScale b₂ a₂ k)⁻¹ ^ 2) *
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2 /
            (hopfMetricQuadForm b₁ a₁ ξ ^ 2 * hopfMetricQuadForm b₂ a₂ ξ ^ 2) ∂μ) =
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ∑ j : Fin 4, ∑ k : Fin 4,
          ((hopfScale b₂ a₂ j)⁻¹ - (hopfScale b₁ a₁ j)⁻¹) ^ 2 *
            ((hopfScale b₁ a₁ k)⁻¹ ^ 2 + (hopfScale b₂ a₂ k)⁻¹ ^ 2) *
            ((ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2 /
              (hopfMetricQuadForm b₁ a₁ ξ ^ 2 * hopfMetricQuadForm b₂ a₂ ξ ^ 2)) ∂μ := by
    simp_rw [← integral_const_mul]
    have hinner (j : Fin 4) : (∑ k : Fin 4, ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ((hopfScale b₂ a₂ j)⁻¹ - (hopfScale b₁ a₁ j)⁻¹) ^ 2 *
          ((hopfScale b₁ a₁ k)⁻¹ ^ 2 + (hopfScale b₂ a₂ k)⁻¹ ^ 2) *
          ((ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2 /
            (hopfMetricQuadForm b₁ a₁ ξ ^ 2 * hopfMetricQuadForm b₂ a₂ ξ ^ 2)) ∂μ) =
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          ∑ k : Fin 4, ((hopfScale b₂ a₂ j)⁻¹ - (hopfScale b₁ a₁ j)⁻¹) ^ 2 *
            ((hopfScale b₁ a₁ k)⁻¹ ^ 2 + (hopfScale b₂ a₂ k)⁻¹ ^ 2) *
            ((ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2 /
              (hopfMetricQuadForm b₁ a₁ ξ ^ 2 * hopfMetricQuadForm b₂ a₂ ξ ^ 2)) ∂μ :=
      (integral_finsetSum Finset.univ fun k _ ↦ hint_term j k).symm
    simp_rw [hinner]
    exact (integral_finsetSum Finset.univ fun j _ ↦ hint_k j).symm
  rw [hpull]
  have hdt := continuous_hopf_det_trace ha₁ ha₂ hb₁ hb₂
  have hc (i : Fin 4) : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (ξ : EuclideanSpace ℝ (Fin 4)) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).comp continuous_subtype_val
  have hi01 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) *
        (hopfPrincipalDet a₁ a₂ b₁ b₂ ξ * hopfPrincipalTrace a₁ a₂ b₁ b₂ ξ)) μ :=
    (((hc 0).pow 2 |>.add ((hc 1).pow 2)).mul hdt).integrable_toSphere
  have hi23 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) *
        (hopfPrincipalDet a₁ a₂ b₁ b₂ ξ * hopfPrincipalTrace a₁ a₂ b₁ b₂ ξ)) μ :=
    (((hc 2).pow 2 |>.add ((hc 3).pow 2)).mul hdt).integrable_toSphere
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi01.const_mul _) (hi23.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hq1 : hopfMetricQuadForm b₁ a₁ ξ ≠ 0 := (hopfMetricQuadForm_pos_of_sphere hb₁ ha₁ ξ).ne'
  have hq2 : hopfMetricQuadForm b₂ a₂ ξ ≠ 0 := (hopfMetricQuadForm_pos_of_sphere hb₂ ha₂ ξ).ne'
  have hsum_k : (∑ k : Fin 4, ((hopfScale b₁ a₁ k)⁻¹ ^ 2 + (hopfScale b₂ a₂ k)⁻¹ ^ 2) *
      (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2) =
      hopfMetricQuadForm b₁ a₁ ξ + hopfMetricQuadForm b₂ a₂ ξ := by
    rw [Fin.sum_univ_four]
    simp only [hopfScale_zero, hopfScale_one, hopfScale_two, hopfScale_three,
      hopfMetricQuadForm_apply]
    ring
  have hsum_j : (∑ j : Fin 4, ((hopfScale b₂ a₂ j)⁻¹ - (hopfScale b₁ a₁ j)⁻¹) ^ 2 *
      (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2) =
      (b₁ - b₂) ^ 2 / (b₁ ^ 2 * b₂ ^ 2) *
          ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
        (a₁ - a₂) ^ 2 / (a₁ ^ 2 * a₂ ^ 2) *
          ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) := by
    rw [Fin.sum_univ_four]
    simp only [hopfScale_zero, hopfScale_one, hopfScale_two, hopfScale_three]
    field_simp [ha₁, ha₂, hb₁, hb₂]
    ring
  have hprod : (∑ j : Fin 4, ∑ k : Fin 4,
      ((hopfScale b₂ a₂ j)⁻¹ - (hopfScale b₁ a₁ j)⁻¹) ^ 2 *
        ((hopfScale b₁ a₁ k)⁻¹ ^ 2 + (hopfScale b₂ a₂ k)⁻¹ ^ 2) *
        ((ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2 /
          (hopfMetricQuadForm b₁ a₁ ξ ^ 2 * hopfMetricQuadForm b₂ a₂ ξ ^ 2))) =
      (∑ j : Fin 4, ((hopfScale b₂ a₂ j)⁻¹ - (hopfScale b₁ a₁ j)⁻¹) ^ 2 *
          (ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2) *
        ((∑ k : Fin 4, ((hopfScale b₁ a₁ k)⁻¹ ^ 2 + (hopfScale b₂ a₂ k)⁻¹ ^ 2) *
          (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2) /
          (hopfMetricQuadForm b₁ a₁ ξ ^ 2 * hopfMetricQuadForm b₂ a₂ ξ ^ 2)) := by
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hdt_eq : (hopfMetricQuadForm b₁ a₁ ξ + hopfMetricQuadForm b₂ a₂ ξ) /
      (hopfMetricQuadForm b₁ a₁ ξ ^ 2 * hopfMetricQuadForm b₂ a₂ ξ ^ 2) =
      hopfPrincipalDet a₁ a₂ b₁ b₂ ξ * hopfPrincipalTrace a₁ a₂ b₁ b₂ ξ := by
    rw [hopfPrincipalDet_apply, hopfPrincipalTrace_apply]
    field_simp [hq1, hq2]
    ring
  change (∑ j : Fin 4, ∑ k : Fin 4,
      ((hopfScale b₂ a₂ j)⁻¹ - (hopfScale b₁ a₁ j)⁻¹) ^ 2 *
        ((hopfScale b₁ a₁ k)⁻¹ ^ 2 + (hopfScale b₂ a₂ k)⁻¹ ^ 2) *
        ((ξ : EuclideanSpace ℝ (Fin 4)) j ^ 2 * (ξ : EuclideanSpace ℝ (Fin 4)) k ^ 2 /
          (hopfMetricQuadForm b₁ a₁ ξ ^ 2 * hopfMetricQuadForm b₂ a₂ ξ ^ 2))) = _
  rw [hprod, hsum_j, hsum_k, hdt_eq]
  ring

/-- **Disproof of the literal denominator typo in Eq. (3.2)**: the paper printed $b_1^2 b_1^2$
(and $a_1^2 a_1^2$) in the denominators of Eq. (3.2) instead of $b_1^2 b_2^2$ (and $a_1^2 a_2^2$).
At $a_1 = a_2 = b_1 = 1$ and $b_2 = 2$, the literal printed RHS is strictly larger than
$\widehat{V}(1, 1, 1, 2)$. -/
theorem not_hopfPotential_literal_denom_typo :
    hopfPotential 1 1 1 2 ≠
      ((1 : ℝ) - 2) ^ 2 / (1 ^ 2 * 1 ^ 2) *
          ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
            ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) *
              (hopfPrincipalDet 1 1 1 2 ξ * hopfPrincipalTrace 1 1 1 2 ξ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere +
        ((1 : ℝ) - 1) ^ 2 / (1 ^ 2 * 1 ^ 2) *
          ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
            ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) *
              (hopfPrincipalDet 1 1 1 2 ξ * hopfPrincipalTrace 1 1 1 2 ξ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := by
  have hrep := hopfPotential_eq_det_trace_integral (a₁ := 1) (a₂ := 1) (b₁ := 1) (b₂ := 2)
    one_ne_zero one_ne_zero one_ne_zero two_ne_zero
  let h : ℝ × ℝ → ℝ := fun p ↦
    p.1 * (((1 : ℝ)⁻¹ ^ 2 * p.1 + (1 : ℝ)⁻¹ ^ 2 * p.2)⁻¹ *
      ((2 : ℝ)⁻¹ ^ 2 * p.1 + (1 : ℝ)⁻¹ ^ 2 * p.2)⁻¹ *
      (((1 : ℝ)⁻¹ ^ 2 * p.1 + (1 : ℝ)⁻¹ ^ 2 * p.2)⁻¹ +
        ((2 : ℝ)⁻¹ ^ 2 * p.1 + (1 : ℝ)⁻¹ ^ 2 * p.2)⁻¹))
  have hh_cont : ContinuousOn h {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1} := by
    refine continuousOn_fst.mul ?_
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 : ℝ)⁻¹ ^ 2 * p.1 + (1 : ℝ)⁻¹ ^ 2 * p.2)
        {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1} := by fun_prop
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (2 : ℝ)⁻¹ ^ 2 * p.1 + (1 : ℝ)⁻¹ ^ 2 * p.2)
        {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1} := by fun_prop
    have h1ne : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1},
        (1 : ℝ)⁻¹ ^ 2 * p.1 + (1 : ℝ)⁻¹ ^ 2 * p.2 ≠ 0 := fun p hp ↦
      (hopfLinear_pos_of_mem_simplex (inv_ne_zero one_ne_zero) (inv_ne_zero one_ne_zero)
        hp.1.1 hp.2.1.1 hp.2.2).ne'
    have h2ne : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1},
        (2 : ℝ)⁻¹ ^ 2 * p.1 + (1 : ℝ)⁻¹ ^ 2 * p.2 ≠ 0 := fun p hp ↦
      (hopfLinear_pos_of_mem_simplex (inv_ne_zero two_ne_zero) (inv_ne_zero one_ne_zero)
        hp.1.1 hp.2.1.1 hp.2.2).ne'
    exact ((h1.inv₀ h1ne).mul (h2.inv₀ h2ne)).mul ((h1.inv₀ h1ne).add (h2.inv₀ h2ne))
  have htor :
      (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) *
          (hopfPrincipalDet 1 1 1 2 ξ * hopfPrincipalTrace 1 1 1 2 ξ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) =
      2 * Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, h (1 - u, u) := by
    rw [← integral_toSphere_fin_four_toric hh_cont]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp [h]
  have hpos_int : 0 < ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) *
        (hopfPrincipalDet 1 1 1 2 ξ * hopfPrincipalTrace 1 1 1 2 ξ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := by
    rw [htor]
    have hcont_u : ContinuousOn (fun u : ℝ ↦ h (1 - u, u)) (Icc 0 1) :=
      hh_cont.comp (by fun_prop) fun u hu ↦
        ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩, hu, by ring⟩
    have hu_pos : 0 < ∫ u in (0 : ℝ)..1, h (1 - u, u) := by
      refine intervalIntegral.integral_pos zero_lt_one hcont_u ?_ ?_
      · intro u hu
        dsimp only [h]
        have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
        have hu2 : 0 ≤ u := hu.1.le
        positivity
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        dsimp only [h]
        norm_num
    exact mul_pos (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) hu_pos
  rw [hrep]
  have hcoeff1 : ((1 : ℝ) - 2) ^ 2 / (1 ^ 2 * 2 ^ 2) = 1 / 4 := by norm_num
  have hcoeff2 : ((1 : ℝ) - 2) ^ 2 / (1 ^ 2 * 1 ^ 2) = 1 := by norm_num
  have hzero : ((1 : ℝ) - 1) ^ 2 / (1 ^ 2 * 1 ^ 2) = 0 := by norm_num
  rw [hcoeff1, hcoeff2, hzero, zero_mul, add_zero, add_zero, one_mul]
  linarith

end DeterminantTrace

/-! ### Section 3: Hopf Coordinates, Symmetry Relations, and Erratum 2a (Eqs. (3.3)–(3.8)) -/

section HopfCoordinates

/-- **Repaired Eq. (3.4)**: evaluation of $\det(\mathfrak{b}_0)\,\mathrm{Tr}(\mathfrak{b}_0)$ along
Hopf toroidal coordinates `MeasureTheory.hopfSphereMap θ φ ψ` on $S^3 \subset \mathbb{R}^4$. -/
theorem hopfPrincipalDet_mul_trace_hopfSphereMap {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (θ φ ψ : ℝ) :
    hopfPrincipalDet a₁ a₂ b₁ b₂ (hopfSphereMap θ φ ψ) *
        hopfPrincipalTrace a₁ a₂ b₁ b₂ (hopfSphereMap θ φ ψ) =
      (a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
          (a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * Real.cos θ ^ 2 + b₂ ^ 2 * Real.sin θ ^ 2) +
            a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * Real.cos θ ^ 2 + b₁ ^ 2 * Real.sin θ ^ 2))) /
        ((a₁ ^ 2 * Real.cos θ ^ 2 + b₁ ^ 2 * Real.sin θ ^ 2) ^ 2 *
          (a₂ ^ 2 * Real.cos θ ^ 2 + b₂ ^ 2 * Real.sin θ ^ 2) ^ 2) := by
  have hc2 : 0 ≤ Real.cos θ ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have hsum : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hL1 : a₁ ^ 2 * Real.cos θ ^ 2 + b₁ ^ 2 * Real.sin θ ^ 2 ≠ 0 :=
    (hopfLinear_pos_of_mem_simplex ha₁ hb₁ hc2 hs2 hsum).ne'
  have hL2 : a₂ ^ 2 * Real.cos θ ^ 2 + b₂ ^ 2 * Real.sin θ ^ 2 ≠ 0 :=
    (hopfLinear_pos_of_mem_simplex ha₂ hb₂ hc2 hs2 hsum).ne'
  have hq1 : hopfMetricQuadForm b₁ a₁ (hopfSphereMap θ φ ψ) =
      (a₁ ^ 2 * Real.cos θ ^ 2 + b₁ ^ 2 * Real.sin θ ^ 2) / (a₁ ^ 2 * b₁ ^ 2) := by
    rw [hopfMetricQuadForm_apply, hopfSphereMap_sq_zero_add_one, hopfSphereMap_sq_two_add_three]
    field_simp [ha₁, hb₁]
  have hq2 : hopfMetricQuadForm b₂ a₂ (hopfSphereMap θ φ ψ) =
      (a₂ ^ 2 * Real.cos θ ^ 2 + b₂ ^ 2 * Real.sin θ ^ 2) / (a₂ ^ 2 * b₂ ^ 2) := by
    rw [hopfMetricQuadForm_apply, hopfSphereMap_sq_zero_add_one, hopfSphereMap_sq_two_add_three]
    field_simp [ha₂, hb₂]
  rw [hopfPrincipalDet_apply, hopfPrincipalTrace_apply, hq1, hq2, inv_div, inv_div]
  have hL1' : Real.cos θ ^ 2 * a₁ ^ 2 + Real.sin θ ^ 2 * b₁ ^ 2 ≠ 0 := by
    rwa [mul_comm (Real.cos θ ^ 2), mul_comm (Real.sin θ ^ 2)]
  have hL2' : Real.cos θ ^ 2 * a₂ ^ 2 + Real.sin θ ^ 2 * b₂ ^ 2 ≠ 0 := by
    rwa [mul_comm (Real.cos θ ^ 2), mul_comm (Real.sin θ ^ 2)]
  field_simp [hL1, hL2, hL1', hL2']

/-- **Disproof of the literal denominator typo in Eq. (3.4)**: the paper printed spurious
$\cos^2\varphi\cdots\sin^2\varphi$ factors inside the denominator of Eq. (3.4). At
$a_1 = a_2 = b_1 = b_2 = 1$ and $(\theta, \varphi, \psi) = (0, \pi / 4, 0)$, the true value
is $2$ whereas the literal printed formula evaluates to $512$. -/
theorem not_hopfPrincipalDet_mul_trace_hopfSphereMap_literal_typo :
    let θ : ℝ := 0
    let φ : ℝ := Real.pi / 4
    let ψ : ℝ := 0
    hopfPrincipalDet 1 1 1 1 (hopfSphereMap θ φ ψ) *
        hopfPrincipalTrace 1 1 1 1 (hopfSphereMap θ φ ψ) ≠
      ((1 : ℝ) ^ 2 * 1 ^ 2 * 1 ^ 2 * 1 ^ 2 *
          (1 ^ 2 * 1 ^ 2 * (1 ^ 2 * Real.cos θ ^ 2 + 1 ^ 2 * Real.sin θ ^ 2) +
            1 ^ 2 * 1 ^ 2 * (1 ^ 2 * Real.cos θ ^ 2 + 1 ^ 2 * Real.sin θ ^ 2))) /
        ((1 ^ 2 * Real.cos φ ^ 2 * (1 ^ 2 * Real.cos θ ^ 2 + 1 ^ 2 * Real.sin θ ^ 2) *
            Real.sin φ ^ 2) ^ 2 *
          (1 ^ 2 * Real.cos φ ^ 2 * (1 ^ 2 * Real.cos θ ^ 2 + 1 ^ 2 * Real.sin θ ^ 2) *
            Real.sin φ ^ 2) ^ 2) := by
  intro θ φ ψ
  rw [hopfPrincipalDet_mul_trace_hopfSphereMap one_ne_zero one_ne_zero one_ne_zero one_ne_zero]
  dsimp only [θ, φ]
  rw [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : (√(2 : ℝ) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  rw [hsq]
  norm_num

/-- Repaired auxiliary sphere integral $I_{\mu,c}$ (Eq. (3.5) with corrected denominator matching
Eq. (3.8)):
$$I_{\mu,c} = \int_{S^3} \frac{\xi_\mu^2 (\xi_0^2 + \xi_1^2)}
{(a_1^2(\xi_0^2 + \xi_1^2) + b_1^2(\xi_2^2 + \xi_3^2))^2
 (a_2^2(\xi_0^2 + \xi_1^2) + b_2^2(\xi_2^2 + \xi_3^2))^2}\,d\sigma.$$ -/
def hopfIntegralCos (a₁ a₂ b₁ b₂ : ℝ) (μ : Fin 4) : ℝ :=
  ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (ξ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 *
        ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) /
      ((a₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
          b₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
            (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2 *
        (a₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
          b₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
            (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2)
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere

/-- Definitional unfolding of `hopfIntegralCos`. -/
theorem hopfIntegralCos_def (a₁ a₂ b₁ b₂ : ℝ) (μ : Fin 4) :
    hopfIntegralCos a₁ a₂ b₁ b₂ μ =
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (ξ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 *
            ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) /
          ((a₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
                (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
              b₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
                (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2 *
            (a₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
                (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
              b₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
                (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := rfl

/-- Repaired auxiliary sphere integral $I_{\mu,s}$ (Eq. (3.6) with corrected denominator matching
Eq. (3.8)):
$$I_{\mu,s} = \int_{S^3} \frac{\xi_\mu^2 (\xi_2^2 + \xi_3^2)}
{(a_1^2(\xi_0^2 + \xi_1^2) + b_1^2(\xi_2^2 + \xi_3^2))^2
 (a_2^2(\xi_0^2 + \xi_1^2) + b_2^2(\xi_2^2 + \xi_3^2))^2}\,d\sigma.$$ -/
def hopfIntegralSin (a₁ a₂ b₁ b₂ : ℝ) (μ : Fin 4) : ℝ :=
  ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (ξ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 *
        ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) /
      ((a₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
          b₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
            (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2 *
        (a₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
          b₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
            (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2)
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere

/-- Definitional unfolding of `hopfIntegralSin`. -/
theorem hopfIntegralSin_def (a₁ a₂ b₁ b₂ : ℝ) (μ : Fin 4) :
    hopfIntegralSin a₁ a₂ b₁ b₂ μ =
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (ξ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 *
            ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) /
          ((a₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
                (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
              b₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
                (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2 *
            (a₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
                (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
              b₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
                (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere := rfl

private lemma continuous_hopfIntegralCos_integrand {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (μ : Fin 4) :
    Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (ξ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 *
          ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) /
        ((a₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
            b₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2 *
          (a₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
            b₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2)) := by
  have hc (i : Fin 4) : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (ξ : EuclideanSpace ℝ (Fin 4)) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).comp continuous_subtype_val
  refine (((hc μ).pow 2).mul (((hc 0).pow 2).add ((hc 1).pow 2))).div ?_ fun ξ ↦ ?_
  · fun_prop
  · have hnorm := congrArg (· ^ 2) (norm_eq_of_mem_sphere ξ)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, one_pow] at hnorm
    simp only [Real.norm_eq_abs, sq_abs] at hnorm
    have h1 := hopfLinear_pos_of_mem_simplex ha₁ hb₁ (by positivity) (by positivity)
      (by linarith : ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
        ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) = 1)
    have h2 := hopfLinear_pos_of_mem_simplex ha₂ hb₂ (by positivity) (by positivity)
      (by linarith : ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
        ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) = 1)
    exact mul_ne_zero (pow_ne_zero 2 h1.ne') (pow_ne_zero 2 h2.ne')

private lemma continuous_hopfIntegralSin_integrand {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (μ : Fin 4) :
    Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (ξ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 *
          ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) /
        ((a₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
            b₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2 *
          (a₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
            b₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2)) := by
  have hc (i : Fin 4) : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      (ξ : EuclideanSpace ℝ (Fin 4)) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).comp continuous_subtype_val
  refine (((hc μ).pow 2).mul (((hc 2).pow 2).add ((hc 3).pow 2))).div ?_ fun ξ ↦ ?_
  · fun_prop
  · have hnorm := congrArg (· ^ 2) (norm_eq_of_mem_sphere ξ)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, one_pow] at hnorm
    simp only [Real.norm_eq_abs, sq_abs] at hnorm
    have h1 := hopfLinear_pos_of_mem_simplex ha₁ hb₁ (by positivity) (by positivity)
      (by linarith : ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
        ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) = 1)
    have h2 := hopfLinear_pos_of_mem_simplex ha₂ hb₂ (by positivity) (by positivity)
      (by linarith : ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
        ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) = 1)
    exact mul_ne_zero (pow_ne_zero 2 h1.ne') (pow_ne_zero 2 h2.ne')

/-- Hopf toroidal coordinate integral representation of $I_{\mu,c}$ (repaired Eq. (3.5)). -/
theorem hopfIntegralCos_eq_hopfSphereMap_integral {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (μ : Fin 4) :
    hopfIntegralCos a₁ a₂ b₁ b₂ μ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.sin θ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 * Real.cos θ ^ 2 /
            ((a₁ ^ 2 * Real.cos θ ^ 2 + b₁ ^ 2 * Real.sin θ ^ 2) ^ 2 *
              (a₂ ^ 2 * Real.cos θ ^ 2 + b₂ ^ 2 * Real.sin θ ^ 2) ^ 2) := by
  rw [hopfIntegralCos_def, integral_toSphere_hopfSphereMap_of_continuous
    (continuous_hopfIntegralCos_integrand ha₁ ha₂ hb₁ hb₂ μ)]
  simp_rw [hopfSphereMap_sq_zero_add_one, hopfSphereMap_sq_two_add_three]

/-- Hopf toroidal coordinate integral representation of $I_{\mu,s}$ (repaired Eq. (3.6)). -/
theorem hopfIntegralSin_eq_hopfSphereMap_integral {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (μ : Fin 4) :
    hopfIntegralSin a₁ a₂ b₁ b₂ μ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.sin θ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          (hopfSphereMap θ φ ψ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 * Real.sin θ ^ 2 /
            ((a₁ ^ 2 * Real.cos θ ^ 2 + b₁ ^ 2 * Real.sin θ ^ 2) ^ 2 *
              (a₂ ^ 2 * Real.cos θ ^ 2 + b₂ ^ 2 * Real.sin θ ^ 2) ^ 2) := by
  rw [hopfIntegralSin_def, integral_toSphere_hopfSphereMap_of_continuous
    (continuous_hopfIntegralSin_integrand ha₁ ha₂ hb₁ hb₂ μ)]
  simp_rw [hopfSphereMap_sq_zero_add_one, hopfSphereMap_sq_two_add_three]

private lemma hopf_sq_mul_toric_zero_one {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    {μ : Fin 4} (hμ : μ ∈ ({0, 1} : Set (Fin 4)))
    (w : ℝ × ℝ → ℝ) (hw : ContinuousOn w {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧
      p.1 + p.2 = 1}) :
    (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (ξ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 *
          w ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
            (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) /
        ((a₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
            b₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2 *
          (a₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
            b₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) =
      Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * w (1 - u, u) /
        ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2) := by
  let h : ℝ × ℝ → ℝ := fun p ↦
    w p / ((a₁ ^ 2 * p.1 + b₁ ^ 2 * p.2) ^ 2 * (a₂ ^ 2 * p.1 + b₂ ^ 2 * p.2) ^ 2)
  have ⟨hden_c, hden_ne⟩ := hopfToricDenom_continuousOn ha₁ ha₂ hb₁ hb₂
  have hh : ContinuousOn h {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1} :=
    hw.div hden_c hden_ne
  have htor := integral_toSphere_fin_four_sq_mem_zero_one_mul_toric hμ hh
  simp only [h] at htor
  have hcongr : (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (ξ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 *
          w ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
            (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) /
        ((a₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
            b₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2 *
          (a₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
            b₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) =
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (ξ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 *
          (w ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
              (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) /
            ((a₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
                  (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
                b₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
                  (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2 *
              (a₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
                  (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
                b₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
                  (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere :=
    integral_congr_ae (ae_of_all _ fun ξ ↦ mul_div_assoc _ _ _)
  rw [hcongr, htor]
  exact congrArg (Real.pi ^ 2 * ·) (intervalIntegral.integral_congr fun u _ ↦ by
    rw [mul_div_assoc])

private lemma hopf_sq_mul_toric_two_three {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    {μ : Fin 4} (hμ : μ ∈ ({2, 3} : Set (Fin 4)))
    (w : ℝ × ℝ → ℝ) (hw : ContinuousOn w {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧
      p.1 + p.2 = 1}) :
    (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (ξ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 *
          w ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
            (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) /
        ((a₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
            b₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2 *
          (a₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
            b₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) =
      Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, u * w (1 - u, u) /
        ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2) := by
  let h : ℝ × ℝ → ℝ := fun p ↦
    w p / ((a₁ ^ 2 * p.1 + b₁ ^ 2 * p.2) ^ 2 * (a₂ ^ 2 * p.1 + b₂ ^ 2 * p.2) ^ 2)
  have ⟨hden_c, hden_ne⟩ := hopfToricDenom_continuousOn ha₁ ha₂ hb₁ hb₂
  have hh : ContinuousOn h {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1} :=
    hw.div hden_c hden_ne
  have htor := integral_toSphere_fin_four_sq_mem_two_three_mul_toric hμ hh
  simp only [h] at htor
  have hcongr : (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (ξ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 *
          w ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
            (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) /
        ((a₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
            b₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2 *
          (a₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
            b₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
              (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) =
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (ξ : EuclideanSpace ℝ (Fin 4)) μ ^ 2 *
          (w ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
              (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) /
            ((a₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
                  (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
                b₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
                  (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2 *
              (a₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
                  (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
                b₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
                  (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) ^ 2))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere :=
    integral_congr_ae (ae_of_all _ fun ξ ↦ mul_div_assoc _ _ _)
  rw [hcongr, htor]
  exact congrArg (Real.pi ^ 2 * ·) (intervalIntegral.integral_congr fun u _ ↦ by
    rw [mul_div_assoc])

/-- Simplex integral formula for $I_{\mu,c}$ when $\mu \in \{0, 1\}$. -/
theorem hopfIntegralCos_eq_simplex_zero_one {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    {μ : Fin 4} (hμ : μ ∈ ({0, 1} : Set (Fin 4))) :
    hopfIntegralCos a₁ a₂ b₁ b₂ μ =
      Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) ^ 2 /
        ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2) := by
  rw [hopfIntegralCos_def, hopf_sq_mul_toric_zero_one ha₁ ha₂ hb₁ hb₂ hμ Prod.fst continuousOn_fst]
  exact congrArg (Real.pi ^ 2 * ·) (intervalIntegral.integral_congr fun u _ ↦ by dsimp; ring)

/-- Simplex integral formula for $I_{\mu,c}$ when $\mu \in \{2, 3\}$. -/
theorem hopfIntegralCos_eq_simplex_two_three {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    {μ : Fin 4} (hμ : μ ∈ ({2, 3} : Set (Fin 4))) :
    hopfIntegralCos a₁ a₂ b₁ b₂ μ =
      Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, u * (1 - u) /
        ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2) := by
  rw [hopfIntegralCos_def, hopf_sq_mul_toric_two_three ha₁ ha₂ hb₁ hb₂ hμ Prod.fst continuousOn_fst]

/-- Simplex integral formula for $I_{\mu,s}$ when $\mu \in \{0, 1\}$. -/
theorem hopfIntegralSin_eq_simplex_zero_one {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    {μ : Fin 4} (hμ : μ ∈ ({0, 1} : Set (Fin 4))) :
    hopfIntegralSin a₁ a₂ b₁ b₂ μ =
      Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * u /
        ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2) := by
  rw [hopfIntegralSin_def, hopf_sq_mul_toric_zero_one ha₁ ha₂ hb₁ hb₂ hμ Prod.snd continuousOn_snd]

/-- Simplex integral formula for $I_{\mu,s}$ when $\mu \in \{2, 3\}$. -/
theorem hopfIntegralSin_eq_simplex_two_three {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    {μ : Fin 4} (hμ : μ ∈ ({2, 3} : Set (Fin 4))) :
    hopfIntegralSin a₁ a₂ b₁ b₂ μ =
      Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, u ^ 2 /
        ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2) := by
  rw [hopfIntegralSin_def,
    hopf_sq_mul_toric_two_three ha₁ ha₂ hb₁ hb₂ hμ Prod.snd continuousOn_snd]
  exact congrArg (Real.pi ^ 2 * ·) (intervalIntegral.integral_congr fun u _ ↦ by dsimp; ring)

/-- Symmetry relation $I_{0,c} = I_{1,c}$ and $I_{2,c} = I_{3,c}$ for Eq. (3.7). -/
theorem hopfIntegralCos_symm {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    hopfIntegralCos a₁ a₂ b₁ b₂ 0 = hopfIntegralCos a₁ a₂ b₁ b₂ 1 ∧
      hopfIntegralCos a₁ a₂ b₁ b₂ 2 = hopfIntegralCos a₁ a₂ b₁ b₂ 3 := by
  constructor
  · rw [hopfIntegralCos_eq_simplex_zero_one ha₁ ha₂ hb₁ hb₂ (by simp),
      hopfIntegralCos_eq_simplex_zero_one ha₁ ha₂ hb₁ hb₂ (by simp)]
  · rw [hopfIntegralCos_eq_simplex_two_three ha₁ ha₂ hb₁ hb₂ (by simp),
      hopfIntegralCos_eq_simplex_two_three ha₁ ha₂ hb₁ hb₂ (by simp)]

/-- Symmetry relation $I_{2,c} = I_{0,s}$ and $I_{3,c} = I_{1,s}$ for Eq. (3.7). -/
theorem hopfIntegralCos_two_three_eq_sin {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    hopfIntegralCos a₁ a₂ b₁ b₂ 2 = hopfIntegralSin a₁ a₂ b₁ b₂ 0 ∧
      hopfIntegralCos a₁ a₂ b₁ b₂ 3 = hopfIntegralSin a₁ a₂ b₁ b₂ 1 := by
  constructor
  · rw [hopfIntegralCos_eq_simplex_two_three ha₁ ha₂ hb₁ hb₂ (by simp),
      hopfIntegralSin_eq_simplex_zero_one ha₁ ha₂ hb₁ hb₂ (by simp)]
    refine congrArg (Real.pi ^ 2 * ·) (intervalIntegral.integral_congr fun u _ ↦ ?_)
    ring
  · rw [hopfIntegralCos_eq_simplex_two_three ha₁ ha₂ hb₁ hb₂ (by simp),
      hopfIntegralSin_eq_simplex_zero_one ha₁ ha₂ hb₁ hb₂ (by simp)]
    refine congrArg (Real.pi ^ 2 * ·) (intervalIntegral.integral_congr fun u _ ↦ ?_)
    ring

/-- Symmetry relation $I_{0,s} = I_{1,s}$ and $I_{2,s} = I_{3,s}$ for Eq. (3.7). -/
theorem hopfIntegralSin_symm {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    hopfIntegralSin a₁ a₂ b₁ b₂ 0 = hopfIntegralSin a₁ a₂ b₁ b₂ 1 ∧
      hopfIntegralSin a₁ a₂ b₁ b₂ 2 = hopfIntegralSin a₁ a₂ b₁ b₂ 3 := by
  constructor
  · rw [hopfIntegralSin_eq_simplex_zero_one ha₁ ha₂ hb₁ hb₂ (by simp),
      hopfIntegralSin_eq_simplex_zero_one ha₁ ha₂ hb₁ hb₂ (by simp)]
  · rw [hopfIntegralSin_eq_simplex_two_three ha₁ ha₂ hb₁ hb₂ (by simp),
      hopfIntegralSin_eq_simplex_two_three ha₁ ha₂ hb₁ hb₂ (by simp)]

/-- **Erratum 2a disproof of Eq. (3.7)**: Eq. (3.7) falsely claims
$I_{0,c} = I_{1,c} = I_{2,c} = I_{3,c}$. In fact, at $a_1 = a_2 = b_1 = b_2 = 1$,
$I_{0,c} = \pi^2 / 3 \ne \pi^2 / 6 = I_{2,c}$. -/
theorem not_hopfIntegralCos_zero_eq_two :
    hopfIntegralCos 1 1 1 1 0 ≠ hopfIntegralCos 1 1 1 1 2 := by
  rw [hopfIntegralCos_eq_simplex_zero_one one_ne_zero one_ne_zero one_ne_zero one_ne_zero
      (by simp),
    hopfIntegralCos_eq_simplex_two_three one_ne_zero one_ne_zero one_ne_zero one_ne_zero
      (by simp)]
  have h1 : (∫ u in (0 : ℝ)..1, (1 - u) ^ 2 /
      (((1 : ℝ) ^ 2 * (1 - u) + 1 ^ 2 * u) ^ 2 * ((1 : ℝ) ^ 2 * (1 - u) + 1 ^ 2 * u) ^ 2)) =
      1 / 3 := by
    have hsimp : (fun u : ℝ ↦ (1 - u) ^ 2 /
        (((1 : ℝ) ^ 2 * (1 - u) + 1 ^ 2 * u) ^ 2 * ((1 : ℝ) ^ 2 * (1 - u) + 1 ^ 2 * u) ^ 2)) =
        fun u ↦ (1 - u) ^ 2 := by
      ext u; have hden : ((1 : ℝ) ^ 2 * (1 - u) + 1 ^ 2 * u) ^ 2 *
          ((1 : ℝ) ^ 2 * (1 - u) + 1 ^ 2 * u) ^ 2 = 1 := by ring
      rw [hden, div_one]
    rw [hsimp]
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ -((1 - x) ^ 3 / 3)) ((1 - u) ^ 2) u := fun u _ ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
        simpa [Pi.sub_def] using (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      exact (((hsub.pow 3).div_const 3).neg).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ (1 - x) ^ 2).intervalIntegrable _ _)]
    norm_num
  have h2 : (∫ u in (0 : ℝ)..1, u * (1 - u) /
      (((1 : ℝ) ^ 2 * (1 - u) + 1 ^ 2 * u) ^ 2 * ((1 : ℝ) ^ 2 * (1 - u) + 1 ^ 2 * u) ^ 2)) =
      1 / 6 := by
    have hsimp : (fun u : ℝ ↦ u * (1 - u) /
        (((1 : ℝ) ^ 2 * (1 - u) + 1 ^ 2 * u) ^ 2 * ((1 : ℝ) ^ 2 * (1 - u) + 1 ^ 2 * u) ^ 2)) =
        fun u ↦ u - u ^ 2 := by
      ext u; have hden : ((1 : ℝ) ^ 2 * (1 - u) + 1 ^ 2 * u) ^ 2 *
          ((1 : ℝ) ^ 2 * (1 - u) + 1 ^ 2 * u) ^ 2 = 1 := by ring
      rw [hden, div_one]; ring
    rw [hsimp]
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - x ^ 3 / 3) (u - u ^ 2) u := fun u _ ↦ by
      have h1' : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
        simpa using ((hasDerivAt_id u).pow 2).div_const 2
      have h2' : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (u ^ 2) u := by
        simpa using ((hasDerivAt_id u).pow 3).div_const 3
      exact (h1'.sub h2').congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ x - x ^ 2).intervalIntegrable _ _)]
    norm_num
  rw [h1, h2]
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  linarith

private lemma hopf_toric_det_trace_integral {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (w : ℝ × ℝ → ℝ) (hw : ContinuousOn w {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧
      p.1 + p.2 = 1}) :
    (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      w ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2,
          (ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) *
        (hopfPrincipalDet a₁ a₂ b₁ b₂ ξ * hopfPrincipalTrace a₁ a₂ b₁ b₂ ξ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) =
      2 * Real.pi ^ 2 * ∫ u in (0 : ℝ)..1,
        w (1 - u, u) * (a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
          (a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) +
            a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u))) /
          ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2) := by
  let h : ℝ × ℝ → ℝ := fun p ↦
    w p * (a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
        (a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * p.1 + b₂ ^ 2 * p.2) +
          a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * p.1 + b₁ ^ 2 * p.2))) /
      ((a₁ ^ 2 * p.1 + b₁ ^ 2 * p.2) ^ 2 * (a₂ ^ 2 * p.1 + b₂ ^ 2 * p.2) ^ 2)
  have ⟨hden_c, hden_ne⟩ := hopfToricDenom_continuousOn ha₁ ha₂ hb₁ hb₂
  have hh : ContinuousOn h {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1} :=
    (hw.mul (by fun_prop)).div hden_c hden_ne
  rw [← integral_toSphere_fin_four_toric hh]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hnorm := congrArg (· ^ 2) (norm_eq_of_mem_sphere ξ)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, one_pow] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm
  have hL1 : a₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
      (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
      b₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
      (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) ≠ 0 :=
    (hopfLinear_pos_of_mem_simplex ha₁ hb₁ (by positivity) (by positivity) (by linarith)).ne'
  have hL2 : a₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
      (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
      b₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
      (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) ≠ 0 :=
    (hopfLinear_pos_of_mem_simplex ha₂ hb₂ (by positivity) (by positivity) (by linarith)).ne'
  have hq1 : hopfMetricQuadForm b₁ a₁ ξ =
      (a₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
        b₁ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) /
      (a₁ ^ 2 * b₁ ^ 2) := by
    rw [hopfMetricQuadForm_apply]
    field_simp [ha₁, hb₁]
  have hq2 : hopfMetricQuadForm b₂ a₂ ξ =
      (a₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) +
        b₂ ^ 2 * ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2)) /
      (a₂ ^ 2 * b₂ ^ 2) := by
    rw [hopfMetricQuadForm_apply]
    field_simp [ha₂, hb₂]
  simp only [h, hopfPrincipalDet_apply, hopfPrincipalTrace_apply]
  rw [hq1, hq2, inv_div, inv_div]
  have hL1' : ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) *
      a₁ ^ 2 + ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) *
      b₁ ^ 2 ≠ 0 := by
    rwa [mul_comm _ (a₁ ^ 2), mul_comm _ (b₁ ^ 2)]
  have hL2' : ((ξ : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) *
      a₂ ^ 2 + ((ξ : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) *
      b₂ ^ 2 ≠ 0 := by
    rwa [mul_comm _ (a₂ ^ 2), mul_comm _ (b₂ ^ 2)]
  field_simp [hL1, hL2, hL1', hL2']

/-- One-dimensional simplex integral representation of `hopfPotential a₁ a₂ b₁ b₂` on `[0, 1]`. -/
theorem hopfPotential_eq_simplex_integral {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    hopfPotential a₁ a₂ b₁ b₂ =
      2 * Real.pi ^ 2 * ∫ u in (0 : ℝ)..1,
        (a₁ ^ 2 * a₂ ^ 2 * (b₁ - b₂) ^ 2 * (1 - u) + b₁ ^ 2 * b₂ ^ 2 * (a₁ - a₂) ^ 2 * u) *
          (a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) +
            a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u)) /
          ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2) := by
  have htor_c := hopf_toric_det_trace_integral ha₁ ha₂ hb₁ hb₂ Prod.fst continuousOn_fst
  have htor_s := hopf_toric_det_trace_integral ha₁ ha₂ hb₁ hb₂ Prod.snd continuousOn_snd
  dsimp only at htor_c htor_s
  have ⟨hden_c, hden_ne⟩ := hopfToricDenom_continuousOn ha₁ ha₂ hb₁ hb₂
  have hcont_c : ContinuousOn (fun p : ℝ × ℝ ↦
      p.1 * (a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
          (a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * p.1 + b₂ ^ 2 * p.2) +
            a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * p.1 + b₁ ^ 2 * p.2))) /
        ((a₁ ^ 2 * p.1 + b₁ ^ 2 * p.2) ^ 2 * (a₂ ^ 2 * p.1 + b₂ ^ 2 * p.2) ^ 2))
      {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1} :=
    ContinuousOn.div (by fun_prop) hden_c hden_ne
  have hcont_s : ContinuousOn (fun p : ℝ × ℝ ↦
      p.2 * (a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
          (a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * p.1 + b₂ ^ 2 * p.2) +
            a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * p.1 + b₁ ^ 2 * p.2))) /
        ((a₁ ^ 2 * p.1 + b₁ ^ 2 * p.2) ^ 2 * (a₂ ^ 2 * p.1 + b₂ ^ 2 * p.2) ^ 2))
      {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1} :=
    ContinuousOn.div (by fun_prop) hden_c hden_ne
  have hmap : MapsTo (fun u : ℝ ↦ (1 - u, u)) (Icc 0 1)
      {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ p.1 + p.2 = 1} := fun u hu ↦
    ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩, hu, by ring⟩
  have hcont_cu : ContinuousOn (fun u : ℝ ↦
      (1 - u) * (a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
          (a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) +
            a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u))) /
        ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2))
      (Icc 0 1) :=
    hcont_c.comp (by fun_prop) hmap
  have hcont_su : ContinuousOn (fun u : ℝ ↦
      u * (a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
          (a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) +
            a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u))) /
        ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2))
      (Icc 0 1) :=
    hcont_s.comp (by fun_prop) hmap
  have hi_detc : IntervalIntegrable (fun u : ℝ ↦
      (1 - u) * (a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
          (a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) +
            a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u))) /
        ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2))
      MeasureTheory.volume 0 1 :=
    hcont_cu.intervalIntegrable_of_Icc zero_le_one
  have hi_dets : IntervalIntegrable (fun u : ℝ ↦
      u * (a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
          (a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) +
            a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u))) /
        ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2))
      MeasureTheory.volume 0 1 :=
    hcont_su.intervalIntegrable_of_Icc zero_le_one
  rw [hopfPotential_eq_det_trace_integral ha₁ ha₂ hb₁ hb₂, htor_c, htor_s]
  have hsplit : (b₁ - b₂) ^ 2 / (b₁ ^ 2 * b₂ ^ 2) * (2 * Real.pi ^ 2 * ∫ u in (0 : ℝ)..1,
        (1 - u) * (a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
          (a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) +
            a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u))) /
        ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2)) +
      (a₁ - a₂) ^ 2 / (a₁ ^ 2 * a₂ ^ 2) * (2 * Real.pi ^ 2 * ∫ u in (0 : ℝ)..1,
        u * (a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
          (a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) +
            a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u))) /
        ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2)) =
      2 * Real.pi ^ 2 * ∫ u in (0 : ℝ)..1,
        ((b₁ - b₂) ^ 2 / (b₁ ^ 2 * b₂ ^ 2) * ((1 - u) * (a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
            (a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) +
              a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u))) /
          ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2)) +
          (a₁ - a₂) ^ 2 / (a₁ ^ 2 * a₂ ^ 2) * (u * (a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
            (a₁ ^ 2 * b₁ ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) +
              a₂ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u))) /
          ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2))) := by
    rw [intervalIntegral.integral_add (hi_detc.const_mul _) (hi_dets.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hsplit]
  refine congrArg (2 * Real.pi ^ 2 * ·) (intervalIntegral.integral_congr fun u _ ↦ ?_)
  field_simp [ha₁, ha₂, hb₁, hb₂]

/-- **Eq. (3.8)**: expression of `hopfPotential a₁ a₂ b₁ b₂` in terms of $I_{0,c}$, $I_{0,s}$, and
$I_{2,s}$ for nonzero scales `a₁, a₂, b₁, b₂`. -/
theorem hopfPotential_eq_hopfIntegral {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    hopfPotential a₁ a₂ b₁ b₂ =
      2 * a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
        (a₁ ^ 2 * a₂ ^ 2 * (b₁ ^ 2 + b₂ ^ 2) *
            ((b₁ - b₂) ^ 2 / (b₁ ^ 2 * b₂ ^ 2) * hopfIntegralCos a₁ a₂ b₁ b₂ 0 +
              (a₁ - a₂) ^ 2 / (a₁ ^ 2 * a₂ ^ 2) * hopfIntegralSin a₁ a₂ b₁ b₂ 0) +
          b₁ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 + a₂ ^ 2) *
            ((b₁ - b₂) ^ 2 / (b₁ ^ 2 * b₂ ^ 2) * hopfIntegralSin a₁ a₂ b₁ b₂ 0 +
              (a₁ - a₂) ^ 2 / (a₁ ^ 2 * a₂ ^ 2) * hopfIntegralSin a₁ a₂ b₁ b₂ 2)) := by
  rw [hopfPotential_eq_simplex_integral ha₁ ha₂ hb₁ hb₂,
    hopfIntegralCos_eq_simplex_zero_one ha₁ ha₂ hb₁ hb₂ (by simp),
    hopfIntegralSin_eq_simplex_zero_one ha₁ ha₂ hb₁ hb₂ (by simp),
    hopfIntegralSin_eq_simplex_two_three ha₁ ha₂ hb₁ hb₂ (by simp)]
  have hi_fun : ∀ k : ℕ, ContinuousOn (fun u : ℝ ↦ u ^ k * (1 - u) ^ (2 - k) /
      ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2)) (Icc 0 1) := by
    intro k
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ mul_ne_zero
      (pow_ne_zero 2 (hopfLinear_pos_of_mem_simplex ha₁ hb₁
        (by linarith [hu.2]) hu.1 (by ring)).ne')
      (pow_ne_zero 2 (hopfLinear_pos_of_mem_simplex ha₂ hb₂
        (by linarith [hu.2]) hu.1 (by ring)).ne')
  have hiu0 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ 2 /
      ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2))
      MeasureTheory.volume 0 1 := by
    simpa only [pow_zero, one_mul, Nat.sub_zero] using
      (hi_fun 0).intervalIntegrable_of_Icc zero_le_one
  have hiu1 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) * u /
      ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2))
      MeasureTheory.volume 0 1 := by
    simpa only [pow_one, Nat.reduceSub, mul_comm] using
      (hi_fun 1).intervalIntegrable_of_Icc zero_le_one
  have hiu2 : IntervalIntegrable (fun u : ℝ ↦ u ^ 2 /
      ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2))
      MeasureTheory.volume 0 1 := by
    simpa only [Nat.sub_self, pow_zero, mul_one] using
      (hi_fun 2).intervalIntegrable_of_Icc zero_le_one
  let c0 : ℝ := a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
    (a₁ ^ 2 * a₂ ^ 2 * (b₁ ^ 2 + b₂ ^ 2) * ((b₁ - b₂) ^ 2 / (b₁ ^ 2 * b₂ ^ 2)))
  let cs0 : ℝ := a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
    (a₁ ^ 2 * a₂ ^ 2 * (b₁ ^ 2 + b₂ ^ 2) * ((a₁ - a₂) ^ 2 / (a₁ ^ 2 * a₂ ^ 2)) +
      b₁ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 + a₂ ^ 2) * ((b₁ - b₂) ^ 2 / (b₁ ^ 2 * b₂ ^ 2)))
  let c2 : ℝ := a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
    (b₁ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 + a₂ ^ 2) * ((a₁ - a₂) ^ 2 / (a₁ ^ 2 * a₂ ^ 2)))
  have hrhs :
      2 * a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 *
        (a₁ ^ 2 * a₂ ^ 2 * (b₁ ^ 2 + b₂ ^ 2) *
            ((b₁ - b₂) ^ 2 / (b₁ ^ 2 * b₂ ^ 2) *
                (Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) ^ 2 /
                  ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2)) +
              (a₁ - a₂) ^ 2 / (a₁ ^ 2 * a₂ ^ 2) *
                (Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * u /
                  ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2))) +
          b₁ ^ 2 * b₂ ^ 2 * (a₁ ^ 2 + a₂ ^ 2) *
            ((b₁ - b₂) ^ 2 / (b₁ ^ 2 * b₂ ^ 2) *
                (Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * u /
                  ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2)) +
              (a₁ - a₂) ^ 2 / (a₁ ^ 2 * a₂ ^ 2) *
                (Real.pi ^ 2 * ∫ u in (0 : ℝ)..1, u ^ 2 /
                  ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2)))) =
      2 * Real.pi ^ 2 * ∫ u in (0 : ℝ)..1,
        (c0 * ((1 - u) ^ 2 /
            ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2)) +
          (cs0 * ((1 - u) * u /
            ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2)) +
          c2 * (u ^ 2 /
            ((a₁ ^ 2 * (1 - u) + b₁ ^ 2 * u) ^ 2 * (a₂ ^ 2 * (1 - u) + b₂ ^ 2 * u) ^ 2)))) := by
    rw [intervalIntegral.integral_add (hiu0.const_mul c0)
      ((hiu1.const_mul cs0).add (hiu2.const_mul c2)),
      intervalIntegral.integral_add (hiu1.const_mul cs0) (hiu2.const_mul c2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    dsimp only [c0, cs0, c2]
    ring
  rw [hrhs]
  refine congrArg (2 * Real.pi ^ 2 * ·) (intervalIntegral.integral_congr fun u _ ↦ ?_)
  dsimp only [c0, cs0, c2]
  field_simp [ha₁, ha₂, hb₁, hb₂]
  ring

end HopfCoordinates

end Papers.arxiv_2202_03765

end
