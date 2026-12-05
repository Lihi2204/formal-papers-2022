module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hojoo Lee, "Marginally trapped surfaces in ${\mathbb{L}}^{4}$ and three Weierstrass
representations", arXiv:2202.09800 (v1), https://arxiv.org/abs/2202.09800. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PaperLib.Analysis.Complex.WirtingerPoincare
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Contractible

/-!
# Two Equivalent Weierstrass Integrable Systems and Fundamental Deformations

The two equivalent integrable systems of Weierstrass data of the first kind `(g, P, Q)` and of
the second kind `(h, M, N)` for marginally trapped surfaces in four-dimensional Lorentz--Minkowski
space, their mutual equivalence transformations on simply connected planar domains, round-trip
recovery up to additive constants, and their parabolic, elliptic, and hyperbolic one-parameter
deformations.

## Main declarations

- `Papers.arxiv_2202_09800.IsWeierstrassFirstKind`,
  `Papers.arxiv_2202_09800.IsWeierstrassSecondKind`: Weierstrass triples of the first kind
  `(g, P, Q)` and of the second kind `(h, M, N)` on `Ω ⊆ ℂ`, together with Cauchy--Riemann and
  real-Laplacian (`M_{uu} + M_{vv} = (Re h)(N_{uu} + N_{vv})`) formulations.
- `Papers.arxiv_2202_09800.exists_secondKind_of_firstKind`,
  `Papers.arxiv_2202_09800.exists_firstKind_of_secondKind`,
  `Papers.arxiv_2202_09800.secondToFirst_of_firstToSecond_eq_add_const`,
  `Papers.arxiv_2202_09800.firstToSecond_of_secondToFirst_eq_add_const`: mutual equivalence
  transformations between the two integrable systems and round-trip recovery up to constants.
- `Papers.arxiv_2202_09800.isWeierstrassSecondKind_add_I_mul`,
  `Papers.arxiv_2202_09800.isWeierstrassFirstKind_exp_I_mul`: imaginary-translation invariance
  of second-kind data and unit-phase rotation invariance of first-kind data.
- `Papers.arxiv_2202_09800.parabolicG`,
  `Papers.arxiv_2202_09800.IsWeierstrassFirstKind.one_add_I_mul_ne_zero_iff`,
  `Papers.arxiv_2202_09800.exists_parabolicDeformation_firstKind`,
  `Papers.arxiv_2202_09800.exists_parabolicDeformation_firstKind_of_ne`,
  `Papers.arxiv_2202_09800.ellipticH`,
  `Papers.arxiv_2202_09800.exists_ellipticDeformation_secondKind`,
  `Papers.arxiv_2202_09800.hyperbolicG`, `Papers.arxiv_2202_09800.hyperbolicP`,
  `Papers.arxiv_2202_09800.hyperbolicQ`,
  `Papers.arxiv_2202_09800.isWeierstrassFirstKind_hyperbolicDeformation`,
  `Papers.arxiv_2202_09800.integrableSystems_nonvacuity`: parabolic, elliptic,
  and hyperbolic deformations of Weierstrass triples and intended-domain non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2202.09800v1`, Section 2):
  , , , ,
  , , , , ,
  , , , ,
  , , , , ,
  , , , , ,
  , .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_09800

open scoped ComplexConjugate Topology
open Complex Set

/-! ### 1. Weierstrass Data of the First and Second Kind -/

section WeierstrassSystems

/-- **Weierstrass data of the first kind** on a domain `Ω ⊆ ℂ`: a nowhere-vanishing holomorphic
function `g : ℂ → ℂ` on `Ω` together with two `C^2` real-valued potentials `P, Q : ℂ → ℝ` on `Ω`
satisfying `P_{z\bar z} = |g|^2 Q_{z\bar z}` and the nondegeneracy condition
`P_z - |g|^2 Q_z ≠ 0` throughout `Ω`. -/
def IsWeierstrassFirstKind (Ω : Set ℂ) (g : ℂ → ℂ) (P Q : ℂ → ℝ) : Prop :=
  DifferentiableOn ℂ g Ω ∧
  (∀ z ∈ Ω, g z ≠ 0) ∧
  ContDiffOn ℝ 2 P Ω ∧
  ContDiffOn ℝ 2 Q Ω ∧
  (∀ z ∈ Ω, realWirtingerZZBar P z = (Complex.normSq (g z) : ℂ) * realWirtingerZZBar Q z) ∧
  (∀ z ∈ Ω, realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z ≠ 0)

lemma isWeierstrassFirstKind_def (Ω : Set ℂ) (g : ℂ → ℂ) (P Q : ℂ → ℝ) :
    IsWeierstrassFirstKind Ω g P Q =
      (DifferentiableOn ℂ g Ω ∧
        (∀ z ∈ Ω, g z ≠ 0) ∧
        ContDiffOn ℝ 2 P Ω ∧
        ContDiffOn ℝ 2 Q Ω ∧
        (∀ z ∈ Ω, realWirtingerZZBar P z = (Complex.normSq (g z) : ℂ) * realWirtingerZZBar Q z) ∧
        (∀ z ∈ Ω, realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z ≠ 0)) := by
  rfl

@[simp, grind =] lemma isWeierstrassFirstKind_iff {Ω : Set ℂ} {g : ℂ → ℂ} {P Q : ℂ → ℝ} :
    IsWeierstrassFirstKind Ω g P Q ↔
      DifferentiableOn ℂ g Ω ∧
      (∀ z ∈ Ω, g z ≠ 0) ∧
      ContDiffOn ℝ 2 P Ω ∧
      ContDiffOn ℝ 2 Q Ω ∧
      (∀ z ∈ Ω, realWirtingerZZBar P z = (Complex.normSq (g z) : ℂ) * realWirtingerZZBar Q z) ∧
      (∀ z ∈ Ω, realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z ≠ 0) := by
  rfl

lemma IsWeierstrassFirstKind.differentiableOn_g {Ω : Set ℂ} {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (h : IsWeierstrassFirstKind Ω g P Q) : DifferentiableOn ℂ g Ω := by exact h.1
lemma IsWeierstrassFirstKind.g_ne_zero {Ω : Set ℂ} {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (h : IsWeierstrassFirstKind Ω g P Q) {z : ℂ} (hz : z ∈ Ω) : g z ≠ 0 := by exact h.2.1 z hz
lemma IsWeierstrassFirstKind.contDiffOn_P {Ω : Set ℂ} {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (h : IsWeierstrassFirstKind Ω g P Q) : ContDiffOn ℝ 2 P Ω := by exact h.2.2.1
lemma IsWeierstrassFirstKind.contDiffOn_Q {Ω : Set ℂ} {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (h : IsWeierstrassFirstKind Ω g P Q) : ContDiffOn ℝ 2 Q Ω := by exact h.2.2.2.1
lemma IsWeierstrassFirstKind.zzbar_eq {Ω : Set ℂ} {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (h : IsWeierstrassFirstKind Ω g P Q) {z : ℂ} (hz : z ∈ Ω) :
    realWirtingerZZBar P z = (Complex.normSq (g z) : ℂ) * realWirtingerZZBar Q z := by
  exact h.2.2.2.2.1 z hz
lemma IsWeierstrassFirstKind.nondegenerate {Ω : Set ℂ} {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (h : IsWeierstrassFirstKind Ω g P Q) {z : ℂ} (hz : z ∈ Ω) :
    realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z ≠ 0 := by
  exact h.2.2.2.2.2 z hz

/-- Cauchy--Riemann formulation of `IsWeierstrassFirstKind` on an open set `Ω ⊆ ℂ` for a
real-differentiable map `g`, expressing holomorphicity via `g_{\bar z} = 0`. -/
theorem isWeierstrassFirstKind_iff_wirtingerBarZ {Ω : Set ℂ} (hΩo : IsOpen Ω) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℝ g Ω) {P Q : ℂ → ℝ} :
    IsWeierstrassFirstKind Ω g P Q ↔
      (∀ z ∈ Ω, wirtingerBarZ g z = 0) ∧
      (∀ z ∈ Ω, g z ≠ 0) ∧
      ContDiffOn ℝ 2 P Ω ∧
      ContDiffOn ℝ 2 Q Ω ∧
      (∀ z ∈ Ω, realWirtingerZZBar P z = (Complex.normSq (g z) : ℂ) * realWirtingerZZBar Q z) ∧
      (∀ z ∈ Ω, realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z ≠ 0) := by
  rw [isWeierstrassFirstKind_iff, differentiableOn_complex_iff_wirtingerBarZ_eq_zero hΩo hg]

/-- **Weierstrass data of the second kind** on a domain `Ω ⊆ ℂ`: a nowhere-vanishing holomorphic
function `h : ℂ → ℂ` on `Ω` together with two `C^2` real-valued potentials `M, N : ℂ → ℝ` on `Ω`
satisfying `M_{z\bar z} = (\mathrm{Re}\, h) N_{z\bar z}` and the nondegeneracy condition
`M_z - (\mathrm{Re}\, h) N_z ≠ 0` throughout `Ω`. -/
def IsWeierstrassSecondKind (Ω : Set ℂ) (h : ℂ → ℂ) (M N : ℂ → ℝ) : Prop :=
  DifferentiableOn ℂ h Ω ∧
  (∀ z ∈ Ω, h z ≠ 0) ∧
  ContDiffOn ℝ 2 M Ω ∧
  ContDiffOn ℝ 2 N Ω ∧
  (∀ z ∈ Ω, realWirtingerZZBar M z = ((h z).re : ℂ) * realWirtingerZZBar N z) ∧
  (∀ z ∈ Ω, realWirtingerZ M z - ((h z).re : ℂ) * realWirtingerZ N z ≠ 0)

lemma isWeierstrassSecondKind_def (Ω : Set ℂ) (h : ℂ → ℂ) (M N : ℂ → ℝ) :
    IsWeierstrassSecondKind Ω h M N =
      (DifferentiableOn ℂ h Ω ∧
        (∀ z ∈ Ω, h z ≠ 0) ∧
        ContDiffOn ℝ 2 M Ω ∧
        ContDiffOn ℝ 2 N Ω ∧
        (∀ z ∈ Ω, realWirtingerZZBar M z = ((h z).re : ℂ) * realWirtingerZZBar N z) ∧
        (∀ z ∈ Ω, realWirtingerZ M z - ((h z).re : ℂ) * realWirtingerZ N z ≠ 0)) := by
  rfl

@[simp, grind =] lemma isWeierstrassSecondKind_iff {Ω : Set ℂ} {h : ℂ → ℂ} {M N : ℂ → ℝ} :
    IsWeierstrassSecondKind Ω h M N ↔
      DifferentiableOn ℂ h Ω ∧
      (∀ z ∈ Ω, h z ≠ 0) ∧
      ContDiffOn ℝ 2 M Ω ∧
      ContDiffOn ℝ 2 N Ω ∧
      (∀ z ∈ Ω, realWirtingerZZBar M z = ((h z).re : ℂ) * realWirtingerZZBar N z) ∧
      (∀ z ∈ Ω, realWirtingerZ M z - ((h z).re : ℂ) * realWirtingerZ N z ≠ 0) := by
  rfl

lemma IsWeierstrassSecondKind.differentiableOn_h {Ω : Set ℂ} {h : ℂ → ℂ} {M N : ℂ → ℝ}
    (hw : IsWeierstrassSecondKind Ω h M N) : DifferentiableOn ℂ h Ω := by exact hw.1
lemma IsWeierstrassSecondKind.h_ne_zero {Ω : Set ℂ} {h : ℂ → ℂ} {M N : ℂ → ℝ}
    (hw : IsWeierstrassSecondKind Ω h M N) {z : ℂ} (hz : z ∈ Ω) : h z ≠ 0 := by exact hw.2.1 z hz
lemma IsWeierstrassSecondKind.contDiffOn_M {Ω : Set ℂ} {h : ℂ → ℂ} {M N : ℂ → ℝ}
    (hw : IsWeierstrassSecondKind Ω h M N) : ContDiffOn ℝ 2 M Ω := by exact hw.2.2.1
lemma IsWeierstrassSecondKind.contDiffOn_N {Ω : Set ℂ} {h : ℂ → ℂ} {M N : ℂ → ℝ}
    (hw : IsWeierstrassSecondKind Ω h M N) : ContDiffOn ℝ 2 N Ω := by exact hw.2.2.2.1
lemma IsWeierstrassSecondKind.zzbar_eq {Ω : Set ℂ} {h : ℂ → ℂ} {M N : ℂ → ℝ}
    (hw : IsWeierstrassSecondKind Ω h M N) {z : ℂ} (hz : z ∈ Ω) :
    realWirtingerZZBar M z = ((h z).re : ℂ) * realWirtingerZZBar N z := by
  exact hw.2.2.2.2.1 z hz
lemma IsWeierstrassSecondKind.nondegenerate {Ω : Set ℂ} {h : ℂ → ℂ} {M N : ℂ → ℝ}
    (hw : IsWeierstrassSecondKind Ω h M N) {z : ℂ} (hz : z ∈ Ω) :
    realWirtingerZ M z - ((h z).re : ℂ) * realWirtingerZ N z ≠ 0 := by
  exact hw.2.2.2.2.2 z hz

/-- Cauchy--Riemann formulation of `IsWeierstrassSecondKind` on an open set `Ω ⊆ ℂ` for a
real-differentiable map `h`, expressing holomorphicity via `h_{\bar z} = 0`. -/
theorem isWeierstrassSecondKind_iff_wirtingerBarZ {Ω : Set ℂ} (hΩo : IsOpen Ω) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℝ h Ω) {M N : ℂ → ℝ} :
    IsWeierstrassSecondKind Ω h M N ↔
      (∀ z ∈ Ω, wirtingerBarZ h z = 0) ∧
      (∀ z ∈ Ω, h z ≠ 0) ∧
      ContDiffOn ℝ 2 M Ω ∧
      ContDiffOn ℝ 2 N Ω ∧
      (∀ z ∈ Ω, realWirtingerZZBar M z = ((h z).re : ℂ) * realWirtingerZZBar N z) ∧
      (∀ z ∈ Ω, realWirtingerZ M z - ((h z).re : ℂ) * realWirtingerZ N z ≠ 0) := by
  rw [isWeierstrassSecondKind_iff, differentiableOn_complex_iff_wirtingerBarZ_eq_zero hΩo hh]

/-- Equivalence between the complex Wirtinger PDE `M_{z\bar z} = (\mathrm{Re}\, h) N_{z\bar z}`
and the linear real Laplacian PDE `M_{uu} + M_{vv} = (\mathrm{Re}\, h) (N_{uu} + N_{vv})` at a
`C^2` point `z`. -/
theorem realWirtingerZZBar_eq_re_mul_iff_laplacian {h : ℂ → ℂ} {M N : ℂ → ℝ} {z : ℂ}
    (hM : ContDiffAt ℝ 2 M z) (hN : ContDiffAt ℝ 2 N z) :
    realWirtingerZZBar M z = ((h z).re : ℂ) * realWirtingerZZBar N z ↔
      fderiv ℝ (fun w ↦ fderiv ℝ M w 1) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ M w I) z I =
        (h z).re *
          (fderiv ℝ (fun w ↦ fderiv ℝ N w 1) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ N w I) z I) := by
  have hre_iff :
      realWirtingerZZBar M z = ((h z).re : ℂ) * realWirtingerZZBar N z ↔
        (realWirtingerZZBar M z).re = (h z).re * (realWirtingerZZBar N z).re := by
    rw [Complex.ext_iff]
    simp [realWirtingerZZBar_im_eq_zero hM, realWirtingerZZBar_im_eq_zero hN]
  rw [hre_iff, ← four_mul_realWirtingerZZBar_re hM, ← four_mul_realWirtingerZZBar_re hN]
  exact ⟨fun h1 ↦ by linarith, fun h2 ↦ by linarith⟩

end WeierstrassSystems

/-! ### 2. Equivalence Between First-Kind and Second-Kind Weierstrass Data -/

section EquivalenceTransformations

private lemma wirtingerBarZ_add_holo_mul_realWirtingerZ {f₁ f₂ : ℂ → ℂ} {P Q : ℂ → ℝ} {z : ℂ}
    (hf₁ : DifferentiableAt ℂ f₁ z) (hf₂ : DifferentiableAt ℂ f₂ z)
    (hP : DifferentiableAt ℝ (realWirtingerZ P) z)
    (hQ : DifferentiableAt ℝ (realWirtingerZ Q) z) :
    wirtingerBarZ (fun w ↦ f₁ w * realWirtingerZ P w + f₂ w * realWirtingerZ Q w) z =
      f₁ z * realWirtingerZZBar P z + f₂ z * realWirtingerZZBar Q z := by
  rw [wirtingerBarZ_add ((hf₁.restrictScalars ℝ).fun_mul hP) ((hf₂.restrictScalars ℝ).fun_mul hQ),
    wirtingerBarZ_mul_realWirtingerZ_of_differentiableAt hf₁ hP,
    wirtingerBarZ_mul_realWirtingerZ_of_differentiableAt hf₂ hQ]

private lemma wirtingerBarZ_sub_holo_mul_realWirtingerZ {f₁ f₂ : ℂ → ℂ} {P Q : ℂ → ℝ} {z : ℂ}
    (hf₁ : DifferentiableAt ℂ f₁ z) (hf₂ : DifferentiableAt ℂ f₂ z)
    (hP : DifferentiableAt ℝ (realWirtingerZ P) z)
    (hQ : DifferentiableAt ℝ (realWirtingerZ Q) z) :
    wirtingerBarZ (fun w ↦ f₁ w * realWirtingerZ P w - f₂ w * realWirtingerZ Q w) z =
      f₁ z * realWirtingerZZBar P z - f₂ z * realWirtingerZZBar Q z := by
  rw [wirtingerBarZ_sub ((hf₁.restrictScalars ℝ).fun_mul hP) ((hf₂.restrictScalars ℝ).fun_mul hQ),
    wirtingerBarZ_mul_realWirtingerZ_of_differentiableAt hf₁ hP,
    wirtingerBarZ_mul_realWirtingerZ_of_differentiableAt hf₂ hQ]

/-- **Equivalence transformation from Weierstrass data of the first kind to the second kind.**
Given Weierstrass data `(g, P, Q)` of the first kind on a simply connected open domain `Ω ⊆ ℂ`,
there exists a `C^2` real potential `M : ℂ → ℝ` on `Ω` satisfying `M_z = g⁻¹ P_z + g Q_z` such
that `(g⁻¹, M, 2 P)` is Weierstrass data of the second kind on `Ω` with
`M_z - (\mathrm{Re}\, g⁻¹) (2 P)_z = -(conj g)⁻¹ (P_z - |g|^2 Q_z)`. -/
theorem exists_secondKind_of_firstKind {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (hw : IsWeierstrassFirstKind Ω g P Q) :
    ∃ M : ℂ → ℝ, ContDiffOn ℝ 2 M Ω ∧
      (∀ z ∈ Ω, realWirtingerZ M z = (g z)⁻¹ * realWirtingerZ P z + g z * realWirtingerZ Q z) ∧
      IsWeierstrassSecondKind Ω (fun z ↦ (g z)⁻¹) M (fun z ↦ 2 * P z) ∧
      (∀ z ∈ Ω,
        realWirtingerZ M z - (((g z)⁻¹).re : ℂ) * realWirtingerZ (fun w ↦ 2 * P w) z =
          -(conj (g z))⁻¹ *
            (realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z)) := by
  have hg_inv_holo : DifferentiableOn ℂ (fun z ↦ (g z)⁻¹) Ω :=
    hw.differentiableOn_g.inv fun _ hz ↦ hw.g_ne_zero hz
  have hg_R : ContDiffOn ℝ 1 g Ω :=
    (hw.differentiableOn_g.contDiffOn (n := 1) hΩo).restrict_scalars ℝ
  have hginv_R : ContDiffOn ℝ 1 (fun z ↦ (g z)⁻¹) Ω :=
    (hg_inv_holo.contDiffOn (n := 1) hΩo).restrict_scalars ℝ
  let E : ℂ → ℂ := fun z ↦ (g z)⁻¹ * realWirtingerZ P z + g z * realWirtingerZ Q z
  have hE : ContDiffOn ℝ 1 E Ω :=
    (hginv_R.mul (contDiffOn_realWirtingerZ hΩo hw.contDiffOn_P)).add
      (hg_R.mul (contDiffOn_realWirtingerZ hΩo hw.contDiffOn_Q))
  have hbar : ∀ z ∈ Ω, wirtingerBarZ E z =
      (((g z)⁻¹).re : ℂ) * realWirtingerZZBar (fun w ↦ 2 * P w) z := fun z hz ↦ by
    have hgz0 : g z ≠ 0 := hw.g_ne_zero hz
    have hcg0 : conj (g z) ≠ 0 := by rwa [ne_eq, map_eq_zero]
    have hsum := wirtingerBarZ_add_holo_mul_realWirtingerZ
      (hg_inv_holo.differentiableAt (hΩo.mem_nhds hz))
      (hw.differentiableOn_g.differentiableAt (hΩo.mem_nhds hz))
      (((contDiffOn_realWirtingerZ hΩo hw.contDiffOn_P).differentiableOn
        one_ne_zero).differentiableAt (hΩo.mem_nhds hz))
      (((contDiffOn_realWirtingerZ hΩo hw.contDiffOn_Q).differentiableOn
        one_ne_zero).differentiableAt (hΩo.mem_nhds hz))
    dsimp only [E]; rw [hsum, realWirtingerZZBar_const_mul, hw.zzbar_eq hz]
    have hre : 2 * (((g z)⁻¹).re : ℂ) = (g z)⁻¹ + (conj (g z))⁻¹ := by
      rw [← map_inv₀]; simpa [two_mul] using (Complex.add_conj (g z)⁻¹).symm
    have hns : (Complex.normSq (g z) : ℂ) = g z * conj (g z) := (Complex.mul_conj (g z)).symm
    rw [ofReal_ofNat, hns]
    calc (g z)⁻¹ * (g z * conj (g z) * realWirtingerZZBar Q z) + g z * realWirtingerZZBar Q z
        = ((g z)⁻¹ + (conj (g z))⁻¹) * (g z * conj (g z) * realWirtingerZZBar Q z) := by
            field_simp [hgz0, hcg0]
      _ = (((g z)⁻¹).re : ℂ) * (2 * (g z * conj (g z) * realWirtingerZZBar Q z)) := by
            linear_combination -(g z * conj (g z) * realWirtingerZZBar Q z) * hre
  have hreal : ∀ z ∈ Ω, (wirtingerBarZ E z).im = 0 := fun z hz ↦ by
    have hPz2 : ContDiffAt ℝ 2 (fun w ↦ 2 * P w) z :=
      contDiffAt_const.mul (hw.contDiffOn_P.contDiffAt (hΩo.mem_nhds hz))
    rw [hbar z hz, mul_im, ofReal_re, ofReal_im, realWirtingerZZBar_im_eq_zero hPz2]; ring
  obtain ⟨M, hM, hME⟩ := exists_contDiffOn_realWirtingerZ_eq hΩo hΩs hE hreal
  have hid : ∀ z ∈ Ω,
      realWirtingerZ M z - (((g z)⁻¹).re : ℂ) * realWirtingerZ (fun w ↦ 2 * P w) z =
        -(conj (g z))⁻¹ *
          (realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z) := fun z hz ↦ by
    have hgz0 : g z ≠ 0 := hw.g_ne_zero hz
    have hcg0 : conj (g z) ≠ 0 := by rwa [ne_eq, map_eq_zero]
    have hre : 2 * (((g z)⁻¹).re : ℂ) = (g z)⁻¹ + (conj (g z))⁻¹ := by
      rw [← map_inv₀]; simpa [two_mul] using (Complex.add_conj (g z)⁻¹).symm
    have hns : (Complex.normSq (g z) : ℂ) = g z * conj (g z) := (Complex.mul_conj (g z)).symm
    rw [(hME z hz).1, realWirtingerZ_const_mul, ofReal_ofNat]; dsimp only [E]
    calc (g z)⁻¹ * realWirtingerZ P z + g z * realWirtingerZ Q z -
          (((g z)⁻¹).re : ℂ) * (2 * realWirtingerZ P z)
        = (g z)⁻¹ * realWirtingerZ P z + g z * realWirtingerZ Q z -
            ((g z)⁻¹ + (conj (g z))⁻¹) * realWirtingerZ P z := by
            linear_combination -realWirtingerZ P z * hre
      _ = -(conj (g z))⁻¹ *
            (realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z) := by
            rw [hns]; field_simp [hgz0, hcg0]; ring
  refine ⟨M, hM, fun z hz ↦ (hME z hz).1,
    ⟨hg_inv_holo, fun _ hz ↦ inv_ne_zero (hw.g_ne_zero hz), hM,
      contDiffOn_const.mul hw.contDiffOn_P,
      fun z hz ↦ (hME z hz).2.trans (hbar z hz), fun z hz ↦ ?_⟩, hid⟩
  have hcg0 : conj (g z) ≠ 0 := by have := hw.g_ne_zero hz; rwa [ne_eq, map_eq_zero]
  rw [hid z hz]
  exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hcg0)) (hw.nondegenerate hz)

/-- **Equivalence transformation from Weierstrass data of the second kind to the first kind.**
Given Weierstrass data `(h, M, N)` of the second kind on a simply connected open domain `Ω ⊆ ℂ`,
there exists a `C^2` real potential `Q : ℂ → ℝ` on `Ω` satisfying
`Q_z = h M_z - (h^2 / 2) N_z` such that `(h⁻¹, N / 2, Q)` is Weierstrass data of the first kind on
`Ω` with `(conj h⁻¹)⁻¹ ((N / 2)_z - |h⁻¹|^2 Q_z) = -(M_z - (\mathrm{Re}\, h) N_z)`. -/
theorem exists_firstKind_of_secondKind {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {h : ℂ → ℂ} {M N : ℂ → ℝ}
    (hw : IsWeierstrassSecondKind Ω h M N) :
    ∃ Q : ℂ → ℝ, ContDiffOn ℝ 2 Q Ω ∧
      (∀ z ∈ Ω,
        realWirtingerZ Q z = h z * realWirtingerZ M z - h z ^ 2 / 2 * realWirtingerZ N z) ∧
      IsWeierstrassFirstKind Ω (fun z ↦ (h z)⁻¹) (fun z ↦ N z / 2) Q ∧
      (∀ z ∈ Ω,
        (conj ((h z)⁻¹))⁻¹ *
          (realWirtingerZ (fun w ↦ N w / 2) z -
            (Complex.normSq ((h z)⁻¹) : ℂ) * realWirtingerZ Q z) =
          -(realWirtingerZ M z - ((h z).re : ℂ) * realWirtingerZ N z)) := by
  have hh_inv_holo : DifferentiableOn ℂ (fun z ↦ (h z)⁻¹) Ω :=
    hw.differentiableOn_h.inv fun _ hz ↦ hw.h_ne_zero hz
  have hh_R : ContDiffOn ℝ 1 h Ω :=
    (hw.differentiableOn_h.contDiffOn (n := 1) hΩo).restrict_scalars ℝ
  let E : ℂ → ℂ := fun z ↦ h z * realWirtingerZ M z - h z ^ 2 / 2 * realWirtingerZ N z
  have hE : ContDiffOn ℝ 1 E Ω :=
    (hh_R.mul (contDiffOn_realWirtingerZ hΩo hw.contDiffOn_M)).sub
      (((hh_R.pow 2).div_const 2).mul (contDiffOn_realWirtingerZ hΩo hw.contDiffOn_N))
  have hbar : ∀ z ∈ Ω, wirtingerBarZ E z =
      (Complex.normSq (h z) : ℂ) / 2 * realWirtingerZZBar N z := fun z hz ↦ by
    have hhz_holo : DifferentiableAt ℂ h z :=
      hw.differentiableOn_h.differentiableAt (hΩo.mem_nhds hz)
    have hsub := wirtingerBarZ_sub_holo_mul_realWirtingerZ hhz_holo
      ((hhz_holo.fun_pow 2).div_const 2)
      (((contDiffOn_realWirtingerZ hΩo hw.contDiffOn_M).differentiableOn
        one_ne_zero).differentiableAt (hΩo.mem_nhds hz))
      (((contDiffOn_realWirtingerZ hΩo hw.contDiffOn_N).differentiableOn
        one_ne_zero).differentiableAt (hΩo.mem_nhds hz))
    dsimp only [E]; rw [hsub, hw.zzbar_eq hz]
    have hre : 2 * ((h z).re : ℂ) = h z + conj (h z) := by
      simpa [two_mul] using (Complex.add_conj (h z)).symm
    rw [(Complex.mul_conj (h z)).symm]
    linear_combination (h z / 2 * realWirtingerZZBar N z) * hre
  have hreal : ∀ z ∈ Ω, (wirtingerBarZ E z).im = 0 := fun z hz ↦ by
    have hNz2 : ContDiffAt ℝ 2 N z := hw.contDiffOn_N.contDiffAt (hΩo.mem_nhds hz)
    have hns_im : ((Complex.normSq (h z) : ℂ) / 2).im = 0 := by simp
    rw [hbar z hz, mul_im, hns_im, realWirtingerZZBar_im_eq_zero hNz2]; ring
  obtain ⟨Q, hQ, hQE⟩ := exists_contDiffOn_realWirtingerZ_eq hΩo hΩs hE hreal
  have hid : ∀ z ∈ Ω,
      (conj ((h z)⁻¹))⁻¹ *
        (realWirtingerZ (fun w ↦ N w / 2) z -
          (Complex.normSq ((h z)⁻¹) : ℂ) * realWirtingerZ Q z) =
        -(realWirtingerZ M z - ((h z).re : ℂ) * realWirtingerZ N z) := fun z hz ↦ by
    have hhz0 : h z ≠ 0 := hw.h_ne_zero hz
    have hch0 : conj (h z) ≠ 0 := by rwa [ne_eq, map_eq_zero]
    have hre : 2 * ((h z).re : ℂ) = h z + conj (h z) := by
      simpa [two_mul] using (Complex.add_conj (h z)).symm
    have hns : (Complex.normSq ((h z)⁻¹) : ℂ) = (h z * conj (h z))⁻¹ := by
      rw [map_inv₀, ofReal_inv, Complex.mul_conj]
    rw [map_inv₀, inv_inv, realWirtingerZ_div_const, ofReal_ofNat, (hQE z hz).1, hns]
    dsimp only [E]
    calc conj (h z) * (realWirtingerZ N z / 2 -
          (h z * conj (h z))⁻¹ * (h z * realWirtingerZ M z - h z ^ 2 / 2 * realWirtingerZ N z))
        = -realWirtingerZ M z + ((h z + conj (h z)) / 2) * realWirtingerZ N z := by
            field_simp [hhz0, hch0]; ring
      _ = -(realWirtingerZ M z - ((h z).re : ℂ) * realWirtingerZ N z) := by
            linear_combination -(realWirtingerZ N z / 2) * hre
  refine ⟨Q, hQ, fun z hz ↦ (hQE z hz).1,
    ⟨hh_inv_holo, fun _ hz ↦ inv_ne_zero (hw.h_ne_zero hz), hw.contDiffOn_N.div_const 2, hQ,
      fun z hz ↦ ?_, fun z hz ↦ ?_⟩, hid⟩
  · have hns0 : (Complex.normSq (h z) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (hw.h_ne_zero hz)).ne'
    rw [realWirtingerZZBar_div_const, ofReal_ofNat, (hQE z hz).2, hbar z hz, map_inv₀, ofReal_inv]
    field_simp [hns0]
  · intro hzero
    have hmul := hid z hz; rw [hzero, mul_zero] at hmul
    exact hw.nondegenerate hz (neg_eq_zero.mp hmul.symm)

/-- **Round-trip recovery (first kind to second kind to first kind).**
Applying `M_z = g⁻¹ P_z + g Q_z` followed by `Q'_z = g⁻¹ M_z - ((g⁻¹)^2 / 2) (2 P)_z` on a
preconnected open domain `Ω ⊆ ℂ` recovers `g` and `P` identically and recovers `Q` up to a real
additive constant. -/
theorem secondToFirst_of_firstToSecond_eq_add_const {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {g : ℂ → ℂ} {P Q M Q' : ℂ → ℝ}
    (hw : IsWeierstrassFirstKind Ω g P Q) (hQ' : DifferentiableOn ℝ Q' Ω)
    (hM : ∀ z ∈ Ω, realWirtingerZ M z = (g z)⁻¹ * realWirtingerZ P z + g z * realWirtingerZ Q z)
    (hQ'z : ∀ z ∈ Ω,
      realWirtingerZ Q' z =
        (g z)⁻¹ * realWirtingerZ M z - ((g z)⁻¹) ^ 2 / 2 * realWirtingerZ (fun w ↦ 2 * P w) z) :
    (fun z ↦ ((g z)⁻¹)⁻¹) = g ∧ (fun z ↦ (2 * P z) / 2) = P ∧
      ∃ c : ℝ, ∀ z ∈ Ω, Q' z = Q z + c := by
  refine ⟨funext fun z ↦ inv_inv (g z), funext fun z ↦ by ring, ?_⟩
  refine eq_add_const_of_realWirtingerZ_eq hΩo hΩc hQ'
    (hw.contDiffOn_Q.differentiableOn (by norm_num)) fun z hz ↦ ?_
  have hgz0 : g z ≠ 0 := hw.g_ne_zero hz
  rw [hQ'z z hz, hM z hz, realWirtingerZ_const_mul, ofReal_ofNat]; field_simp [hgz0]; ring

/-- **Round-trip recovery (second kind to first kind to second kind).**
Applying `Q_z = h M_z - (h^2 / 2) N_z` followed by `M'_z = ((h⁻¹)⁻¹) (N / 2)_z + h⁻¹ Q_z` on a
preconnected open domain `Ω ⊆ ℂ` recovers `h` and `N` identically and recovers `M` up to a real
additive constant. -/
theorem firstToSecond_of_secondToFirst_eq_add_const {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {h : ℂ → ℂ} {M N Q M' : ℂ → ℝ}
    (hw : IsWeierstrassSecondKind Ω h M N) (hM' : DifferentiableOn ℝ M' Ω)
    (hQ : ∀ z ∈ Ω,
      realWirtingerZ Q z = h z * realWirtingerZ M z - h z ^ 2 / 2 * realWirtingerZ N z)
    (hM'z : ∀ z ∈ Ω,
      realWirtingerZ M' z =
        ((h z)⁻¹)⁻¹ * realWirtingerZ (fun w ↦ N w / 2) z + (h z)⁻¹ * realWirtingerZ Q z) :
    (fun z ↦ ((h z)⁻¹)⁻¹) = h ∧ (fun z ↦ 2 * (N z / 2)) = N ∧
      ∃ c : ℝ, ∀ z ∈ Ω, M' z = M z + c := by
  refine ⟨funext fun z ↦ inv_inv (h z), funext fun z ↦ by ring, ?_⟩
  refine eq_add_const_of_realWirtingerZ_eq hΩo hΩc hM'
    (hw.contDiffOn_M.differentiableOn (by norm_num)) fun z hz ↦ ?_
  have hhz0 : h z ≠ 0 := hw.h_ne_zero hz
  rw [hM'z z hz, hQ z hz, inv_inv, realWirtingerZ_div_const, ofReal_ofNat]
  field_simp [hhz0]; ring

end EquivalenceTransformations

/-! ### 3. Parabolic, Elliptic, and Hyperbolic Deformations -/

section Deformations

/-- Imaginary-translation invariance of Weierstrass data of the second kind: adding `i lam`
(`lam : ℝ`) to `h` preserves `\mathrm{Re}(h + i lam) = \mathrm{Re}\, h`, so `(h + i lam, M, N)`
remains Weierstrass data of the second kind whenever `h(z) + i lam ≠ 0` on `Ω`. -/
theorem isWeierstrassSecondKind_add_I_mul {Ω : Set ℂ} {h : ℂ → ℂ} {M N : ℂ → ℝ}
    (hw : IsWeierstrassSecondKind Ω h M N) (lam : ℝ)
    (hlam : ∀ z ∈ Ω, h z + I * (lam : ℂ) ≠ 0) :
    IsWeierstrassSecondKind Ω (fun z ↦ h z + I * (lam : ℂ)) M N := by
  have hre : ∀ z : ℂ, (h z + I * (lam : ℂ)).re = (h z).re := fun z ↦ by simp
  refine ⟨hw.differentiableOn_h.add (differentiableOn_const _), hlam, hw.contDiffOn_M,
    hw.contDiffOn_N, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hre]; exact hw.zzbar_eq hz
  · rw [hre]; exact hw.nondegenerate hz

/-- Unit-phase rotation invariance of Weierstrass data of the first kind: multiplying `g` by
`e^{i τ}` (`τ : ℝ`) preserves `|e^{i τ} g|^2 = |g|^2`, so `(e^{i τ} g, P, Q)` remains Weierstrass
data of the first kind on `Ω`. -/
theorem isWeierstrassFirstKind_exp_I_mul {Ω : Set ℂ} {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (hw : IsWeierstrassFirstKind Ω g P Q) (τ : ℝ) :
    IsWeierstrassFirstKind Ω (fun z ↦ Complex.exp (I * (τ : ℂ)) * g z) P Q := by
  have hns : ∀ z : ℂ, Complex.normSq (Complex.exp (I * (τ : ℂ)) * g z) =
      Complex.normSq (g z) := fun z ↦ by
    have h1 : ‖Complex.exp (I * (τ : ℂ))‖ = 1 := by simp [mul_comm I]
    rw [map_mul, Complex.normSq_eq_norm_sq (Complex.exp _), h1, one_pow, one_mul]
  refine ⟨hw.differentiableOn_g.const_mul _,
    fun z hz ↦ mul_ne_zero (Complex.exp_ne_zero _) (hw.g_ne_zero hz),
    hw.contDiffOn_P, hw.contDiffOn_Q, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hns]; exact hw.zzbar_eq hz
  · rw [hns]; exact hw.nondegenerate hz

/-- Equivalence between `1 + i lam w ≠ 0` and `w ≠ -1 / (i lam)` when `lam ≠ 0`. -/
theorem one_add_I_mul_ne_zero_iff {lam : ℝ} (hlam : lam ≠ 0) (w : ℂ) :
    1 + I * (lam : ℂ) * w ≠ 0 ↔ w ≠ -1 / (I * (lam : ℂ)) := by
  have hlam0 : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam
  have hIl : I * (lam : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hlam0
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [eq_div_iff hIl, mul_comm]; linear_combination h
  · rw [h]; field_simp [I_ne_zero, hlam0]; ring

/-- Under `IsWeierstrassFirstKind Ω g P Q` (in particular `g z ≠ 0` on `Ω`), the nonvanishing
condition `1 + i lam g(z) ≠ 0` on `Ω` is equivalent to the literal reciprocal condition
`g(z) ≠ -1 / (i lam)` for every `lam : ℝ`, including `lam = 0` via totalized division by zero. -/
lemma IsWeierstrassFirstKind.one_add_I_mul_ne_zero_iff {Ω : Set ℂ} {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (hw : IsWeierstrassFirstKind Ω g P Q) (lam : ℝ) :
    (∀ z ∈ Ω, 1 + I * (lam : ℂ) * g z ≠ 0) ↔ (∀ z ∈ Ω, g z ≠ -1 / (I * (lam : ℂ))) := by
  by_cases hlam : lam = 0
  · subst hlam
    simp only [ofReal_zero, mul_zero, zero_mul, add_zero, ne_eq, one_ne_zero, not_false_eq_true,
      implies_true, div_zero, true_iff]
    exact fun z hz ↦ hw.g_ne_zero hz
  · exact forall₂_congr fun z _ ↦ Papers.arxiv_2202_09800.one_add_I_mul_ne_zero_iff hlam (g z)

/-- Parabolically deformed holomorphic Gauss map `g_lam(z) = g(z) / (1 + i lam g(z))`. -/
noncomputable def parabolicG (lam : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  g z / (1 + I * (lam : ℂ) * g z)

lemma parabolicG_def (lam : ℝ) (g : ℂ → ℂ) :
    parabolicG lam g = fun z ↦ g z / (1 + I * (lam : ℂ) * g z) := by rfl
@[simp, grind =] lemma parabolicG_apply (lam : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    parabolicG lam g z = g z / (1 + I * (lam : ℂ) * g z) := by rfl
@[simp] lemma parabolicG_zero (g : ℂ → ℂ) : parabolicG 0 g = g := by ext z; simp

/-- Reciprocal identity `(g_lam(z))⁻¹ = g(z)⁻¹ + i lam` for `g(z) ≠ 0`. -/
theorem inv_parabolicG (lam : ℝ) {g : ℂ → ℂ} {z : ℂ} (hg : g z ≠ 0) :
    (parabolicG lam g z)⁻¹ = (g z)⁻¹ + I * (lam : ℂ) := by
  rw [parabolicG_apply, inv_div]; field_simp [hg]

/-- **Parabolic deformation of Weierstrass data of the first kind.**
Given Weierstrass data `(g, P, Q)` of the first kind on a simply connected open domain `Ω ⊆ ℂ`
and `lam : ℝ` with `1 + i lam g(z) ≠ 0` on `Ω`, there exists a `C^2` real potential
`Q_lam : ℂ → ℝ` on `Ω` satisfying `(Q_lam)_z = (g⁻¹ + i lam) (g Q_z - i lam P_z)` such that
`(parabolicG lam g, P, Q_lam)` is Weierstrass data of the first kind on `Ω` with
`P_z - |g_lam|^2 (Q_lam)_z = (conj g_lam / conj g) (P_z - |g|^2 Q_z)`. -/
theorem exists_parabolicDeformation_firstKind {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (hw : IsWeierstrassFirstKind Ω g P Q) (lam : ℝ)
    (hlam : ∀ z ∈ Ω, 1 + I * (lam : ℂ) * g z ≠ 0) :
    ∃ Q_lam : ℂ → ℝ, ContDiffOn ℝ 2 Q_lam Ω ∧
      (∀ z ∈ Ω,
        realWirtingerZ Q_lam z =
          ((g z)⁻¹ + I * (lam : ℂ)) *
            (g z * realWirtingerZ Q z - I * (lam : ℂ) * realWirtingerZ P z)) ∧
      IsWeierstrassFirstKind Ω (parabolicG lam g) P Q_lam ∧
      (∀ z ∈ Ω,
        realWirtingerZ P z - (Complex.normSq (parabolicG lam g z) : ℂ) * realWirtingerZ Q_lam z =
          conj (parabolicG lam g z) / conj (g z) *
            (realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z)) := by
  have hg_lam_holo : DifferentiableOn ℂ (parabolicG lam g) Ω :=
    hw.differentiableOn_g.div
      ((differentiableOn_const 1).add (hw.differentiableOn_g.const_mul (I * (lam : ℂ)))) hlam
  have hg_lam_ne : ∀ z ∈ Ω, parabolicG lam g z ≠ 0 :=
    fun z hz ↦ div_ne_zero (hw.g_ne_zero hz) (hlam z hz)
  have hg_R : ContDiffOn ℝ 1 g Ω :=
    (hw.differentiableOn_g.contDiffOn (n := 1) hΩo).restrict_scalars ℝ
  have hginv_holo : DifferentiableOn ℂ (fun z ↦ (g z)⁻¹ + I * (lam : ℂ)) Ω :=
    (hw.differentiableOn_g.inv fun _ hz ↦ hw.g_ne_zero hz).add
      (differentiableOn_const (I * (lam : ℂ)))
  have hginv_R : ContDiffOn ℝ 1 (fun z ↦ (g z)⁻¹ + I * (lam : ℂ)) Ω :=
    (hginv_holo.contDiffOn (n := 1) hΩo).restrict_scalars ℝ
  let E : ℂ → ℂ := fun z ↦
    ((g z)⁻¹ + I * (lam : ℂ)) * (g z * realWirtingerZ Q z - I * (lam : ℂ) * realWirtingerZ P z)
  have hE : ContDiffOn ℝ 1 E Ω :=
    hginv_R.mul ((hg_R.mul (contDiffOn_realWirtingerZ hΩo hw.contDiffOn_Q)).sub
      (contDiffOn_const.mul (contDiffOn_realWirtingerZ hΩo hw.contDiffOn_P)))
  have hbar : ∀ z ∈ Ω, wirtingerBarZ E z =
      (Complex.normSq (parabolicG lam g z) : ℂ)⁻¹ * realWirtingerZZBar P z := fun z hz ↦ by
    have hgz0 : g z ≠ 0 := hw.g_ne_zero hz
    have hcg0 : conj (g z) ≠ 0 := by rwa [ne_eq, map_eq_zero]
    have h1_holo : DifferentiableAt ℂ (fun w ↦ (g w)⁻¹ + I * (lam : ℂ)) z :=
      hginv_holo.differentiableAt (hΩo.mem_nhds hz)
    have hgz_holo : DifferentiableAt ℂ g z :=
      hw.differentiableOn_g.differentiableAt (hΩo.mem_nhds hz)
    have hPz : DifferentiableAt ℝ (realWirtingerZ P) z :=
      ((contDiffOn_realWirtingerZ hΩo hw.contDiffOn_P).differentiableOn
        one_ne_zero).differentiableAt (hΩo.mem_nhds hz)
    have hQz : DifferentiableAt ℝ (realWirtingerZ Q) z :=
      ((contDiffOn_realWirtingerZ hΩo hw.contDiffOn_Q).differentiableOn
        one_ne_zero).differentiableAt (hΩo.mem_nhds hz)
    have hd2 : DifferentiableAt ℝ (fun w ↦ g w * realWirtingerZ Q w -
        I * (lam : ℂ) * realWirtingerZ P w) z :=
      ((hgz_holo.restrictScalars ℝ).fun_mul hQz).fun_sub (hPz.const_mul (I * (lam : ℂ)))
    have hm1 := wirtingerBarZ_mul (h1_holo.restrictScalars ℝ) hd2
    have hm2 := wirtingerBarZ_sub_holo_mul_realWirtingerZ hgz_holo
      (differentiableAt_const (I * (lam : ℂ))) hQz hPz
    rw [wirtingerBarZ_eq_zero_of_differentiableAt h1_holo, zero_mul, zero_add, hm2] at hm1
    dsimp only [E]; rw [hm1]
    have hinv_gl : (parabolicG lam g z)⁻¹ = (g z)⁻¹ + I * (lam : ℂ) := inv_parabolicG lam hgz0
    have hcinv_gl : (conj (parabolicG lam g z))⁻¹ = (conj (g z))⁻¹ - I * (lam : ℂ) := by
      simpa [sub_eq_add_neg] using congrArg (starRingEnd ℂ) hinv_gl
    have hPeq : g z * realWirtingerZZBar Q z = (conj (g z))⁻¹ * realWirtingerZZBar P z := by
      have hzz := hw.zzbar_eq hz
      rw [← Complex.mul_conj] at hzz; rw [hzz]; field_simp [hgz0, hcg0]
    rw [hPeq, ← hinv_gl, ← Complex.mul_conj]
    calc (parabolicG lam g z)⁻¹ *
          ((conj (g z))⁻¹ * realWirtingerZZBar P z - I * (lam : ℂ) * realWirtingerZZBar P z)
        = (parabolicG lam g z)⁻¹ *
            (((conj (g z))⁻¹ - I * (lam : ℂ)) * realWirtingerZZBar P z) := by ring
      _ = (parabolicG lam g z)⁻¹ * ((conj (parabolicG lam g z))⁻¹ * realWirtingerZZBar P z) := by
            rw [hcinv_gl]
      _ = (parabolicG lam g z * conj (parabolicG lam g z))⁻¹ * realWirtingerZZBar P z := by
            rw [mul_inv, ← mul_assoc]
  have hreal : ∀ z ∈ Ω, (wirtingerBarZ E z).im = 0 := fun z hz ↦ by
    have hPz2 : ContDiffAt ℝ 2 P z := hw.contDiffOn_P.contDiffAt (hΩo.mem_nhds hz)
    rw [hbar z hz, ← ofReal_inv, mul_im, ofReal_re, ofReal_im, realWirtingerZZBar_im_eq_zero hPz2]
    ring
  obtain ⟨Q_lam, hQ_lam, hQE⟩ := exists_contDiffOn_realWirtingerZ_eq hΩo hΩs hE hreal
  have hid : ∀ z ∈ Ω,
      realWirtingerZ P z - (Complex.normSq (parabolicG lam g z) : ℂ) * realWirtingerZ Q_lam z =
        conj (parabolicG lam g z) / conj (g z) *
          (realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z) := fun z hz ↦ by
    have hgz0 : g z ≠ 0 := hw.g_ne_zero hz
    have hcg0 : conj (g z) ≠ 0 := by rwa [ne_eq, map_eq_zero]
    have hgl0 : parabolicG lam g z ≠ 0 := hg_lam_ne z hz
    have hcgl0 : conj (parabolicG lam g z) ≠ 0 := by rwa [ne_eq, map_eq_zero]
    have hinv_gl : (parabolicG lam g z)⁻¹ = (g z)⁻¹ + I * (lam : ℂ) := inv_parabolicG lam hgz0
    have hcinv_gl : (conj (parabolicG lam g z))⁻¹ + I * (lam : ℂ) = (conj (g z))⁻¹ := by
      have hc := congrArg (starRingEnd ℂ) hinv_gl
      simp only [map_inv₀, map_add, map_mul, conj_I, conj_ofReal] at hc
      linear_combination hc
    rw [(hQE z hz).1]; dsimp only [E]
    rw [← hinv_gl, ← Complex.mul_conj, ← Complex.mul_conj]
    calc realWirtingerZ P z -
          parabolicG lam g z * conj (parabolicG lam g z) *
            ((parabolicG lam g z)⁻¹ *
              (g z * realWirtingerZ Q z - I * (lam : ℂ) * realWirtingerZ P z))
        = conj (parabolicG lam g z) *
            (((conj (parabolicG lam g z))⁻¹ + I * (lam : ℂ)) * realWirtingerZ P z -
              g z * realWirtingerZ Q z) := by
            field_simp [hgl0, hcgl0]; ring
      _ = conj (parabolicG lam g z) *
            ((conj (g z))⁻¹ * realWirtingerZ P z - g z * realWirtingerZ Q z) := by rw [hcinv_gl]
      _ = conj (parabolicG lam g z) / conj (g z) *
            (realWirtingerZ P z - g z * conj (g z) * realWirtingerZ Q z) := by field_simp [hcg0]
  refine ⟨Q_lam, hQ_lam, fun z hz ↦ (hQE z hz).1,
    ⟨hg_lam_holo, hg_lam_ne, hw.contDiffOn_P, hQ_lam, fun z hz ↦ ?_, fun z hz ↦ ?_⟩, hid⟩
  · have hns0 : (Complex.normSq (parabolicG lam g z) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (hg_lam_ne z hz)).ne'
    rw [(hQE z hz).2, hbar z hz, mul_inv_cancel_left₀ hns0]
  · have hcg0 : conj (g z) ≠ 0 := by have := hw.g_ne_zero hz; rwa [ne_eq, map_eq_zero]
    have hcgl0 : conj (parabolicG lam g z) ≠ 0 := by
      have := hg_lam_ne z hz; rwa [ne_eq, map_eq_zero]
    rw [hid z hz]
    exact mul_ne_zero (div_ne_zero hcgl0 hcg0) (hw.nondegenerate hz)

/-- **Parabolic deformation of Weierstrass data of the first kind (reciprocal-parameter form).**
Companion to `exists_parabolicDeformation_firstKind` taking the literal parameter condition
`g(z) ≠ -1 / (i lam)` on `Ω` for any `lam : ℝ` (including `lam = 0` via `/ 0 = 0`). -/
theorem exists_parabolicDeformation_firstKind_of_ne {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (hw : IsWeierstrassFirstKind Ω g P Q) (lam : ℝ)
    (hlam : ∀ z ∈ Ω, g z ≠ -1 / (I * (lam : ℂ))) :
    ∃ Q_lam : ℂ → ℝ, ContDiffOn ℝ 2 Q_lam Ω ∧
      (∀ z ∈ Ω,
        realWirtingerZ Q_lam z =
          ((g z)⁻¹ + I * (lam : ℂ)) *
            (g z * realWirtingerZ Q z - I * (lam : ℂ) * realWirtingerZ P z)) ∧
      IsWeierstrassFirstKind Ω (parabolicG lam g) P Q_lam ∧
      (∀ z ∈ Ω,
        realWirtingerZ P z - (Complex.normSq (parabolicG lam g z) : ℂ) * realWirtingerZ Q_lam z =
          conj (parabolicG lam g z) / conj (g z) *
            (realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z)) :=
  exists_parabolicDeformation_firstKind hΩo hΩs hw lam
    ((hw.one_add_I_mul_ne_zero_iff lam).mpr hlam)

/-- Elliptically deformed holomorphic function `h_τ(z) = e^{-i τ} h(z)`. -/
noncomputable def ellipticH (τ : ℝ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-I * (τ : ℂ)) * h z

lemma ellipticH_def (τ : ℝ) (h : ℂ → ℂ) :
    ellipticH τ h = fun z ↦ Complex.exp (-I * (τ : ℂ)) * h z := by rfl
@[simp, grind =] lemma ellipticH_apply (τ : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    ellipticH τ h z = Complex.exp (-I * (τ : ℂ)) * h z := by rfl
@[simp] lemma ellipticH_zero (h : ℂ → ℂ) : ellipticH 0 h = h := by ext z; simp

/-- **Elliptic deformation of Weierstrass data of the second kind.**
Given Weierstrass data `(h, M, N)` of the second kind on a simply connected open domain `Ω ⊆ ℂ`
and `τ : ℝ`, there exists a `C^2` real potential `M_τ : ℂ → ℝ` on `Ω` satisfying
`(M_τ)_z = e^{i τ} M_z - ((e^{i τ} - e^{-i τ}) / 2) h N_z` such that `(ellipticH τ h, M_τ, N)` is
Weierstrass data of the second kind on `Ω` with
`(M_τ)_z - (\mathrm{Re}\, h_τ) N_z = e^{i τ} (M_z - (\mathrm{Re}\, h) N_z)`. -/
theorem exists_ellipticDeformation_secondKind {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {h : ℂ → ℂ} {M N : ℂ → ℝ}
    (hw : IsWeierstrassSecondKind Ω h M N) (τ : ℝ) :
    ∃ M_τ : ℂ → ℝ, ContDiffOn ℝ 2 M_τ Ω ∧
      (∀ z ∈ Ω,
        realWirtingerZ M_τ z =
          Complex.exp (I * (τ : ℂ)) * realWirtingerZ M z -
            (Complex.exp (I * (τ : ℂ)) - Complex.exp (-I * (τ : ℂ))) / 2 *
              h z * realWirtingerZ N z) ∧
      IsWeierstrassSecondKind Ω (ellipticH τ h) M_τ N ∧
      (∀ z ∈ Ω,
        realWirtingerZ M_τ z - ((ellipticH τ h z).re : ℂ) * realWirtingerZ N z =
          Complex.exp (I * (τ : ℂ)) *
            (realWirtingerZ M z - ((h z).re : ℂ) * realWirtingerZ N z)) := by
  have hh_τ_holo : DifferentiableOn ℂ (ellipticH τ h) Ω :=
    hw.differentiableOn_h.const_mul (Complex.exp (-I * (τ : ℂ)))
  have hh_τ_ne : ∀ z ∈ Ω, ellipticH τ h z ≠ 0 :=
    fun _ hz ↦ mul_ne_zero (Complex.exp_ne_zero _) (hw.h_ne_zero hz)
  have hh_R : ContDiffOn ℝ 1 h Ω :=
    (hw.differentiableOn_h.contDiffOn (n := 1) hΩo).restrict_scalars ℝ
  let cτ : ℂ := (Complex.exp (I * (τ : ℂ)) - Complex.exp (-I * (τ : ℂ))) / 2
  let E : ℂ → ℂ := fun z ↦
    Complex.exp (I * (τ : ℂ)) * realWirtingerZ M z - cτ * h z * realWirtingerZ N z
  have hE : ContDiffOn ℝ 1 E Ω :=
    (contDiffOn_const.mul (contDiffOn_realWirtingerZ hΩo hw.contDiffOn_M)).sub
      ((contDiffOn_const.mul hh_R).mul (contDiffOn_realWirtingerZ hΩo hw.contDiffOn_N))
  have hre_hτ : ∀ z : ℂ, 2 * ((ellipticH τ h z).re : ℂ) =
      Complex.exp (-I * (τ : ℂ)) * h z + Complex.exp (I * (τ : ℂ)) * conj (h z) := fun z ↦ by
    have hconj_exp : conj (Complex.exp (-I * (τ : ℂ))) = Complex.exp (I * (τ : ℂ)) := by
      rw [← Complex.exp_conj]; congr 1; simp
    have h1 : 2 * ((ellipticH τ h z).re : ℂ) = ellipticH τ h z + conj (ellipticH τ h z) := by
      simpa [two_mul] using (Complex.add_conj (ellipticH τ h z)).symm
    rw [h1, ellipticH_apply, map_mul, hconj_exp]
  have hbar : ∀ z ∈ Ω, wirtingerBarZ E z =
      ((ellipticH τ h z).re : ℂ) * realWirtingerZZBar N z := fun z hz ↦ by
    have hsub := wirtingerBarZ_sub_holo_mul_realWirtingerZ
      (differentiableAt_const (Complex.exp (I * (τ : ℂ))))
      ((hw.differentiableOn_h.differentiableAt (hΩo.mem_nhds hz)).const_mul cτ)
      (((contDiffOn_realWirtingerZ hΩo hw.contDiffOn_M).differentiableOn
        one_ne_zero).differentiableAt (hΩo.mem_nhds hz))
      (((contDiffOn_realWirtingerZ hΩo hw.contDiffOn_N).differentiableOn
        one_ne_zero).differentiableAt (hΩo.mem_nhds hz))
    dsimp only [E, cτ]; rw [hsub, hw.zzbar_eq hz]
    have hre_h : 2 * ((h z).re : ℂ) = h z + conj (h z) := by
      simpa [two_mul] using (Complex.add_conj (h z)).symm
    linear_combination
      (Complex.exp (I * (τ : ℂ)) / 2 * realWirtingerZZBar N z) * hre_h -
      (realWirtingerZZBar N z / 2) * hre_hτ z
  have hreal : ∀ z ∈ Ω, (wirtingerBarZ E z).im = 0 := fun z hz ↦ by
    have hNz2 : ContDiffAt ℝ 2 N z := hw.contDiffOn_N.contDiffAt (hΩo.mem_nhds hz)
    rw [hbar z hz, mul_im, ofReal_re, ofReal_im, realWirtingerZZBar_im_eq_zero hNz2]; ring
  obtain ⟨M_τ, hM_τ, hME⟩ := exists_contDiffOn_realWirtingerZ_eq hΩo hΩs hE hreal
  have hid : ∀ z ∈ Ω,
      realWirtingerZ M_τ z - ((ellipticH τ h z).re : ℂ) * realWirtingerZ N z =
        Complex.exp (I * (τ : ℂ)) *
          (realWirtingerZ M z - ((h z).re : ℂ) * realWirtingerZ N z) := fun z hz ↦ by
    have hre_h : 2 * ((h z).re : ℂ) = h z + conj (h z) := by
      simpa [two_mul] using (Complex.add_conj (h z)).symm
    rw [(hME z hz).1]; dsimp only [E, cτ]
    linear_combination
      -(realWirtingerZ N z / 2) * hre_hτ z +
      (Complex.exp (I * (τ : ℂ)) / 2 * realWirtingerZ N z) * hre_h
  refine ⟨M_τ, hM_τ, fun z hz ↦ (hME z hz).1,
    ⟨hh_τ_holo, hh_τ_ne, hM_τ, hw.contDiffOn_N, fun z hz ↦ (hME z hz).2.trans (hbar z hz),
      fun z hz ↦ ?_⟩, hid⟩
  rw [hid z hz]
  exact mul_ne_zero (Complex.exp_ne_zero _) (hw.nondegenerate hz)

/-- Hyperbolically deformed holomorphic Gauss map `g_η(z) = e^η g(z)`. -/
noncomputable def hyperbolicG (η : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ := (Real.exp η : ℂ) * g z
/-- Hyperbolically deformed first real potential `P_η(z) = e^η P(z)`. -/
noncomputable def hyperbolicP (η : ℝ) (P : ℂ → ℝ) (z : ℂ) : ℝ := Real.exp η * P z
/-- Hyperbolically deformed second real potential `Q_η(z) = e^{-η} Q(z)`. -/
noncomputable def hyperbolicQ (η : ℝ) (Q : ℂ → ℝ) (z : ℂ) : ℝ := Real.exp (-η) * Q z

lemma hyperbolicG_def (η : ℝ) (g : ℂ → ℂ) :
    hyperbolicG η g = fun z ↦ (Real.exp η : ℂ) * g z := by rfl
lemma hyperbolicP_def (η : ℝ) (P : ℂ → ℝ) :
    hyperbolicP η P = fun z ↦ Real.exp η * P z := by rfl
lemma hyperbolicQ_def (η : ℝ) (Q : ℂ → ℝ) :
    hyperbolicQ η Q = fun z ↦ Real.exp (-η) * Q z := by rfl

@[simp, grind =] lemma hyperbolicG_apply (η : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    hyperbolicG η g z = (Real.exp η : ℂ) * g z := by rfl
@[simp, grind =] lemma hyperbolicP_apply (η : ℝ) (P : ℂ → ℝ) (z : ℂ) :
    hyperbolicP η P z = Real.exp η * P z := by rfl
@[simp, grind =] lemma hyperbolicQ_apply (η : ℝ) (Q : ℂ → ℝ) (z : ℂ) :
    hyperbolicQ η Q z = Real.exp (-η) * Q z := by rfl

@[simp] lemma hyperbolicG_zero (g : ℂ → ℂ) : hyperbolicG 0 g = g := by ext z; simp
@[simp] lemma hyperbolicP_zero (P : ℂ → ℝ) : hyperbolicP 0 P = P := by ext z; simp
@[simp] lemma hyperbolicQ_zero (Q : ℂ → ℝ) : hyperbolicQ 0 Q = Q := by ext z; simp

/-- Scaling identity `(P_η)_z - |g_η|^2 (Q_η)_z = e^η (P_z - |g|^2 Q_z)` for the hyperbolic
deformation of Weierstrass data of the first kind. -/
theorem hyperbolicDeformation_nondegenerate_eq (η : ℝ) (g : ℂ → ℂ) (P Q : ℂ → ℝ) (z : ℂ) :
    realWirtingerZ (hyperbolicP η P) z -
      (Complex.normSq (hyperbolicG η g z) : ℂ) * realWirtingerZ (hyperbolicQ η Q) z =
      (Real.exp η : ℂ) *
        (realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z) := by
  have hexp : Real.exp η * Real.exp η * Real.exp (-η) = Real.exp η := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  simp only [hyperbolicP_def, hyperbolicQ_def, hyperbolicG_apply, realWirtingerZ_const_mul,
    map_mul, Complex.normSq_ofReal]
  calc (Real.exp η : ℂ) * realWirtingerZ P z -
        (((Real.exp η * Real.exp η) * Complex.normSq (g z) : ℝ) : ℂ) *
          ((Real.exp (-η) : ℂ) * realWirtingerZ Q z)
      = (Real.exp η : ℂ) * realWirtingerZ P z -
          ((Real.exp η * Real.exp η * Real.exp (-η) : ℝ) : ℂ) *
            ((Complex.normSq (g z) : ℂ) * realWirtingerZ Q z) := by push_cast; ring
    _ = (Real.exp η : ℂ) *
          (realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z) := by
          rw [hexp]; ring

/-- **Hyperbolic deformation of Weierstrass data of the first kind.**
For any Weierstrass data `(g, P, Q)` of the first kind on `Ω ⊆ ℂ` and any real parameter `η : ℝ`,
the rescaled triple `(e^η g, e^η P, e^{-η} Q)` is Weierstrass data of the first kind on `Ω`. -/
theorem isWeierstrassFirstKind_hyperbolicDeformation {Ω : Set ℂ} {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (hw : IsWeierstrassFirstKind Ω g P Q) (η : ℝ) :
    IsWeierstrassFirstKind Ω (hyperbolicG η g) (hyperbolicP η P) (hyperbolicQ η Q) := by
  have hexp : Real.exp η * Real.exp η * Real.exp (-η) = Real.exp η := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  refine ⟨hw.differentiableOn_g.const_mul _,
    fun z hz ↦ mul_ne_zero (ofReal_ne_zero.mpr (Real.exp_ne_zero η)) (hw.g_ne_zero hz),
    contDiffOn_const.mul hw.contDiffOn_P, contDiffOn_const.mul hw.contDiffOn_Q,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [hyperbolicP_def, hyperbolicQ_def, hyperbolicG_apply, realWirtingerZZBar_const_mul,
      map_mul, Complex.normSq_ofReal, hw.zzbar_eq hz]
    calc (Real.exp η : ℂ) * ((Complex.normSq (g z) : ℂ) * realWirtingerZZBar Q z)
        = ((Real.exp η * Real.exp η * Real.exp (-η) : ℝ) : ℂ) *
            ((Complex.normSq (g z) : ℂ) * realWirtingerZZBar Q z) := by rw [hexp]
      _ = (((Real.exp η * Real.exp η) * Complex.normSq (g z) : ℝ) : ℂ) *
            ((Real.exp (-η) : ℂ) * realWirtingerZZBar Q z) := by push_cast; ring
  · rw [hyperbolicDeformation_nondegenerate_eq]
    exact mul_ne_zero (ofReal_ne_zero.mpr (Real.exp_ne_zero η)) (hw.nondegenerate hz)

end Deformations

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

private lemma realWirtingerZ_re_sq (z : ℂ) :
    realWirtingerZ (fun w : ℂ ↦ w.re ^ 2) z = (z.re : ℂ) := by
  have hre : DifferentiableAt ℝ Complex.re z := Complex.reCLM.differentiableAt
  have hsq : (fun w : ℂ ↦ w.re ^ 2) = fun w ↦ w.re * w.re := funext fun w ↦ sq w.re
  rw [hsq, realWirtingerZ_mul hre hre, realWirtingerZ_reCLM]
  ring

private lemma realWirtingerZZBar_re_sq (z : ℂ) :
    realWirtingerZZBar (fun w : ℂ ↦ w.re ^ 2) z = 1 / 2 := by
  have hfun : realWirtingerZ (fun w : ℂ ↦ w.re ^ 2) = fun w ↦ (w.re : ℂ) :=
    funext realWirtingerZ_re_sq
  rw [← wirtingerBarZ_realWirtingerZ, hfun, wirtingerBarZ_ofReal,
    realWirtingerBarZ_eq_conj, realWirtingerZ_reCLM]
  simp only [one_div, map_inv₀, map_ofNat]

private lemma realWirtingerZZBar_re (z : ℂ) :
    realWirtingerZZBar Complex.re z = 0 := by
  have hfun : realWirtingerZ Complex.re = fun _ ↦ (1 / 2 : ℂ) := funext realWirtingerZ_reCLM
  rw [← wirtingerBarZ_realWirtingerZ, hfun, wirtingerBarZ_const]

/-- **Non-vacuity witness on `Ω = Set.univ`:** explicit non-degenerate Weierstrass triples of
both the first kind (`g(z) = 2`, `P(z) = 4 (Re z)^2 + Re z`, `Q(z) = (Re z)^2`) and the second
kind (`h(z) = 2`, `M(z) = 2 (Re z)^2 + Re z`, `N(z) = (Re z)^2`) on the simply connected open
domain `Set.univ ⊆ ℂ`, with nonvanishing `Q_{z\bar z}`, `N_{z\bar z}`, `1 + i (1) g(z)`, and
`h(z) + i (1)`. -/
theorem integrableSystems_nonvacuity :
    IsOpen (Set.univ : Set ℂ) ∧
    IsSimplyConnected (Set.univ : Set ℂ) ∧
    IsPreconnected (Set.univ : Set ℂ) ∧
    (∃ (g : ℂ → ℂ) (P Q : ℂ → ℝ),
      IsWeierstrassFirstKind Set.univ g P Q ∧
      (∀ z : ℂ, realWirtingerZZBar Q z ≠ 0) ∧
      (∀ z : ℂ, 1 + I * (1 : ℝ) * g z ≠ 0)) ∧
    (∃ (h : ℂ → ℂ) (M N : ℂ → ℝ),
      IsWeierstrassSecondKind Set.univ h M N ∧
      (∀ z : ℂ, realWirtingerZZBar N z ≠ 0) ∧
      (∀ z : ℂ, h z + I * (1 : ℝ) ≠ 0)) := by
  have hre_cd : ContDiff ℝ 2 Complex.re := Complex.reCLM.contDiff
  have hre_sq_cd : ContDiff ℝ 2 (fun z : ℂ ↦ z.re ^ 2) := hre_cd.pow 2
  have hre_diff : ∀ z : ℂ, DifferentiableAt ℝ Complex.re z := fun _ ↦ Complex.reCLM.differentiableAt
  have hre_sq_diff : ∀ z : ℂ, DifferentiableAt ℝ (fun w : ℂ ↦ w.re ^ 2) z :=
    fun z ↦ (hre_diff z).pow 2
  have hns2 : (Complex.normSq (2 : ℂ) : ℂ) = 4 := by
    simp; norm_num
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) :=
    have : ContractibleSpace (Set.univ : Set ℂ) :=
      Convex.contractibleSpace convex_univ Set.univ_nonempty
    SimplyConnectedSpace.ofContractible _
  refine ⟨isOpen_univ, hsc, isPreconnected_univ, ?_, ?_⟩
  · refine ⟨fun _ ↦ 2, fun z ↦ 4 * z.re ^ 2 + z.re, fun z ↦ z.re ^ 2,
      ⟨differentiableOn_const 2, fun _ _ ↦ by norm_num,
        ((contDiff_const.mul hre_sq_cd).add hre_cd).contDiffOn, hre_sq_cd.contDiffOn,
        fun z _ ↦ ?_, fun z _ ↦ ?_⟩,
      fun z ↦ ?_, fun z ↦ ?_⟩
    · rw [realWirtingerZZBar_add ((contDiff_const.mul hre_sq_cd).contDiffAt) hre_cd.contDiffAt,
        realWirtingerZZBar_const_mul, realWirtingerZZBar_re_sq, realWirtingerZZBar_re, hns2]
      push_cast; ring
    · rw [realWirtingerZ_add ((hre_sq_diff z).const_mul 4) (hre_diff z),
        realWirtingerZ_const_mul, realWirtingerZ_re_sq, realWirtingerZ_reCLM, hns2]
      intro h0
      have hre0 := congrArg Complex.re h0
      simp at hre0
    · rw [realWirtingerZZBar_re_sq]
      norm_num
    · intro h0
      have hre0 := congrArg Complex.re h0
      simp at hre0
  · refine ⟨fun _ ↦ 2, fun z ↦ 2 * z.re ^ 2 + z.re, fun z ↦ z.re ^ 2,
      ⟨differentiableOn_const 2, fun _ _ ↦ by norm_num,
        ((contDiff_const.mul hre_sq_cd).add hre_cd).contDiffOn, hre_sq_cd.contDiffOn,
        fun z _ ↦ ?_, fun z _ ↦ ?_⟩,
      fun z ↦ ?_, fun z ↦ ?_⟩
    · rw [realWirtingerZZBar_add ((contDiff_const.mul hre_sq_cd).contDiffAt) hre_cd.contDiffAt,
        realWirtingerZZBar_const_mul, realWirtingerZZBar_re_sq, realWirtingerZZBar_re]
      simp
    · rw [realWirtingerZ_add ((hre_sq_diff z).const_mul 2) (hre_diff z),
        realWirtingerZ_const_mul, realWirtingerZ_re_sq, realWirtingerZ_reCLM]
      intro h0
      have hre0 := congrArg Complex.re h0
      simp at hre0
    · rw [realWirtingerZZBar_re_sq]
      norm_num
    · intro h0
      have hre0 := congrArg Complex.re h0
      simp at hre0

end NonVacuity

end Papers.arxiv_2202_09800
