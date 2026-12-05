module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hojoo Lee, "Marginally trapped surfaces in ${\mathbb{L}}^{4}$ and three Weierstrass
representations", arXiv:2202.09800 (v1), https://arxiv.org/abs/2202.09800. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Geometry.PseudoRiemannian.SpacelikeSurface
public import PaperLib.Analysis.Complex.WirtingerPoincare
public import Papers.arxiv_2202_09800.IntegrableSystems
public import Papers.arxiv_2202_09800.WeierstrassRepresentations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Third Weierstrass Representation and Subspace Reductions in $\mathbb{L}^4$

Conformal Weierstrass representation of the third kind for marginally trapped surfaces in
four-dimensional Lorentz--Minkowski space $\mathbb{R}_1^4$, translation equivalence with the
first-kind representation, classical reductions to minimal surfaces in $\mathbb{R}^3$ and
maximal surfaces in $\mathbb{R}_1^3$, and intended-domain non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2202_09800.thirdKindU1`, `Papers.arxiv_2202_09800.thirdKindU2`,
  `Papers.arxiv_2202_09800.IsWeierstrassThirdKind`,
  `Papers.arxiv_2202_09800.exists_marginallyTrapped_thirdKind`,
  `Papers.arxiv_2202_09800.thirdKind_patch_eq_firstKind_add_const`: third Weierstrass
  representation from `(g, A, B)` and translation equivalence with the first kind.
- `Papers.arxiv_2202_09800.minimal_surface_reduction`,
  `Papers.arxiv_2202_09800.maximal_surface_reduction`,
  `Papers.arxiv_2202_09800.kobayashi_maximal_reduction_lorentz3`,
  `Papers.arxiv_2202_09800.minimal_surface_reduction_euclid3`,
  `Papers.arxiv_2202_09800.maximal_surface_reduction_lorentz3`,
  `Papers.arxiv_2202_09800.weierstrassRepresentations_nonvacuity`: 3D subspace reductions to
  minimal and maximal surfaces and intended-domain non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2202.09800v1`, Section 4.3):
  ,  (items (2)-(4)), and 3D subspace reductions.
- All results are verified under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_09800

open scoped ComplexConjugate Topology
open Complex PseudoEuclidean Set

private lemma wirtingerDeriv_ofReal_comp_eq_realWirtingerZ {X : ℂ → Fin 4 → ℝ} {z : ℂ}
    (hX : DifferentiableAt ℝ X z) (i : Fin 4) :
    TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 i =
      realWirtingerZ (fun w ↦ X w i) z := by
  have hXC : DifferentiableAt ℝ (fun w j ↦ (X w j : ℂ)) z :=
    differentiableAt_pi.mpr fun j ↦
      Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_pi.mp hX j)
  rw [← wirtingerZ_def, wirtingerZ_pi_apply hXC i, wirtingerZ_ofReal]

private lemma wirtingerDeriv_add_const {X₀ : ℂ → Fin 4 → ℝ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hX₀ : ContDiffOn ℝ 2 X₀ Ω) (b : Fin 4 → ℝ) {z : ℂ} (hz : z ∈ Ω) :
    TauCeti.wirtingerDeriv (fun w j ↦ ((X₀ w + b) j : ℂ)) z 1 =
      TauCeti.wirtingerDeriv (fun w j ↦ (X₀ w j : ℂ)) z 1 := by
  let X : ℂ → Fin 4 → ℝ := fun w ↦ X₀ w + b
  have hX : ContDiffOn ℝ 2 X Ω := hX₀.add contDiffOn_const
  have hX₀d : DifferentiableAt ℝ X₀ z :=
    (hX₀.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by decide)
  have hXd : DifferentiableAt ℝ X z :=
    (hX.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by decide)
  ext i
  rw [wirtingerDeriv_ofReal_comp_eq_realWirtingerZ hXd i,
    wirtingerDeriv_ofReal_comp_eq_realWirtingerZ hX₀d i,
    realWirtingerZ_eq_fderiv, realWirtingerZ_eq_fderiv]
  have hfn : (fun w ↦ X w i) = fun w ↦ X₀ w i + b i := funext fun _ ↦ rfl
  rw [hfn, fderiv_add_const]

private lemma translate_patch_invariants {X₀ : ℂ → Fin 4 → ℝ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hX₀ : ContDiffOn ℝ 2 X₀ Ω) (hconf₀ : IsConformalSpacelikeOn minkowski31Sign Ω X₀)
    (hmt₀ : IsMarginallyTrappedOn minkowski31Sign Ω X₀) (b : Fin 4 → ℝ) :
    let X : ℂ → Fin 4 → ℝ := fun z ↦ X₀ z + b
    ContDiffOn ℝ 2 X Ω ∧
      IsConformalSpacelikeOn minkowski31Sign Ω X ∧
      IsMarginallyTrappedOn minkowski31Sign Ω X ∧
      (∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 =
        TauCeti.wirtingerDeriv (fun w j ↦ (X₀ w j : ℂ)) z 1) ∧
      (∀ z, surfaceMetricE minkowski31Sign X z = surfaceMetricE minkowski31Sign X₀ z ∧
        surfaceTensionVec minkowski31Sign X z = surfaceTensionVec minkowski31Sign X₀ z ∧
        surfaceMeanCurvatureVec minkowski31Sign X z =
          surfaceMeanCurvatureVec minkowski31Sign X₀ z) := by
  dsimp only
  refine ⟨hX₀.add contDiffOn_const,
    (isConformalSpacelikeOn_affine_isometry_iff isCausalSignVec_minkowski31Sign
      isLorentz31Transformation_id b X₀ Ω).mpr hconf₀,
    (isMarginallyTrappedOn_affine_isometry_iff isCausalSignVec_minkowski31Sign
      isLorentz31Transformation_id b X₀ Ω).mpr hmt₀,
    fun z hz ↦ wirtingerDeriv_add_const hΩo hX₀ b hz, fun z ↦ ⟨?_, ?_, ?_⟩⟩
  · exact surfaceMetricE_affine_isometry isCausalSignVec_minkowski31Sign
      isLorentz31Transformation_id b X₀ z
  · exact surfaceTensionVec_affine_isometry isCausalSignVec_minkowski31Sign
      isLorentz31Transformation_id b X₀ z
  · exact surfaceMeanCurvatureVec_affine_isometry isCausalSignVec_minkowski31Sign
      isLorentz31Transformation_id b X₀ z

/-! ### 3. Third Weierstrass Representation and Minimal / Maximal Reductions -/

section ThirdWeierstrass

/-- First complex generator `U₁(g) = ((g⁻¹ - g)/2, i(g⁻¹ + g)/2, 1, 0)` for the third
Weierstrass representation. -/
noncomputable def thirdKindU1 (g : ℂ) : Fin 4 → ℂ :=
  ![(g⁻¹ - g) / 2, I / 2 * (g⁻¹ + g), 1, 0]

/-- Second complex generator `U₂(g) = ((g⁻¹ + g)/2, i(g⁻¹ - g)/2, 0, 1)` for the third
Weierstrass representation. -/
noncomputable def thirdKindU2 (g : ℂ) : Fin 4 → ℂ :=
  ![(g⁻¹ + g) / 2, I / 2 * (g⁻¹ - g), 0, 1]

lemma thirdKindU1_def :
    thirdKindU1 = fun g : ℂ ↦ ![(g⁻¹ - g) / 2, I / 2 * (g⁻¹ + g), 1, 0] := by rfl
lemma thirdKindU2_def :
    thirdKindU2 = fun g : ℂ ↦ ![(g⁻¹ + g) / 2, I / 2 * (g⁻¹ - g), 0, 1] := by rfl

@[simp, grind =] lemma thirdKindU1_apply (g : ℂ) :
    thirdKindU1 g = ![(g⁻¹ - g) / 2, I / 2 * (g⁻¹ + g), 1, 0] := by rfl
@[simp, grind =] lemma thirdKindU2_apply (g : ℂ) :
    thirdKindU2 g = ![(g⁻¹ + g) / 2, I / 2 * (g⁻¹ - g), 0, 1] := by rfl

/-- **Weierstrass data of the third kind** on a domain `Ω ⊆ ℂ`: a nowhere-vanishing holomorphic
function `g : ℂ → ℂ` on `Ω` together with two `C^2` real height potentials `A, B : ℂ → ℝ` on `Ω`
satisfying `A_{z\bar z} = ((-1 + |g|²) / (1 + |g|²)) B_{z\bar z}` and the nondegeneracy
condition `A_z ≠ ((-1 + |g|²) / (1 + |g|²)) B_z` throughout `Ω`. -/
def IsWeierstrassThirdKind (Ω : Set ℂ) (g : ℂ → ℂ) (A B : ℂ → ℝ) : Prop :=
  DifferentiableOn ℂ g Ω ∧
  (∀ z ∈ Ω, g z ≠ 0) ∧
  ContDiffOn ℝ 2 A Ω ∧
  ContDiffOn ℝ 2 B Ω ∧
  (∀ z ∈ Ω, realWirtingerZZBar A z =
    ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) *
      realWirtingerZZBar B z) ∧
  (∀ z ∈ Ω, realWirtingerZ A z ≠
    ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) *
      realWirtingerZ B z)

lemma isWeierstrassThirdKind_def (Ω : Set ℂ) (g : ℂ → ℂ) (A B : ℂ → ℝ) :
    IsWeierstrassThirdKind Ω g A B =
      (DifferentiableOn ℂ g Ω ∧
        (∀ z ∈ Ω, g z ≠ 0) ∧
        ContDiffOn ℝ 2 A Ω ∧
        ContDiffOn ℝ 2 B Ω ∧
        (∀ z ∈ Ω, realWirtingerZZBar A z =
          ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) *
            realWirtingerZZBar B z) ∧
        (∀ z ∈ Ω, realWirtingerZ A z ≠
          ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) *
            realWirtingerZ B z)) := by rfl

@[simp, grind =] lemma isWeierstrassThirdKind_iff {Ω : Set ℂ} {g : ℂ → ℂ} {A B : ℂ → ℝ} :
    IsWeierstrassThirdKind Ω g A B ↔
      DifferentiableOn ℂ g Ω ∧
      (∀ z ∈ Ω, g z ≠ 0) ∧
      ContDiffOn ℝ 2 A Ω ∧
      ContDiffOn ℝ 2 B Ω ∧
      (∀ z ∈ Ω, realWirtingerZZBar A z =
        ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) *
          realWirtingerZZBar B z) ∧
      (∀ z ∈ Ω, realWirtingerZ A z ≠
        ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) *
          realWirtingerZ B z) := by rfl

lemma IsWeierstrassThirdKind.differentiableOn_g {Ω : Set ℂ} {g : ℂ → ℂ} {A B : ℂ → ℝ}
    (hw : IsWeierstrassThirdKind Ω g A B) : DifferentiableOn ℂ g Ω := by exact hw.1
lemma IsWeierstrassThirdKind.g_ne_zero {Ω : Set ℂ} {g : ℂ → ℂ} {A B : ℂ → ℝ}
    (hw : IsWeierstrassThirdKind Ω g A B) {z : ℂ} (hz : z ∈ Ω) : g z ≠ 0 := by exact hw.2.1 z hz
lemma IsWeierstrassThirdKind.contDiffOn_A {Ω : Set ℂ} {g : ℂ → ℂ} {A B : ℂ → ℝ}
    (hw : IsWeierstrassThirdKind Ω g A B) : ContDiffOn ℝ 2 A Ω := by exact hw.2.2.1
lemma IsWeierstrassThirdKind.contDiffOn_B {Ω : Set ℂ} {g : ℂ → ℂ} {A B : ℂ → ℝ}
    (hw : IsWeierstrassThirdKind Ω g A B) : ContDiffOn ℝ 2 B Ω := by exact hw.2.2.2.1
lemma IsWeierstrassThirdKind.zzbar_eq {Ω : Set ℂ} {g : ℂ → ℂ} {A B : ℂ → ℝ}
    (hw : IsWeierstrassThirdKind Ω g A B) {z : ℂ} (hz : z ∈ Ω) :
    realWirtingerZZBar A z =
      ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) *
        realWirtingerZZBar B z := by exact hw.2.2.2.2.1 z hz
lemma IsWeierstrassThirdKind.nondegenerate {Ω : Set ℂ} {g : ℂ → ℂ} {A B : ℂ → ℝ}
    (hw : IsWeierstrassThirdKind Ω g A B) {z : ℂ} (hz : z ∈ Ω) :
    realWirtingerZ A z ≠
      ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) *
        realWirtingerZ B z := by exact hw.2.2.2.2.2 z hz
lemma IsWeierstrassThirdKind.sub_ne_zero {Ω : Set ℂ} {g : ℂ → ℂ} {A B : ℂ → ℝ}
    (hw : IsWeierstrassThirdKind Ω g A B) {z : ℂ} (hz : z ∈ Ω) :
    realWirtingerZ A z -
      ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) *
        realWirtingerZ B z ≠ 0 := fun h ↦ hw.nondegenerate hz (sub_eq_zero.mp h)

/-- Cauchy--Riemann formulation of `IsWeierstrassThirdKind` on an open set `Ω ⊆ ℂ` for a
real-differentiable map `g`, expressing holomorphicity via `g_{\bar z} = 0`. -/
theorem isWeierstrassThirdKind_iff_wirtingerBarZ {Ω : Set ℂ} (hΩo : IsOpen Ω) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℝ g Ω) {A B : ℂ → ℝ} :
    IsWeierstrassThirdKind Ω g A B ↔
      (∀ z ∈ Ω, wirtingerBarZ g z = 0) ∧
      (∀ z ∈ Ω, g z ≠ 0) ∧
      ContDiffOn ℝ 2 A Ω ∧
      ContDiffOn ℝ 2 B Ω ∧
      (∀ z ∈ Ω, realWirtingerZZBar A z =
        ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) *
          realWirtingerZZBar B z) ∧
      (∀ z ∈ Ω, realWirtingerZ A z ≠
        ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) *
          realWirtingerZ B z) := by
  rw [isWeierstrassThirdKind_iff, differentiableOn_complex_iff_wirtingerBarZ_eq_zero hΩo hg]

/-- Linear frame transformation relating `(G₁(g), G₂(g))` to `(U₁(g), U₂(g))`. -/
theorem firstKindCombo_half_eq_thirdKindCombo (g a b : ℂ) :
    ((a + b) / 2) • firstKindG1 g + ((-a + b) / 2) • firstKindG2 g =
      a • thirdKindU1 g + b • thirdKindU2 g := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, firstKindG1_apply, firstKindG2_apply, thirdKindU1_apply, thirdKindU2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] <;> ring

private lemma one_add_normSq_pos (w : ℂ) : (0 : ℝ) < 1 + Complex.normSq w := by
  linarith [Complex.normSq_nonneg w]

private lemma one_add_normSq_ne_zero_complex (w : ℂ) : (1 + (Complex.normSq w : ℂ)) ≠ 0 := by
  have h : (1 + Complex.normSq w : ℝ) ≠ 0 := (one_add_normSq_pos w).ne'
  exact_mod_cast h

private lemma realWirtingerZ_neg_add_div_two {A B : ℂ → ℝ} {z : ℂ}
    (hA : DifferentiableAt ℝ A z) (hB : DifferentiableAt ℝ B z) :
    realWirtingerZ (fun w ↦ (-A w + B w) / 2) z =
      (-realWirtingerZ A z + realWirtingerZ B z) / 2 := by
  rw [realWirtingerZ_div_const, ofReal_ofNat,
    realWirtingerZ_add (P := fun w ↦ -A w) (Q := B) hA.neg hB, realWirtingerZ_neg]

private lemma realWirtingerZZBar_neg_add_div_two {A B : ℂ → ℝ} {z : ℂ}
    (hA : ContDiffAt ℝ 2 A z) (hB : ContDiffAt ℝ 2 B z) :
    realWirtingerZZBar (fun w ↦ (-A w + B w) / 2) z =
      (-realWirtingerZZBar A z + realWirtingerZZBar B z) / 2 := by
  rw [realWirtingerZZBar_div_const, ofReal_ofNat,
    realWirtingerZZBar_add (P := fun w ↦ -A w) (Q := B) hA.neg hB, realWirtingerZZBar_neg]

/-- Equivalence between first-kind data `(g, (A + B) / 2, (-A + B) / 2)` and third-kind data
`(g, A, B)` on an open domain `Ω ⊆ ℂ`. -/
theorem isWeierstrassFirstKind_half_sum_diff_iff_thirdKind {Ω : Set ℂ} (hΩo : IsOpen Ω)
    {g : ℂ → ℂ} {A B : ℂ → ℝ} :
    IsWeierstrassFirstKind Ω g (fun z ↦ (A z + B z) / 2) (fun z ↦ (-A z + B z) / 2) ↔
      IsWeierstrassThirdKind Ω g A B := by
  let P : ℂ → ℝ := fun z ↦ (A z + B z) / 2
  let Q : ℂ → ℝ := fun z ↦ (-A z + B z) / 2
  have hAB : (fun z ↦ P z - Q z) = A ∧ (fun z ↦ P z + Q z) = B :=
    ⟨funext fun z ↦ by dsimp [P, Q]; ring, funext fun z ↦ by dsimp [P, Q]; ring⟩
  have hPQ_contDiff : (ContDiffOn ℝ 2 P Ω ∧ ContDiffOn ℝ 2 Q Ω) ↔
      (ContDiffOn ℝ 2 A Ω ∧ ContDiffOn ℝ 2 B Ω) :=
    ⟨fun ⟨hP, hQ⟩ ↦ ⟨hAB.1 ▸ hP.sub hQ, hAB.2 ▸ hP.add hQ⟩,
      fun ⟨hA, hB⟩ ↦ ⟨(hA.add hB).div_const 2, (hA.neg.add hB).div_const 2⟩⟩
  have hPQ_z : ContDiffOn ℝ 2 A Ω → ContDiffOn ℝ 2 B Ω → ∀ z ∈ Ω,
      realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z =
        ((1 + (Complex.normSq (g z) : ℂ)) / 2) *
          (realWirtingerZ A z -
            ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) *
              realWirtingerZ B z) := fun hA hB z hz ↦ by
    have hAd : DifferentiableAt ℝ A z :=
      (hA.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by decide)
    have hBd : DifferentiableAt ℝ B z :=
      (hB.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by decide)
    have hp : realWirtingerZ P z = (realWirtingerZ A z + realWirtingerZ B z) / 2 := by
      dsimp [P]
      rw [realWirtingerZ_div_const, ofReal_ofNat, realWirtingerZ_add hAd hBd]
    have hq : realWirtingerZ Q z = (-realWirtingerZ A z + realWirtingerZ B z) / 2 :=
      realWirtingerZ_neg_add_div_two hAd hBd
    have h1 : (1 + (Complex.normSq (g z) : ℂ)) ≠ 0 := one_add_normSq_ne_zero_complex (g z)
    rw [hp, hq]; field_simp [h1]; ring
  have hPQ_zz : ContDiffOn ℝ 2 A Ω → ContDiffOn ℝ 2 B Ω → ∀ z ∈ Ω,
      realWirtingerZZBar P z - (Complex.normSq (g z) : ℂ) * realWirtingerZZBar Q z =
        ((1 + (Complex.normSq (g z) : ℂ)) / 2) *
          (realWirtingerZZBar A z -
            ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) *
              realWirtingerZZBar B z) := fun hA hB z hz ↦ by
    have hA2 : ContDiffAt ℝ 2 A z := hA.contDiffAt (hΩo.mem_nhds hz)
    have hB2 : ContDiffAt ℝ 2 B z := hB.contDiffAt (hΩo.mem_nhds hz)
    have hp : realWirtingerZZBar P z = (realWirtingerZZBar A z + realWirtingerZZBar B z) / 2 := by
      dsimp [P]
      rw [realWirtingerZZBar_div_const, ofReal_ofNat, realWirtingerZZBar_add hA2 hB2]
    have hq : realWirtingerZZBar Q z = (-realWirtingerZZBar A z + realWirtingerZZBar B z) / 2 :=
      realWirtingerZZBar_neg_add_div_two hA2 hB2
    have h1 : (1 + (Complex.normSq (g z) : ℂ)) ≠ 0 := one_add_normSq_ne_zero_complex (g z)
    rw [hp, hq]; field_simp [h1]; ring
  constructor
  · intro hw1
    have hA : ContDiffOn ℝ 2 A Ω := (hPQ_contDiff.mp ⟨hw1.contDiffOn_P, hw1.contDiffOn_Q⟩).1
    have hB : ContDiffOn ℝ 2 B Ω := (hPQ_contDiff.mp ⟨hw1.contDiffOn_P, hw1.contDiffOn_Q⟩).2
    refine isWeierstrassThirdKind_iff.mpr ⟨hw1.differentiableOn_g, fun z hz ↦ hw1.g_ne_zero hz,
      hA, hB, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have h12 : (1 + (Complex.normSq (g z) : ℂ)) / 2 ≠ 0 :=
        div_ne_zero (one_add_normSq_ne_zero_complex (g z)) two_ne_zero
      have hsub := hPQ_zz hA hB z hz
      rw [hw1.zzbar_eq hz, sub_self, eq_comm, mul_eq_zero] at hsub
      exact sub_eq_zero.mp (hsub.resolve_left h12)
    · intro hEq
      apply hw1.nondegenerate hz
      have hsub := hPQ_z hA hB z hz
      rw [hEq, sub_self, mul_zero] at hsub
      exact hsub
  · intro hw3
    have hPQ := hPQ_contDiff.mpr ⟨hw3.contDiffOn_A, hw3.contDiffOn_B⟩
    refine isWeierstrassFirstKind_iff.mpr ⟨hw3.differentiableOn_g, fun z hz ↦ hw3.g_ne_zero hz,
      hPQ.1, hPQ.2, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have hsub := hPQ_zz hw3.contDiffOn_A hw3.contDiffOn_B z hz
      rw [hw3.zzbar_eq hz, sub_self, mul_zero] at hsub
      exact sub_eq_zero.mp hsub
    · have h12 : (1 + (Complex.normSq (g z) : ℂ)) / 2 ≠ 0 :=
        div_ne_zero (one_add_normSq_ne_zero_complex (g z)) two_ne_zero
      rw [hPQ_z hw3.contDiffOn_A hw3.contDiffOn_B z hz]
      exact mul_ne_zero h12 (hw3.sub_ne_zero hz)

/-- **Third Weierstrass representation for marginally trapped surfaces in `ℝ_1^4`.**
Given Weierstrass data `(g, A, B)` of the third kind on a simply connected open domain `Ω ⊆ ℂ`,
there exists a `C^2` conformal spacelike marginally trapped immersion `X : Ω → ℝ_1^4` solving
`X_z = A_z U₁(g) + B_z U₂(g)` with `x₃ = A` and `x₄ = B` up to additive constants, null Gauss
map `N(g)`, induced conformal metric `(|g| + |g|⁻¹)² |A_z - ((-1 + |g|²)/(1 + |g|²)) B_z|² |dz|²`,
and tension and mean curvature vectors collinear with `N(g)`. -/
theorem exists_marginallyTrapped_thirdKind {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {g : ℂ → ℂ} {A B : ℂ → ℝ}
    (hw : IsWeierstrassThirdKind Ω g A B) :
    ∃ X : ℂ → Fin 4 → ℝ,
      ContDiffOn ℝ 2 X Ω ∧
      IsConformalSpacelikeOn minkowski31Sign Ω X ∧
      IsMarginallyTrappedOn minkowski31Sign Ω X ∧
      (∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 =
        realWirtingerZ A z • thirdKindU1 (g z) + realWirtingerZ B z • thirdKindU2 (g z)) ∧
      (∃ c3 c4 : ℝ, (∀ z ∈ Ω, X z 2 = A z + c3) ∧ (∀ z ∈ Ω, X z 3 = B z + c4)) ∧
      (∀ z ∈ Ω, complexMinkowski31Bilinear (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1)
          (fun i ↦ (weierstrassGaussMap (g z) i : ℂ)) = 0) ∧
      (∀ z ∈ Ω, surfaceMetricE minkowski31Sign X z =
          (‖g z‖ + ‖g z‖⁻¹) ^ 2 *
            Complex.normSq (realWirtingerZ A z -
              ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) *
                realWirtingerZ B z) ∧
        surfaceMetricG minkowski31Sign X z = surfaceMetricE minkowski31Sign X z ∧
        surfaceMetricF minkowski31Sign X z = 0) ∧
      (∀ z ∈ Ω, surfaceTensionVec minkowski31Sign X z =
          (4 * (realWirtingerZZBar B z).re /
            ((1 + Complex.normSq (g z)) * surfaceMetricE minkowski31Sign X z)) •
            weierstrassGaussMap (g z) ∧
        surfaceMeanCurvatureVec minkowski31Sign X z =
          (2 * (realWirtingerZZBar B z).re /
            ((1 + Complex.normSq (g z)) * surfaceMetricE minkowski31Sign X z)) •
            weierstrassGaussMap (g z)) := by
  let P : ℂ → ℝ := fun z ↦ (A z + B z) / 2
  let Q : ℂ → ℝ := fun z ↦ (-A z + B z) / 2
  have hw1 : IsWeierstrassFirstKind Ω g P Q :=
    (isWeierstrassFirstKind_half_sum_diff_iff_thirdKind hΩo).mpr hw
  obtain ⟨X, hX, hconf, hmt, hXz, -, -, ⟨c3, c4, hc3, hc4⟩, horth, hmet, hτH⟩ :=
    exists_marginallyTrapped_firstKind hΩo hΩs hw1
  have hXz3 : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 =
      realWirtingerZ A z • thirdKindU1 (g z) + realWirtingerZ B z • thirdKindU2 (g z) :=
    fun z hz ↦ by
      have hAd : DifferentiableAt ℝ A z :=
        (hw.contDiffOn_A.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by decide)
      have hBd : DifferentiableAt ℝ B z :=
        (hw.contDiffOn_B.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by decide)
      have hp : realWirtingerZ P z = (realWirtingerZ A z + realWirtingerZ B z) / 2 := by
        dsimp [P]; rw [realWirtingerZ_div_const, ofReal_ofNat, realWirtingerZ_add hAd hBd]
      have hq : realWirtingerZ Q z = (-realWirtingerZ A z + realWirtingerZ B z) / 2 :=
        realWirtingerZ_neg_add_div_two hAd hBd
      rw [hXz z hz, hp, hq, firstKindCombo_half_eq_thirdKindCombo]
  have hc34 : ∃ c3 c4 : ℝ, (∀ z ∈ Ω, X z 2 = A z + c3) ∧ (∀ z ∈ Ω, X z 3 = B z + c4) :=
    ⟨c3, c4, fun z hz ↦ by dsimp [P, Q] at hc3; linarith [hc3 z hz],
      fun z hz ↦ by dsimp [P, Q] at hc4; linarith [hc4 z hz]⟩
  have hmet3 : ∀ z ∈ Ω, surfaceMetricE minkowski31Sign X z =
      (‖g z‖ + ‖g z‖⁻¹) ^ 2 *
        Complex.normSq (realWirtingerZ A z -
          ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) *
            realWirtingerZ B z) ∧
      surfaceMetricG minkowski31Sign X z = surfaceMetricE minkowski31Sign X z ∧
      surfaceMetricF minkowski31Sign X z = 0 := fun z hz ↦ by
    rcases hmet z hz with ⟨hE, hG, hF⟩
    refine ⟨?_, hG, hF⟩
    have hAd : DifferentiableAt ℝ A z :=
      (hw.contDiffOn_A.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by decide)
    have hBd : DifferentiableAt ℝ B z :=
      (hw.contDiffOn_B.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by decide)
    have hp : realWirtingerZ P z = (realWirtingerZ A z + realWirtingerZ B z) / 2 := by
      dsimp [P]; rw [realWirtingerZ_div_const, ofReal_ofNat, realWirtingerZ_add hAd hBd]
    have hq : realWirtingerZ Q z = (-realWirtingerZ A z + realWirtingerZ B z) / 2 :=
      realWirtingerZ_neg_add_div_two hAd hBd
    have h1 : (1 + (Complex.normSq (g z) : ℂ)) ≠ 0 := one_add_normSq_ne_zero_complex (g z)
    have hlin : realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z =
        ((1 + (Complex.normSq (g z) : ℂ)) / 2) *
          (realWirtingerZ A z -
            ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) *
              realWirtingerZ B z) := by
      rw [hp, hq]; field_simp [h1]; ring
    have hsq := congrArg Complex.normSq hlin
    have hn_factor : Complex.normSq ((1 + (Complex.normSq (g z) : ℂ)) / 2) =
        (1 + Complex.normSq (g z)) ^ 2 / 4 := by
      rw [← ofReal_one, ← ofReal_add, ← ofReal_ofNat, ← ofReal_div, Complex.normSq_ofReal]
      ring
    rw [map_mul, hn_factor] at hsq
    have hnr0 : ‖g z‖ ≠ 0 := norm_ne_zero_iff.mpr (hw.g_ne_zero hz)
    have hns_eq : Complex.normSq (g z) = ‖g z‖ ^ 2 := Complex.normSq_eq_norm_sq (g z)
    rw [hE, hsq, hns_eq]
    field_simp [hnr0]
    ring
  have hQzz : ∀ z ∈ Ω, (realWirtingerZZBar Q z).re =
      (realWirtingerZZBar B z).re / (1 + Complex.normSq (g z)) := fun z hz ↦ by
    have hA2 : ContDiffAt ℝ 2 A z := hw.contDiffOn_A.contDiffAt (hΩo.mem_nhds hz)
    have hB2 : ContDiffAt ℝ 2 B z := hw.contDiffOn_B.contDiffAt (hΩo.mem_nhds hz)
    have hq : realWirtingerZZBar Q z = (-realWirtingerZZBar A z + realWirtingerZZBar B z) / 2 :=
      realWirtingerZZBar_neg_add_div_two hA2 hB2
    have h1 : (1 + (Complex.normSq (g z) : ℂ)) ≠ 0 := one_add_normSq_ne_zero_complex (g z)
    have hq_c : realWirtingerZZBar Q z =
        realWirtingerZZBar B z / (1 + (Complex.normSq (g z) : ℂ)) := by
      rw [hq, hw.zzbar_eq hz]; field_simp [h1]; ring
    have hq_c' : realWirtingerZZBar Q z =
        ((1 + Complex.normSq (g z))⁻¹ : ℝ) * realWirtingerZZBar B z := by
      rw [hq_c, ← ofReal_one, ← ofReal_add, ofReal_inv, inv_mul_eq_div]
    rw [hq_c', mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, inv_mul_eq_div]
  have hτH3 : ∀ z ∈ Ω, surfaceTensionVec minkowski31Sign X z =
      (4 * (realWirtingerZZBar B z).re /
        ((1 + Complex.normSq (g z)) * surfaceMetricE minkowski31Sign X z)) •
        weierstrassGaussMap (g z) ∧
      surfaceMeanCurvatureVec minkowski31Sign X z =
        (2 * (realWirtingerZZBar B z).re /
          ((1 + Complex.normSq (g z)) * surfaceMetricE minkowski31Sign X z)) •
          weierstrassGaussMap (g z) := fun z hz ↦ by
    rcases hτH z hz with ⟨hτ, hH⟩
    rw [hQzz z hz] at hτ hH
    have h1pos : (1 + Complex.normSq (g z)) ≠ 0 := (one_add_normSq_pos (g z)).ne'
    have hEpos : surfaceMetricE minkowski31Sign X z ≠ 0 :=
      ((isConformalSpacelikeOn_iff.mp hconf).2 z hz).2.ne'
    refine ⟨?_, ?_⟩
    · rw [hτ]; congr 1; field_simp [h1pos, hEpos]
    · rw [hH]; congr 1; field_simp [h1pos, hEpos]
  exact ⟨X, hX, hconf, hmt, hXz3, hc34, fun z hz ↦ (horth z hz).1, hmet3, hτH3⟩

/-- **Translation equivalence between first-kind and third-kind patches.**
If `(g, A, B)` and `(g, P, Q)` satisfy `P = (A + B) / 2` and `Q = (-A + B) / 2` on a
preconnected open domain `Ω`, then any two real-differentiable patches `X₃` and `X₁` solving
the third-kind and first-kind `∂_z X` equations on `Ω` differ by a constant vector. -/
theorem thirdKind_patch_eq_firstKind_add_const {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {g : ℂ → ℂ} {A B P Q : ℂ → ℝ} {X₃ X₁ : ℂ → Fin 4 → ℝ}
    (hA : DifferentiableOn ℝ A Ω) (hB : DifferentiableOn ℝ B Ω)
    (hP : ∀ z ∈ Ω, P z = (A z + B z) / 2) (hQ : ∀ z ∈ Ω, Q z = (-A z + B z) / 2)
    (hX₃ : DifferentiableOn ℝ X₃ Ω) (hX₁ : DifferentiableOn ℝ X₁ Ω)
    (hX₃z : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X₃ w j : ℂ)) z 1 =
      realWirtingerZ A z • thirdKindU1 (g z) + realWirtingerZ B z • thirdKindU2 (g z))
    (hX₁z : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X₁ w j : ℂ)) z 1 =
      realWirtingerZ P z • firstKindG1 (g z) + realWirtingerZ Q z • firstKindG2 (g z)) :
    ∃ c : Fin 4 → ℝ, ∀ z ∈ Ω, X₃ z = X₁ z + c := by
  refine eq_add_const_pi_of_realWirtingerZ_eq hΩo hΩc hX₃ hX₁ fun z hz i ↦ ?_
  have hAd : DifferentiableAt ℝ A z := hA.differentiableAt (hΩo.mem_nhds hz)
  have hBd : DifferentiableAt ℝ B z := hB.differentiableAt (hΩo.mem_nhds hz)
  have hPz : realWirtingerZ P z = (realWirtingerZ A z + realWirtingerZ B z) / 2 := by
    have hev : P =ᶠ[𝓝 z] fun w ↦ (A w + B w) / 2 := Filter.eventuallyEq_of_mem (hΩo.mem_nhds hz) hP
    rw [realWirtingerZ_congr_of_eventuallyEq hev, realWirtingerZ_div_const, ofReal_ofNat,
      realWirtingerZ_add hAd hBd]
  have hQz : realWirtingerZ Q z = (-realWirtingerZ A z + realWirtingerZ B z) / 2 := by
    have hev : Q =ᶠ[𝓝 z] fun w ↦ (-A w + B w) / 2 := Filter.eventuallyEq_of_mem (hΩo.mem_nhds hz) hQ
    rw [realWirtingerZ_congr_of_eventuallyEq hev, realWirtingerZ_neg_add_div_two hAd hBd]
  rw [← wirtingerDeriv_ofReal_comp_eq_realWirtingerZ (hX₃.differentiableAt (hΩo.mem_nhds hz)) i,
    ← wirtingerDeriv_ofReal_comp_eq_realWirtingerZ (hX₁.differentiableAt (hΩo.mem_nhds hz)) i,
    hX₃z z hz, hX₁z z hz, hPz, hQz, firstKindCombo_half_eq_thirdKindCombo]

/-- Any holomorphic nonzero `g`, any harmonic `C^2` potential `A` with `A_z ≠ 0`, and any
constant `c4 : ℝ` form Weierstrass data of the third kind. -/
theorem isWeierstrassThirdKind_const_B_of_harmonic {Ω : Set ℂ} {g : ℂ → ℂ} {A : ℂ → ℝ} {c4 : ℝ}
    (hg : DifferentiableOn ℂ g Ω) (hg0 : ∀ z ∈ Ω, g z ≠ 0) (hA : ContDiffOn ℝ 2 A Ω)
    (hA_harm : ∀ z ∈ Ω, realWirtingerZZBar A z = 0) (hAz : ∀ z ∈ Ω, realWirtingerZ A z ≠ 0) :
    IsWeierstrassThirdKind Ω g A (fun _ ↦ c4) := by
  refine isWeierstrassThirdKind_iff.mpr ⟨hg, hg0, hA, contDiffOn_const, fun z hz ↦ ?_,
    fun z hz ↦ ?_⟩
  · simp [hA_harm z hz]
  · simp [hAz z hz]

/-- Any holomorphic `g` with `g ≠ 0` and `|g| ≠ 1`, any constant `c3 : ℝ`, and any harmonic `C^2`
potential `B` with `B_z ≠ 0` form Weierstrass data of the third kind. -/
theorem isWeierstrassThirdKind_const_A_of_harmonic {Ω : Set ℂ} {g : ℂ → ℂ} {c3 : ℝ} {B : ℂ → ℝ}
    (hg : DifferentiableOn ℂ g Ω) (hg0 : ∀ z ∈ Ω, g z ≠ 0)
    (hg1 : ∀ z ∈ Ω, Complex.normSq (g z) ≠ 1) (hB : ContDiffOn ℝ 2 B Ω)
    (hB_harm : ∀ z ∈ Ω, realWirtingerZZBar B z = 0) (hBz : ∀ z ∈ Ω, realWirtingerZ B z ≠ 0) :
    IsWeierstrassThirdKind Ω g (fun _ ↦ c3) B := by
  refine isWeierstrassThirdKind_iff.mpr ⟨hg, hg0, contDiffOn_const, hB, fun z hz ↦ ?_,
    fun z hz ↦ ?_⟩
  · simp [hB_harm z hz]
  · simp only [realWirtingerZ_const, ne_eq, eq_comm (a := (0 : ℂ)), mul_eq_zero,
      div_eq_zero_iff, not_or]
    refine ⟨⟨fun hnum ↦ hg1 z hz ?_, one_add_normSq_ne_zero_complex (g z)⟩, hBz z hz⟩
    have hns : (-1 + Complex.normSq (g z) : ℂ) = 0 := hnum
    have hr : -1 + Complex.normSq (g z) = 0 := by exact_mod_cast hns
    linarith

/-- **Euclidean minimal surface specialization of the third Weierstrass representation.**
When `B_z = 0` throughout a simply connected open domain `Ω`, `B` is constant, `A` is harmonic
(`A_{z\bar z} = 0`, equivalently `A_z` is holomorphic), and the surface translates into
`ℝ³ = ℝ_1^4 ∩ {x₄ = 0}` as a conformal minimal surface (`τ = H = 0`) with `X_z = A_z U₁(g)` and
induced metric `(|g| + |g|⁻¹)² |A_z|² |dz|²`. -/
theorem minimal_surface_reduction {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω)
    {g : ℂ → ℂ} {A B : ℂ → ℝ} (hw : IsWeierstrassThirdKind Ω g A B)
    (hBz : ∀ z ∈ Ω, realWirtingerZ B z = 0) :
    (∃ c : ℝ, ∀ z ∈ Ω, B z = c) ∧
      DifferentiableOn ℂ (realWirtingerZ A) Ω ∧
      (∀ z ∈ Ω, realWirtingerZZBar A z = 0) ∧
      ∃ X : ℂ → Fin 4 → ℝ,
        ContDiffOn ℝ 2 X Ω ∧
        IsConformalSpacelikeOn minkowski31Sign Ω X ∧
        IsMarginallyTrappedOn minkowski31Sign Ω X ∧
        (∀ z ∈ Ω, X z 3 = 0) ∧
        (∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 =
          realWirtingerZ A z • thirdKindU1 (g z)) ∧
        (∀ z ∈ Ω, surfaceTensionVec minkowski31Sign X z = 0 ∧
          surfaceMeanCurvatureVec minkowski31Sign X z = 0) ∧
        (∀ z ∈ Ω, surfaceMetricE minkowski31Sign X z =
          (‖g z‖ + ‖g z‖⁻¹) ^ 2 * Complex.normSq (realWirtingerZ A z)) := by
  have hΩc : IsPreconnected Ω := hΩs.isPathConnected.isConnected.isPreconnected
  have hc :=
    (realWirtingerZ_eq_zero_iff_const hΩo hΩc
      (hw.contDiffOn_B.differentiableOn (by decide))).mp hBz
  have hBzz : ∀ z ∈ Ω, realWirtingerZZBar B z = 0 := fun z hz ↦ by
    have hev : realWirtingerZ B =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) :=
      Filter.eventuallyEq_of_mem (hΩo.mem_nhds hz) hBz
    rw [← wirtingerBarZ_realWirtingerZ, wirtingerBarZ_congr_of_eventuallyEq hev,
      wirtingerBarZ_const]
  have hA_harm : ∀ z ∈ Ω, realWirtingerZZBar A z = 0 := fun z hz ↦ by
    rw [hw.zzbar_eq hz, hBzz z hz, mul_zero]
  have hA_holo : DifferentiableOn ℂ (realWirtingerZ A) Ω :=
    (differentiableOn_realWirtingerZ_iff_zzbar_eq_zero hΩo hw.contDiffOn_A).mpr hA_harm
  obtain ⟨X₀, hX₀, hconf₀, hmt₀, hXz₀, ⟨-, c4, -, hc4⟩, -, hmet₀, hτH₀⟩ :=
    exists_marginallyTrapped_thirdKind hΩo hΩs hw
  rcases hc with ⟨c, hc⟩
  let b : Fin 4 → ℝ := ![0, 0, 0, -(c + c4)]
  obtain ⟨hX, hconf, hmt, hXz_tr, hinv⟩ := translate_patch_invariants hΩo hX₀ hconf₀ hmt₀ b
  refine ⟨⟨c, hc⟩, hA_holo, hA_harm, fun z ↦ X₀ z + b, hX, hconf, hmt, fun z hz ↦ ?_,
    fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only [b]
    rw [Pi.add_apply, hc4 z hz, hc z hz]
    simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  · rw [hXz_tr z hz, hXz₀ z hz, hBz z hz, zero_smul, add_zero]
  · rw [(hinv z).2.1, (hinv z).2.2, (hτH₀ z hz).1, (hτH₀ z hz).2, hBzz z hz]
    simp
  · rw [(hinv z).1, (hmet₀ z hz).1, hBz z hz, mul_zero, sub_zero]

/-- **Lorentzian maximal surface specialization of the third Weierstrass representation.**
When `A_z = 0` throughout a simply connected open domain `Ω`, `A` is constant, `|g| ≠ 1`, `B`
is harmonic (`B_{z\bar z} = 0`, equivalently `B_z` is holomorphic), and the surface translates
into `ℝ_1^3 = ℝ_1^4 ∩ {x₃ = 0}` as a conformal maximal surface (`τ = H = 0`) with
`X_z = B_z U₂(g)` and induced metric `(|g| - |g|⁻¹)² |B_z|² |dz|²`. -/
theorem maximal_surface_reduction {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω)
    {g : ℂ → ℂ} {A B : ℂ → ℝ} (hw : IsWeierstrassThirdKind Ω g A B)
    (hAz : ∀ z ∈ Ω, realWirtingerZ A z = 0) :
    (∃ c : ℝ, ∀ z ∈ Ω, A z = c) ∧
      (∀ z ∈ Ω, Complex.normSq (g z) ≠ 1) ∧
      DifferentiableOn ℂ (realWirtingerZ B) Ω ∧
      (∀ z ∈ Ω, realWirtingerZZBar B z = 0) ∧
      ∃ X : ℂ → Fin 4 → ℝ,
        ContDiffOn ℝ 2 X Ω ∧
        IsConformalSpacelikeOn minkowski31Sign Ω X ∧
        IsMarginallyTrappedOn minkowski31Sign Ω X ∧
        (∀ z ∈ Ω, X z 2 = 0) ∧
        (∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 =
          realWirtingerZ B z • thirdKindU2 (g z)) ∧
        (∀ z ∈ Ω, surfaceTensionVec minkowski31Sign X z = 0 ∧
          surfaceMeanCurvatureVec minkowski31Sign X z = 0) ∧
        (∀ z ∈ Ω, surfaceMetricE minkowski31Sign X z =
          (‖g z‖ - ‖g z‖⁻¹) ^ 2 * Complex.normSq (realWirtingerZ B z)) := by
  have hΩc : IsPreconnected Ω := hΩs.isPathConnected.isConnected.isPreconnected
  have hc :=
    (realWirtingerZ_eq_zero_iff_const hΩo hΩc
      (hw.contDiffOn_A.differentiableOn (by decide))).mp hAz
  have hg1 : ∀ z ∈ Ω, Complex.normSq (g z) ≠ 1 := fun z hz h1 ↦ by
    have hnd := hw.nondegenerate hz
    simp [hAz z hz, h1] at hnd
  have hAzz : ∀ z ∈ Ω, realWirtingerZZBar A z = 0 := fun z hz ↦ by
    have hev : realWirtingerZ A =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) :=
      Filter.eventuallyEq_of_mem (hΩo.mem_nhds hz) hAz
    rw [← wirtingerBarZ_realWirtingerZ, wirtingerBarZ_congr_of_eventuallyEq hev,
      wirtingerBarZ_const]
  have hB_harm : ∀ z ∈ Ω, realWirtingerZZBar B z = 0 := fun z hz ↦ by
    have hzz := hw.zzbar_eq hz
    rw [hAzz z hz, eq_comm, mul_eq_zero, div_eq_zero_iff] at hzz
    refine hzz.resolve_left ?_
    rintro (hnum | hden)
    · apply hg1 z hz
      have hr : -1 + Complex.normSq (g z) = 0 := by exact_mod_cast hnum
      linarith
    · exact one_add_normSq_ne_zero_complex (g z) hden
  have hB_holo : DifferentiableOn ℂ (realWirtingerZ B) Ω :=
    (differentiableOn_realWirtingerZ_iff_zzbar_eq_zero hΩo hw.contDiffOn_B).mpr hB_harm
  obtain ⟨X₀, hX₀, hconf₀, hmt₀, hXz₀, ⟨c3, -, hc3, -⟩, -, hmet₀, hτH₀⟩ :=
    exists_marginallyTrapped_thirdKind hΩo hΩs hw
  rcases hc with ⟨c, hc⟩
  let b : Fin 4 → ℝ := ![0, 0, -(c + c3), 0]
  obtain ⟨hX, hconf, hmt, hXz_tr, hinv⟩ := translate_patch_invariants hΩo hX₀ hconf₀ hmt₀ b
  refine ⟨⟨c, hc⟩, hg1, hB_holo, hB_harm, fun z ↦ X₀ z + b, hX, hconf, hmt, fun z hz ↦ ?_,
    fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only [b]
    rw [Pi.add_apply, hc3 z hz, hc z hz]
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · rw [hXz_tr z hz, hXz₀ z hz, hAz z hz, zero_smul, zero_add]
  · rw [(hinv z).2.1, (hinv z).2.2, (hτH₀ z hz).1, (hτH₀ z hz).2, hB_harm z hz]
    simp
  · have hnr0 : ‖g z‖ ≠ 0 := norm_ne_zero_iff.mpr (hw.g_ne_zero hz)
    have hns_eq : Complex.normSq (g z) = ‖g z‖ ^ 2 := Complex.normSq_eq_norm_sq (g z)
    have hratio : Complex.normSq
        ((-1 + (Complex.normSq (g z) : ℂ)) / (1 + (Complex.normSq (g z) : ℂ))) =
        (-1 + Complex.normSq (g z)) ^ 2 / (1 + Complex.normSq (g z)) ^ 2 := by
      rw [← ofReal_one, ← ofReal_neg, ← ofReal_add, ← ofReal_add, ← ofReal_div,
        Complex.normSq_ofReal, ← sq, div_pow]
    have hden0 : (1 + ‖g z‖ ^ 2) ≠ 0 := by linarith [sq_nonneg ‖g z‖]
    rw [(hinv z).1, (hmet₀ z hz).1, hAz z hz, zero_sub, Complex.normSq_neg, map_mul, hratio,
      hns_eq]
    have hscalar : (‖g z‖ + ‖g z‖⁻¹) ^ 2 * ((-1 + ‖g z‖ ^ 2) ^ 2 / (1 + ‖g z‖ ^ 2) ^ 2) =
        (‖g z‖ - ‖g z‖⁻¹) ^ 2 := by
      field_simp [hnr0, hden0]; ring
    rw [← mul_assoc, hscalar]

end ThirdWeierstrass

/-! ### 4. 3D Subspace Reductions and Intended-Domain Non-Vacuity -/

section SubspaceReductionsAndWitnesses

private lemma subspace3_reduction_of_drop_coord {Ω : Set ℂ} (hΩo : IsOpen Ω)
    {X : ℂ → Fin 4 → ℝ} (hX : ContDiffOn ℝ 2 X Ω)
    (hconf : IsConformalSpacelikeOn minkowski31Sign Ω X)
    (hH0 : ∀ z ∈ Ω, surfaceMeanCurvatureVec minkowski31Sign X z = 0)
    (ι : Fin 3 → Fin 4) (ε₃ : Fin 3 → ℝ) (k : Fin 4) (hdrop : ∀ z ∈ Ω, X z k = 0)
    (hiso : ∀ u v : Fin 4 → ℝ, u k = 0 → v k = 0 →
      signedInner ε₃ (fun j ↦ u (ι j)) (fun j ↦ v (ι j)) = minkowski31Inner u v) :
    let X₃ : ℂ → Fin 3 → ℝ := fun z ↦ ![X z (ι 0), X z (ι 1), X z (ι 2)]
    IsConformalSpacelikeOn ε₃ Ω X₃ ∧
      (∀ z ∈ Ω, ∀ v w : ℂ,
        surfaceInducedMetric ε₃ X₃ z v w = surfaceInducedMetric minkowski31Sign X z v w) ∧
      (∀ z ∈ Ω, surfaceMeanCurvatureVec ε₃ X₃ z = 0) := by
  let Lι : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun j ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (ι j)
  let X₃ : ℂ → Fin 3 → ℝ := fun z ↦ ![X z (ι 0), X z (ι 1), X z (ι 2)]
  have hX₃_eq : X₃ = Lι ∘ X := funext fun z ↦ by ext j; fin_cases j <;> rfl
  have hX₃_cd : ContDiffOn ℝ 2 X₃ Ω := hX₃_eq ▸ Lι.contDiff.comp_contDiffOn hX
  have hf1 : ∀ z ∈ Ω, ∀ v : ℂ, fderiv ℝ X₃ z v = Lι (fderiv ℝ X z v) := fun z hz v ↦ by
    have hXd := (hX.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by decide)
    rw [hX₃_eq, (Lι.hasFDerivAt.comp z hXd.hasFDerivAt).fderiv]; rfl
  have hfk : ∀ z ∈ Ω, ∀ v : ℂ, fderiv ℝ X z v k = 0 := fun z hz v ↦ by
    have hev : (fun w ↦ X w k) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hΩo.mem_nhds hz) hdrop
    have hXd := (hX.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by decide)
    have hp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).hasFDerivAt.comp
      z hXd.hasFDerivAt).fderiv
    have h0 : fderiv ℝ (fun w ↦ X w k) z = 0 := by
      rw [hev.fderiv_eq]; ext x; simp
    simpa using congrArg (fun (f : ℂ →L[ℝ] ℝ) ↦ f v) (hp.symm.trans h0)
  have hmet : ∀ z ∈ Ω, ∀ v w : ℂ,
      surfaceInducedMetric ε₃ X₃ z v w = surfaceInducedMetric minkowski31Sign X z v w :=
    fun z hz v w ↦ by
      rw [surfaceInducedMetric_apply, surfaceInducedMetric_apply, hf1 z hz v, hf1 z hz w]
      exact (hiso _ _ (hfk z hz v) (hfk z hz w)).trans (minkowski31Inner_def _ _)
  have hconf_mp := isConformalSpacelikeOn_iff.mp hconf
  have hconf₃ : IsConformalSpacelikeOn ε₃ Ω X₃ :=
    isConformalSpacelikeOn_iff.mpr ⟨hX₃_cd, fun z hz ↦ by
      obtain ⟨hcp, hE⟩ := hconf_mp.2 z hz
      obtain ⟨_, hEG, hF⟩ := isConformalPatchAt_iff.mp hcp
      have hE_eq : surfaceMetricE ε₃ X₃ z = surfaceMetricE minkowski31Sign X z := by
        rw [surfaceMetricE_apply, ← surfaceInducedMetric_apply, hmet z hz 1 1,
          surfaceInducedMetric_apply, ← surfaceMetricE_apply]
      have hG_eq : surfaceMetricG ε₃ X₃ z = surfaceMetricG minkowski31Sign X z := by
        rw [surfaceMetricG_apply, ← surfaceInducedMetric_apply, hmet z hz I I,
          surfaceInducedMetric_apply, ← surfaceMetricG_apply]
      have hF_eq : surfaceMetricF ε₃ X₃ z = surfaceMetricF minkowski31Sign X z := by
        rw [surfaceMetricF_apply, ← surfaceInducedMetric_apply, hmet z hz 1 I,
          surfaceInducedMetric_apply, ← surfaceMetricF_apply]
      refine ⟨isConformalPatchAt_iff.mpr
        ⟨(hX₃_cd.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by decide), ?_, ?_⟩, ?_⟩
      · rw [hE_eq, hG_eq, hEG]
      · rw [hF_eq, hF]
      · rw [hE_eq]; exact hE⟩
  refine ⟨hconf₃, hmet, fun z hz ↦ ?_⟩
  have hXz := hX.contDiffAt (hΩo.mem_nhds hz)
  have hf2 : ∀ v : ℂ, fderiv ℝ (fun w ↦ fderiv ℝ X₃ w v) z v =
      Lι (fderiv ℝ (fun w ↦ fderiv ℝ X w v) z v) := fun v ↦ by
    have hev : (fun w ↦ fderiv ℝ X₃ w v) =ᶠ[𝓝 z] Lι ∘ fun w ↦ fderiv ℝ X w v :=
      Filter.eventuallyEq_of_mem (hΩo.mem_nhds hz) fun w hw ↦ funext fun j ↦ by
        simp [hf1 w hw v, Lι]
    rw [hev.fderiv_eq, (Lι.hasFDerivAt.comp z (hXz.hasFDerivAt_fderiv_apply le_rfl v)).fderiv,
      (hXz.hasFDerivAt_fderiv_apply le_rfl v).fderiv]; rfl
  have hlap4 : fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I =
    0 := by
    have hτ := surfaceTensionVec_eq_inv_smul_laplacian_of_conformal hΩo hX
      (fun w hw ↦ (hconf_mp.2 w hw).1) hz (hconf_mp.2 z hz).2
    have hτ0 : surfaceTensionVec minkowski31Sign X z = 0 := by
      have h := hH0 z hz; rw [surfaceMeanCurvatureVec_def, smul_eq_zero] at h
      exact h.resolve_left (by norm_num)
    rw [hτ0, eq_comm, smul_eq_zero] at hτ
    exact hτ.resolve_left (inv_ne_zero (hconf_mp.2 z hz).2.ne')
  rw [surfaceMeanCurvatureVec_def, surfaceTensionVec_eq_inv_smul_laplacian_of_conformal hΩo hX₃_cd
    (fun w hw ↦ ((isConformalSpacelikeOn_iff.mp hconf₃).2 w hw).1) hz
    ((isConformalSpacelikeOn_iff.mp hconf₃).2 z hz).2, hf2 1, hf2 I, ← map_add, hlap4,
    map_zero, smul_zero, smul_zero]

/-- **3D Lorentzian Kobayashi maximal surface reduction** into `(ℝ_1^3, ![1, 1, -1])`. -/
theorem kobayashi_maximal_reduction_lorentz3 {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {h : ℂ → ℂ} {M N : ℂ → ℝ}
    (hw : IsWeierstrassSecondKind Ω h M N) (hMz : ∀ z ∈ Ω, realWirtingerZ M z = 0) :
    ∃ X : ℂ → Fin 4 → ℝ,
      let X₃ : ℂ → Fin 3 → ℝ := fun z ↦ ![X z 1, X z 2, X z 3]
      (∀ z ∈ Ω, X z 0 = 0) ∧
      IsConformalSpacelikeOn ![1, 1, -1] Ω X₃ ∧
      (∀ z ∈ Ω, ∀ v w : ℂ,
        surfaceInducedMetric ![1, 1, -1] X₃ z v w = surfaceInducedMetric minkowski31Sign X z v w) ∧
      (∀ z ∈ Ω, surfaceMeanCurvatureVec ![1, 1, -1] X₃ z = 0) := by
  obtain ⟨-, -, -, X, hX, hconf, -, hX0, -, hτH, -⟩ := kobayashi_maximal_reduction hΩo hΩs hw hMz
  exact ⟨X, hX0, subspace3_reduction_of_drop_coord hΩo hX hconf (fun z hz ↦ (hτH z hz).2)
    ![1, 2, 3] ![1, 1, -1] 0 hX0 fun u v hu hv ↦ by
      simp [signedInner_apply, Fin.sum_univ_three, minkowski31Inner_apply, hu, hv]; ring⟩

/-- **3D Euclidean minimal surface reduction** into `(ℝ^3, ![1, 1, 1])`. -/
theorem minimal_surface_reduction_euclid3 {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {g : ℂ → ℂ} {A B : ℂ → ℝ}
    (hw : IsWeierstrassThirdKind Ω g A B) (hBz : ∀ z ∈ Ω, realWirtingerZ B z = 0) :
    ∃ X : ℂ → Fin 4 → ℝ,
      let X₃ : ℂ → Fin 3 → ℝ := fun z ↦ ![X z 0, X z 1, X z 2]
      (∀ z ∈ Ω, X z 3 = 0) ∧
      IsConformalSpacelikeOn ![1, 1, 1] Ω X₃ ∧
      (∀ z ∈ Ω, ∀ v w : ℂ,
        surfaceInducedMetric ![1, 1, 1] X₃ z v w = surfaceInducedMetric minkowski31Sign X z v w) ∧
      (∀ z ∈ Ω, surfaceMeanCurvatureVec ![1, 1, 1] X₃ z = 0) := by
  obtain ⟨-, -, -, X, hX, hconf, -, hX3, -, hτH, -⟩ := minimal_surface_reduction hΩo hΩs hw hBz
  exact ⟨X, hX3, subspace3_reduction_of_drop_coord hΩo hX hconf (fun z hz ↦ (hτH z hz).2)
    ![0, 1, 2] ![1, 1, 1] 3 hX3 fun u v hu hv ↦ by
      simp [signedInner_apply, Fin.sum_univ_three, minkowski31Inner_apply, hu, hv]⟩

/-- **3D Lorentzian maximal surface reduction** into `(ℝ_1^3, ![1, 1, -1])`. -/
theorem maximal_surface_reduction_lorentz3 {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {g : ℂ → ℂ} {A B : ℂ → ℝ}
    (hw : IsWeierstrassThirdKind Ω g A B) (hAz : ∀ z ∈ Ω, realWirtingerZ A z = 0) :
    ∃ X : ℂ → Fin 4 → ℝ,
      let X₃ : ℂ → Fin 3 → ℝ := fun z ↦ ![X z 0, X z 1, X z 3]
      (∀ z ∈ Ω, X z 2 = 0) ∧
      IsConformalSpacelikeOn ![1, 1, -1] Ω X₃ ∧
      (∀ z ∈ Ω, ∀ v w : ℂ,
        surfaceInducedMetric ![1, 1, -1] X₃ z v w = surfaceInducedMetric minkowski31Sign X z v w) ∧
      (∀ z ∈ Ω, surfaceMeanCurvatureVec ![1, 1, -1] X₃ z = 0) := by
  obtain ⟨-, -, -, -, X, hX, hconf, -, hX2, -, hτH, -⟩ := maximal_surface_reduction hΩo hΩs hw hAz
  exact ⟨X, hX2, subspace3_reduction_of_drop_coord hΩo hX hconf (fun z hz ↦ (hτH z hz).2)
    ![0, 1, 3] ![1, 1, -1] 2 hX2 fun u v hu hv ↦ by
      simp [signedInner_apply, Fin.sum_univ_three, minkowski31Inner_apply, hu, hv]; ring⟩

/-- **Intended-domain non-vacuity witness on `Ω = Set.univ`:** explicit non-degenerate
Weierstrass data on `Set.univ` for the first, second, and third kinds (with nowhere-vanishing
mean curvature vector for the third-kind immersion), as well as the harmonic reductions to
Kobayashi maximal surfaces in `ℝ_1^3` and minimal/maximal surfaces in `ℝ^3` and `ℝ_1^3`. -/
theorem weierstrassRepresentations_nonvacuity :
    IsOpen (Set.univ : Set ℂ) ∧
    IsSimplyConnected (Set.univ : Set ℂ) ∧
    (∃ (g : ℂ → ℂ) (P Q : ℂ → ℝ), IsWeierstrassFirstKind Set.univ g P Q) ∧
    (∃ (h : ℂ → ℂ) (M N : ℂ → ℝ), IsWeierstrassSecondKind Set.univ h M N) ∧
    (∃ (g : ℂ → ℂ) (A B : ℂ → ℝ) (X : ℂ → Fin 4 → ℝ),
      IsWeierstrassThirdKind Set.univ g A B ∧
      IsConformalSpacelikeOn minkowski31Sign Set.univ X ∧
      IsMarginallyTrappedOn minkowski31Sign Set.univ X ∧
      (∀ z ∈ (Set.univ : Set ℂ), surfaceMeanCurvatureVec minkowski31Sign X z ≠ 0)) ∧
    (∃ (h : ℂ → ℂ) (M N : ℂ → ℝ),
      IsWeierstrassSecondKind Set.univ h M N ∧ ∀ z ∈ (Set.univ : Set ℂ), realWirtingerZ M z = 0) ∧
    (∃ (g : ℂ → ℂ) (A B : ℂ → ℝ),
      IsWeierstrassThirdKind Set.univ g A B ∧ ∀ z ∈ (Set.univ : Set ℂ), realWirtingerZ B z = 0) ∧
    (∃ (g : ℂ → ℂ) (A B : ℂ → ℝ),
      IsWeierstrassThirdKind Set.univ g A B ∧
        ∀ z ∈ (Set.univ : Set ℂ), realWirtingerZ A z = 0) := by
  obtain ⟨ho, hsc, -, ⟨g₁, P₁, Q₁, hw₁, -⟩, ⟨h₂, M₂, N₂, hw₂, -⟩⟩ := integrableSystems_nonvacuity
  have hns_eq : (Complex.normSq : ℂ → ℝ) = fun w ↦ w.re * w.re + w.im * w.im :=
    funext Complex.normSq_apply
  have hns_cd : ContDiff ℝ 2 Complex.normSq :=
    hns_eq ▸ (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hns_d : ∀ z : ℂ, DifferentiableAt ℝ Complex.normSq z :=
    fun _ ↦ hns_cd.contDiffAt.differentiableAt (by decide)
  have hre_cd : ContDiff ℝ 2 Complex.re := Complex.reCLM.contDiff
  have hre_d : ∀ z : ℂ, DifferentiableAt ℝ Complex.re z := fun _ ↦ Complex.reCLM.differentiableAt
  have hre_zz : ∀ z : ℂ, realWirtingerZZBar Complex.re z = 0 := fun z ↦ by
    rw [← wirtingerBarZ_realWirtingerZ, funext realWirtingerZ_reCLM, wirtingerBarZ_const]
  have hw₃ : IsWeierstrassThirdKind Set.univ (fun _ : ℂ ↦ 2)
      (fun z ↦ 3 * Complex.normSq z + z.re) (fun z ↦ 5 * Complex.normSq z) := by
    have hns2 : (Complex.normSq (2 : ℂ) : ℂ) = 4 := by simp; norm_num
    refine ⟨differentiableOn_const 2, fun _ _ ↦ by norm_num,
      ((contDiff_const.mul hns_cd).add hre_cd).contDiffOn, (contDiff_const.mul hns_cd).contDiffOn,
      fun z _ ↦ ?_, fun z _ ↦ ?_⟩
    · rw [realWirtingerZZBar_add ((contDiff_const.mul hns_cd).contDiffAt) hre_cd.contDiffAt,
        realWirtingerZZBar_const_mul, realWirtingerZZBar_const_mul,
        (realWirtingerZZBar_normSq z).2, hre_zz z, hns2]
      push_cast; ring
    · rw [realWirtingerZ_add ((hns_d z).const_mul 3) (hre_d z), realWirtingerZ_const_mul,
        realWirtingerZ_const_mul, (realWirtingerZZBar_normSq z).1, realWirtingerZ_reCLM, hns2]
      intro h0
      rw [show ((-1 + (4 : ℂ)) / (1 + 4)) = ((3 / 5 : ℝ) : ℂ) by norm_num] at h0
      have hr := congrArg Complex.re h0
      simp only [add_re, mul_re, re_ofNat, conj_re, conj_im, zero_mul, sub_zero,
        one_div, inv_re, normSq_ofNat, ofReal_re, ofReal_im] at hr
      linarith
  obtain ⟨X₃, -, hconf₃, hmt₃, -, -, -, -, hτH₃⟩ := exists_marginallyTrapped_thirdKind ho hsc hw₃
  refine ⟨ho, hsc, ⟨g₁, P₁, Q₁, hw₁⟩, ⟨h₂, M₂, N₂, hw₂⟩,
    ⟨_, _, _, X₃, hw₃, hconf₃, hmt₃, fun z _ ↦ ?_⟩,
    ⟨fun _ ↦ 1, fun _ ↦ 0, Complex.re,
      isWeierstrassSecondKind_const_of_harmonic (differentiableOn_const 1) (fun _ _ ↦ one_ne_zero)
        (fun _ _ ↦ by simp) hre_cd.contDiffOn (fun z _ ↦ hre_zz z) (fun z _ ↦ by simp),
      fun z _ ↦ realWirtingerZ_const 0 z⟩,
    ⟨fun _ ↦ 1, Complex.re, fun _ ↦ 0,
      isWeierstrassThirdKind_const_B_of_harmonic (differentiableOn_const 1) (fun _ _ ↦ one_ne_zero)
        hre_cd.contDiffOn (fun z _ ↦ hre_zz z) (fun z _ ↦ by simp),
      fun z _ ↦ realWirtingerZ_const 0 z⟩,
    ⟨fun _ ↦ 2, fun _ ↦ 0, Complex.re,
      isWeierstrassThirdKind_const_A_of_harmonic (differentiableOn_const 2) (fun _ _ ↦ by norm_num)
        (fun _ _ ↦ by simp; norm_num) hre_cd.contDiffOn (fun z _ ↦ hre_zz z)
        (fun z _ ↦ by simp),
      fun z _ ↦ realWirtingerZ_const 0 z⟩⟩
  rw [(hτH₃ z (Set.mem_univ z)).2]
  refine smul_ne_zero ?_ fun hN0 ↦ by
    have h3 := congrFun hN0 3; norm_num [weierstrassGaussMap_apply] at h3
  have hE0 : surfaceMetricE minkowski31Sign X₃ z ≠ 0 :=
    ((isConformalSpacelikeOn_iff.mp hconf₃).2 z (Set.mem_univ z)).2.ne'
  rw [realWirtingerZZBar_const_mul, (realWirtingerZZBar_normSq z).2]
  simp only [ofReal_ofNat, mul_one, re_ofNat, ne_eq, div_eq_zero_iff, mul_eq_zero]
  push Not
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, hE0⟩
  linarith [Complex.normSq_nonneg ((2 : ℂ))]

end SubspaceReductionsAndWitnesses

end Papers.arxiv_2202_09800
