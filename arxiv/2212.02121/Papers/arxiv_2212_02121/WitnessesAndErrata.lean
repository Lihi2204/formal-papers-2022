module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ayatola Dramé, Ameth Ndiaye,
   Abdoul Salam Diallo, "2-Ruled Hypersurfaces in a Walker 4-Manifold", arXiv:2212.02121,
   https://arxiv.org/abs/2212.02121, DOI: https://doi.org/10.22190/FUMI221202005D. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02121.MeanCurvature
public import Papers.arxiv_2212_02121.LaplaceBeltrami

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Walker Manifold Witnesses, Laplace-Beltrami Witnesses, and Non-Flatness Counterexamples

This module serves two verification purposes on strict Walker `4`-manifolds `(ℝ⁴, g_f)`:

1. **Intended-domain non-vacuity (`CurvedWalkerWitnesses`)**:
   - Certifies that `(ℝ⁴, g_{u₃ u₄})` with `f(u₃, u₄) = u₃ * u₄` (`f₃ = u₄`, `f₄ = u₃`) is a
     genuine smooth four-dimensional Walker manifold (`curvedWalker_isWalkerFourManifold`).
   - Constructs explicit non-degenerate, non-flat `2`-ruled hypersurfaces of type-1, type-2, and
     type-3 on `(ℝ⁴, g_{u₃ u₄})` (`det[g_{ij}] ≠ 0`, `A ≠ 0`, `K_f ≠ 0`, with orthogonal directors
     `e = 0` for type-1 and type-2).
   - Instantiates the minimality and Laplace-Beltrami operator theorems for orthogonal type-1
     (`type1_orth_laplace_witness`, with `det[g_{ij}] < 0`), orthogonal type-2
     (`type2_orth_laplace_witness`, with `det[g_{ij}] > 0`), and curved non-orthogonal type-3
     (`curvedType3_laplace_witness`, on an explicit open box `U ⊂ ℝ³`).
2. **Non-flatness counterexamples (`NonFlatnessCounterexamples`)**: For the non-constant Walker
   metric `f(u₃, u₄) = u₃ + u₄` (`f₃ = 1`, `f₄ = 1`), constructs explicit non-degenerate `2`-ruled
   hypersurfaces of type-1, type-2, and type-3 (`det[g_{ij}] ≠ 0` and `A ≠ 0` everywhere on `ℝ³`)
   that are everywhere **flat** (`det[h_{ij}] = 0` and `K_f = 0`), disproving the unconditional
   non-flatness assertions of Theorems 3.2, 3.7, and 3.12 in `arXiv:2212.02121` (see
   `Papers/arxiv-2212.02121/README.md`, `## Formalization Notes`).

## Main declarations

- `Papers.«arxiv-2212.02121».curvedWalkerF`,
  `Papers.«arxiv-2212.02121».contDiffOn_curvedWalkerF`,
  `Papers.«arxiv-2212.02121».curvedWalker_isWalkerFourManifold`
- `Papers.«arxiv-2212.02121».curvedType1_nondegenerate_and_nonflat`,
  `Papers.«arxiv-2212.02121».curvedType2_nondegenerate_and_nonflat`,
  `Papers.«arxiv-2212.02121».curvedType3_nondegenerate_and_nonflat`
- `Papers.«arxiv-2212.02121».type1_orth_laplace_witness`,
  `Papers.«arxiv-2212.02121».type2_orth_laplace_witness`,
  `Papers.«arxiv-2212.02121».curvedType3_laplace_witness`
- `Papers.«arxiv-2212.02121».linearWalkerF`,
  `Papers.«arxiv-2212.02121».counterexample_theorem3_2_flat_nonconst`,
  `Papers.«arxiv-2212.02121».counterexample_theorem3_7_flat_nonconst`,
  `Papers.«arxiv-2212.02121».counterexample_theorem3_12_flat_nonconst`,
  `Papers.«arxiv-2212.02121».not_all_type1_nonflat`,
  `Papers.«arxiv-2212.02121».not_all_type2_nonflat`,
  `Papers.«arxiv-2212.02121».not_all_type3_nonflat`,
  `Papers.«arxiv-2212.02121».cubicWalkerF`,
  `Papers.«arxiv-2212.02121».contDiffOn_cubicWalkerF`,
  `Papers.«arxiv-2212.02121».walkerF3_cubicWalkerF`,
  `Papers.«arxiv-2212.02121».walkerF4_cubicWalkerF`,
  `Papers.«arxiv-2212.02121».nonflat_hypotheses_nonvacuous`,
  `Papers.«arxiv-2212.02121».nonflat_type2_hypotheses_nonvacuous`,
  `Papers.«arxiv-2212.02121».nonflat_type3_hypotheses_nonvacuous`,
  `Papers.«arxiv-2212.02121».type3_orth_hypotheses_nonvacuous`
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff Matrix

namespace Papers.arxiv_2212_02121

section CurvedWalkerWitnesses

private lemma hasDerivAt_fin4 {γ : ℝ → Fin 4 → ℝ} {v : Fin 4 → ℝ} {t : ℝ}
    (h : ∀ i : Fin 4, HasDerivAt (fun s ↦ γ s i) (v i) t) :
    HasDerivAt γ v t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  convert hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt using 1
  ext c; simp

/-- Non-constant curved Walker warping function `f(u₃, u₄) = u₃ * u₄` (`f₃ = u₄`, `f₄ = u₃`). -/
def curvedWalkerF (u₃ u₄ : ℝ) : ℝ := u₃ * u₄

/-- Smoothness of `curvedWalkerF (u₃, u₄) = u₃ * u₄` on all of `ℝ⁴`. -/
theorem contDiffOn_curvedWalkerF :
    ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ curvedWalkerF (x 2) (x 3))
      (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)) := by
  change ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 2 * x 3) Set.univ
  fun_prop

/-- **Walker Manifold Witness**: `(ℝ⁴, g_{u₃ u₄})` with `f(u₃, u₄) = u₃ * u₄` is a genuine
smooth four-dimensional Walker manifold (`PseudoRiemannian.IsWalkerFourManifold`). -/
theorem curvedWalker_isWalkerFourManifold :
    PseudoRiemannian.IsWalkerFourManifold
      (walkerManifoldMetric ⊤ curvedWalkerF contDiffOn_curvedWalkerF) :=
  isWalkerFourManifold_walkerManifoldMetric ⊤ curvedWalkerF contDiffOn_curvedWalkerF

private lemma walkerF3_curvedWalkerF (x : Fin 4 → ℝ) : walkerF3 curvedWalkerF x = x 3 := by
  rw [walkerF3_def]
  have hd : HasDerivAt (fun t ↦ curvedWalkerF t (x 3)) (1 * x 3) (x 2) :=
    (hasDerivAt_id' (x 2)).mul_const (x 3)
  simpa using hd.deriv

private lemma walkerF4_curvedWalkerF (x : Fin 4 → ℝ) : walkerF4 curvedWalkerF x = x 2 := by
  rw [walkerF4_def]
  have hd : HasDerivAt (fun t ↦ curvedWalkerF (x 2) t) (x 2 * 1) (x 3) :=
    (hasDerivAt_id' (x 3)).const_mul (x 2)
  simpa using hd.deriv

/-- Base curve `α(t) = (t², 0, 1 + t, 1 + 3t)` for curved type-1 and type-2 witnesses. -/
def curvedWitnessAlpha12 (t : ℝ) : Fin 4 → ℝ
  | 0 => t ^ 2
  | 1 => 0
  | 2 => 1 + t
  | 3 => 1 + 3 * t

/-- Type-1 spacelike director `β(t) = (1, 0, 1/2, 0)` (`g_f(β, β) = 1`). -/
def curvedWitnessBeta1 (_t : ℝ) : Fin 4 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 1 / 2
  | 3 => 0

/-- Type-1 spacelike director `γ(t) = (-1/2, 1, 0, 1/2)` (`g_f(γ, γ) = 1`, `g_f(β, γ) = 0` at
`f = 1`). -/
def curvedWitnessGamma1 (_t : ℝ) : Fin 4 → ℝ
  | 0 => -(1 / 2 : ℝ)
  | 1 => 1
  | 2 => 0
  | 3 => 1 / 2

private lemma deriv_curvedWitnessAlpha12 (t : ℝ) :
    deriv curvedWitnessAlpha12 t = fun i : Fin 4 ↦
      match i with | 0 => 2 * t | 1 => 0 | 2 => 1 | 3 => 3 := by
  have hd : HasDerivAt curvedWitnessAlpha12
      (fun i : Fin 4 ↦ match i with | 0 => 2 * t | 1 => 0 | 2 => 1 | 3 => 3) t := by
    refine hasDerivAt_fin4 fun i ↦ ?_
    fin_cases i <;> dsimp only [curvedWitnessAlpha12]
    · simpa using (hasDerivAt_pow 2 t)
    · exact hasDerivAt_const t (0 : ℝ)
    · simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
    · simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul (3 : ℝ))
  exact hd.deriv

private lemma deriv2_curvedWitnessAlpha12 (t : ℝ) :
    deriv (deriv curvedWitnessAlpha12) t = fun i : Fin 4 ↦
      match i with | 0 => 2 | _ => 0 := by
  have hfun : deriv curvedWitnessAlpha12 = fun s (i : Fin 4) ↦
      match i with | 0 => 2 * s | 1 => 0 | 2 => 1 | 3 => 3 := by
    ext s i; exact congr_fun (deriv_curvedWitnessAlpha12 s) i
  rw [hfun]
  have hd : HasDerivAt (fun s (i : Fin 4) ↦
      match i with | 0 => 2 * s | 1 => 0 | 2 => 1 | 3 => 3)
      (fun i : Fin 4 ↦ match i with | 0 => 2 | _ => 0) t := by
    refine hasDerivAt_fin4 fun i ↦ ?_
    fin_cases i <;> dsimp only
    · simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)
    · exact hasDerivAt_const t (1 : ℝ)
    · exact hasDerivAt_const t (3 : ℝ)
  exact hd.deriv

private lemma contDiff_curvedWitnessAlpha12 : ContDiff ℝ 3 curvedWitnessAlpha12 := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i <;> dsimp only [curvedWitnessAlpha12] <;> fun_prop

private lemma contDiff_constVec (v : Fin 4 → ℝ) : ContDiff ℝ 3 (fun _ : ℝ ↦ v) :=
  contDiff_const

private lemma deriv_curvedWitnessBeta1 (t : ℝ) : deriv curvedWitnessBeta1 t = 0 :=
  deriv_const t _

private lemma deriv_curvedWitnessGamma1 (t : ℝ) : deriv curvedWitnessGamma1 t = 0 :=
  deriv_const t _

/-- **Curved-Walker Type-1 Witness**: on `(ℝ⁴, g_{u₃ u₄})`, the `2`-ruled hypersurface with
`α(t) = (t², 0, 1 + t, 1 + 3t)`, `β(t) = (1, 0, 1/2, 0)`, `γ(t) = (-1/2, 1, 0, 1/2)` is of
type-1 on `ℝ³`, has orthogonal directors at `u = 0` (`e = 0`), is non-degenerate at `u = 0`
(`det[g_{ij}] = -37/4 ≠ 0`, `A = √37 / 2 ≠ 0`), and has nonzero Gaussian curvature `K_f ≠ 0`. -/
theorem curvedType1_nondegenerate_and_nonflat :
    IsTwoRuledType1 curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1
        Set.univ ∧
      ruledEInner curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 0 = 0 ∧
      IsNonDegenerateWalkerAt curvedWalkerF
        (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1) 0 ∧
      ruledNormFactor curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 0 ≠
        0 ∧
      walkerGaussCurv curvedWalkerF
        (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1) 0 ≠ 0 := by
  have ht1 : IsTwoRuledType1 curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta1
      curvedWitnessGamma1 Set.univ := by
    refine ⟨fun _ _ ↦ contDiff_curvedWitnessAlpha12.contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt, fun u _ ↦ ?_⟩
    simp [walkerBilin_self, curvedWitnessAlpha12, curvedWitnessBeta1,
      curvedWitnessGamma1, curvedWalkerF]
  have hdetg : (walkerFirstFundForm curvedWalkerF
      (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1) 0).det =
      -(37 / 4 : ℝ) := by
    rw [det_walkerFirstFundForm_type1 curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta1
      curvedWitnessGamma1 ht1 (Set.mem_univ 0)]
    simp [ruledDetType1_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def, ruledE_def,
      ruledF_def, deriv_curvedWitnessAlpha12, curvedWitnessAlpha12, curvedWitnessBeta1,
      curvedWitnessGamma1, curvedWalkerF]
    norm_num
  have hA : ruledNormFactor curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta1
      curvedWitnessGamma1 0 = Real.sqrt 37 / 2 := by
    have h1 :
        |2 * ruledG1 curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 0 *
          ruledG3 curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 0 +
        2 * ruledG2 curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 0 *
          ruledG4 curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 0 +
        2 * curvedWalkerF
          (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 0 2)
          (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 0 3) *
        ruledG3 curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 0 *
        ruledG4 curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 0| =
        37 / 2 ^ 2 := by
      simp [ruledG1_def, ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def,
        deriv_curvedWitnessAlpha12, curvedWitnessAlpha12, curvedWitnessBeta1, curvedWitnessGamma1,
        curvedWalkerF]
      norm_num
    rw [ruledNormFactor_def]; dsimp only
    rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hdeth : (walkerSecondFundForm curvedWalkerF
      (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1) 0).det ≠ 0 := by
    rw [walkerSecondFundForm_twoRuledMap curvedWalkerF
      ((ht1.1 _ (Set.mem_univ 0)).of_le (by decide))
      ((ht1.2.1 _ (Set.mem_univ 0)).of_le (by decide))
      ((ht1.2.2.1 _ (Set.mem_univ 0)).of_le (by decide)),
      Matrix.det_fin_three]
    simp [ruledH11_def, ruledH12_def, ruledH13_def, ruledH22_def, ruledH23_def, ruledH33_def,
      ruledNormalVec_def, hA, walkerF3_curvedWalkerF, walkerF4_curvedWalkerF, walkerBilin_eq,
      deriv_curvedWitnessAlpha12, deriv2_curvedWitnessAlpha12, deriv_curvedWitnessBeta1,
      deriv_curvedWitnessGamma1, ruledG1_def, ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def,
      curvedWitnessAlpha12, curvedWitnessBeta1, curvedWitnessGamma1, curvedWalkerF]
    have hsq : Real.sqrt 37 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsq]; norm_num
  refine ⟨ht1, ?_, ?_, ?_, ?_⟩
  · simp [ruledEInner_def, curvedWitnessAlpha12, curvedWitnessBeta1, curvedWitnessGamma1,
      curvedWalkerF]
  · rw [IsNonDegenerateWalkerAt_def, hdetg]; norm_num
  · rw [hA]; exact div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num)
  · rw [walkerGaussCurv_def, div_ne_zero_iff]; exact ⟨hdeth, by rw [hdetg]; norm_num⟩

/-- Type-2 timelike director `β(t) = (-1, 0, 1/2, 0)` (`g_f(β, β) = -1`). -/
def curvedWitnessBeta2 (_t : ℝ) : Fin 4 → ℝ
  | 0 => -1
  | 1 => 0
  | 2 => 1 / 2
  | 3 => 0

/-- Type-2 timelike director `γ(t) = (-1/2, -1, 0, 1/2)` (`g_f(γ, γ) = -1`, `g_f(β, γ) = 0` at
`f = 1`). -/
def curvedWitnessGamma2 (_t : ℝ) : Fin 4 → ℝ
  | 0 => -(1 / 2 : ℝ)
  | 1 => -1
  | 2 => 0
  | 3 => 1 / 2

private lemma deriv_curvedWitnessBeta2 (t : ℝ) : deriv curvedWitnessBeta2 t = 0 :=
  deriv_const t _

private lemma deriv_curvedWitnessGamma2 (t : ℝ) : deriv curvedWitnessGamma2 t = 0 :=
  deriv_const t _

/-- **Curved-Walker Type-2 Witness**: on `(ℝ⁴, g_{u₃ u₄})`, the `2`-ruled hypersurface with
`α(t) = (t², 0, 1 + t, 1 + 3t)`, `β(t) = (-1, 0, 1/2, 0)`, `γ(t) = (-1/2, -1, 0, 1/2)` is of
type-2 on `ℝ³`, has orthogonal directors at `u = 0` (`e = 0`), is non-degenerate at `u = 0`
(`det[g_{ij}] = 61/4 ≠ 0`, `A = √61 / 2 ≠ 0`), and has nonzero Gaussian curvature `K_f ≠ 0`. -/
theorem curvedType2_nondegenerate_and_nonflat :
    IsTwoRuledType2 curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2
        Set.univ ∧
      ruledEInner curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 0 = 0 ∧
      IsNonDegenerateWalkerAt curvedWalkerF
        (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2) 0 ∧
      ruledNormFactor curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 0 ≠
        0 ∧
      walkerGaussCurv curvedWalkerF
        (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2) 0 ≠ 0 := by
  have ht2 : IsTwoRuledType2 curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta2
      curvedWitnessGamma2 Set.univ := by
    refine ⟨fun _ _ ↦ contDiff_curvedWitnessAlpha12.contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt, fun u _ ↦ ?_⟩
    simp [walkerBilin_self, curvedWitnessAlpha12, curvedWitnessBeta2,
      curvedWitnessGamma2, curvedWalkerF]
  have hdetg : (walkerFirstFundForm curvedWalkerF
      (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2) 0).det =
      61 / 4 := by
    rw [det_walkerFirstFundForm_type2 curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta2
      curvedWitnessGamma2 ht2 (Set.mem_univ 0)]
    simp [ruledDetType2_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def, ruledE_def,
      ruledF_def, deriv_curvedWitnessAlpha12, curvedWitnessAlpha12, curvedWitnessBeta2,
      curvedWitnessGamma2, curvedWalkerF]
    norm_num
  have hA : ruledNormFactor curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta2
      curvedWitnessGamma2 0 = Real.sqrt 61 / 2 := by
    have h1 :
        |2 * ruledG1 curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 0 *
          ruledG3 curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 0 +
        2 * ruledG2 curvedWalkerF curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 0 *
          ruledG4 curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 0 +
        2 * curvedWalkerF
          (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 0 2)
          (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 0 3) *
        ruledG3 curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 0 *
        ruledG4 curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 0| =
        61 / 2 ^ 2 := by
      simp [ruledG1_def, ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def,
        deriv_curvedWitnessAlpha12, curvedWitnessAlpha12, curvedWitnessBeta2, curvedWitnessGamma2,
        curvedWalkerF]
      norm_num
    rw [ruledNormFactor_def]; dsimp only
    rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hdeth : (walkerSecondFundForm curvedWalkerF
      (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2) 0).det ≠ 0 := by
    rw [walkerSecondFundForm_twoRuledMap curvedWalkerF
      ((ht2.1 _ (Set.mem_univ 0)).of_le (by decide))
      ((ht2.2.1 _ (Set.mem_univ 0)).of_le (by decide))
      ((ht2.2.2.1 _ (Set.mem_univ 0)).of_le (by decide)),
      Matrix.det_fin_three]
    simp [ruledH11_def, ruledH12_def, ruledH13_def, ruledH22_def, ruledH23_def, ruledH33_def,
      ruledNormalVec_def, hA, walkerF3_curvedWalkerF, walkerF4_curvedWalkerF, walkerBilin_eq,
      deriv_curvedWitnessAlpha12, deriv2_curvedWitnessAlpha12, deriv_curvedWitnessBeta2,
      deriv_curvedWitnessGamma2, ruledG1_def, ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def,
      curvedWitnessAlpha12, curvedWitnessBeta2, curvedWitnessGamma2, curvedWalkerF]
    have hsq : Real.sqrt 61 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsq]; norm_num
  refine ⟨ht2, ?_, ?_, ?_, ?_⟩
  · simp [ruledEInner_def, curvedWitnessAlpha12, curvedWitnessBeta2, curvedWitnessGamma2,
      curvedWalkerF]
  · rw [IsNonDegenerateWalkerAt_def, hdetg]; norm_num
  · rw [hA]; exact div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num)
  · rw [walkerGaussCurv_def, div_ne_zero_iff]; exact ⟨hdeth, by rw [hdetg]; norm_num⟩

/-- Base curve `α(t) = (t + t², t, 1 + 2t, 1 + t)` for the curved type-3 witness. -/
def curvedWitnessAlpha3 (t : ℝ) : Fin 4 → ℝ
  | 0 => t + t ^ 2
  | 1 => t
  | 2 => 1 + 2 * t
  | 3 => 1 + t

/-- Type-3 null director `β(t) = (-1, 0, 1, 1)` (`g_f(β, β) = 0` when `f = 1`). -/
def curvedWitnessBeta3 (_t : ℝ) : Fin 4 → ℝ
  | 0 => -1
  | 1 => 0
  | 2 => 1
  | 3 => 1

/-- Type-3 null director `γ(t) = (0, 0, 0, 1)` (`g_f(γ, γ) = 0` identically). -/
def curvedWitnessGamma3 (_t : ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1

private lemma deriv_curvedWitnessAlpha3 (t : ℝ) :
    deriv curvedWitnessAlpha3 t = fun i : Fin 4 ↦
      match i with | 0 => 1 + 2 * t | 1 => 1 | 2 => 2 | 3 => 1 := by
  have hd : HasDerivAt curvedWitnessAlpha3
      (fun i : Fin 4 ↦ match i with | 0 => 1 + 2 * t | 1 => 1 | 2 => 2 | 3 => 1) t := by
    refine hasDerivAt_fin4 fun i ↦ ?_
    fin_cases i <;> dsimp only [curvedWitnessAlpha3]
    · simpa using (hasDerivAt_id' t).fun_add (hasDerivAt_pow 2 t)
    · exact hasDerivAt_id' t
    · simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul (2 : ℝ))
    · simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
  exact hd.deriv

private lemma deriv2_curvedWitnessAlpha3 (t : ℝ) :
    deriv (deriv curvedWitnessAlpha3) t = fun i : Fin 4 ↦
      match i with | 0 => 2 | _ => 0 := by
  have hfun : deriv curvedWitnessAlpha3 = fun s (i : Fin 4) ↦
      match i with | 0 => 1 + 2 * s | 1 => 1 | 2 => 2 | 3 => 1 := by
    ext s i; exact congr_fun (deriv_curvedWitnessAlpha3 s) i
  rw [hfun]
  have hd : HasDerivAt (fun s (i : Fin 4) ↦
      match i with | 0 => 1 + 2 * s | 1 => 1 | 2 => 2 | 3 => 1)
      (fun i : Fin 4 ↦ match i with | 0 => 2 | _ => 0) t := by
    refine hasDerivAt_fin4 fun i ↦ ?_
    fin_cases i <;> dsimp only
    · simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul (2 : ℝ))
    · exact hasDerivAt_const t (1 : ℝ)
    · exact hasDerivAt_const t (2 : ℝ)
    · exact hasDerivAt_const t (1 : ℝ)
  exact hd.deriv

private lemma contDiff_curvedWitnessAlpha3 : ContDiff ℝ 3 curvedWitnessAlpha3 := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i <;> dsimp only [curvedWitnessAlpha3] <;> fun_prop

private lemma deriv_curvedWitnessBeta3 (t : ℝ) : deriv curvedWitnessBeta3 t = 0 :=
  deriv_const t _

private lemma deriv_curvedWitnessGamma3 (t : ℝ) : deriv curvedWitnessGamma3 t = 0 :=
  deriv_const t _

/-- **Curved-Walker Type-3 Witness**: on `(ℝ⁴, g_{u₃ u₄})`, the `2`-ruled hypersurface with
`α(t) = (t + t², t, 1 + 2t, 1 + t)`, `β(t) = (-1, 0, 1, 1)`, `γ(t) = (0, 0, 0, 1)` is of
type-3 on the locus `{u | (1 + 2 u₁ + u₂) * (1 + u₁ + u₂ + u₃) = 1}`, is non-degenerate at
`u = 0` (`det[g_{ij}] = 8 ≠ 0`, `A = √8 ≠ 0`), and has nonzero Gaussian curvature `K_f ≠ 0`. -/
theorem curvedType3_nondegenerate_and_nonflat :
    let U : Set (Fin 3 → ℝ) := {u |
      curvedWalkerF (twoRuledMap curvedWitnessAlpha3 curvedWitnessBeta3 curvedWitnessGamma3 u 2)
        (twoRuledMap curvedWitnessAlpha3 curvedWitnessBeta3 curvedWitnessGamma3 u 3) = 1}
    IsTwoRuledType3 curvedWalkerF curvedWitnessAlpha3 curvedWitnessBeta3 curvedWitnessGamma3 U ∧
      (0 : Fin 3 → ℝ) ∈ U ∧
      IsNonDegenerateWalkerAt curvedWalkerF
        (twoRuledMap curvedWitnessAlpha3 curvedWitnessBeta3 curvedWitnessGamma3) 0 ∧
      ruledNormFactor curvedWalkerF curvedWitnessAlpha3 curvedWitnessBeta3 curvedWitnessGamma3 0 ≠
        0 ∧
      walkerGaussCurv curvedWalkerF
        (twoRuledMap curvedWitnessAlpha3 curvedWitnessBeta3 curvedWitnessGamma3) 0 ≠ 0 := by
  intro U
  have h0U : (0 : Fin 3 → ℝ) ∈ U := by
    simp [U, curvedWitnessAlpha3, curvedWitnessBeta3, curvedWitnessGamma3, curvedWalkerF]
  have ht3 : IsTwoRuledType3 curvedWalkerF curvedWitnessAlpha3 curvedWitnessBeta3
      curvedWitnessGamma3 U := by
    refine ⟨fun _ _ ↦ contDiff_curvedWitnessAlpha3.contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt, fun u hu ↦ ?_⟩
    simp only [U, Set.mem_ofPred_eq, twoRuledMap_apply, curvedWitnessBeta3,
      curvedWitnessGamma3, mul_one, mul_zero, add_zero, add_assoc] at hu
    simp [walkerBilin_self, curvedWitnessBeta3, curvedWitnessGamma3, add_assoc, hu]
  have hdetg : (walkerFirstFundForm curvedWalkerF
      (twoRuledMap curvedWitnessAlpha3 curvedWitnessBeta3 curvedWitnessGamma3) 0).det = 8 := by
    rw [det_walkerFirstFundForm_type3 curvedWalkerF curvedWitnessAlpha3 curvedWitnessBeta3
      curvedWitnessGamma3 ht3 h0U]
    simp [ruledDetType3_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def, ruledE_def,
      ruledF_def, deriv_curvedWitnessAlpha3, curvedWitnessAlpha3, curvedWitnessBeta3,
      curvedWitnessGamma3, curvedWalkerF]
    norm_num
  have hA : ruledNormFactor curvedWalkerF curvedWitnessAlpha3 curvedWitnessBeta3
      curvedWitnessGamma3 0 = Real.sqrt 8 := by
    have h1 :
        |2 * ruledG1 curvedWalkerF curvedWitnessAlpha3 curvedWitnessBeta3 curvedWitnessGamma3 0 *
          ruledG3 curvedWitnessAlpha3 curvedWitnessBeta3 curvedWitnessGamma3 0 +
        2 * ruledG2 curvedWalkerF curvedWitnessAlpha3 curvedWitnessBeta3 curvedWitnessGamma3 0 *
          ruledG4 curvedWitnessAlpha3 curvedWitnessBeta3 curvedWitnessGamma3 0 +
        2 * curvedWalkerF
          (twoRuledMap curvedWitnessAlpha3 curvedWitnessBeta3 curvedWitnessGamma3 0 2)
          (twoRuledMap curvedWitnessAlpha3 curvedWitnessBeta3 curvedWitnessGamma3 0 3) *
        ruledG3 curvedWitnessAlpha3 curvedWitnessBeta3 curvedWitnessGamma3 0 *
        ruledG4 curvedWitnessAlpha3 curvedWitnessBeta3 curvedWitnessGamma3 0| = 8 := by
      simp [ruledG1_def, ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def,
        deriv_curvedWitnessAlpha3, curvedWitnessAlpha3, curvedWitnessBeta3, curvedWitnessGamma3,
        curvedWalkerF]
      norm_num
    rw [ruledNormFactor_def]; dsimp only; rw [h1]
  have hdeth : (walkerSecondFundForm curvedWalkerF
      (twoRuledMap curvedWitnessAlpha3 curvedWitnessBeta3 curvedWitnessGamma3) 0).det ≠ 0 := by
    rw [walkerSecondFundForm_twoRuledMap curvedWalkerF
      ((ht3.1 _ h0U).of_le (by decide))
      ((ht3.2.1 _ h0U).of_le (by decide))
      ((ht3.2.2.1 _ h0U).of_le (by decide)),
      Matrix.det_fin_three]
    simp [ruledH11_def, ruledH12_def, ruledH13_def, ruledH22_def, ruledH23_def, ruledH33_def,
      ruledNormalVec_def, hA, walkerF3_curvedWalkerF, walkerF4_curvedWalkerF, walkerBilin_eq,
      deriv_curvedWitnessAlpha3, deriv2_curvedWitnessAlpha3, deriv_curvedWitnessBeta3,
      deriv_curvedWitnessGamma3, ruledG1_def, ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def,
      curvedWitnessAlpha3, curvedWitnessBeta3, curvedWitnessGamma3, curvedWalkerF]
    have hsq : Real.sqrt 8 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsq]; norm_num
  refine ⟨ht3, h0U, ?_, ?_, ?_⟩
  · rw [IsNonDegenerateWalkerAt_def, hdetg]; norm_num
  · rw [hA]; exact Real.sqrt_ne_zero'.mpr (by norm_num)
  · rw [walkerGaussCurv_def, div_ne_zero_iff]; exact ⟨hdeth, by rw [hdetg]; norm_num⟩

private lemma deriv_diagLine (t : ℝ) :
    deriv (fun (s : ℝ) (_ : Fin 4) ↦ s) t = fun _ ↦ (1 : ℝ) := by
  have hd : HasDerivAt (fun (s : ℝ) (_ : Fin 4) ↦ s) (fun _ : Fin 4 ↦ (1 : ℝ)) t :=
    hasDerivAt_fin4 fun _ ↦ hasDerivAt_id' t
  exact hd.deriv

private lemma deriv2_diagLine (t : ℝ) :
    deriv (deriv (fun (s : ℝ) (_ : Fin 4) ↦ s)) t = 0 := by
  have hfun : deriv (fun (s : ℝ) (_ : Fin 4) ↦ s) = fun _ (_ : Fin 4) ↦ (1 : ℝ) := by
    ext s i; exact congr_fun (deriv_diagLine s) i
  rw [hfun, deriv_const]

private lemma contDiff_diagLine : ContDiff ℝ 3 (fun (s : ℝ) (_ : Fin 4) ↦ s) :=
  contDiff_pi.mpr fun _ ↦ contDiff_id

private lemma deriv2_const_fn {g : ℝ → Fin 4 → ℝ} (hg : ∀ s, deriv g s = 0) (t : ℝ) :
    deriv (deriv g) t = 0 := by
  have hfun : deriv g = fun _ : ℝ ↦ (0 : Fin 4 → ℝ) := funext hg
  rw [hfun, deriv_const]

/-- **Orthogonal Type-1 Minimal & Laplace-Beltrami Witness**: on `(ℝ⁴, g₁)` with `f = 1`,
`α(t) = (t, t, t, t)`, `β(t) = (1, 0, 1/2, 0)`, and `γ(t) = (-1/2, 1, 0, 1/2)`, the hypersurface is
of type-1 on `ℝ³`, has orthogonal directors (`e = 0`), satisfies `det[g_{ij}] = -1/4 < 0`,
instantiates `walkerLaplaceBeltrami_type1_orth` at `u = 0`, and is minimal on `ℝ³`. -/
theorem type1_orth_laplace_witness :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let α : ℝ → Fin 4 → ℝ := fun t _ ↦ t
    IsTwoRuledType1 f α curvedWitnessBeta1 curvedWitnessGamma1 Set.univ ∧
      IsOrthogonalDirectors f α curvedWitnessBeta1 curvedWitnessGamma1 Set.univ ∧
      ruledDetType1 f α curvedWitnessBeta1 curvedWitnessGamma1 0 < 0 ∧
      ruledDetType1 f α curvedWitnessBeta1 curvedWitnessGamma1 0 ≠ 0 ∧
      (∀ coord : Fin 4,
        walkerLaplaceBeltrami f (twoRuledMap α curvedWitnessBeta1 curvedWitnessGamma1)
          (fun w ↦ twoRuledMap α curvedWitnessBeta1 curvedWitnessGamma1 w coord) 0 =
        ruledLaplaceType1OrthComp f α curvedWitnessBeta1 curvedWitnessGamma1 0 coord) ∧
      IsMinimalWalkerHypersurfaceOn f
        (twoRuledMap α curvedWitnessBeta1 curvedWitnessGamma1) Set.univ := by
  intro f α
  have ht1 : IsTwoRuledType1 f α curvedWitnessBeta1 curvedWitnessGamma1 Set.univ := by
    refine ⟨fun _ _ ↦ contDiff_diagLine.contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt, fun u _ ↦ ?_⟩
    simp [f, walkerBilin_self, curvedWitnessBeta1, curvedWitnessGamma1]
  have horth : IsOrthogonalDirectors f α curvedWitnessBeta1 curvedWitnessGamma1 Set.univ := by
    intro u _
    simp [f, walkerBilin_eq, curvedWitnessBeta1, curvedWitnessGamma1]
  have hdet_eq : ∀ u : Fin 3 → ℝ,
      ruledDetType1 f α curvedWitnessBeta1 curvedWitnessGamma1 u = -(1 / 4 : ℝ) := fun u ↦ by
    simp [f, α, ruledDetType1_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def,
      ruledE_def, ruledF_def, deriv_diagLine, deriv_curvedWitnessBeta1,
      deriv_curvedWitnessGamma1, curvedWitnessBeta1, curvedWitnessGamma1]
    norm_num
  have hneg : ruledDetType1 f α curvedWitnessBeta1 curvedWitnessGamma1 0 < 0 := by
    rw [hdet_eq]; norm_num
  have hne : ruledDetType1 f α curvedWitnessBeta1 curvedWitnessGamma1 0 ≠ 0 := hneg.ne
  have hlap : ∀ coord : Fin 4,
      walkerLaplaceBeltrami f (twoRuledMap α curvedWitnessBeta1 curvedWitnessGamma1)
        (fun w ↦ twoRuledMap α curvedWitnessBeta1 curvedWitnessGamma1 w coord) 0 =
      ruledLaplaceType1OrthComp f α curvedWitnessBeta1 curvedWitnessGamma1 0 coord :=
    fun coord ↦ walkerLaplaceBeltrami_type1_orth f α curvedWitnessBeta1 curvedWitnessGamma1
      coord isOpen_univ ht1 horth (Set.mem_univ 0) hne (differentiableAt_const (1 : ℝ))
  have hmin : IsMinimalWalkerHypersurfaceOn f
      (twoRuledMap α curvedWitnessBeta1 curvedWitnessGamma1) Set.univ := by
    rw [isMinimalWalkerHypersurfaceOn_type1_orth_iff f α curvedWitnessBeta1 curvedWitnessGamma1
      ht1 horth (fun u _ ↦ by rw [hdet_eq]; norm_num)]
    intro u _
    rw [ruledMeanNumerType1Orth_def]
    simp [ruledUnnormH11_def, ruledUnnormH12_def, ruledUnnormH13_def, ruledUnnormH22_def,
      ruledUnnormH23_def, ruledUnnormH33_def, f, α, walkerF3_def, walkerF4_def, deriv2_diagLine,
      deriv_curvedWitnessBeta1, deriv_curvedWitnessGamma1,
      deriv2_const_fn deriv_curvedWitnessBeta1, deriv2_const_fn deriv_curvedWitnessGamma1]
  exact ⟨ht1, horth, hneg, hne, hlap, hmin⟩

/-- **Orthogonal Type-2 Minimal & Laplace-Beltrami Witness**: on `(ℝ⁴, g₁)` with `f = 1`,
`α(t) = (t, t, t, t)`, `β(t) = (-1, 0, 1/2, 0)`, and `γ(t) = (-1/2, -1, 0, 1/2)`, the
hypersurface is of type-2 on `ℝ³`, has orthogonal directors (`e = 0`), satisfies
`det[g_{ij}] = 25/4 > 0`, instantiates `walkerLaplaceBeltrami_type2_orth` at `u = 0`, and is
minimal on `ℝ³`. -/
theorem type2_orth_laplace_witness :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let α : ℝ → Fin 4 → ℝ := fun t _ ↦ t
    IsTwoRuledType2 f α curvedWitnessBeta2 curvedWitnessGamma2 Set.univ ∧
      IsOrthogonalDirectors f α curvedWitnessBeta2 curvedWitnessGamma2 Set.univ ∧
      0 < ruledDetType2 f α curvedWitnessBeta2 curvedWitnessGamma2 0 ∧
      ruledDetType2 f α curvedWitnessBeta2 curvedWitnessGamma2 0 ≠ 0 ∧
      (∀ coord : Fin 4,
        walkerLaplaceBeltrami f (twoRuledMap α curvedWitnessBeta2 curvedWitnessGamma2)
          (fun w ↦ twoRuledMap α curvedWitnessBeta2 curvedWitnessGamma2 w coord) 0 =
        ruledLaplaceType2OrthComp f α curvedWitnessBeta2 curvedWitnessGamma2 0 coord) ∧
      IsMinimalWalkerHypersurfaceOn f
        (twoRuledMap α curvedWitnessBeta2 curvedWitnessGamma2) Set.univ := by
  intro f α
  have ht2 : IsTwoRuledType2 f α curvedWitnessBeta2 curvedWitnessGamma2 Set.univ := by
    refine ⟨fun _ _ ↦ contDiff_diagLine.contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt, fun u _ ↦ ?_⟩
    simp [f, walkerBilin_self, curvedWitnessBeta2, curvedWitnessGamma2]
  have horth : IsOrthogonalDirectors f α curvedWitnessBeta2 curvedWitnessGamma2 Set.univ := by
    intro u _
    simp [f, walkerBilin_eq, curvedWitnessBeta2, curvedWitnessGamma2]
  have hdet_eq : ∀ u : Fin 3 → ℝ,
      ruledDetType2 f α curvedWitnessBeta2 curvedWitnessGamma2 u = (25 / 4 : ℝ) := fun u ↦ by
    simp [f, α, ruledDetType2_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def,
      ruledE_def, ruledF_def, deriv_diagLine, deriv_curvedWitnessBeta2,
      deriv_curvedWitnessGamma2, curvedWitnessBeta2, curvedWitnessGamma2]
    norm_num
  have hpos : 0 < ruledDetType2 f α curvedWitnessBeta2 curvedWitnessGamma2 0 := by
    rw [hdet_eq]; norm_num
  have hne : ruledDetType2 f α curvedWitnessBeta2 curvedWitnessGamma2 0 ≠ 0 := hpos.ne'
  have hlap : ∀ coord : Fin 4,
      walkerLaplaceBeltrami f (twoRuledMap α curvedWitnessBeta2 curvedWitnessGamma2)
        (fun w ↦ twoRuledMap α curvedWitnessBeta2 curvedWitnessGamma2 w coord) 0 =
      ruledLaplaceType2OrthComp f α curvedWitnessBeta2 curvedWitnessGamma2 0 coord :=
    fun coord ↦ walkerLaplaceBeltrami_type2_orth f α curvedWitnessBeta2 curvedWitnessGamma2
      coord isOpen_univ ht2 horth (Set.mem_univ 0) hne (differentiableAt_const (1 : ℝ))
  have hmin : IsMinimalWalkerHypersurfaceOn f
      (twoRuledMap α curvedWitnessBeta2 curvedWitnessGamma2) Set.univ := by
    rw [isMinimalWalkerHypersurfaceOn_type2_orth_iff f α curvedWitnessBeta2 curvedWitnessGamma2
      ht2 horth (fun u _ ↦ by rw [hdet_eq]; norm_num)]
    intro u _
    rw [ruledMeanNumerType2Orth_def]
    simp [ruledUnnormH11_def, ruledUnnormH12_def, ruledUnnormH13_def, ruledUnnormH22_def,
      ruledUnnormH23_def, ruledUnnormH33_def, f, α, walkerF3_def, walkerF4_def, deriv2_diagLine,
      deriv_curvedWitnessBeta2, deriv_curvedWitnessGamma2,
      deriv2_const_fn deriv_curvedWitnessBeta2, deriv2_const_fn deriv_curvedWitnessGamma2]
  exact ⟨ht2, horth, hpos, hne, hlap, hmin⟩

/-- Type-3 null director `β(t) = (0, 1, 0, 0)` (`g_f(β, β) = 0` identically). -/
def flatCounterBeta3 (_t : ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 0

private lemma deriv_flatCounterBeta3 (t : ℝ) : deriv flatCounterBeta3 t = 0 :=
  deriv_const t _

private lemma deriv_curvedLaplaceAlpha3 (t : ℝ) :
    deriv (fun (s : ℝ) (i : Fin 4) ↦
        match i with | 0 => -2 * s | 1 => s | 2 => 1 + s | 3 => 1) t =
      fun i : Fin 4 ↦ match i with | 0 => -2 | 1 => 1 | 2 => 1 | 3 => 0 := by
  have hd : HasDerivAt
      (fun (s : ℝ) (i : Fin 4) ↦
        match i with | 0 => -2 * s | 1 => s | 2 => 1 + s | 3 => 1)
      (fun i : Fin 4 ↦ match i with | 0 => -2 | 1 => 1 | 2 => 1 | 3 => 0) t := by
    refine hasDerivAt_fin4 fun i ↦ ?_
    fin_cases i <;> dsimp only
    · simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
    · exact hasDerivAt_id' t
    · simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
    · exact hasDerivAt_const t (1 : ℝ)
  exact hd.deriv

private lemma contDiff_curvedLaplaceAlpha3 :
    ContDiff ℝ 3 (fun (s : ℝ) (i : Fin 4) ↦
      match i with | 0 => -2 * s | 1 => s | 2 => 1 + s | 3 => 1) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i <;> dsimp only <;> fun_prop

private lemma isOpen_box3 (r : ℝ) :
    IsOpen {u : Fin 3 → ℝ | |u 0| < r ∧ |u 1| < r ∧ |u 2| < r} := by
  have hset : {u : Fin 3 → ℝ | |u 0| < r ∧ |u 1| < r ∧ |u 2| < r} =
      (fun u : Fin 3 → ℝ ↦ |u 0|) ⁻¹' Set.Iio r ∩
        ((fun u : Fin 3 → ℝ ↦ |u 1|) ⁻¹' Set.Iio r ∩
          (fun u : Fin 3 → ℝ ↦ |u 2|) ⁻¹' Set.Iio r) := by
    ext u; rfl
  rw [hset]
  exact (isOpen_Iio.preimage (continuous_abs.comp (continuous_apply 0))).inter
    ((isOpen_Iio.preimage (continuous_abs.comp (continuous_apply 1))).inter
      (isOpen_Iio.preimage (continuous_abs.comp (continuous_apply 2))))

/-- **Curved-Walker Type-3 Minimal & Laplace-Beltrami Witness**: on `(ℝ⁴, g_{u₃ u₄})` with
`f(u₃, u₄) = u₃ * u₄`, over the open box `U = {|u₀| < 1/4, |u₁| < 1/4, |u₂| < 1/4}` containing
`0`, the `2`-ruled hypersurface with `α(t) = (-2t, t, 1 + t, 1)`, `β(t) = (0, 1, 0, 0)`, and
`γ(t) = (0, 0, 0, 1)` is of type-3 on `U`, has `det[g_{ij}](0) = D(0) = 4 ≠ 0`, instantiates
`walkerLaplaceBeltrami_type3` at `0 ∈ U`, and is minimal on `U`. -/
theorem curvedType3_laplace_witness :
    let U : Set (Fin 3 → ℝ) := {u | |u 0| < 1 / 4 ∧ |u 1| < 1 / 4 ∧ |u 2| < 1 / 4}
    let α : ℝ → Fin 4 → ℝ := fun t i ↦
      match i with | 0 => -2 * t | 1 => t | 2 => 1 + t | 3 => 1
    IsOpen U ∧
      (0 : Fin 3 → ℝ) ∈ U ∧
      IsTwoRuledType3 curvedWalkerF α flatCounterBeta3 curvedWitnessGamma3 U ∧
      ruledDetType3 curvedWalkerF α flatCounterBeta3 curvedWitnessGamma3 0 = 4 ∧
      ruledDetType3 curvedWalkerF α flatCounterBeta3 curvedWitnessGamma3 0 ≠ 0 ∧
      (∀ coord : Fin 4,
        walkerLaplaceBeltrami curvedWalkerF
          (twoRuledMap α flatCounterBeta3 curvedWitnessGamma3)
          (fun w ↦ twoRuledMap α flatCounterBeta3 curvedWitnessGamma3 w coord) 0 =
        ruledLaplaceType3Comp curvedWalkerF α flatCounterBeta3 curvedWitnessGamma3 0 coord) ∧
      IsMinimalWalkerHypersurfaceOn curvedWalkerF
        (twoRuledMap α flatCounterBeta3 curvedWitnessGamma3) U := by
  intro U α
  have hU : IsOpen U := isOpen_box3 (1 / 4)
  have h0U : (0 : Fin 3 → ℝ) ∈ U := by simp [U]
  have ht3 : IsTwoRuledType3 curvedWalkerF α flatCounterBeta3 curvedWitnessGamma3 U := by
    refine ⟨fun _ _ ↦ contDiff_curvedLaplaceAlpha3.contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt, fun u _ ↦ ?_⟩
    simp [walkerBilin_self, flatCounterBeta3, curvedWitnessGamma3]
  have hdα : ∀ t : ℝ, deriv α t = fun i : Fin 4 ↦
      match i with | 0 => -2 | 1 => 1 | 2 => 1 | 3 => 0 :=
    deriv_curvedLaplaceAlpha3
  have hd2α : ∀ t : ℝ, deriv (deriv α) t = 0 := fun t ↦ by
    have hfun : deriv α = fun _ (i : Fin 4) ↦
        match i with | 0 => -2 | 1 => 1 | 2 => 1 | 3 => 0 := funext hdα
    rw [hfun, deriv_const]
  have hdet_eq : ∀ u : Fin 3 → ℝ,
      ruledDetType3 curvedWalkerF α flatCounterBeta3 curvedWitnessGamma3 u = 4 := fun u ↦ by
    simp [ruledDetType3_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def,
      ruledE_def, ruledF_def, hdα, deriv_flatCounterBeta3, deriv_curvedWitnessGamma3,
      flatCounterBeta3, curvedWitnessGamma3]
    norm_num
  have hdet0 : ruledDetType3 curvedWalkerF α flatCounterBeta3 curvedWitnessGamma3 0 = 4 :=
    hdet_eq 0
  have hne0 : ruledDetType3 curvedWalkerF α flatCounterBeta3 curvedWitnessGamma3 0 ≠ 0 := by
    rw [hdet0]; norm_num
  have hf0 : DifferentiableAt ℝ (Function.uncurry curvedWalkerF)
      (twoRuledMap α flatCounterBeta3 curvedWitnessGamma3 0 2,
       twoRuledMap α flatCounterBeta3 curvedWitnessGamma3 0 3) := by
    change DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1 * p.2) _
    fun_prop
  have hlap : ∀ coord : Fin 4,
      walkerLaplaceBeltrami curvedWalkerF
        (twoRuledMap α flatCounterBeta3 curvedWitnessGamma3)
        (fun w ↦ twoRuledMap α flatCounterBeta3 curvedWitnessGamma3 w coord) 0 =
      ruledLaplaceType3Comp curvedWalkerF α flatCounterBeta3 curvedWitnessGamma3 0 coord :=
    fun coord ↦ walkerLaplaceBeltrami_type3 curvedWalkerF α flatCounterBeta3
      curvedWitnessGamma3 coord hU ht3 h0U hne0 hf0
  have hmin : IsMinimalWalkerHypersurfaceOn curvedWalkerF
      (twoRuledMap α flatCounterBeta3 curvedWitnessGamma3) U := by
    rw [isMinimalWalkerHypersurfaceOn_type3_iff curvedWalkerF α flatCounterBeta3
      curvedWitnessGamma3 ht3 (fun u _ ↦ by rw [hdet_eq]; norm_num)]
    intro u _
    rw [ruledMeanNumerType3_def]
    simp [ruledUnnormH11_def, ruledUnnormH12_def, ruledUnnormH13_def, ruledUnnormH22_def,
      ruledUnnormH23_def, ruledUnnormH33_def, ruledNormalVec_def, ruledG4_def, ruledE_def,
      ruledB_def, ruledF_def, hdα, hd2α, deriv_flatCounterBeta3, deriv_curvedWitnessGamma3,
      deriv2_const_fn deriv_flatCounterBeta3, deriv2_const_fn deriv_curvedWitnessGamma3,
      flatCounterBeta3, curvedWitnessGamma3]
  exact ⟨hU, h0U, ht3, hdet0, hne0, hlap, hmin⟩

end CurvedWalkerWitnesses

section NonFlatnessCounterexamples

/-- Non-constant Walker warping function `f(u₃, u₄) = u₃ + u₄` (`f₃ = 1`, `f₄ = 1` everywhere). -/
def linearWalkerF (u₃ u₄ : ℝ) : ℝ := u₃ + u₄

/-- Base curve `α(t) = (0, 0, 1 + t, 1)` for type-1 and type-2 counterexamples. -/
def flatCounterAlpha12 (t : ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1 + t
  | 3 => 1

private lemma deriv_flatCounterAlpha12 (t : ℝ) :
    deriv flatCounterAlpha12 t = fun i : Fin 4 ↦
      match i with | 2 => 1 | _ => 0 := by
  have hd : HasDerivAt flatCounterAlpha12
      (fun i : Fin 4 ↦ match i with | 2 => 1 | _ => 0) t := by
    refine hasDerivAt_fin4 fun i ↦ ?_
    fin_cases i <;> dsimp only [flatCounterAlpha12]
    · exact hasDerivAt_const t (0 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)
    · simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
    · exact hasDerivAt_const t (1 : ℝ)
  exact hd.deriv

private lemma contDiff_flatCounterAlpha12 : ContDiff ℝ 3 flatCounterAlpha12 := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i <;> dsimp only [flatCounterAlpha12] <;> fun_prop

/-- **Counterexample to Theorem 3.2 (`main.tex:498-500`)**: for the non-constant Walker metric
`f(u₃, u₄) = u₃ + u₄`, the `2`-ruled hypersurface with `α(t) = (0, 0, 1 + t, 1)`,
`β(t) = (1, 0, 1/2, 0)`, `γ(t) = (-1/2, 1, 0, 1/2)` is of **type-1** on all of `ℝ³`, is
everywhere non-degenerate (`det[g_{ij}] = -1 ≠ 0` and `A = 1 ≠ 0`), yet is everywhere **flat**
(`IsFlatWalkerHypersurfaceOn`, `K_f = 0`). See `Papers/arxiv-2212.02121/README.md`
(`## Formalization Notes`). -/
theorem counterexample_theorem3_2_flat_nonconst :
    IsTwoRuledType1 linearWalkerF flatCounterAlpha12 curvedWitnessBeta1 curvedWitnessGamma1
        Set.univ ∧
      (∀ u : Fin 3 → ℝ, ruledNormFactor linearWalkerF flatCounterAlpha12 curvedWitnessBeta1
        curvedWitnessGamma1 u = 1) ∧
      IsFlatWalkerHypersurfaceOn linearWalkerF
        (twoRuledMap flatCounterAlpha12 curvedWitnessBeta1 curvedWitnessGamma1) Set.univ := by
  have ht1 : IsTwoRuledType1 linearWalkerF flatCounterAlpha12 curvedWitnessBeta1
      curvedWitnessGamma1 Set.univ := by
    refine ⟨fun _ _ ↦ contDiff_flatCounterAlpha12.contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt, fun u _ ↦ ?_⟩
    simp [walkerBilin_self, curvedWitnessBeta1, curvedWitnessGamma1]
  have hA : ∀ u : Fin 3 → ℝ, ruledNormFactor linearWalkerF flatCounterAlpha12
      curvedWitnessBeta1 curvedWitnessGamma1 u = 1 := fun u ↦ by
    have h1 :
        2 * ruledG1 linearWalkerF flatCounterAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 u *
          ruledG3 flatCounterAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 u +
        2 * ruledG2 linearWalkerF flatCounterAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 u *
          ruledG4 flatCounterAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 u +
        2 * linearWalkerF
          (twoRuledMap flatCounterAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 u 2)
          (twoRuledMap flatCounterAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 u 3) *
        ruledG3 flatCounterAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 u *
        ruledG4 flatCounterAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 u = -1 := by
      simp [ruledG1_def, ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def,
        deriv_flatCounterAlpha12, deriv_curvedWitnessBeta1, deriv_curvedWitnessGamma1,
        flatCounterAlpha12, curvedWitnessBeta1, curvedWitnessGamma1]
    rw [ruledNormFactor_def]; dsimp only; rw [h1]; norm_num
  refine ⟨ht1, hA, fun u _ ↦ ⟨?_, ?_⟩⟩
  · rw [IsNonDegenerateWalkerAt_def,
      det_walkerFirstFundForm_type1 linearWalkerF flatCounterAlpha12 curvedWitnessBeta1
        curvedWitnessGamma1 ht1 (Set.mem_univ u)]
    have hB : ruledDetType1 linearWalkerF flatCounterAlpha12 curvedWitnessBeta1
        curvedWitnessGamma1 u = -1 := by
      simp [ruledDetType1_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def, ruledE_def,
        ruledF_def, deriv_flatCounterAlpha12, deriv_curvedWitnessBeta1, deriv_curvedWitnessGamma1,
        flatCounterAlpha12, curvedWitnessBeta1, curvedWitnessGamma1]
      ring
    rw [hB]; norm_num
  · rw [walkerGaussCurv_def,
      walkerSecondFundForm_twoRuledMap linearWalkerF
        ((ht1.1 _ (Set.mem_univ u)).of_le (by decide))
        ((ht1.2.1 _ (Set.mem_univ u)).of_le (by decide))
        ((ht1.2.2.1 _ (Set.mem_univ u)).of_le (by decide)),
      Matrix.det_fin_three]
    have h0 :
        ruledH13 linearWalkerF flatCounterAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 u = 0 ∧
        ruledH23 linearWalkerF flatCounterAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 u = 0 ∧
        ruledH33 linearWalkerF flatCounterAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 u = 0 := by
      simp [ruledH13_def, ruledH23_def, ruledH33_def, ruledNormalVec_def, ruledG3_def, ruledE_def,
        deriv_flatCounterAlpha12, deriv_curvedWitnessBeta1, deriv_curvedWitnessGamma1,
        curvedWitnessBeta1, curvedWitnessGamma1]
    simp [h0.1, h0.2.1, h0.2.2]

/-- **Counterexample to Theorem 3.7 (`main.tex:708-710`)**: for `f(u₃, u₄) = u₃ + u₄`, the
`2`-ruled hypersurface with `α(t) = (0, 0, 1 + t, 1)`, `β(t) = (-1, 0, 1/2, 0)`,
`γ(t) = (-1/2, -1, 0, 1/2)` is of **type-2** on all of `ℝ³`, is everywhere non-degenerate
(`det[g_{ij}] = 1 ≠ 0` and `A = 1 ≠ 0`), yet is everywhere **flat**
(`IsFlatWalkerHypersurfaceOn`, `K_f = 0`). See `Papers/arxiv-2212.02121/README.md`
(`## Formalization Notes`). -/
theorem counterexample_theorem3_7_flat_nonconst :
    IsTwoRuledType2 linearWalkerF flatCounterAlpha12 curvedWitnessBeta2 curvedWitnessGamma2
        Set.univ ∧
      (∀ u : Fin 3 → ℝ, ruledNormFactor linearWalkerF flatCounterAlpha12 curvedWitnessBeta2
        curvedWitnessGamma2 u = 1) ∧
      IsFlatWalkerHypersurfaceOn linearWalkerF
        (twoRuledMap flatCounterAlpha12 curvedWitnessBeta2 curvedWitnessGamma2) Set.univ := by
  have ht2 : IsTwoRuledType2 linearWalkerF flatCounterAlpha12 curvedWitnessBeta2
      curvedWitnessGamma2 Set.univ := by
    refine ⟨fun _ _ ↦ contDiff_flatCounterAlpha12.contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt, fun u _ ↦ ?_⟩
    simp [walkerBilin_self, curvedWitnessBeta2, curvedWitnessGamma2]
  have hA : ∀ u : Fin 3 → ℝ, ruledNormFactor linearWalkerF flatCounterAlpha12
      curvedWitnessBeta2 curvedWitnessGamma2 u = 1 := fun u ↦ by
    have h1 :
        2 * ruledG1 linearWalkerF flatCounterAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 u *
          ruledG3 flatCounterAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 u +
        2 * ruledG2 linearWalkerF flatCounterAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 u *
          ruledG4 flatCounterAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 u +
        2 * linearWalkerF
          (twoRuledMap flatCounterAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 u 2)
          (twoRuledMap flatCounterAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 u 3) *
        ruledG3 flatCounterAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 u *
        ruledG4 flatCounterAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 u = 1 := by
      simp [ruledG1_def, ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def,
        deriv_flatCounterAlpha12, deriv_curvedWitnessBeta2, deriv_curvedWitnessGamma2,
        flatCounterAlpha12, curvedWitnessBeta2, curvedWitnessGamma2]
    rw [ruledNormFactor_def]; dsimp only; rw [h1]; norm_num
  refine ⟨ht2, hA, fun u _ ↦ ⟨?_, ?_⟩⟩
  · rw [IsNonDegenerateWalkerAt_def,
      det_walkerFirstFundForm_type2 linearWalkerF flatCounterAlpha12 curvedWitnessBeta2
        curvedWitnessGamma2 ht2 (Set.mem_univ u)]
    have hC : ruledDetType2 linearWalkerF flatCounterAlpha12 curvedWitnessBeta2
        curvedWitnessGamma2 u = 1 := by
      simp [ruledDetType2_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def, ruledE_def,
        ruledF_def, deriv_flatCounterAlpha12, deriv_curvedWitnessBeta2, deriv_curvedWitnessGamma2,
        flatCounterAlpha12, curvedWitnessBeta2, curvedWitnessGamma2]
      ring
    rw [hC]; norm_num
  · rw [walkerGaussCurv_def,
      walkerSecondFundForm_twoRuledMap linearWalkerF
        ((ht2.1 _ (Set.mem_univ u)).of_le (by decide))
        ((ht2.2.1 _ (Set.mem_univ u)).of_le (by decide))
        ((ht2.2.2.1 _ (Set.mem_univ u)).of_le (by decide)),
      Matrix.det_fin_three]
    have h0 :
        ruledH13 linearWalkerF flatCounterAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 u = 0 ∧
        ruledH23 linearWalkerF flatCounterAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 u = 0 ∧
        ruledH33 linearWalkerF flatCounterAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 u = 0 := by
      simp [ruledH13_def, ruledH23_def, ruledH33_def, ruledNormalVec_def, ruledG3_def, ruledE_def,
        deriv_flatCounterAlpha12, deriv_curvedWitnessBeta2, deriv_curvedWitnessGamma2,
        curvedWitnessBeta2, curvedWitnessGamma2]
    simp [h0.1, h0.2.1, h0.2.2]

/-- Base curve `α(t) = (t, t, 1 + t, 1)` for the type-3 counterexample. -/
def flatCounterAlpha3 (t : ℝ) : Fin 4 → ℝ
  | 0 => t
  | 1 => t
  | 2 => 1 + t
  | 3 => 1

private lemma deriv_flatCounterAlpha3 (t : ℝ) :
    deriv flatCounterAlpha3 t = fun i : Fin 4 ↦
      match i with | 3 => 0 | _ => 1 := by
  have hd : HasDerivAt flatCounterAlpha3
      (fun i : Fin 4 ↦ match i with | 3 => 0 | _ => 1) t := by
    refine hasDerivAt_fin4 fun i ↦ ?_
    fin_cases i <;> dsimp only [flatCounterAlpha3]
    · exact hasDerivAt_id' t
    · exact hasDerivAt_id' t
    · simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
    · exact hasDerivAt_const t (1 : ℝ)
  exact hd.deriv

private lemma contDiff_flatCounterAlpha3 : ContDiff ℝ 3 flatCounterAlpha3 := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i <;> dsimp only [flatCounterAlpha3] <;> fun_prop

/-- **Counterexample to Theorem 3.12 (`main.tex:871-873`)**: for `f(u₃, u₄) = u₃ + u₄`, the
`2`-ruled hypersurface with `α(t) = (t, t, 1 + t, 1)`, `β(t) = (0, 1, 0, 0)`,
`γ(t) = (0, 0, 0, 1)` is of **type-3** on all of `ℝ³`, is everywhere non-degenerate
(`det[g_{ij}] = -2 ≠ 0` and `A = √2 ≠ 0`), yet is everywhere **flat**
(`IsFlatWalkerHypersurfaceOn`, `K_f = 0`). See `Papers/arxiv-2212.02121/README.md`
(`## Formalization Notes`). -/
theorem counterexample_theorem3_12_flat_nonconst :
    IsTwoRuledType3 linearWalkerF flatCounterAlpha3 flatCounterBeta3 curvedWitnessGamma3
        Set.univ ∧
      (∀ u : Fin 3 → ℝ, ruledNormFactor linearWalkerF flatCounterAlpha3 flatCounterBeta3
        curvedWitnessGamma3 u = Real.sqrt 2) ∧
      IsFlatWalkerHypersurfaceOn linearWalkerF
        (twoRuledMap flatCounterAlpha3 flatCounterBeta3 curvedWitnessGamma3) Set.univ := by
  have ht3 : IsTwoRuledType3 linearWalkerF flatCounterAlpha3 flatCounterBeta3
      curvedWitnessGamma3 Set.univ := by
    refine ⟨fun _ _ ↦ contDiff_flatCounterAlpha3.contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt, fun u _ ↦ ?_⟩
    simp [walkerBilin_self, flatCounterBeta3, curvedWitnessGamma3]
  have hA : ∀ u : Fin 3 → ℝ, ruledNormFactor linearWalkerF flatCounterAlpha3
      flatCounterBeta3 curvedWitnessGamma3 u = Real.sqrt 2 := fun u ↦ by
    have h1 : 2 * ruledG1 linearWalkerF flatCounterAlpha3 flatCounterBeta3 curvedWitnessGamma3 u *
        ruledG3 flatCounterAlpha3 flatCounterBeta3 curvedWitnessGamma3 u +
        2 * ruledG2 linearWalkerF flatCounterAlpha3 flatCounterBeta3 curvedWitnessGamma3 u *
        ruledG4 flatCounterAlpha3 flatCounterBeta3 curvedWitnessGamma3 u +
        2 * linearWalkerF
          (twoRuledMap flatCounterAlpha3 flatCounterBeta3 curvedWitnessGamma3 u 2)
          (twoRuledMap flatCounterAlpha3 flatCounterBeta3 curvedWitnessGamma3 u 3) *
        ruledG3 flatCounterAlpha3 flatCounterBeta3 curvedWitnessGamma3 u *
        ruledG4 flatCounterAlpha3 flatCounterBeta3 curvedWitnessGamma3 u = -2 := by
      simp [ruledG1_def, ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def,
        deriv_flatCounterAlpha3, deriv_flatCounterBeta3, deriv_curvedWitnessGamma3,
        flatCounterAlpha3, flatCounterBeta3, curvedWitnessGamma3]
    rw [ruledNormFactor_def]; dsimp only; rw [h1, show |(-2 : ℝ)| = 2 by norm_num]
  refine ⟨ht3, hA, fun u _ ↦ ⟨?_, ?_⟩⟩
  · rw [IsNonDegenerateWalkerAt_def,
      det_walkerFirstFundForm_type3 linearWalkerF flatCounterAlpha3 flatCounterBeta3
        curvedWitnessGamma3 ht3 (Set.mem_univ u)]
    have hD : ruledDetType3 linearWalkerF flatCounterAlpha3 flatCounterBeta3
        curvedWitnessGamma3 u = -2 := by
      simp [ruledDetType3_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def, ruledE_def,
        ruledF_def, deriv_flatCounterAlpha3, deriv_flatCounterBeta3, deriv_curvedWitnessGamma3,
        flatCounterAlpha3, flatCounterBeta3, curvedWitnessGamma3]
    rw [hD]; norm_num
  · rw [walkerGaussCurv_def,
      walkerSecondFundForm_twoRuledMap linearWalkerF
        ((ht3.1 _ (Set.mem_univ u)).of_le (by decide))
        ((ht3.2.1 _ (Set.mem_univ u)).of_le (by decide))
        ((ht3.2.2.1 _ (Set.mem_univ u)).of_le (by decide)),
      Matrix.det_fin_three]
    have h0 : ruledH12 linearWalkerF flatCounterAlpha3 flatCounterBeta3 curvedWitnessGamma3 u = 0 ∧
        ruledH22 linearWalkerF flatCounterAlpha3 flatCounterBeta3 curvedWitnessGamma3 u = 0 ∧
        ruledH23 linearWalkerF flatCounterAlpha3 flatCounterBeta3 curvedWitnessGamma3 u = 0 := by
      simp [ruledH12_def, ruledH22_def, ruledH23_def, walkerBilin_eq,
        deriv_flatCounterBeta3, flatCounterBeta3]
    simp [h0.1, h0.2.1, h0.2.2]

private lemma contDiffOn_linearWalkerF :
    ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ linearWalkerF (x 2) (x 3))
      (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)) := by
  change ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 2 + x 3) Set.univ
  fun_prop

private lemma walkerF3_linearWalkerF (x : Fin 4 → ℝ) : walkerF3 linearWalkerF x = 1 := by
  rw [walkerF3_def]
  have hd : HasDerivAt (fun t ↦ linearWalkerF t (x 3)) (1 + 0) (x 2) :=
    (hasDerivAt_id' (x 2)).add (hasDerivAt_const (x 2) (x 3))
  simpa using hd.deriv

private lemma walkerF4_linearWalkerF (x : Fin 4 → ℝ) : walkerF4 linearWalkerF x = 1 := by
  rw [walkerF4_def]
  have hd : HasDerivAt (fun t ↦ linearWalkerF (x 2) t) (0 + 1) (x 3) :=
    (hasDerivAt_const (x 3) (x 2)).add (hasDerivAt_id' (x 3))
  simpa using hd.deriv

private lemma walkerF34_linearWalkerF :
    ∀ x : Fin 4 → ℝ, walkerF3 linearWalkerF x ≠ 0 ∧ walkerF4 linearWalkerF x ≠ 0 :=
  fun x ↦ ⟨by rw [walkerF3_linearWalkerF]; exact one_ne_zero,
    by rw [walkerF4_linearWalkerF]; exact one_ne_zero⟩

/-- **Refutation of Theorem 3.2 (`main.tex:498-500`)**: not every non-degenerate `2`-ruled
hypersurface of **type-1** on a nonempty open domain in a smooth non-constant Walker `4`-manifold
(`f₃ ≠ 0`, `f₄ ≠ 0` everywhere) is non-flat. -/
theorem not_all_type1_nonflat :
    ¬ (∀ (f : ℝ → ℝ → ℝ) (α β γ : ℝ → Fin 4 → ℝ) (U : Set (Fin 3 → ℝ)),
        ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) ⊤ →
        (∀ x : Fin 4 → ℝ, walkerF3 f x ≠ 0 ∧ walkerF4 f x ≠ 0) →
        IsTwoRuledType1 f α β γ U →
        IsOpen U →
        (∀ u ∈ U, IsNonDegenerateWalkerAt f (twoRuledMap α β γ) u) →
        U.Nonempty →
        ¬ IsFlatWalkerHypersurfaceOn f (twoRuledMap α β γ) U) := by
  intro hall
  rcases counterexample_theorem3_2_flat_nonconst with ⟨ht1, _, hflat⟩
  exact hall linearWalkerF flatCounterAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 Set.univ
    contDiffOn_linearWalkerF walkerF34_linearWalkerF ht1 isOpen_univ (fun u hu ↦ (hflat u hu).1)
    ⟨0, Set.mem_univ 0⟩ hflat

/-- **Refutation of Theorem 3.7 (`main.tex:708-710`)**: not every non-degenerate `2`-ruled
hypersurface of **type-2** on a nonempty open domain in a smooth non-constant Walker `4`-manifold
(`f₃ ≠ 0`, `f₄ ≠ 0` everywhere) is non-flat. -/
theorem not_all_type2_nonflat :
    ¬ (∀ (f : ℝ → ℝ → ℝ) (α β γ : ℝ → Fin 4 → ℝ) (U : Set (Fin 3 → ℝ)),
        ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) ⊤ →
        (∀ x : Fin 4 → ℝ, walkerF3 f x ≠ 0 ∧ walkerF4 f x ≠ 0) →
        IsTwoRuledType2 f α β γ U →
        IsOpen U →
        (∀ u ∈ U, IsNonDegenerateWalkerAt f (twoRuledMap α β γ) u) →
        U.Nonempty →
        ¬ IsFlatWalkerHypersurfaceOn f (twoRuledMap α β γ) U) := by
  intro hall
  rcases counterexample_theorem3_7_flat_nonconst with ⟨ht2, _, hflat⟩
  exact hall linearWalkerF flatCounterAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 Set.univ
    contDiffOn_linearWalkerF walkerF34_linearWalkerF ht2 isOpen_univ (fun u hu ↦ (hflat u hu).1)
    ⟨0, Set.mem_univ 0⟩ hflat

/-- **Refutation of Theorem 3.12 (`main.tex:871-873`)**: not every non-degenerate `2`-ruled
hypersurface of **type-3** on a nonempty open domain in a smooth non-constant Walker `4`-manifold
(`f₃ ≠ 0`, `f₄ ≠ 0` everywhere) is non-flat. -/
theorem not_all_type3_nonflat :
    ¬ (∀ (f : ℝ → ℝ → ℝ) (α β γ : ℝ → Fin 4 → ℝ) (U : Set (Fin 3 → ℝ)),
        ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) ⊤ →
        (∀ x : Fin 4 → ℝ, walkerF3 f x ≠ 0 ∧ walkerF4 f x ≠ 0) →
        IsTwoRuledType3 f α β γ U →
        IsOpen U →
        (∀ u ∈ U, IsNonDegenerateWalkerAt f (twoRuledMap α β γ) u) →
        U.Nonempty →
        ¬ IsFlatWalkerHypersurfaceOn f (twoRuledMap α β γ) U) := by
  intro hall
  rcases counterexample_theorem3_12_flat_nonconst with ⟨ht3, _, hflat⟩
  exact hall linearWalkerF flatCounterAlpha3 flatCounterBeta3 curvedWitnessGamma3 Set.univ
    contDiffOn_linearWalkerF walkerF34_linearWalkerF ht3 isOpen_univ (fun u hu ↦ (hflat u hu).1)
    ⟨0, Set.mem_univ 0⟩ hflat

/-- Smooth Walker warping function
`f(u₃, u₄) = ((u₃ - 1)³ / 3 + (u₃ - 1)) + ((u₄ - 1)³ / 3 + (u₄ - 1)) + 1`, satisfying
`f(1, 1) = 1`, `f₃(u₃, u₄) = (u₃ - 1)² + 1 ≥ 1`, and `f₄(u₃, u₄) = (u₄ - 1)² + 1 ≥ 1`. -/
def cubicWalkerF (u₃ u₄ : ℝ) : ℝ :=
  (u₃ - 1) ^ 3 / 3 + (u₃ - 1) + ((u₄ - 1) ^ 3 / 3 + (u₄ - 1)) + 1

/-- Smoothness of `cubicWalkerF` on all of `ℝ⁴`. -/
theorem contDiffOn_cubicWalkerF :
    ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ cubicWalkerF (x 2) (x 3))
      (⊤ : TopologicalSpace.Opens (Fin 4 → ℝ)) := by
  change ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦
    (x 2 - 1) ^ 3 / 3 + (x 2 - 1) + ((x 3 - 1) ^ 3 / 3 + (x 3 - 1)) + 1) Set.univ
  fun_prop

/-- Partial derivative `f₃ = (u₃ - 1)² + 1` of `cubicWalkerF`. -/
theorem walkerF3_cubicWalkerF (x : Fin 4 → ℝ) :
    walkerF3 cubicWalkerF x = (x 2 - 1) ^ 2 + 1 := by
  rw [walkerF3_def]
  have hd : HasDerivAt (fun t ↦ cubicWalkerF t (x 3))
      (((3 * (x 2 - 1) ^ 2 * 1) / 3 + 1) + 0) (x 2) :=
    ((((((hasDerivAt_id' (x 2)).sub_const 1).pow 3).div_const 3).fun_add
      ((hasDerivAt_id' (x 2)).sub_const 1)).fun_add (hasDerivAt_const _ _)).add_const 1
  rw [hd.deriv]; ring

/-- Partial derivative `f₄ = (u₄ - 1)² + 1` of `cubicWalkerF`. -/
theorem walkerF4_cubicWalkerF (x : Fin 4 → ℝ) :
    walkerF4 cubicWalkerF x = (x 3 - 1) ^ 2 + 1 := by
  rw [walkerF4_def]
  have hd : HasDerivAt (fun t ↦ cubicWalkerF (x 2) t)
      (0 + ((3 * (x 3 - 1) ^ 2 * 1) / 3 + 1)) (x 3) :=
    ((hasDerivAt_const _ _).fun_add
      (((((hasDerivAt_id' (x 3)).sub_const 1).pow 3).div_const 3).fun_add
        ((hasDerivAt_id' (x 3)).sub_const 1))).add_const 1
  rw [hd.deriv]; ring

private lemma walkerF34_cubicWalkerF :
    ∀ x : Fin 4 → ℝ, walkerF3 cubicWalkerF x ≠ 0 ∧ walkerF4 cubicWalkerF x ≠ 0 := fun x ↦ by
  rw [walkerF3_cubicWalkerF, walkerF4_cubicWalkerF]; exact ⟨by positivity, by positivity⟩

private lemma walkerGaussCurv_twoRuled_congr_at {f₁ f₂ : ℝ → ℝ → ℝ}
    {α β γ : ℝ → Fin 4 → ℝ} {u : Fin 3 → ℝ}
    (hα : ContDiffAt ℝ 2 α (u 0)) (hβ : ContDiffAt ℝ 2 β (u 0)) (hγ : ContDiffAt ℝ 2 γ (u 0))
    (hf : f₁ (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3) =
      f₂ (twoRuledMap α β γ u 2) (twoRuledMap α β γ u 3))
    (hf3 : walkerF3 f₁ (twoRuledMap α β γ u) = walkerF3 f₂ (twoRuledMap α β γ u))
    (hf4 : walkerF4 f₁ (twoRuledMap α β γ u) = walkerF4 f₂ (twoRuledMap α β γ u)) :
    walkerGaussCurv f₁ (twoRuledMap α β γ) u = walkerGaussCurv f₂ (twoRuledMap α β γ) u := by
  have hbil : ∀ v w : Fin 4 → ℝ,
      walkerBilin f₁ (twoRuledMap α β γ u) v w =
        walkerBilin f₂ (twoRuledMap α β γ u) v w := fun v w ↦ by simp only [walkerBilin_eq, hf]
  have hg : walkerFirstFundForm f₁ (twoRuledMap α β γ) u =
      walkerFirstFundForm f₂ (twoRuledMap α β γ) u := by
    ext i j; simp only [walkerFirstFundForm_apply, hbil]
  have hG1 : ruledG1 f₁ α β γ u = ruledG1 f₂ α β γ u := by simp only [ruledG1_def, hf]
  have hG2 : ruledG2 f₁ α β γ u = ruledG2 f₂ α β γ u := by simp only [ruledG2_def, hf]
  have hN : ruledNormalVec f₁ α β γ u = ruledNormalVec f₂ α β γ u := by
    simp only [ruledNormalVec_def, hG1, hG2]
  have hNF : ruledNormFactor f₁ α β γ u = ruledNormFactor f₂ α β γ u := by
    simp only [ruledNormFactor_def, hG1, hG2, hf]
  have hh : walkerSecondFundForm f₁ (twoRuledMap α β γ) u =
      walkerSecondFundForm f₂ (twoRuledMap α β γ) u := by
    rw [walkerSecondFundForm_twoRuledMap f₁ hα hβ hγ, walkerSecondFundForm_twoRuledMap f₂ hα hβ hγ]
    simp only [ruledH11_def, ruledH12_def, ruledH13_def, ruledH22_def, ruledH23_def, ruledH33_def,
      hNF, hN, hf3, hf4, hbil]
  rw [walkerGaussCurv_def, walkerGaussCurv_def, hg, hh]

private lemma cubic_small_bound {t : ℝ} (h1 : -(1 / 8 : ℝ) < t) (h2 : t < 1 / 8) :
    -(1 / 7 : ℝ) < t ^ 3 / 3 + t ∧ t ^ 3 / 3 + t < 1 / 7 := by
  have ht2 : t ^ 2 ≤ 1 / 64 := by nlinarith
  exact ⟨by nlinarith [mul_nonneg (by linarith : 0 ≤ t + 1 / 8) (by linarith : 0 ≤ 1 / 64 - t ^ 2)],
    by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 8 - t) (by linarith : 0 ≤ 1 / 64 - t ^ 2)]⟩

private lemma cubicWalkerF_box_bounds {u : Fin 3 → ℝ}
    (hu : |u 0| < 1 / 32 ∧ |u 1| < 1 / 32 ∧ |u 2| < 1 / 32) :
    5 / 7 < cubicWalkerF (1 + u 0 + u 1 / 2) (1 + 3 * u 0 + u 2 / 2) ∧
      cubicWalkerF (1 + u 0 + u 1 / 2) (1 + 3 * u 0 + u 2 / 2) < 9 / 7 := by
  rcases hu with ⟨hu0, hu1, hu2⟩; rw [abs_lt] at hu0 hu1 hu2
  have hp := cubic_small_bound (t := u 0 + u 1 / 2) (by linarith) (by linarith)
  have hq := cubic_small_bound (t := 3 * u 0 + u 2 / 2) (by linarith) (by linarith)
  have heq : cubicWalkerF (1 + u 0 + u 1 / 2) (1 + 3 * u 0 + u 2 / 2) =
      ((u 0 + u 1 / 2) ^ 3 / 3 + (u 0 + u 1 / 2)) +
        ((3 * u 0 + u 2 / 2) ^ 3 / 3 + (3 * u 0 + u 2 / 2)) + 1 := by
    simp only [cubicWalkerF]; ring
  exact ⟨by linarith [hp.1, hq.1], by linarith [hp.2, hq.2]⟩

private lemma det_type1_bounds_ne_zero {u0 fu a b c e : ℝ}
    (hu0_lo : -(1 / 32 : ℝ) < u0) (hu0_hi : u0 < 1 / 32)
    (hfu_lo : 5 / 7 < fu) (hfu_hi : fu < 9 / 7)
    (ha_eq : a = 6 * fu + 4 * u0) (hb_eq : b = (3 / 2 : ℝ) * fu + 1 + u0)
    (hc_eq : c = (1 / 2 : ℝ) * fu + 5 / 2) (he_eq : e = (fu - 1) / 4) :
    -b ^ 2 + 2 * c * b * e - c ^ 2 - a * e ^ 2 + a ≠ 0 := by
  have hcb_lo : 0 < c * b := mul_pos (by linarith) (by linarith)
  have hcb_hi : c * b < 12 := by nlinarith
  have hcbe : 2 * c * b * e < 12 / 5 := by nlinarith
  have hae : 0 ≤ a * e ^ 2 := mul_nonneg (by linarith) (sq_nonneg e)
  nlinarith

/-- **Non-vacuity of the standing non-flatness hypotheses**: there exist `f, α, β, γ, U`
satisfying all standing hypotheses of `not_all_type1_nonflat` (`f` smooth on `ℝ⁴`, `f₃ ≠ 0` and
`f₄ ≠ 0` everywhere on `ℝ⁴`, type-1 on the nonempty open box `U`, and everywhere non-degenerate
on `U`) that is genuinely non-flat (`walkerGaussCurv ≠ 0` at `u = 0`). -/
theorem nonflat_hypotheses_nonvacuous :
    ∃ (f : ℝ → ℝ → ℝ) (α β γ : ℝ → Fin 4 → ℝ) (U : Set (Fin 3 → ℝ)),
      ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) ⊤ ∧
        (∀ x : Fin 4 → ℝ, walkerF3 f x ≠ 0 ∧ walkerF4 f x ≠ 0) ∧
        IsTwoRuledType1 f α β γ U ∧
        IsOpen U ∧
        (∀ u ∈ U, IsNonDegenerateWalkerAt f (twoRuledMap α β γ) u) ∧
        U.Nonempty ∧
        walkerGaussCurv f (twoRuledMap α β γ) 0 ≠ 0 := by
  let U : Set (Fin 3 → ℝ) := {u | |u 0| < 1 / 32 ∧ |u 1| < 1 / 32 ∧ |u 2| < 1 / 32}
  have hU : IsOpen U := isOpen_box3 (1 / 32)
  have h0U : (0 : Fin 3 → ℝ) ∈ U := by simp [U]
  have ht1U : IsTwoRuledType1 cubicWalkerF curvedWitnessAlpha12 curvedWitnessBeta1
      curvedWitnessGamma1 U := by
    refine ⟨fun _ _ ↦ contDiff_curvedWitnessAlpha12.contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt, fun u _ ↦ ?_⟩
    simp [walkerBilin_self, curvedWitnessBeta1, curvedWitnessGamma1]
  have hnd : ∀ u ∈ U, IsNonDegenerateWalkerAt cubicWalkerF
      (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1) u := by
    intro u hu
    have hfu := cubicWalkerF_box_bounds hu
    have hu0 := abs_lt.mp hu.1
    set fu := cubicWalkerF
      (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 u 2)
      (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 u 3)
    have hfu_id : fu = cubicWalkerF (1 + u 0 + u 1 / 2) (1 + 3 * u 0 + u 2 / 2) := by
      simp only [fu, twoRuledMap_apply, curvedWitnessAlpha12, curvedWitnessBeta1,
        curvedWitnessGamma1]; congr 1 <;> ring
    have ha_eq : ruledA cubicWalkerF curvedWitnessAlpha12 curvedWitnessBeta1
        curvedWitnessGamma1 u = 6 * fu + 4 * u 0 := by
      simp only [fu, ruledA_def, deriv_curvedWitnessAlpha12, deriv_curvedWitnessBeta1,
        deriv_curvedWitnessGamma1, Pi.zero_apply, mul_zero, add_zero]; ring
    have hb_eq : ruledB cubicWalkerF curvedWitnessAlpha12 curvedWitnessBeta1
        curvedWitnessGamma1 u = (3 / 2 : ℝ) * fu + 1 + u 0 := by
      simp only [fu, ruledB_def, ruledF_def, deriv_curvedWitnessAlpha12, deriv_curvedWitnessBeta1,
        deriv_curvedWitnessGamma1, curvedWitnessBeta1, Pi.zero_apply, mul_zero, add_zero]; ring
    have hc_eq : ruledC cubicWalkerF curvedWitnessAlpha12 curvedWitnessBeta1
        curvedWitnessGamma1 u = (1 / 2 : ℝ) * fu + 5 / 2 := by
      simp only [fu, ruledC_def, ruledE_def, deriv_curvedWitnessAlpha12, deriv_curvedWitnessBeta1,
        deriv_curvedWitnessGamma1, curvedWitnessGamma1, Pi.zero_apply, mul_zero, add_zero]; ring
    have he_eq : ruledEInner cubicWalkerF curvedWitnessAlpha12 curvedWitnessBeta1
        curvedWitnessGamma1 u = (fu - 1) / 4 := by
      simp only [fu, ruledEInner_def, curvedWitnessBeta1, curvedWitnessGamma1]; ring
    rw [IsNonDegenerateWalkerAt_def, det_walkerFirstFundForm_type1 cubicWalkerF
      curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1 ht1U hu, ruledDetType1_def]
    exact det_type1_bounds_ne_zero hu0.1 hu0.2 (hfu_id ▸ hfu.1) (hfu_id ▸ hfu.2)
      ha_eq hb_eq hc_eq he_eq
  have hK : walkerGaussCurv cubicWalkerF
      (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta1 curvedWitnessGamma1) 0 ≠ 0 := by
    have hKeq := walkerGaussCurv_twoRuled_congr_at (f₁ := cubicWalkerF) (f₂ := curvedWalkerF)
      (u := 0) ((ht1U.1 0 h0U).of_le (by decide)) ((ht1U.2.1 0 h0U).of_le (by decide))
      ((ht1U.2.2.1 0 h0U).of_le (by decide))
      (by simp [cubicWalkerF, curvedWalkerF, twoRuledMap_apply, curvedWitnessAlpha12,
        curvedWitnessBeta1, curvedWitnessGamma1])
      (by rw [walkerF3_cubicWalkerF, walkerF3_curvedWalkerF]
          simp [twoRuledMap_apply, curvedWitnessAlpha12, curvedWitnessBeta1, curvedWitnessGamma1])
      (by rw [walkerF4_cubicWalkerF, walkerF4_curvedWalkerF]
          simp [twoRuledMap_apply, curvedWitnessAlpha12, curvedWitnessBeta1, curvedWitnessGamma1])
    rw [hKeq]; exact curvedType1_nondegenerate_and_nonflat.2.2.2.2
  exact ⟨cubicWalkerF, curvedWitnessAlpha12, curvedWitnessBeta1, curvedWitnessGamma1, U,
    contDiffOn_cubicWalkerF, walkerF34_cubicWalkerF, ht1U, hU, hnd, ⟨0, h0U⟩, hK⟩

private lemma det_type2_bounds_ne_zero {u0 fu a b c e : ℝ}
    (hu0_lo : -(1 / 32 : ℝ) < u0) (hu0_hi : u0 < 1 / 32)
    (hfu_lo : 5 / 7 < fu) (hfu_hi : fu < 9 / 7)
    (ha_eq : a = 6 * fu + 4 * u0) (hb_eq : b = (3 / 2 : ℝ) * fu - 1 + u0)
    (hc_eq : c = (1 / 2 : ℝ) * fu - 7 / 2) (he_eq : e = (fu - 1) / 4) :
    b ^ 2 + 2 * c * b * e + c ^ 2 - a * e ^ 2 + a ≠ 0 := by
  have hcb_lo : -4 < c * b := by nlinarith
  have hcb_hi : c * b < 0 := by nlinarith
  have hcbe : -(4 / 5 : ℝ) < 2 * c * b * e := by nlinarith
  have hae : a * e ^ 2 < 1 := by nlinarith
  nlinarith [sq_nonneg b]

/-- **Non-vacuity of the standing type-2 non-flatness hypotheses**: there exist `f, α, β, γ, U`
satisfying all standing hypotheses of `not_all_type2_nonflat` (`f` smooth on `ℝ⁴`, `f₃ ≠ 0` and
`f₄ ≠ 0` everywhere on `ℝ⁴`, type-2 on a nonempty open box `U`, and everywhere non-degenerate on
`U`) that is genuinely non-flat (`walkerGaussCurv ≠ 0` at `u = 0`). -/
theorem nonflat_type2_hypotheses_nonvacuous :
    ∃ (f : ℝ → ℝ → ℝ) (α β γ : ℝ → Fin 4 → ℝ) (U : Set (Fin 3 → ℝ)),
      ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) ⊤ ∧
        (∀ x : Fin 4 → ℝ, walkerF3 f x ≠ 0 ∧ walkerF4 f x ≠ 0) ∧
        IsTwoRuledType2 f α β γ U ∧
        IsOpen U ∧
        (∀ u ∈ U, IsNonDegenerateWalkerAt f (twoRuledMap α β γ) u) ∧
        U.Nonempty ∧
        walkerGaussCurv f (twoRuledMap α β γ) 0 ≠ 0 := by
  let U : Set (Fin 3 → ℝ) := {u | |u 0| < 1 / 32 ∧ |u 1| < 1 / 32 ∧ |u 2| < 1 / 32}
  have hU : IsOpen U := isOpen_box3 (1 / 32)
  have h0U : (0 : Fin 3 → ℝ) ∈ U := by simp [U]
  have ht2U : IsTwoRuledType2 cubicWalkerF curvedWitnessAlpha12 curvedWitnessBeta2
      curvedWitnessGamma2 U := by
    refine ⟨fun _ _ ↦ contDiff_curvedWitnessAlpha12.contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt, fun u _ ↦ ?_⟩
    simp [walkerBilin_self, curvedWitnessBeta2, curvedWitnessGamma2]
  have hnd : ∀ u ∈ U, IsNonDegenerateWalkerAt cubicWalkerF
      (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2) u := by
    intro u hu
    have hfu := cubicWalkerF_box_bounds hu
    have hu0 := abs_lt.mp hu.1
    set fu := cubicWalkerF
      (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 u 2)
      (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 u 3)
    have hfu_id : fu = cubicWalkerF (1 + u 0 + u 1 / 2) (1 + 3 * u 0 + u 2 / 2) := by
      simp only [fu, twoRuledMap_apply, curvedWitnessAlpha12, curvedWitnessBeta2,
        curvedWitnessGamma2]; congr 1 <;> ring
    have ha_eq : ruledA cubicWalkerF curvedWitnessAlpha12 curvedWitnessBeta2
        curvedWitnessGamma2 u = 6 * fu + 4 * u 0 := by
      simp only [fu, ruledA_def, deriv_curvedWitnessAlpha12, deriv_curvedWitnessBeta2,
        deriv_curvedWitnessGamma2, Pi.zero_apply, mul_zero, add_zero]; ring
    have hb_eq : ruledB cubicWalkerF curvedWitnessAlpha12 curvedWitnessBeta2
        curvedWitnessGamma2 u = (3 / 2 : ℝ) * fu - 1 + u 0 := by
      simp only [fu, ruledB_def, ruledF_def, deriv_curvedWitnessAlpha12, deriv_curvedWitnessBeta2,
        deriv_curvedWitnessGamma2, curvedWitnessBeta2, Pi.zero_apply, mul_zero, add_zero]; ring
    have hc_eq : ruledC cubicWalkerF curvedWitnessAlpha12 curvedWitnessBeta2
        curvedWitnessGamma2 u = (1 / 2 : ℝ) * fu - 7 / 2 := by
      simp only [fu, ruledC_def, ruledE_def, deriv_curvedWitnessAlpha12, deriv_curvedWitnessBeta2,
        deriv_curvedWitnessGamma2, curvedWitnessGamma2, Pi.zero_apply, mul_zero, add_zero]; ring
    have he_eq : ruledEInner cubicWalkerF curvedWitnessAlpha12 curvedWitnessBeta2
        curvedWitnessGamma2 u = (fu - 1) / 4 := by
      simp only [fu, ruledEInner_def, curvedWitnessBeta2, curvedWitnessGamma2]; ring
    rw [IsNonDegenerateWalkerAt_def, det_walkerFirstFundForm_type2 cubicWalkerF
      curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2 ht2U hu, ruledDetType2_def]
    exact det_type2_bounds_ne_zero hu0.1 hu0.2 (hfu_id ▸ hfu.1) (hfu_id ▸ hfu.2)
      ha_eq hb_eq hc_eq he_eq
  have hK : walkerGaussCurv cubicWalkerF
      (twoRuledMap curvedWitnessAlpha12 curvedWitnessBeta2 curvedWitnessGamma2) 0 ≠ 0 := by
    have hKeq := walkerGaussCurv_twoRuled_congr_at (f₁ := cubicWalkerF) (f₂ := curvedWalkerF)
      (u := 0) ((ht2U.1 0 h0U).of_le (by decide)) ((ht2U.2.1 0 h0U).of_le (by decide))
      ((ht2U.2.2.1 0 h0U).of_le (by decide))
      (by simp [cubicWalkerF, curvedWalkerF, twoRuledMap_apply, curvedWitnessAlpha12,
        curvedWitnessBeta2, curvedWitnessGamma2])
      (by rw [walkerF3_cubicWalkerF, walkerF3_curvedWalkerF]
          simp [twoRuledMap_apply, curvedWitnessAlpha12, curvedWitnessBeta2, curvedWitnessGamma2])
      (by rw [walkerF4_cubicWalkerF, walkerF4_curvedWalkerF]
          simp [twoRuledMap_apply, curvedWitnessAlpha12, curvedWitnessBeta2, curvedWitnessGamma2])
    rw [hKeq]; exact curvedType2_nondegenerate_and_nonflat.2.2.2.2
  exact ⟨cubicWalkerF, curvedWitnessAlpha12, curvedWitnessBeta2, curvedWitnessGamma2, U,
    contDiffOn_cubicWalkerF, walkerF34_cubicWalkerF, ht2U, hU, hnd, ⟨0, h0U⟩, hK⟩

private def nonflatType3Alpha (t : ℝ) : Fin 4 → ℝ | 0 => 0 | 1 => t | 2 => 1 | 3 => 1 + t
private def nonflatType3Beta (t : ℝ) : Fin 4 → ℝ | 0 => 1 | 1 => t | 2 => 0 | 3 => 0
private def nonflatType3Gamma (_t : ℝ) : Fin 4 → ℝ | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0

private lemma deriv_nonflatType3Alpha (t : ℝ) :
    deriv nonflatType3Alpha t = fun i : Fin 4 ↦ match i with | 1 => 1 | 3 => 1 | _ => 0 :=
  (hasDerivAt_fin4 fun i ↦ by
    fin_cases i <;> dsimp only [nonflatType3Alpha]
    · exact hasDerivAt_const t (0 : ℝ)
    · exact hasDerivAt_id' t
    · exact hasDerivAt_const t (1 : ℝ)
    · simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).deriv

private lemma deriv_nonflatType3Beta (t : ℝ) :
    deriv nonflatType3Beta t = fun i : Fin 4 ↦ match i with | 1 => 1 | _ => 0 :=
  (hasDerivAt_fin4 fun i ↦ by
    fin_cases i <;> dsimp only [nonflatType3Beta]
    · exact hasDerivAt_const t (1 : ℝ)
    · exact hasDerivAt_id' t
    · exact hasDerivAt_const t (0 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)).deriv

private lemma deriv2_nonflatType3Alpha (t : ℝ) : deriv (deriv nonflatType3Alpha) t = 0 := by
  have hfun : deriv nonflatType3Alpha =
      fun _ (i : Fin 4) ↦ match i with | 1 => 1 | 3 => 1 | _ => 0 := by
    ext s i; exact congr_fun (deriv_nonflatType3Alpha s) i
  rw [hfun]; exact deriv_const t _

/-- **Non-vacuity of the standing type-3 non-flatness hypotheses**: there exist `f, α, β, γ, U`
satisfying all standing hypotheses of `not_all_type3_nonflat` (`f` smooth on `ℝ⁴`, `f₃ ≠ 0` and
`f₄ ≠ 0` everywhere on `ℝ⁴`, type-3 on a nonempty open box `U`, and everywhere non-degenerate on
`U`) that is genuinely non-flat (`walkerGaussCurv ≠ 0` at `u = 0`). -/
theorem nonflat_type3_hypotheses_nonvacuous :
    ∃ (f : ℝ → ℝ → ℝ) (α β γ : ℝ → Fin 4 → ℝ) (U : Set (Fin 3 → ℝ)),
      ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) ⊤ ∧
        (∀ x : Fin 4 → ℝ, walkerF3 f x ≠ 0 ∧ walkerF4 f x ≠ 0) ∧
        IsTwoRuledType3 f α β γ U ∧
        IsOpen U ∧
        (∀ u ∈ U, IsNonDegenerateWalkerAt f (twoRuledMap α β γ) u) ∧
        U.Nonempty ∧
        walkerGaussCurv f (twoRuledMap α β γ) 0 ≠ 0 := by
  let U : Set (Fin 3 → ℝ) := {u | |u 0| < 1 / 8 ∧ |u 1| < 1 / 8 ∧ |u 2| < 1 / 8}
  have hU : IsOpen U := isOpen_box3 (1 / 8)
  have h0U : (0 : Fin 3 → ℝ) ∈ U := by simp [U]
  have ht3U : IsTwoRuledType3 cubicWalkerF nonflatType3Alpha nonflatType3Beta
      nonflatType3Gamma U := by
    refine ⟨fun _ _ ↦ (contDiff_pi.mpr fun i ↦ by
        fin_cases i <;> dsimp only [nonflatType3Alpha] <;> fun_prop).contDiffAt,
      fun _ _ ↦ (contDiff_pi.mpr fun i ↦ by
        fin_cases i <;> dsimp only [nonflatType3Beta] <;> fun_prop).contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt, fun u _ ↦ ?_⟩
    simp [walkerBilin_self, nonflatType3Beta, nonflatType3Gamma]
  have hD : ∀ u : Fin 3 → ℝ, ruledDetType3 cubicWalkerF nonflatType3Alpha nonflatType3Beta
      nonflatType3Gamma u = 2 * u 0 *
        cubicWalkerF (twoRuledMap nonflatType3Alpha nonflatType3Beta nonflatType3Gamma u 2)
          (twoRuledMap nonflatType3Alpha nonflatType3Beta nonflatType3Gamma u 3) -
        2 * (1 + u 1) := fun u ↦ by
    have hdg : deriv nonflatType3Gamma (u 0) = 0 := deriv_const (u 0) _
    simp only [ruledDetType3_def, ruledA_def, ruledB_def, ruledC_def, ruledEInner_def, ruledE_def,
      ruledF_def, deriv_nonflatType3Alpha, deriv_nonflatType3Beta, hdg, nonflatType3Beta,
      nonflatType3Gamma, Pi.zero_apply]; ring
  have hnd : ∀ u ∈ U, IsNonDegenerateWalkerAt cubicWalkerF
      (twoRuledMap nonflatType3Alpha nonflatType3Beta nonflatType3Gamma) u := by
    intro u hu
    have huMem : u ∈ U := hu
    rcases hu with ⟨hu0, hu1, hu2⟩; rw [abs_lt] at hu0 hu1 hu2
    have hp := cubic_small_bound hu2.1 hu2.2
    have hq := cubic_small_bound hu0.1 hu0.2
    set fu := cubicWalkerF
      (twoRuledMap nonflatType3Alpha nonflatType3Beta nonflatType3Gamma u 2)
      (twoRuledMap nonflatType3Alpha nonflatType3Beta nonflatType3Gamma u 3)
    have hfu_eq : fu = ((u 2) ^ 3 / 3 + u 2) + ((u 0) ^ 3 / 3 + u 0) + 1 := by
      simp only [fu, cubicWalkerF, twoRuledMap_apply, nonflatType3Alpha, nonflatType3Beta,
        nonflatType3Gamma]; ring
    rw [IsNonDegenerateWalkerAt_def, det_walkerFirstFundForm_type3 cubicWalkerF
      nonflatType3Alpha nonflatType3Beta nonflatType3Gamma ht3U huMem, hD u]
    nlinarith [hp.1, hp.2, hq.1, hq.2]
  have hK : walkerGaussCurv cubicWalkerF
      (twoRuledMap nonflatType3Alpha nonflatType3Beta nonflatType3Gamma) 0 ≠ 0 := by
    have hdetg : (walkerFirstFundForm cubicWalkerF
        (twoRuledMap nonflatType3Alpha nonflatType3Beta nonflatType3Gamma) 0).det = -2 := by
      rw [det_walkerFirstFundForm_type3 cubicWalkerF nonflatType3Alpha nonflatType3Beta
        nonflatType3Gamma ht3U h0U, hD 0]; norm_num
    have hA : ruledNormFactor cubicWalkerF nonflatType3Alpha nonflatType3Beta
        nonflatType3Gamma 0 = Real.sqrt 2 := by
      rw [ruledNormFactor_type3_eq cubicWalkerF nonflatType3Alpha nonflatType3Beta
        nonflatType3Gamma ht3U h0U, hD 0]; norm_num
    have hdeth : (walkerSecondFundForm cubicWalkerF
        (twoRuledMap nonflatType3Alpha nonflatType3Beta nonflatType3Gamma) 0).det ≠ 0 := by
      have hdg : deriv nonflatType3Gamma 0 = 0 := deriv_const 0 _
      rw [walkerSecondFundForm_twoRuledMap cubicWalkerF
        ((ht3U.1 0 h0U).of_le (by decide)) ((ht3U.2.1 0 h0U).of_le (by decide))
        ((ht3U.2.2.1 0 h0U).of_le (by decide)), Matrix.det_fin_three]
      simp [ruledH11_def, ruledH12_def, ruledH13_def, ruledH22_def, ruledH23_def, ruledH33_def,
        ruledNormalVec_def, hA, walkerF3_cubicWalkerF, walkerF4_cubicWalkerF, walkerBilin_eq,
        deriv_nonflatType3Alpha, deriv2_nonflatType3Alpha, deriv_nonflatType3Beta, hdg,
        ruledG1_def, ruledG2_def, ruledG3_def, ruledG4_def, ruledE_def, nonflatType3Alpha,
        nonflatType3Beta, nonflatType3Gamma, cubicWalkerF]
    rw [walkerGaussCurv_def, div_ne_zero_iff]; exact ⟨hdeth, by rw [hdetg]; norm_num⟩
  exact ⟨cubicWalkerF, nonflatType3Alpha, nonflatType3Beta, nonflatType3Gamma, U,
    contDiffOn_cubicWalkerF, walkerF34_cubicWalkerF, ht3U, hU, hnd, ⟨0, h0U⟩, hK⟩

private def orthType3Alpha (t : ℝ) : Fin 4 → ℝ | 0 => 0 | 1 => 0 | 2 => 1 + t | 3 => 1 + t
private def orthType3Beta (_t : ℝ) : Fin 4 → ℝ | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0
private def orthType3Gamma (_t : ℝ) : Fin 4 → ℝ | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0

private lemma deriv_orthType3Alpha (t : ℝ) :
    deriv orthType3Alpha t = fun i : Fin 4 ↦
      match i with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 :=
  (hasDerivAt_fin4 fun i ↦ by
    fin_cases i <;> dsimp only [orthType3Alpha]
    · exact hasDerivAt_const t (0 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)
    · simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
    · simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).deriv

/-- **Non-vacuity of the standing orthogonal type-3 hypotheses**: there exist `f, α, β, γ, U`
with `f` smooth and `f₃ ≠ 0, f₄ ≠ 0` everywhere, a smooth `3D` immersion of type-3 with
orthogonal directors on the nonempty open set `U = ℝ³` (`ruledB ≠ 0`, `ruledC ≠ 0`),
satisfying `ruledMeanNumerType3Orth = 0` everywhere on `U`, yet failing
`IsMinimalWalkerHypersurfaceOn` (because orthogonality forces `det[g_{ij}] = 0`). -/
theorem type3_orth_hypotheses_nonvacuous :
    ∃ (f : ℝ → ℝ → ℝ) (α β γ : ℝ → Fin 4 → ℝ) (U : Set (Fin 3 → ℝ)),
      ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) ⊤ ∧
        (∀ x : Fin 4 → ℝ, walkerF3 f x ≠ 0 ∧ walkerF4 f x ≠ 0) ∧
        IsTwoRuledType3 f α β γ U ∧
        IsOrthogonalDirectors f α β γ U ∧
        IsOpen U ∧
        U.Nonempty ∧
        (∀ u ∈ U, LinearIndependent ℝ
          (fun i : Fin 3 ↦ PseudoEuclidean.coordPartial i (twoRuledMap α β γ) u)) ∧
        (∀ u ∈ U, ruledB f α β γ u ≠ 0 ∧ ruledC f α β γ u ≠ 0) ∧
        (∀ u ∈ U, ruledMeanNumerType3Orth f α β γ u = 0) ∧
        ¬ IsMinimalWalkerHypersurfaceOn f (twoRuledMap α β γ) U := by
  have ht3 : IsTwoRuledType3 cubicWalkerF orthType3Alpha orthType3Beta orthType3Gamma Set.univ := by
    refine ⟨fun _ _ ↦ (contDiff_pi.mpr fun i ↦ by
        fin_cases i <;> dsimp only [orthType3Alpha] <;> fun_prop).contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt,
      fun _ _ ↦ (contDiff_constVec _).contDiffAt, fun u _ ↦ ?_⟩
    simp [walkerBilin_self, orthType3Beta, orthType3Gamma]
  have horth : IsOrthogonalDirectors cubicWalkerF orthType3Alpha orthType3Beta orthType3Gamma
      Set.univ := fun u _ ↦ by simp [walkerBilin_eq, orthType3Beta, orthType3Gamma]
  have hlin : ∀ u ∈ (Set.univ : Set (Fin 3 → ℝ)),
      LinearIndependent ℝ (fun i : Fin 3 ↦
        PseudoEuclidean.coordPartial i
          (twoRuledMap orthType3Alpha orthType3Beta orthType3Gamma) u) := by
    intro u hu
    have hdb : deriv orthType3Beta (u 0) = 0 := deriv_const (u 0) _
    have hdg : deriv orthType3Gamma (u 0) = 0 := deriv_const (u 0) _
    have h0 : PseudoEuclidean.coordPartial 0
        (twoRuledMap orthType3Alpha orthType3Beta orthType3Gamma) u =
        deriv orthType3Alpha (u 0) := by
      rw [coordPartial_zero_twoRuledMap ((ht3.1 u hu).differentiableAt (by decide))
        ((ht3.2.1 u hu).differentiableAt (by decide))
        ((ht3.2.2.1 u hu).differentiableAt (by decide)),
        hdb, hdg, smul_zero, smul_zero, add_zero, add_zero]
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcomp : ∀ k : Fin 4,
        c 0 * deriv orthType3Alpha (u 0) k + c 1 * orthType3Beta (u 0) k +
          c 2 * orthType3Gamma (u 0) k = 0 := fun k ↦ by
      have h := congr_fun hc k
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        h0, coordPartial_one_twoRuledMap, coordPartial_two_twoRuledMap] at h
      exact h
    have hc0 := hcomp 0; have hc1 := hcomp 1; have hc2 := hcomp 2
    rw [deriv_orthType3Alpha] at hc0 hc1 hc2
    change c 0 * 0 + c 1 * 1 + c 2 * 0 = 0 at hc0
    change c 0 * 0 + c 1 * 0 + c 2 * 1 = 0 at hc1
    change c 0 * 1 + c 1 * 0 + c 2 * 0 = 0 at hc2
    fin_cases i <;> dsimp <;> linarith
  have hbc : ∀ u ∈ (Set.univ : Set (Fin 3 → ℝ)),
      ruledB cubicWalkerF orthType3Alpha orthType3Beta orthType3Gamma u ≠ 0 ∧
        ruledC cubicWalkerF orthType3Alpha orthType3Beta orthType3Gamma u ≠ 0 := by
    intro u _
    have hdb : deriv orthType3Beta (u 0) = 0 := deriv_const (u 0) _
    have hdg : deriv orthType3Gamma (u 0) = 0 := deriv_const (u 0) _
    have hb1 : ruledB cubicWalkerF orthType3Alpha orthType3Beta orthType3Gamma u = 1 := by
      simp [ruledB_def, ruledF_def, deriv_orthType3Alpha, hdb, hdg, orthType3Beta]
    have hc1 : ruledC cubicWalkerF orthType3Alpha orthType3Beta orthType3Gamma u = 1 := by
      simp [ruledC_def, ruledE_def, deriv_orthType3Alpha, hdb, hdg, orthType3Gamma]
    exact ⟨by rw [hb1]; exact one_ne_zero, by rw [hc1]; exact one_ne_zero⟩
  have hnum : ∀ u ∈ (Set.univ : Set (Fin 3 → ℝ)),
      ruledMeanNumerType3Orth cubicWalkerF orthType3Alpha orthType3Beta orthType3Gamma u = 0 := by
    intro u _
    simp [ruledMeanNumerType3Orth_def, ruledUnnormH22_def, ruledUnnormH23_def, ruledUnnormH33_def,
      orthType3Beta, orthType3Gamma]
  exact ⟨cubicWalkerF, orthType3Alpha, orthType3Beta, orthType3Gamma, Set.univ,
    contDiffOn_cubicWalkerF, walkerF34_cubicWalkerF, ht3, horth, isOpen_univ,
    ⟨0, Set.mem_univ 0⟩, hlin, hbc, hnum,
    not_isMinimalWalkerHypersurfaceOn_type3_of_orth cubicWalkerF orthType3Alpha orthType3Beta
      orthType3Gamma ht3 horth ⟨0, Set.mem_univ 0⟩⟩

end NonFlatnessCounterexamples

end Papers.arxiv_2212_02121
