module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "Quadratic first integrals of constrained autonomous conservative dynamical systems with
   fixed energy", arXiv:2209.04700 (v1), https://arxiv.org/abs/2209.04700, DOI:
   https://doi.org/10.3390/sym14091870. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2209_04700.OffDiagConformalMetric
public import Papers.arxiv_2209_04700.OffDiagConformalSymmetries

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Killing-Vector-Free (`f = -x³ e^y (x + e^y)`) and Lorentzian Toda Metrics (`eq.2d32`–`eq.2d50`)

Formalization of Sections 6.2 and 6.3 (plus Remark 2) of Mitsopoulos and Tsamparlis
(`arXiv:2209.04700v1`, Symmetry 14(9), 1870, 2022), proved under standard Lean axioms.

## Main declarations
- Section 6.2 (`f = -x³ e^y (x + e^y)`): `kvFreeDomain`, `kvFreeF`, `kvFreeMetric` (`eq.2d32`),
  `scalarCurvature_kvFreeMetric`, `isConstrainedGeodesic_kvFreeMetric_iff`
  (`eq.2d33.1`–`eq.2d33.3`), `kvFree_isKillingField_eq_zero` (full nonexistence of nontrivial
  Killing vector fields), `kvFree_integrability_A2_zero` (`eq.2d34`),
  `kvFreeQFI_isOffDiagQFIPDESolution` (`eq.2d35`–`eq.2d37`), `kvFreeQFI_isConstrainedQFI`
  (`eq.2d39`), `kvFree_zeroQFI_integration` (`eq.2d40`–`eq.2d43`), and `kvFree_lapse_remark2`
  (Remark 2).
- Section 6.3 (Lorentzian Toda metric): `todaF` (`eq.2d44`), `todaMetric` (`eq.2d45`),
  `scalarCurvature_todaMetric_eq_zero_iff` (`R = 0 ↔ b₃ = 2(b₂ - b₁)`),
  `todaQFI_isOffDiagQFIPDESolution` (`eq.2d46`–`eq.2d48`), and
  `todaQFI_isConstrainedQFI` (`eq.2d50`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2209_04700

open TauCeti.Manifold

/-! ### 1. Section 6.2: The Killing-Vector-Free Metric `f(x, y) = -x³ e^y (x + e^y)` -/

section KVFree

/-- The open domain `{(x, y) : ℝ × ℝ | x ≠ 0 ∧ x + exp y ≠ 0}` for `eq.2d32`. -/
def kvFreeDomain : Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | p.1 ≠ 0 ∧ p.1 + Real.exp p.2 ≠ 0},
    (isOpen_ne.preimage continuous_fst).inter
      (isOpen_ne.preimage (continuous_fst.add (Real.continuous_exp.comp continuous_snd)))⟩

theorem kvFreeDomain_def :
    kvFreeDomain =
      ⟨{p : ℝ × ℝ | p.1 ≠ 0 ∧ p.1 + Real.exp p.2 ≠ 0},
        (isOpen_ne.preimage continuous_fst).inter
          (isOpen_ne.preimage (continuous_fst.add (Real.continuous_exp.comp continuous_snd)))⟩ := by
  rfl

@[simp, grind =] theorem mem_kvFreeDomain_iff (p : ℝ × ℝ) :
    p ∈ kvFreeDomain ↔ p.1 ≠ 0 ∧ p.1 + Real.exp p.2 ≠ 0 := by rfl

/-- The conformal factor `f(x, y) = -x³ e^y (x + e^y)` of Section 6.2 (`eq.2d32`). -/
def kvFreeF (p : ℝ × ℝ) : ℝ := -p.1 ^ 3 * Real.exp p.2 * (p.1 + Real.exp p.2)

theorem kvFreeF_def (p : ℝ × ℝ) : kvFreeF p = -p.1 ^ 3 * Real.exp p.2 * (p.1 + Real.exp p.2) := by
  rfl

@[simp, grind =] theorem kvFreeF_apply (x y : ℝ) :
    kvFreeF (x, y) = -x ^ 3 * Real.exp y * (x + Real.exp y) := by rfl

theorem kvFreeF_ne {U : Opens (ℝ × ℝ)} (hU : ∀ p : U, p.1.1 ≠ 0 ∧ p.1.1 + Real.exp p.1.2 ≠ 0)
    (p : U) : kvFreeF p.1 ≠ 0 := by
  rw [kvFreeF_def]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (hU p).1))
    (Real.exp_ne_zero p.1.2)) (hU p).2

theorem contMDiff_kvFreeF (U : Opens (ℝ × ℝ)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (kvFreeF ∘ Subtype.val : U → ℝ) := by
  have hc : ContDiff ℝ ∞ kvFreeF := by
    change ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ -z.1 ^ 3 * Real.exp z.2 * (z.1 + Real.exp z.2))
    fun_prop
  exact hc.contMDiff.comp contMDiff_subtype_val

/-- The 2D Lorentzian metric `γ_{ab} = -x³ e^y (x + e^y) [[0, 1], [1, 0]]` (`eq.2d32`). -/
def kvFreeMetric (U : Opens (ℝ × ℝ)) (hU : ∀ p : U, p.1.1 ≠ 0 ∧ p.1.1 + Real.exp p.1.2 ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := U) :=
  offDiagConformalMetric U kvFreeF (contMDiff_kvFreeF U) (kvFreeF_ne hU)

theorem kvFreeMetric_def (U : Opens (ℝ × ℝ))
    (hU : ∀ p : U, p.1.1 ≠ 0 ∧ p.1.1 + Real.exp p.1.2 ≠ 0) :
    kvFreeMetric U hU =
      offDiagConformalMetric U kvFreeF (contMDiff_kvFreeF U) (kvFreeF_ne hU) := by rfl

@[simp, grind =] theorem kvFreeMetric_apply (U : Opens (ℝ × ℝ))
    (hU : ∀ p : U, p.1.1 ≠ 0 ∧ p.1.1 + Real.exp p.1.2 ≠ 0) (p : U)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    kvFreeMetric U hU p v w =
      (-p.1.1 ^ 3 * Real.exp p.1.2 * (p.1.1 + Real.exp p.1.2)) *
        ((offDiagCoord p v).1 * (offDiagCoord p w).2 +
          (offDiagCoord p v).2 * (offDiagCoord p w).1) :=
  offDiagConformalMetric_apply U kvFreeF _ (kvFreeF_ne hU) p v w

private theorem hasFDerivAt_snd_exp (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ Real.exp w.2)
      ((Real.exp z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  convert (Real.hasDerivAt_exp z.2).hasFDerivAt.comp z hasFDerivAt_snd using 1
  · rfl
  · exact ContinuousLinearMap.ext fun v ↦ by simp; ring

private theorem hasFDerivAt_kvFreeF (z : ℝ × ℝ) :
    HasFDerivAt kvFreeF
      ((-z.1 ^ 2 * Real.exp z.2 * (4 * z.1 + 3 * Real.exp z.2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-z.1 ^ 3 * Real.exp z.2 * (z.1 + 2 * Real.exp z.2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have hx : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hy := hasFDerivAt_snd_exp z
  have hx3 : HasFDerivAt (fun w : ℝ × ℝ ↦ -w.1 ^ 3)
      ((-3 * z.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have h := ((hasDerivAt_pow 3 z.1).neg).hasFDerivAt.comp z hx
    convert h using 1
    · rfl
    · exact ContinuousLinearMap.ext fun v ↦ by simp; ring
  convert (hx3.mul hy).mul (hx.add hy) using 1
  · funext w; simp [kvFreeF]
  · exact ContinuousLinearMap.ext fun v ↦ by simp; ring

theorem partialXOn_kvFreeF (U : Opens (ℝ × ℝ)) (p : U) :
    partialXOn U kvFreeF p = -p.1.1 ^ 2 * Real.exp p.1.2 * (4 * p.1.1 + 3 * Real.exp p.1.2) := by
  rw [partialXOn_apply]
  exact (mvfderiv_comp_val_of_hasFDerivAt (hasFDerivAt_kvFreeF p.1)
    (offDiagPartialX U p)).trans (by simp [offDiagCoord_offDiagPartialX])

theorem partialYOn_kvFreeF (U : Opens (ℝ × ℝ)) (p : U) :
    partialYOn U kvFreeF p = -p.1.1 ^ 3 * Real.exp p.1.2 * (p.1.1 + 2 * Real.exp p.1.2) := by
  rw [partialYOn_apply]
  exact (mvfderiv_comp_val_of_hasFDerivAt (hasFDerivAt_kvFreeF p.1)
    (offDiagPartialY U p)).trans (by simp [offDiagCoord_offDiagPartialY])

private theorem hasFDerivAt_partialX_kvFreeF (z : ℝ × ℝ) :
    HasFDerivAt
      (fun w : ℝ × ℝ ↦ -w.1 ^ 2 * Real.exp w.2 * (4 * w.1 + 3 * Real.exp w.2))
      ((-z.1 * Real.exp z.2 * (12 * z.1 + 6 * Real.exp z.2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-z.1 ^ 2 * Real.exp z.2 * (4 * z.1 + 6 * Real.exp z.2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have hx : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hy := hasFDerivAt_snd_exp z
  have hx2 : HasFDerivAt (fun w : ℝ × ℝ ↦ -w.1 ^ 2)
      ((-2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have h := ((hasDerivAt_pow 2 z.1).neg).hasFDerivAt.comp z hx
    convert h using 1
    · rfl
    · exact ContinuousLinearMap.ext fun v ↦ by simp; ring
  convert (hx2.mul hy).mul ((hx.const_mul 4).add (hy.const_mul 3)) using 1
  exact ContinuousLinearMap.ext fun v ↦ by simp; ring

theorem partialXYOn_kvFreeF (U : Opens (ℝ × ℝ)) (p : U) :
    partialXYOn U kvFreeF p = -p.1.1 ^ 2 * Real.exp p.1.2 * (4 * p.1.1 + 6 * Real.exp p.1.2) := by
  have hfn : partialXOn U kvFreeF =
      (fun z : ℝ × ℝ ↦ -z.1 ^ 2 * Real.exp z.2 * (4 * z.1 + 3 * Real.exp z.2)) ∘
        (Subtype.val : U → ℝ × ℝ) := funext fun q ↦ partialXOn_kvFreeF U q
  rw [partialXYOn_apply, hfn]
  exact (mvfderiv_comp_val_of_hasFDerivAt (hasFDerivAt_partialX_kvFreeF p.1)
    (offDiagPartialY U p)).trans (by simp [offDiagCoord_offDiagPartialY])

theorem partialXXOn_kvFreeF (U : Opens (ℝ × ℝ)) (p : U) :
    partialXXOn U kvFreeF p = -p.1.1 * Real.exp p.1.2 * (12 * p.1.1 + 6 * Real.exp p.1.2) := by
  have hfn : partialXOn U kvFreeF =
      (fun z : ℝ × ℝ ↦ -z.1 ^ 2 * Real.exp z.2 * (4 * z.1 + 3 * Real.exp z.2)) ∘
        (Subtype.val : U → ℝ × ℝ) := funext fun q ↦ partialXOn_kvFreeF U q
  rw [partialXXOn_apply, hfn]
  exact (mvfderiv_comp_val_of_hasFDerivAt (hasFDerivAt_partialX_kvFreeF p.1)
    (offDiagPartialX U p)).trans (by simp [offDiagCoord_offDiagPartialX])

theorem partialYYOn_kvFreeF (U : Opens (ℝ × ℝ)) (p : U) :
    partialYYOn U kvFreeF p = -p.1.1 ^ 3 * Real.exp p.1.2 * (p.1.1 + 4 * Real.exp p.1.2) := by
  have hfn : partialYOn U kvFreeF =
      (fun z : ℝ × ℝ ↦ -z.1 ^ 3 * Real.exp z.2 * (z.1 + 2 * Real.exp z.2)) ∘
        (Subtype.val : U → ℝ × ℝ) := funext fun q ↦ partialYOn_kvFreeF U q
  have hfd : HasFDerivAt
      (fun z : ℝ × ℝ ↦ -z.1 ^ 3 * Real.exp z.2 * (z.1 + 2 * Real.exp z.2))
      ((-p.1.1 ^ 2 * Real.exp p.1.2 * (4 * p.1.1 + 6 * Real.exp p.1.2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-p.1.1 ^ 3 * Real.exp p.1.2 * (p.1.1 + 4 * Real.exp p.1.2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p.1 := by
    have hx : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p.1 :=
      hasFDerivAt_fst
    have hy := hasFDerivAt_snd_exp p.1
    have hx3 : HasFDerivAt (fun w : ℝ × ℝ ↦ -w.1 ^ 3)
        ((-3 * p.1.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p.1 := by
      have h := ((hasDerivAt_pow 3 p.1.1).neg).hasFDerivAt.comp p.1 hx
      convert h using 1
      · rfl
      · exact ContinuousLinearMap.ext fun v ↦ by simp; ring
    convert (hx3.mul hy).mul (hx.add (hy.const_mul 2)) using 1
    exact ContinuousLinearMap.ext fun v ↦ by simp; ring
  rw [partialYYOn_apply, hfn]
  exact (mvfderiv_comp_val_of_hasFDerivAt hfd (offDiagPartialY U p)).trans
    (by simp [offDiagCoord_offDiagPartialY])

/-- Riemann curvature component `R_{1212} = x³ e^{2y} / (x + e^y)` for `eq.2d32`
(`main.tex:884`). -/
theorem riemann_kvFreeMetric {U : Opens (ℝ × ℝ)}
    (hU : ∀ p : U, p.1.1 ≠ 0 ∧ p.1.1 + Real.exp p.1.2 ≠ 0) (p : U) :
    kvFreeMetric U hU p
      ((kvFreeMetric U hU).leviCivitaConnection.curvatureTensor p
        (offDiagPartialX U p) (offDiagPartialY U p) (offDiagPartialY U p))
      (offDiagPartialX U p) =
      p.1.1 ^ 3 * Real.exp p.1.2 ^ 2 / (p.1.1 + Real.exp p.1.2) := by
  rw [kvFreeMetric_def, offDiagConformalMetric_curvatureTensor_partialX_partialY_partialY_partialX,
    offDiagCurvatureNum_apply, partialXYOn_kvFreeF, partialXOn_kvFreeF, partialYOn_kvFreeF,
    kvFreeF_def]
  have hx := (hU p).1; have hxe := (hU p).2; have he := Real.exp_ne_zero p.1.2
  field_simp [hx, hxe, he]; ring

/-- Scalar curvature `R = -2 / (x³ (x + e^y)³)` for `eq.2d32` (`main.tex:884`). -/
theorem scalarCurvature_kvFreeMetric {U : Opens (ℝ × ℝ)}
    (hU : ∀ p : U, p.1.1 ≠ 0 ∧ p.1.1 + Real.exp p.1.2 ≠ 0) (p : U) :
    (kvFreeMetric U hU).scalarCurvature (kvFreeMetric U hU).leviCivitaConnection p =
      -2 / (p.1.1 ^ 3 * (p.1.1 + Real.exp p.1.2) ^ 3) := by
  rw [kvFreeMetric_def, scalarCurvature_offDiagConformalMetric, offDiagCurvatureNum_apply,
    partialXYOn_kvFreeF, partialXOn_kvFreeF, partialYOn_kvFreeF, kvFreeF_def]
  have hx := (hU p).1; have hxe := (hU p).2; have he := Real.exp_ne_zero p.1.2
  field_simp [hx, hxe, he]; ring

/-- **Constrained geodesic system (`eq.2d33.1`–`eq.2d33.3`)** for `f = -x³ e^y (x + e^y)`. -/
theorem isConstrainedGeodesic_kvFreeMetric_iff {U : Opens (ℝ × ℝ)}
    (hU : ∀ p : U, p.1.1 ≠ 0 ∧ p.1.1 + Real.exp p.1.2 ≠ 0) {γ : ℝ → U} {s : Set ℝ}
    (hs : IsOpen s) (E₀ : ℝ) :
    ((kvFreeMetric U hU).IsPseudoGeodesicCurveOn γ s ∧
        ∀ t ∈ s, (1 / 2 : ℝ) * kvFreeMetric U hU (γ t)
          (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t)
          (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) = E₀) ↔
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 2 γ s ∧
        ∀ t ∈ s,
          deriv (deriv (fun r ↦ (γ r).1.1)) t +
              (1 / ((γ t).1.1 + Real.exp (γ t).1.2) + 3 / (γ t).1.1) *
                (deriv (fun r ↦ (γ r).1.1) t) ^ 2 = 0 ∧
            deriv (deriv (fun r ↦ (γ r).1.2)) t +
              (Real.exp (γ t).1.2 / ((γ t).1.1 + Real.exp (γ t).1.2) + 1) *
                (deriv (fun r ↦ (γ r).1.2) t) ^ 2 = 0 ∧
            -((γ t).1.1 ^ 3) * Real.exp (γ t).1.2 * ((γ t).1.1 + Real.exp (γ t).1.2) *
              deriv (fun r ↦ (γ r).1.1) t * deriv (fun r ↦ (γ r).1.2) t = E₀ := by
  rw [kvFreeMetric_def, isPseudoGeodesicCurveOn_offDiagConformalMetric_iff_of_isOpen (U := U) hs,
    and_assoc]
  refine and_congr_right fun hγ ↦ ?_
  have h_eq (t : ℝ) :
      partialXOn U kvFreeF (γ t) / kvFreeF (γ t).1 =
        1 / ((γ t).1.1 + Real.exp (γ t).1.2) + 3 / (γ t).1.1 ∧
      partialYOn U kvFreeF (γ t) / kvFreeF (γ t).1 =
        Real.exp (γ t).1.2 / ((γ t).1.1 + Real.exp (γ t).1.2) + 1 := by
    rw [partialXOn_kvFreeF, partialYOn_kvFreeF, kvFreeF_def]
    have hx := (hU (γ t)).1; have hxe := (hU (γ t)).2; have he := Real.exp_ne_zero (γ t).1.2
    exact ⟨by field_simp [hx, hxe, he]; ring, by field_simp [hx, hxe, he]; ring⟩
  have h_ene (t : ℝ) (ht : t ∈ s) :
      (1 / 2 : ℝ) * offDiagConformalMetric U kvFreeF (contMDiff_kvFreeF U) (kvFreeF_ne hU) (γ t)
        (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) = E₀ ↔
        -((γ t).1.1 ^ 3) * Real.exp (γ t).1.2 * ((γ t).1.1 + Real.exp (γ t).1.2) *
          deriv (fun r ↦ (γ r).1.1) t * deriv (fun r ↦ (γ r).1.2) t = E₀ := by
    have he := (half_offDiagConformalMetric_curveVelocityWithin_eq_iff (U := U) (f := kvFreeF)
      (hf := contMDiff_kvFreeF U) (hf_ne := kvFreeF_ne hU)
      (hγ.mdifferentiableOn (by decide) t ht) (hs.uniqueDiffWithinAt ht) E₀)
    have hnhds := hs.mem_nhds ht
    rw [derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds hnhds, kvFreeF_def] at he
    simpa only [neg_mul, mul_assoc] using he
  constructor
  · rintro ⟨h1, h2⟩ t ht
    obtain ⟨hx, hy⟩ := h1 t ht
    obtain ⟨hx', hy'⟩ := h_eq t
    rw [hx'] at hx; rw [hy'] at hy
    exact ⟨hx, hy, (h_ene t ht).1 (h2 t ht)⟩
  · intro h
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ (h_ene t ht).2 (h t ht).2.2⟩
    obtain ⟨hx, hy, _⟩ := h t ht
    obtain ⟨hx', hy'⟩ := h_eq t
    rw [hx', hy']; exact ⟨hx, hy⟩

private theorem kvFree_ode_vanish {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁)
    (hsub_x0 : ∀ x ∈ Ioo x₀ x₁, x ≠ 0) {F₁ F₂ : ℝ → ℝ}
    (hF₁ : ∀ y ∈ Ioo y₀ y₁, ContDiffAt ℝ ∞ F₁ y) (hF₂ : ∀ x ∈ Ioo x₀ x₁, ContDiffAt ℝ ∞ F₂ x)
    (heq : ∀ x ∈ Ioo x₀ x₁, ∀ y ∈ Ioo y₀ y₁,
      F₂ x * (-x ^ 2 * Real.exp y * (4 * x + 3 * Real.exp y)) +
        F₁ y * (-x ^ 3 * Real.exp y * (x + 2 * Real.exp y)) +
        (-x ^ 3 * Real.exp y * (x + Real.exp y)) * (deriv F₁ y + deriv F₂ x) = 0) :
    (∀ y ∈ Ioo y₀ y₁, F₁ y = 0) ∧ (∀ x ∈ Ioo x₀ x₁, F₂ x = 0) := by
  set xm := (x₀ + x₁) / 2
  set ym := (y₀ + y₁) / 2
  have hxm : xm ∈ Ioo x₀ x₁ := by dsimp only [xm]; constructor <;> linarith
  have hym : ym ∈ Ioo y₀ y₁ := by dsimp only [ym]; constructor <;> linarith
  have hF₁_0 (y : ℝ) (hyy : y ∈ Ioo y₀ y₁) : DifferentiableAt ℝ F₁ y :=
    (hF₁ y hyy).differentiableAt (by simp)
  have hF₂_0 (x : ℝ) (hxx : x ∈ Ioo x₀ x₁) : DifferentiableAt ℝ F₂ x :=
    (hF₂ x hxx).differentiableAt (by simp)
  have hdF₁ (y : ℝ) (hyy : y ∈ Ioo y₀ y₁) : ContDiffAt ℝ 2 (deriv F₁) y := by
    rw [show deriv F₁ = fun r ↦ fderiv ℝ F₁ r 1 from funext fun r ↦ by
      rw [fderiv_eq_smul_deriv]; simp]
    exact ((hF₁ y hyy).fderiv_right (m := 2) (by decide)).clm_apply contDiffAt_const
  have hdF₂ (x : ℝ) (hxx : x ∈ Ioo x₀ x₁) : DifferentiableAt ℝ (deriv F₂) x := by
    have hcd : ContDiffAt ℝ 1 (deriv F₂) x := by
      rw [show deriv F₂ = fun r ↦ fderiv ℝ F₂ r 1 from funext fun r ↦ by
        rw [fderiv_eq_smul_deriv]; simp]
      exact ((hF₂ x hxx).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
    exact hcd.differentiableAt (by decide)
  let g₁ : ℝ → ℝ := fun x ↦ 4 * F₂ x + x * deriv F₂ x
  let g₂ : ℝ → ℝ := fun x ↦ 3 * F₂ x / x + deriv F₂ x
  let h₁ : ℝ → ℝ := fun y ↦ F₁ y + deriv F₁ y
  let h₂ : ℝ → ℝ := fun y ↦ Real.exp y * (2 * F₁ y + deriv F₁ y)
  have hg_sum : ∀ x ∈ Ioo x₀ x₁, ∀ y ∈ Ioo y₀ y₁,
      g₁ x + Real.exp y * g₂ x + x * h₁ y + h₂ y = 0 := fun x hxx y hyy ↦ by
    have hxne := hsub_x0 x hxx
    have hene := Real.exp_ne_zero y
    have h0 := heq x hxx y hyy
    have hmul : (-x ^ 3 * Real.exp y) * (g₁ x + Real.exp y * g₂ x + x * h₁ y + h₂ y) =
        F₂ x * (-x ^ 2 * Real.exp y * (4 * x + 3 * Real.exp y)) +
          F₁ y * (-x ^ 3 * Real.exp y * (x + 2 * Real.exp y)) +
          (-x ^ 3 * Real.exp y * (x + Real.exp y)) * (deriv F₁ y + deriv F₂ x) := by
      simp only [g₁, g₂, h₁, h₂]; field_simp [hxne]; ring
    rw [h0] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hxne)) hene)
  have hh₁_diff (y : ℝ) (hyy : y ∈ Ioo y₀ y₁) : ContDiffAt ℝ 2 h₁ y :=
    ((hF₁ y hyy).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).add (hdF₁ y hyy)
  have hh₂_diff (y : ℝ) (hyy : y ∈ Ioo y₀ y₁) : ContDiffAt ℝ 2 h₂ y :=
    (Real.contDiff_exp.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).mul
      (((contDiffAt_const (c := (2 : ℝ))).mul
        ((hF₁ y hyy).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))).add (hdF₁ y hyy))
  have hh₁'_diff (y : ℝ) (hyy : y ∈ Ioo y₀ y₁) : DifferentiableAt ℝ (deriv h₁) y := by
    have hcd : ContDiffAt ℝ 1 (deriv h₁) y := by
      rw [show deriv h₁ = fun r ↦ fderiv ℝ h₁ r 1 from funext fun r ↦ by
        rw [fderiv_eq_smul_deriv]; simp]
      exact ((hh₁_diff y hyy).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
    exact hcd.differentiableAt (by decide)
  have hh₂'_diff (y : ℝ) (hyy : y ∈ Ioo y₀ y₁) : DifferentiableAt ℝ (deriv h₂) y := by
    have hcd : ContDiffAt ℝ 1 (deriv h₂) y := by
      rw [show deriv h₂ = fun r ↦ fderiv ℝ h₂ r 1 from funext fun r ↦ by
        rw [fderiv_eq_smul_deriv]; simp]
      exact ((hh₂_diff y hyy).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
    exact hcd.differentiableAt (by decide)
  have hstep1 : ∀ x ∈ Ioo x₀ x₁, ∀ y ∈ Ioo y₀ y₁,
      Real.exp y * g₂ x + x * deriv h₁ y + deriv h₂ y = 0 := fun x hxx y hyy ↦ by
    let φ : ℝ → ℝ := fun r ↦ g₁ x + Real.exp r * g₂ x + x * h₁ r + h₂ r
    have hφ : HasDerivAt φ
        (0 + Real.exp y * g₂ x + x * deriv h₁ y + deriv h₂ y) y := by
      have d1 := ((Real.hasDerivAt_exp y).mul_const (g₂ x)).const_add (g₁ x)
      have d2 := (((hh₁_diff y hyy).differentiableAt (by decide)).hasDerivAt).const_mul x
      have d3 := ((hh₂_diff y hyy).differentiableAt (by decide)).hasDerivAt
      convert (d1.add d2).add d3 using 1; ring
    have hz : φ =ᶠ[𝓝 y] 0 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hyy) fun r hr ↦ hg_sum x hxx r hr
    have hdz : deriv φ y = 0 := by rw [hz.deriv_eq]; simp
    have hdval : deriv φ y = Real.exp y * g₂ x + x * deriv h₁ y + deriv h₂ y := by
      rw [hφ.deriv]; ring
    linarith
  have hstep1' : ∀ x ∈ Ioo x₀ x₁, ∀ y ∈ Ioo y₀ y₁,
      g₂ x + x * (Real.exp (-y) * deriv h₁ y) + Real.exp (-y) * deriv h₂ y = 0 :=
    fun x hxx y hyy ↦ by
    have h0 := hstep1 x hxx y hyy
    have hex : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul : Real.exp (-y) * (Real.exp y * g₂ x + x * deriv h₁ y + deriv h₂ y) = 0 := by
      rw [h0, mul_zero]
    linear_combination hmul - g₂ x * hex
  have hstep2 : ∀ x ∈ Ioo x₀ x₁, ∀ y ∈ Ioo y₀ y₁,
      x * deriv (fun r ↦ Real.exp (-r) * deriv h₁ r) y +
        deriv (fun r ↦ Real.exp (-r) * deriv h₂ r) y = 0 := fun x hxx y hyy ↦ by
    let ψ : ℝ → ℝ := fun r ↦ g₂ x + x * (Real.exp (-r) * deriv h₁ r) + Real.exp (-r) * deriv h₂ r
    have he1 : HasDerivAt (fun r ↦ Real.exp (-r) * deriv h₁ r)
        (deriv (fun r ↦ Real.exp (-r) * deriv h₁ r) y) y :=
      (((Real.contDiff_exp (n := ∞)).comp contDiff_neg).contDiffAt.differentiableAt
        (by simp) |>.mul (hh₁'_diff y hyy)).hasDerivAt
    have he2 : HasDerivAt (fun r ↦ Real.exp (-r) * deriv h₂ r)
        (deriv (fun r ↦ Real.exp (-r) * deriv h₂ r) y) y :=
      (((Real.contDiff_exp (n := ∞)).comp contDiff_neg).contDiffAt.differentiableAt
        (by simp) |>.mul (hh₂'_diff y hyy)).hasDerivAt
    have hψ : HasDerivAt ψ
        (0 + x * deriv (fun r ↦ Real.exp (-r) * deriv h₁ r) y +
          deriv (fun r ↦ Real.exp (-r) * deriv h₂ r) y) y := by
      convert ((he1.const_mul x).const_add (g₂ x)).add he2 using 1; ring
    have hz : ψ =ᶠ[𝓝 y] 0 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hyy) fun r hr ↦ hstep1' x hxx r hr
    have hdz : deriv ψ y = 0 := by rw [hz.deriv_eq]; simp
    have hdval : deriv ψ y = x * deriv (fun r ↦ Real.exp (-r) * deriv h₁ r) y +
        deriv (fun r ↦ Real.exp (-r) * deriv h₂ r) y := by rw [hψ.deriv]; ring
    linarith
  have hd_h1 : ∀ y ∈ Ioo y₀ y₁, deriv (fun r ↦ Real.exp (-r) * deriv h₁ r) y = 0 :=
    fun y hyy ↦ by
    have ha := hstep2 ((2 * x₀ + x₁) / 3) ⟨by linarith, by linarith⟩ y hyy
    have hb := hstep2 ((x₀ + 2 * x₁) / 3) ⟨by linarith, by linarith⟩ y hyy
    have hdiff : ((x₁ - x₀) / 3) * deriv (fun r ↦ Real.exp (-r) * deriv h₁ r) y = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (by linarith)
  have hd_h2 : ∀ y ∈ Ioo y₀ y₁, deriv (fun r ↦ Real.exp (-r) * deriv h₂ r) y = 0 :=
    fun y hyy ↦ by have h := hstep2 xm hxm y hyy; rw [hd_h1 y hyy, mul_zero, zero_add] at h; exact h
  set A : ℝ := Real.exp (-ym) * deriv h₁ ym
  set C : ℝ := Real.exp (-ym) * deriv h₂ ym
  have hdh₁_eq : ∀ y ∈ Ioo y₀ y₁, deriv h₁ y = A * Real.exp y := fun y hyy ↦ by
    have hc : Real.exp (-y) * deriv h₁ y = A :=
      isPreconnected_Ioo.eq_of_hasDerivWithinAt_zero
        (f := fun r ↦ Real.exp (-r) * deriv h₁ r) (fun r hr ↦ by
          have hd : DifferentiableAt ℝ (fun u ↦ Real.exp (-u) * deriv h₁ u) r :=
            (((Real.contDiff_exp (n := ∞)).comp contDiff_neg).contDiffAt.differentiableAt
              (by simp)).mul (hh₁'_diff r hr)
          refine (hd.hasDerivAt.hasDerivWithinAt).congr_deriv ?_
          exact hd_h1 r hr) hyy hym
    have hex : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination Real.exp y * hc - deriv h₁ y * hex
  have hdh₂_eq : ∀ y ∈ Ioo y₀ y₁, deriv h₂ y = C * Real.exp y := fun y hyy ↦ by
    have hc : Real.exp (-y) * deriv h₂ y = C :=
      isPreconnected_Ioo.eq_of_hasDerivWithinAt_zero
        (f := fun r ↦ Real.exp (-r) * deriv h₂ r) (fun r hr ↦ by
          have hd : DifferentiableAt ℝ (fun u ↦ Real.exp (-u) * deriv h₂ u) r :=
            (((Real.contDiff_exp (n := ∞)).comp contDiff_neg).contDiffAt.differentiableAt
              (by simp)).mul (hh₂'_diff r hr)
          refine (hd.hasDerivAt.hasDerivWithinAt).congr_deriv ?_
          exact hd_h2 r hr) hyy hym
    have hex : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination Real.exp y * hc - deriv h₂ y * hex
  set B : ℝ := h₁ ym - A * Real.exp ym
  set D : ℝ := h₂ ym - C * Real.exp ym
  have hh₁_eq : ∀ y ∈ Ioo y₀ y₁, h₁ y = A * Real.exp y + B := fun y hyy ↦ by
    have hc : h₁ y - A * Real.exp y = B :=
      isPreconnected_Ioo.eq_of_hasDerivWithinAt_zero
        (f := fun r ↦ h₁ r - A * Real.exp r) (fun r hr ↦ by
          have d1 := ((hh₁_diff r hr).differentiableAt (by decide)).hasDerivAt
          have d2 := (Real.hasDerivAt_exp r).const_mul A
          refine ((d1.sub d2).hasDerivWithinAt).congr_deriv ?_
          rw [hdh₁_eq r hr]; simp) hyy hym
    linarith
  have hh₂_eq : ∀ y ∈ Ioo y₀ y₁, h₂ y = C * Real.exp y + D := fun y hyy ↦ by
    have hc : h₂ y - C * Real.exp y = D :=
      isPreconnected_Ioo.eq_of_hasDerivWithinAt_zero
        (f := fun r ↦ h₂ r - C * Real.exp r) (fun r hr ↦ by
          have d1 := ((hh₂_diff r hr).differentiableAt (by decide)).hasDerivAt
          have d2 := (Real.hasDerivAt_exp r).const_mul C
          refine ((d1.sub d2).hasDerivWithinAt).congr_deriv ?_
          rw [hdh₂_eq r hr]; simp) hyy hym
    linarith
  have hg₂_eq : ∀ x ∈ Ioo x₀ x₁, g₂ x = -(A * x + C) := fun x hxx ↦ by
    have h0 := hstep1 x hxx ym hym
    rw [hdh₁_eq ym hym, hdh₂_eq ym hym] at h0
    have hmul : Real.exp ym * (g₂ x + (A * x + C)) = 0 := by linarith
    have he := Real.exp_ne_zero ym
    linarith [(mul_eq_zero.mp hmul).resolve_left he]
  have hg₁_eq : ∀ x ∈ Ioo x₀ x₁, g₁ x = -(B * x + D) := fun x hxx ↦ by
    have h0 := hg_sum x hxx ym hym
    rw [hg₂_eq x hxx, hh₁_eq ym hym, hh₂_eq ym hym] at h0
    linarith
  have hF₂_quad : ∀ x ∈ Ioo x₀ x₁, F₂ x = A * x ^ 2 + (C - B) * x - D := fun x hxx ↦ by
    have h1 := hg₁_eq x hxx
    have h2 := hg₂_eq x hxx
    dsimp only [g₁] at h1; dsimp only [g₂] at h2
    have hxne := hsub_x0 x hxx
    have h3 : 3 * F₂ x + x * deriv F₂ x = -(A * x ^ 2 + C * x) := by
      have hm : x * (3 * F₂ x / x + deriv F₂ x) = x * -(A * x + C) := congrArg (x * ·) h2
      field_simp [hxne] at hm; linarith
    linarith
  have hF₂_poly : ∀ x ∈ Ioo x₀ x₁,
      6 * A * x ^ 2 + (5 * C - 4 * B) * x - 3 * D = 0 := fun x hxx ↦ by
    have hd : deriv F₂ x = 2 * A * x + (C - B) := by
      have hfn : F₂ =ᶠ[𝓝 x] fun r ↦ A * r ^ 2 + (C - B) * r - D :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxx) fun r hr ↦ hF₂_quad r hr
      have hd1 : HasDerivAt (fun r ↦ A * r ^ 2 + (C - B) * r - D) (2 * A * x + (C - B)) x := by
        convert (((hasDerivAt_pow 2 x).const_mul A).add
          ((hasDerivAt_id' x).const_mul (C - B))).sub_const D using 1
        simp; ring
      rw [hfn.deriv_eq, hd1.deriv]
    have h1 := hg₁_eq x hxx
    dsimp only [g₁] at h1
    rw [hF₂_quad x hxx, hd] at h1; linarith
  have hp1 := hF₂_poly ((3 * x₀ + x₁) / 4) ⟨by linarith, by linarith⟩
  have hp2 := hF₂_poly ((x₀ + x₁) / 2) ⟨by linarith, by linarith⟩
  have hp3 := hF₂_poly ((x₀ + 3 * x₁) / 4) ⟨by linarith, by linarith⟩
  have hA0 : A = 0 := by
    have hdx := (by linarith : x₀ < x₁)
    have hdiff : (3 / 4 : ℝ) * A * (x₁ - x₀) ^ 2 = 0 := by linarith
    have hsq : (x₁ - x₀) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    have hne : (3 / 4 : ℝ) * (x₁ - x₀) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hsq
    exact (mul_eq_zero.mp (show A * ((3 / 4 : ℝ) * (x₁ - x₀) ^ 2) = 0 by
      linear_combination hdiff)).resolve_right hne
  have h5C4B : 5 * C - 4 * B = 0 := by
    rw [hA0] at hp1 hp2
    have h12 : (5 * C - 4 * B) * ((x₁ - x₀) / 4) = 0 := by linarith
    exact (mul_eq_zero.mp h12).resolve_right (by linarith)
  have hD0 : D = 0 := by
    rw [hA0] at hp2; linear_combination -((1 : ℝ) / 3) * (hp2 - h5C4B * ((x₀ + x₁) / 2))
  have hF₁_eq : ∀ y ∈ Ioo y₀ y₁, F₁ y = C - B := fun y hyy ↦ by
    have h1 := hh₁_eq y hyy
    have h2 := hh₂_eq y hyy
    dsimp only [h₁] at h1; dsimp only [h₂] at h2
    rw [hA0, zero_mul, zero_add] at h1
    rw [hD0, add_zero] at h2
    have he := Real.exp_ne_zero y
    have h2' : 2 * F₁ y + deriv F₁ y = C := by
      have hm : Real.exp y * (2 * F₁ y + deriv F₁ y - C) = 0 := by linarith
      linarith [(mul_eq_zero.mp hm).resolve_left he]
    linarith
  have hdF₁_zero : deriv F₁ ym = 0 := by
    have hfn : F₁ =ᶠ[𝓝 ym] fun _ ↦ C - B :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hym) fun r hr ↦ hF₁_eq r hr
    rw [hfn.deriv_eq, deriv_const']
  have hBC : C - B = B := by
    have h1 := hh₁_eq ym hym
    dsimp only [h₁] at h1
    rw [hA0, zero_mul, zero_add, hdF₁_zero, add_zero] at h1
    linarith [hF₁_eq ym hym]
  have hB0 : B = 0 := by linarith
  have hC0 : C = 0 := by linarith
  refine ⟨fun y hyy ↦ ?_, fun x hxx ↦ ?_⟩
  · rw [hF₁_eq y hyy, hC0, hB0, sub_zero]
  · rw [hF₂_quad x hxx, hA0, hB0, hC0, hD0]; ring

/-- **Complete nonexistence of nontrivial Killing vector fields on `kvFreeMetric`
(`main.tex:884`)**: every smooth Killing vector field `B` on any open `U ⊆ kvFreeDomain` vanishes
identically (`B = 0`). -/
theorem kvFree_isKillingField_eq_zero {U : Opens (ℝ × ℝ)}
    (hU : ∀ p : U, p.1.1 ≠ 0 ∧ p.1.1 + Real.exp p.1.2 ≠ 0)
    {B : Π p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p}
    (hBsmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (B q)))
    (hkv : (kvFreeMetric U hU).IsKillingField
      (kvFreeMetric U hU).leviCivitaConnection B) (p : U) : B p = 0 := by
  let g := kvFreeMetric U hU
  classical
  let Bext : ℝ × ℝ → ℝ × ℝ :=
    fun z ↦ if hz : z ∈ U then offDiagCoord ⟨z, hz⟩ (B ⟨z, hz⟩) else (0, 0)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp U.isOpen p.1 p.2
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr_pos
  set x₀ := p.1.1 - δ; set x₁ := p.1.1 + δ
  set y₀ := p.1.2 - δ; set y₁ := p.1.2 + δ
  have hrect : Ioo x₀ x₁ ×ˢ Ioo y₀ y₁ ⊆ (U : Set (ℝ × ℝ)) := fun z hz ↦ hr_sub <| by
    dsimp only [x₀, x₁, y₀, y₁, δ] at hz
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩
    · rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩
  have hBext_sm : ContDiffOn ℝ ∞ Bext (U : Set (ℝ × ℝ)) := by
    have hcoord : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : U ↦ offDiagCoord q (B q)) := by
      have hBeq :
          (fun q : U ↦
            TotalSpace.mk' (ℝ × ℝ) q (offDiagVecField U (fun y ↦ offDiagCoord y (B y)) q)) =
            fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (B q) :=
        funext fun q ↦ by simp only [offDiagVecField_def, ContinuousLinearEquiv.symm_apply_apply]
      exact contMDiff_offDiagVecField_iff.1 (hBeq.symm ▸ hBsmooth)
    have hcd : ContDiffOn ℝ ∞
        ((fun y : U ↦ offDiagCoord y (B y)) ∘ (extChartAt 𝓘(ℝ, ℝ × ℝ) p).symm)
        (U : Set (ℝ × ℝ)) := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
          ((fun y : U ↦ offDiagCoord y (B y)) ∘ (extChartAt 𝓘(ℝ, ℝ × ℝ) p).symm)
          (extChartAt 𝓘(ℝ, ℝ × ℝ) p).target :=
        (hcoord.contMDiffOn (s := Set.univ)).comp (contMDiffOn_extChartAt_symm p)
          (fun _ _ ↦ Set.mem_univ _)
      rw [Opens.extChartAt_opens_target U p] at h1
      exact contMDiffOn_iff_contDiffOn.mp h1
    refine hcd.congr fun w hw ↦ ?_
    have hwt : w ∈ (extChartAt 𝓘(ℝ, ℝ × ℝ) p).target := by rwa [Opens.extChartAt_opens_target U p]
    have hsymm : (extChartAt 𝓘(ℝ, ℝ × ℝ) p).symm w = ⟨w, hw⟩ :=
      Subtype.ext (Opens.coe_extChartAt_symm_apply U p hwt)
    have hw' : w ∈ U := hw
    dsimp only [Function.comp_apply, Bext]
    rw [hsymm]
    split_ifs
    rfl
  have hB_eq (q : U) : offDiagCoord q (B q) = Bext q.1 := by
    have hq' : q.1 ∈ U := q.2; simp [Bext, hq']
  have hB1_cd (q : U) : ContDiffAt ℝ ∞ (fun z ↦ (Bext z).1) q.1 :=
    contDiffAt_fst.comp q.1 ((hBext_sm q.1 q.2).contDiffAt (U.isOpen.mem_nhds q.2))
  have hB2_cd (q : U) : ContDiffAt ℝ ∞ (fun z ↦ (Bext z).2) q.1 :=
    contDiffAt_snd.comp q.1 ((hBext_sm q.1 q.2).contDiffAt (U.isOpen.mem_nhds q.2))
  have hB_md (q : U) := (hBsmooth q).mdifferentiableAt (by simp)
  have hkill_xx (q : U) :
      mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y : U ↦ (offDiagCoord y (B y)).2) q (offDiagPartialX U q) = 0 := by
    have h0 := (g.isKillingField_iff_apply g.leviCivitaConnection B).1 hkv q
      (offDiagPartialX U q) (offDiagPartialX U q)
    rw [g.apply_comm q (offDiagPartialX U q), ← two_mul] at h0
    dsimp only [g] at h0
    rw [kvFreeMetric_def, offDiagConformalMetric_apply,
      offDiagCoord_leviCivitaConnection_offDiagConformalMetric (hB_md q),
      offDiagCoord_offDiagPartialX] at h0
    simp only [mul_zero, mul_one, zero_add] at h0
    have hmul : 2 * kvFreeF q.1 * mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y : U ↦ (offDiagCoord y (B y)).2) q
        (offDiagPartialX U q) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero (kvFreeF_ne hU q))
  have hkill_yy (q : U) :
      mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y : U ↦ (offDiagCoord y (B y)).1) q (offDiagPartialY U q) = 0 := by
    have h0 := (g.isKillingField_iff_apply g.leviCivitaConnection B).1 hkv q
      (offDiagPartialY U q) (offDiagPartialY U q)
    rw [g.apply_comm q (offDiagPartialY U q), ← two_mul] at h0
    dsimp only [g] at h0
    rw [kvFreeMetric_def, offDiagConformalMetric_apply,
      offDiagCoord_leviCivitaConnection_offDiagConformalMetric (hB_md q),
      offDiagCoord_offDiagPartialY] at h0
    simp only [mul_zero, mul_one, add_zero] at h0
    have hmul : 2 * kvFreeF q.1 * mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y : U ↦ (offDiagCoord y (B y)).1) q
        (offDiagPartialY U q) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero (kvFreeF_ne hU q))
  have hB2_const_x (x₁' x₂' : ℝ) (hx1 : x₁' ∈ Ioo x₀ x₁) (hx2 : x₂' ∈ Ioo x₀ x₁)
      (y : ℝ) (hy : y ∈ Ioo y₀ y₁) : (Bext (x₁', y)).2 = (Bext (x₂', y)).2 := by
    refine isPreconnected_Ioo.eq_of_hasDerivWithinAt_zero
      (f := fun r ↦ (Bext (r, y)).2) (fun r hr ↦ ?_) hx1 hx2
    let q : U := ⟨(r, y), hrect (mk_mem_prod hr hy)⟩
    have h2 : HasDerivAt (fun t ↦ (Bext (t, y)).2)
        (fderiv ℝ (fun z ↦ (Bext z).2) q.1 (1, 0)) r := by
      have hfa := ((hB2_cd q).differentiableAt (by simp)).hasFDerivAt
      have hcur : HasDerivAt (fun t ↦ (t, y)) (1, 0) r :=
        (hasDerivAt_id' r).prodMk (hasDerivAt_const r y)
      exact (HasFDerivAt.comp_hasDerivAt r hfa hcur :
        HasDerivAt ((fun z ↦ (Bext z).2) ∘ fun t ↦ (t, y)) _ r)
    have hzero : fderiv ℝ (fun z ↦ (Bext z).2) q.1 (1, 0) = 0 := by
      have h1 : (fun w : U ↦ (offDiagCoord w (B w)).2) =
          (fun z ↦ (Bext z).2) ∘ (Subtype.val : U → ℝ × ℝ) := funext fun w ↦ by
        simp [hB_eq w]
      have hx' := hkill_xx q
      rw [h1,
        mvfderiv_comp_val_of_hasFDerivAt (((hB2_cd q).differentiableAt (by simp)).hasFDerivAt),
        offDiagCoord_offDiagPartialX] at hx'
      exact hx'
    rw [hzero] at h2; exact h2.hasDerivWithinAt
  have hB1_const_y (x : ℝ) (hx : x ∈ Ioo x₀ x₁) (y₁' y₂' : ℝ) (hy1 : y₁' ∈ Ioo y₀ y₁)
      (hy2 : y₂' ∈ Ioo y₀ y₁) : (Bext (x, y₁')).1 = (Bext (x, y₂')).1 := by
    refine isPreconnected_Ioo.eq_of_hasDerivWithinAt_zero
      (f := fun r ↦ (Bext (x, r)).1) (fun r hr ↦ ?_) hy1 hy2
    let q : U := ⟨(x, r), hrect (mk_mem_prod hx hr)⟩
    have h1 : HasDerivAt (fun t ↦ (Bext (x, t)).1)
        (fderiv ℝ (fun z ↦ (Bext z).1) q.1 (0, 1)) r := by
      have hfa := ((hB1_cd q).differentiableAt (by simp)).hasFDerivAt
      have hcur : HasDerivAt (fun t ↦ (x, t)) (0, 1) r :=
        (hasDerivAt_const r x).prodMk (hasDerivAt_id' r)
      exact (HasFDerivAt.comp_hasDerivAt r hfa hcur :
        HasDerivAt ((fun z ↦ (Bext z).1) ∘ fun t ↦ (x, t)) _ r)
    have hzero : fderiv ℝ (fun z ↦ (Bext z).1) q.1 (0, 1) = 0 := by
      have h2 : (fun w : U ↦ (offDiagCoord w (B w)).1) =
          (fun z ↦ (Bext z).1) ∘ (Subtype.val : U → ℝ × ℝ) := funext fun w ↦ by
        simp [hB_eq w]
      have hy' := hkill_yy q
      rw [h2,
        mvfderiv_comp_val_of_hasFDerivAt (((hB1_cd q).differentiableAt (by simp)).hasFDerivAt),
        offDiagCoord_offDiagPartialY] at hy'
      exact hy'
    rw [hzero] at h1; exact h1.hasDerivWithinAt
  let F₁ : ℝ → ℝ := fun y ↦ (Bext (p.1.1, y)).2
  let F₂ : ℝ → ℝ := fun x ↦ (Bext (x, p.1.2)).1
  have hp1_mem : p.1.1 ∈ Ioo x₀ x₁ := by dsimp only [x₀, x₁, δ]; constructor <;> linarith
  have hp2_mem : p.1.2 ∈ Ioo y₀ y₁ := by dsimp only [y₀, y₁, δ]; constructor <;> linarith
  have hF₁_cd : ∀ y ∈ Ioo y₀ y₁, ContDiffAt ℝ ∞ F₁ y := fun y hyy ↦ by
    change ContDiffAt ℝ ∞ ((fun z ↦ (Bext z).2) ∘ fun t ↦ (p.1.1, t)) y
    exact (hB2_cd ⟨(p.1.1, y), hrect (mk_mem_prod hp1_mem hyy)⟩).comp y
      ((contDiffAt_const (c := p.1.1)).prodMk (contDiffAt_id (𝕜 := ℝ)))
  have hF₂_cd : ∀ x ∈ Ioo x₀ x₁, ContDiffAt ℝ ∞ F₂ x := fun x hxx ↦ by
    change ContDiffAt ℝ ∞ ((fun z ↦ (Bext z).1) ∘ fun t ↦ (t, p.1.2)) x
    exact (hB1_cd ⟨(x, p.1.2), hrect (mk_mem_prod hxx hp2_mem)⟩).comp x
      ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (c := p.1.2)))
  have heq : ∀ x ∈ Ioo x₀ x₁, ∀ y ∈ Ioo y₀ y₁,
      F₂ x * (-x ^ 2 * Real.exp y * (4 * x + 3 * Real.exp y)) +
        F₁ y * (-x ^ 3 * Real.exp y * (x + 2 * Real.exp y)) +
        (-x ^ 3 * Real.exp y * (x + Real.exp y)) * (deriv F₁ y + deriv F₂ x) = 0 :=
    fun x hxx y hyy ↦ by
    let q : U := ⟨(x, y), hrect (mk_mem_prod hxx hyy)⟩
    have hxy := (g.isKillingField_iff_apply g.leviCivitaConnection B).1 hkv q
      (offDiagPartialX U q) (offDiagPartialY U q)
    dsimp only [g] at hxy
    simp only [kvFreeMetric_def, offDiagConformalMetric_apply,
      offDiagCoord_leviCivitaConnection_offDiagConformalMetric (hB_md q),
      offDiagCoord_offDiagPartialX, offDiagCoord_offDiagPartialY] at hxy
    have hB1_val : (offDiagCoord q (B q)).1 = F₂ x := by
      rw [hB_eq q]; exact hB1_const_y x hxx y p.1.2 hyy hp2_mem
    have hB2_val : (offDiagCoord q (B q)).2 = F₁ y := by
      rw [hB_eq q]; exact hB2_const_x x p.1.1 hxx hp1_mem y hyy
    have hd1 : mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun w : U ↦ (offDiagCoord w (B w)).1) q
        (offDiagPartialX U q) = deriv F₂ x := by
      have hw : (fun w : U ↦ (offDiagCoord w (B w)).1) =
          (fun z ↦ (Bext z).1) ∘ (Subtype.val : U → ℝ × ℝ) := funext fun w ↦ by simp [hB_eq w]
      rw [hw,
        mvfderiv_comp_val_of_hasFDerivAt (((hB1_cd q).differentiableAt (by simp)).hasFDerivAt),
        offDiagCoord_offDiagPartialX]
      have hfn2 : (fun t ↦ (Bext (t, y)).1) =ᶠ[𝓝 x] F₂ :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxx) fun t ht ↦
          hB1_const_y t ht y p.1.2 hyy hp2_mem
      have hd_t : HasDerivAt (fun t ↦ (Bext (t, y)).1)
          (fderiv ℝ (fun z ↦ (Bext z).1) q.1 (1, 0)) x :=
        (HasFDerivAt.comp_hasDerivAt x (((hB1_cd q).differentiableAt (by simp)).hasFDerivAt)
          ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)) :
          HasDerivAt ((fun z ↦ (Bext z).1) ∘ fun t ↦ (t, y)) _ x)
      rw [← hd_t.deriv, hfn2.deriv_eq]
    have hd2 : mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun w : U ↦ (offDiagCoord w (B w)).2) q
        (offDiagPartialY U q) = deriv F₁ y := by
      have hw : (fun w : U ↦ (offDiagCoord w (B w)).2) =
          (fun z ↦ (Bext z).2) ∘ (Subtype.val : U → ℝ × ℝ) := funext fun w ↦ by simp [hB_eq w]
      rw [hw,
        mvfderiv_comp_val_of_hasFDerivAt (((hB2_cd q).differentiableAt (by simp)).hasFDerivAt),
        offDiagCoord_offDiagPartialY]
      have hfn2 : (fun t ↦ (Bext (x, t)).2) =ᶠ[𝓝 y] F₁ :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hyy) fun t ht ↦
          hB2_const_x x p.1.1 hxx hp1_mem t ht
      have hd_t : HasDerivAt (fun t ↦ (Bext (x, t)).2)
          (fderiv ℝ (fun z ↦ (Bext z).2) q.1 (0, 1)) y :=
        (HasFDerivAt.comp_hasDerivAt y (((hB2_cd q).differentiableAt (by simp)).hasFDerivAt)
          ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)) :
          HasDerivAt ((fun z ↦ (Bext z).2) ∘ fun t ↦ (x, t)) _ y)
      rw [← hd_t.deriv, hfn2.deriv_eq]
    rw [hd1, hd2, hB1_val, hB2_val] at hxy
    simp only [mul_zero, zero_mul, mul_one, one_mul, add_zero] at hxy
    have hpx := partialXOn_kvFreeF U q; have hpy := partialYOn_kvFreeF U q
    have hfne := kvFreeF_ne hU q
    have h0 : kvFreeF q.1 * (deriv F₂ x + partialXOn U kvFreeF q / kvFreeF q.1 * F₂ x) +
        kvFreeF q.1 * (deriv F₁ y + partialYOn U kvFreeF q / kvFreeF q.1 * F₁ y) = 0 := hxy
    rw [mul_add, mul_add, ← mul_assoc (kvFreeF q.1), mul_div_cancel₀ _ hfne,
      ← mul_assoc (kvFreeF q.1), mul_div_cancel₀ _ hfne, hpx, hpy, kvFreeF_def] at h0
    linarith
  have ⟨hF₁_0, hF₂_0⟩ := kvFree_ode_vanish
    (by dsimp only [x₀, x₁]; linarith) (by dsimp only [y₀, y₁]; linarith)
    (fun x hx ↦ (hU ⟨(x, p.1.2), hrect (mk_mem_prod hx hp2_mem)⟩).1) hF₁_cd hF₂_cd heq
  apply (offDiagCoord p).injective
  rw [map_zero, hB_eq p]
  exact Prod.ext (hF₂_0 p.1.1 hp1_mem) (hF₁_0 p.1.2 hp2_mem)

/-- **Polynomial reduction of the integrability PDE `eq.2d9` for `A₂ = 0` (`eq.2d34`)**. -/
theorem kvFree_integrability_A2_zero {U : Opens (ℝ × ℝ)}
    {hU : ∀ p : U, p.1.1 ≠ 0 ∧ p.1.1 + Real.exp p.1.2 ≠ 0} {E₀ : ℝ} {A₁ : ℝ → ℝ}
    {G : U → ℝ} (h : IsOffDiagQFIPDESolution U kvFreeF E₀ A₁ 0 G) (hE : E₀ ≠ 0) (p : U) :
    (A₁ p.1.2 + (3 / 2 : ℝ) * deriv A₁ p.1.2 + (1 / 2 : ℝ) * deriv (deriv A₁) p.1.2) * p.1.1 +
        Real.exp p.1.2 *
          (4 * A₁ p.1.2 + 3 * deriv A₁ p.1.2 + (1 / 2 : ℝ) * deriv (deriv A₁) p.1.2) = 0 := by
  have hint := h.integrability_eq (contMDiff_kvFreeF U) hE p
  rw [partialYYOn_kvFreeF, partialYOn_kvFreeF, kvFreeF_def] at hint
  simp only [Pi.zero_apply, Pi.zero_def, deriv_const', mul_zero, sub_zero] at hint
  have hx := (hU p).1; have he := Real.exp_ne_zero p.1.2
  have hmul : -p.1.1 ^ 3 * Real.exp p.1.2 *
      ((A₁ p.1.2 + (3 / 2 : ℝ) * deriv A₁ p.1.2 + (1 / 2 : ℝ) * deriv (deriv A₁) p.1.2) * p.1.1 +
        Real.exp p.1.2 *
          (4 * A₁ p.1.2 + 3 * deriv A₁ p.1.2 + (1 / 2 : ℝ) * deriv (deriv A₁) p.1.2)) = 0 := by
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hx)) he)

/-- PDE solution `(A₁(y) = exp(-2 y), A₂ = 0, G(x, y) = (E₀ / 2) x⁴)` (`eq.2d35`–`eq.2d37`). -/
theorem kvFreeQFI_isOffDiagQFIPDESolution (U : Opens (ℝ × ℝ)) (E₀ : ℝ) :
    IsOffDiagQFIPDESolution U kvFreeF E₀ (fun y ↦ Real.exp (-2 * y)) 0
      (fun p ↦ (E₀ / 2) * p.1.1 ^ 4) where
  smoothG := by
    have hc : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (E₀ / 2) * z.1 ^ 4) := by fun_prop
    exact hc.contMDiff.comp contMDiff_subtype_val
  smoothA₁ _ := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  smoothA₂ _ := contDiffAt_const
  eq_Gx p := by
    have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (-2 * y)) (-2 * Real.exp (-2 * p.1.2)) p.1.2 := by
      convert (hasDerivAt_id' p.1.2 |>.const_mul (-2 : ℝ)).exp using 1; ring
    have hfd : HasFDerivAt (fun z : ℝ × ℝ ↦ (E₀ / 2) * z.1 ^ 4)
        ((2 * E₀ * p.1.1 ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ) p.1 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (E₀ / 2) * x ^ 4) (2 * E₀ * p.1.1 ^ 3) p.1.1 := by
        convert (hasDerivAt_pow 4 p.1.1).const_mul (E₀ / 2) using 1; ring
      convert h1.hasFDerivAt.comp p.1 hasFDerivAt_fst using 1
      · rfl
      · exact ContinuousLinearMap.ext fun v ↦ by simp; ring
    rw [show (fun p : U ↦ (E₀ / 2) * p.1.1 ^ 4) =
        (fun z : ℝ × ℝ ↦ (E₀ / 2) * z.1 ^ 4) ∘ (Subtype.val : U → ℝ × ℝ) from rfl,
      mvfderiv_comp_val_of_hasFDerivAt hfd, offDiagCoord_offDiagPartialX,
      partialYOn_kvFreeF, kvFreeF_def, hd.deriv]
    simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    have hsq : Real.exp p.1.2 ^ 2 * Real.exp (-2 * p.1.2) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc (2 * E₀ * p.1.1 ^ 3) * 1
        = -2 * E₀ * (-p.1.1 ^ 3 * (Real.exp p.1.2 ^ 2 * Real.exp (-2 * p.1.2))) := by
          rw [hsq]; ring
      _ = -2 * E₀ *
            (-p.1.1 ^ 3 * Real.exp p.1.2 * (p.1.1 + 2 * Real.exp p.1.2) * Real.exp (-2 * p.1.2) +
              -p.1.1 ^ 3 * Real.exp p.1.2 * (p.1.1 + Real.exp p.1.2) / 2 *
                (-2 * Real.exp (-2 * p.1.2))) := by
          ring
  eq_Gy p := by
    have hfd : HasFDerivAt (fun z : ℝ × ℝ ↦ (E₀ / 2) * z.1 ^ 4)
        ((2 * E₀ * p.1.1 ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ) p.1 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (E₀ / 2) * x ^ 4) (2 * E₀ * p.1.1 ^ 3) p.1.1 := by
        convert (hasDerivAt_pow 4 p.1.1).const_mul (E₀ / 2) using 1; ring
      convert h1.hasFDerivAt.comp p.1 hasFDerivAt_fst using 1
      · rfl
      · exact ContinuousLinearMap.ext fun v ↦ by simp; ring
    rw [show (fun p : U ↦ (E₀ / 2) * p.1.1 ^ 4) =
        (fun z : ℝ × ℝ ↦ (E₀ / 2) * z.1 ^ 4) ∘ (Subtype.val : U → ℝ × ℝ) from rfl,
      mvfderiv_comp_val_of_hasFDerivAt hfd, offDiagCoord_offDiagPartialY,
      show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl, deriv_const']
    simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_zero, add_zero]

/-- The conserved QFI `I₁ = x⁶ (x + e^y)² x'² + (E₀ / 2) x⁴` of Section 6.2 (`eq.2d39`). -/
def kvFreeQFI (E₀ : ℝ) (U : Opens (ℝ × ℝ)) (_t : ℝ) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) : ℝ :=
  p.1.1 ^ 6 * (p.1.1 + Real.exp p.1.2) ^ 2 * (offDiagCoord p v).1 ^ 2 + (E₀ / 2) * p.1.1 ^ 4

theorem kvFreeQFI_def (E₀ : ℝ) (U : Opens (ℝ × ℝ)) :
    kvFreeQFI E₀ U = fun _t p v ↦
      p.1.1 ^ 6 * (p.1.1 + Real.exp p.1.2) ^ 2 * (offDiagCoord p v).1 ^ 2 +
        (E₀ / 2) * p.1.1 ^ 4 := by rfl

@[simp, grind =] theorem kvFreeQFI_apply (E₀ : ℝ) (U : Opens (ℝ × ℝ)) (t : ℝ) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    kvFreeQFI E₀ U t p v =
      p.1.1 ^ 6 * (p.1.1 + Real.exp p.1.2) ^ 2 * (offDiagCoord p v).1 ^ 2 +
        (E₀ / 2) * p.1.1 ^ 4 := by rfl

/-- Conservation of `I₁ = x⁶ (x + e^y)² x'² + (E₀ / 2) x⁴` along constrained geodesics
(`eq.2d39`). -/
theorem kvFreeQFI_isConstrainedQFI (U : Opens (ℝ × ℝ))
    (hU : ∀ p : U, p.1.1 ≠ 0 ∧ p.1.1 + Real.exp p.1.2 ≠ 0) (E₀ : ℝ) :
    IsConstrainedQFI (kvFreeMetric U hU) (0 : U → ℝ) E₀ (kvFreeQFI E₀ U) := by
  have hqfi := (kvFreeQFI_isOffDiagQFIPDESolution U E₀).isConstrainedQFI
    (hf := contMDiff_kvFreeF U) (hf_ne := kvFreeF_ne hU)
  have hfn : offDiagQFI U kvFreeF (fun y ↦ Real.exp (-2 * y)) 0 (fun p ↦ (E₀ / 2) * p.1.1 ^ 4) =
      kvFreeQFI E₀ U := by
    funext t p v
    simp only [offDiagQFI_apply, kvFreeQFI_apply, kvFreeF_def, Pi.zero_apply, zero_mul, add_zero]
    have hsq : Real.exp p.1.2 ^ 2 * Real.exp (-2 * p.1.2) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc (-p.1.1 ^ 3 * Real.exp p.1.2 * (p.1.1 + Real.exp p.1.2)) ^ 2 *
          (Real.exp (-2 * p.1.2) * (offDiagCoord p v).1 ^ 2) + (E₀ / 2) * p.1.1 ^ 4
        = p.1.1 ^ 6 * (p.1.1 + Real.exp p.1.2) ^ 2 * (offDiagCoord p v).1 ^ 2 *
            (Real.exp p.1.2 ^ 2 * Real.exp (-2 * p.1.2)) + (E₀ / 2) * p.1.1 ^ 4 := by ring
      _ = _ := by rw [hsq, mul_one]
  rwa [← hfn]

/-- **Explicit integration of `I₁ = 0` constrained geodesics (`eq.2d40`–`eq.2d43`)**:
for any `C¹` curve `(x, y)` in `kvFreeDomain` on a preconnected open interval `s` satisfying
the constraint `-x³ e^y (x + e^y) x' y' = E₀` (`E₀ ≠ 0`) and `I₁ = 0`, we have `E₀ < 0`,
`y = ln(c₁ x² - 2 x)` (`eq.2d41`), `(c₁ x³ - x²)² x'² = -E₀ / 2` (`eq.2d42`), and when
`(c₁ x³ - x²) x'` has constant sign `σ ∈ {-1, 1}`, `t = σ √(-2 / E₀) ((c₁/4) x⁴ - x³/3) + t₀`
(`eq.2d43`). -/
theorem kvFree_zeroQFI_integration {U : Opens (ℝ × ℝ)}
    (hU : ∀ p : U, p.1.1 ≠ 0 ∧ p.1.1 + Real.exp p.1.2 ≠ 0) {γ : ℝ → U} {s : Set ℝ}
    (hs : IsOpen s) (hconn : IsPreconnected s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 2 γ s)
    {E₀ : ℝ} (hE : E₀ ≠ 0) (t_ref : ℝ) (ht_ref : t_ref ∈ s)
    (hcon : ∀ t ∈ s, -((γ t).1.1 ^ 3) * Real.exp (γ t).1.2 * ((γ t).1.1 + Real.exp (γ t).1.2) *
      deriv (fun r ↦ (γ r).1.1) t * deriv (fun r ↦ (γ r).1.2) t = E₀)
    (hI : ∀ t ∈ s, (γ t).1.1 ^ 6 * ((γ t).1.1 + Real.exp (γ t).1.2) ^ 2 *
      (deriv (fun r ↦ (γ r).1.1) t) ^ 2 + (E₀ / 2) * (γ t).1.1 ^ 4 = 0) :
    E₀ < 0 ∧
      ∃ c₁ : ℝ,
        (∀ t ∈ s, Real.exp (γ t).1.2 = c₁ * (γ t).1.1 ^ 2 - 2 * (γ t).1.1 ∧
          0 < c₁ * (γ t).1.1 ^ 2 - 2 * (γ t).1.1 ∧
          (γ t).1.2 = Real.log (c₁ * (γ t).1.1 ^ 2 - 2 * (γ t).1.1)) ∧
        (∀ t ∈ s, (c₁ * (γ t).1.1 ^ 3 - (γ t).1.1 ^ 2) ^ 2 *
          (deriv (fun r ↦ (γ r).1.1) t) ^ 2 = -E₀ / 2) ∧
        (∀ σ : ℝ, σ = 1 ∨ σ = -1 →
          (∀ t ∈ s, (c₁ * (γ t).1.1 ^ 3 - (γ t).1.1 ^ 2) * deriv (fun r ↦ (γ r).1.1) t =
            σ * Real.sqrt (-E₀ / 2)) →
          ∃ t₀ : ℝ, ∀ t ∈ s,
            t = σ * Real.sqrt (-2 / E₀) *
              ((c₁ / 4) * (γ t).1.1 ^ 4 - (γ t).1.1 ^ 3 / 3) + t₀) := by
  have hval : ContDiffOn ℝ 2 (fun r ↦ (γ r).1) s :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := U) (n := 2)).comp_contMDiffOn hγ)
  have hx_diff : ∀ t ∈ s, DifferentiableAt ℝ (fun r ↦ (γ r).1.1) t := fun t ht ↦
    ((contDiff_fst.contDiffAt.comp_contDiffWithinAt t (hval t ht)).differentiableWithinAt
      (by decide)).differentiableAt (hs.mem_nhds ht)
  have hy_diff : ∀ t ∈ s, DifferentiableAt ℝ (fun r ↦ (γ r).1.2) t := fun t ht ↦
    ((contDiff_snd.contDiffAt.comp_contDiffWithinAt t (hval t ht)).differentiableWithinAt
      (by decide)).differentiableAt (hs.mem_nhds ht)
  have h2d40 : ∀ t ∈ s, E₀ = -2 * (γ t).1.1 ^ 2 * ((γ t).1.1 + Real.exp (γ t).1.2) ^ 2 *
      (deriv (fun r ↦ (γ r).1.1) t) ^ 2 := fun t ht ↦ by
    have hx4 : (γ t).1.1 ^ 4 ≠ 0 := pow_ne_zero 4 (hU (γ t)).1
    have hmul : (γ t).1.1 ^ 4 * (E₀ + 2 * (γ t).1.1 ^ 2 * ((γ t).1.1 + Real.exp (γ t).1.2) ^ 2 *
        (deriv (fun r ↦ (γ r).1.1) t) ^ 2) = 0 := by linear_combination 2 * hI t ht
    linarith [(mul_eq_zero.mp hmul).resolve_left hx4]
  have hE_neg : E₀ < 0 := by
    have h0 := h2d40 t_ref ht_ref
    have hsq : 0 ≤ (γ t_ref).1.1 ^ 2 * ((γ t_ref).1.1 + Real.exp (γ t_ref).1.2) ^ 2 *
        (deriv (fun r ↦ (γ r).1.1) t_ref) ^ 2 := by positivity
    have hle : E₀ ≤ 0 := by rw [h0]; nlinarith [hsq]
    exact lt_of_le_of_ne hle hE
  let c₁ : ℝ := Real.exp (γ t_ref).1.2 / (γ t_ref).1.1 ^ 2 + 2 / (γ t_ref).1.1
  have hconst_c1 : ∀ t ∈ s,
      Real.exp (γ t).1.2 / (γ t).1.1 ^ 2 + 2 / (γ t).1.1 = c₁ := fun t ht ↦ by
    refine hconn.eq_of_hasDerivWithinAt_zero
      (f := fun r ↦ Real.exp (γ r).1.2 / (γ r).1.1 ^ 2 + 2 / (γ r).1.1)
      (fun r hr ↦ ?_) ht ht_ref
    have hxne := (hU (γ r)).1
    have hxene := (hU (γ r)).2
    have here := Real.exp_ne_zero (γ r).1.2
    have hdx := (hx_diff r hr).hasDerivAt
    have hdy := (hy_diff r hr).hasDerivAt
    have hd_exp : HasDerivAt (fun u ↦ Real.exp (γ u).1.2)
        (Real.exp (γ r).1.2 * deriv (fun u ↦ (γ u).1.2) r) r := hdy.exp
    have hd_x2 : HasDerivAt (fun u ↦ (γ u).1.1 ^ 2)
        (2 * (γ r).1.1 * deriv (fun u ↦ (γ u).1.1) r) r := by
      convert hdx.pow 2 using 1; ring
    have hd_q1 := hd_exp.div hd_x2 (pow_ne_zero 2 hxne)
    have hd_q2 := (hasDerivAt_const r (2 : ℝ)).div hdx hxne
    have hderiv_zero :
        (Real.exp (γ r).1.2 * deriv (fun u ↦ (γ u).1.2) r * (γ r).1.1 ^ 2 -
            Real.exp (γ r).1.2 * (2 * (γ r).1.1 * deriv (fun u ↦ (γ u).1.1) r)) /
            ((γ r).1.1 ^ 2) ^ 2 +
          (0 * (γ r).1.1 - 2 * deriv (fun u ↦ (γ u).1.1) r) / (γ r).1.1 ^ 2 = 0 := by
      have h_40 := h2d40 r hr
      have h_con := hcon r hr
      have hrel : (γ r).1.1 * Real.exp (γ r).1.2 * deriv (fun u ↦ (γ u).1.2) r =
          2 * ((γ r).1.1 + Real.exp (γ r).1.2) * deriv (fun u ↦ (γ u).1.1) r := by
        have hdx_ne : deriv (fun u ↦ (γ u).1.1) r ≠ 0 := fun hdz ↦ by
          rw [hdz, zero_pow two_ne_zero, mul_zero] at h_40; exact hE h_40
        have hfac : -(γ r).1.1 ^ 2 * ((γ r).1.1 + Real.exp (γ r).1.2) *
            deriv (fun u ↦ (γ u).1.1) r *
            ((γ r).1.1 * Real.exp (γ r).1.2 * deriv (fun u ↦ (γ u).1.2) r -
              2 * ((γ r).1.1 + Real.exp (γ r).1.2) * deriv (fun u ↦ (γ u).1.1) r) = 0 := by
          linarith [h_con, h_40]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hxne)) hxene) hdx_ne))
      have hnum :
          (Real.exp (γ r).1.2 * deriv (fun u ↦ (γ u).1.2) r * (γ r).1.1 ^ 2 -
              Real.exp (γ r).1.2 * (2 * (γ r).1.1 * deriv (fun u ↦ (γ u).1.1) r)) /
              ((γ r).1.1 ^ 2) ^ 2 +
            (0 * (γ r).1.1 - 2 * deriv (fun u ↦ (γ u).1.1) r) / (γ r).1.1 ^ 2 =
          ((γ r).1.1 * Real.exp (γ r).1.2 * deriv (fun u ↦ (γ u).1.2) r -
            2 * ((γ r).1.1 + Real.exp (γ r).1.2) * deriv (fun u ↦ (γ u).1.1) r) /
            (γ r).1.1 ^ 3 := by
        field_simp [hxne]; ring
      rw [hnum, hrel, sub_self, zero_div]
    have hfull := hd_q1.add hd_q2
    rw [hderiv_zero] at hfull
    exact hfull.hasDerivWithinAt
  have horb : ∀ t ∈ s, Real.exp (γ t).1.2 = c₁ * (γ t).1.1 ^ 2 - 2 * (γ t).1.1 ∧
      0 < c₁ * (γ t).1.1 ^ 2 - 2 * (γ t).1.1 ∧
      (γ t).1.2 = Real.log (c₁ * (γ t).1.1 ^ 2 - 2 * (γ t).1.1) := fun t ht ↦ by
    have hxne := (hU (γ t)).1
    have hct := hconst_c1 t ht
    have hexp_eq : Real.exp (γ t).1.2 = c₁ * (γ t).1.1 ^ 2 - 2 * (γ t).1.1 := by
      field_simp [hxne] at hct; linarith
    refine ⟨hexp_eq, hexp_eq ▸ Real.exp_pos _, ?_⟩
    rw [← hexp_eq, Real.log_exp]
  have h2d42 : ∀ t ∈ s, (c₁ * (γ t).1.1 ^ 3 - (γ t).1.1 ^ 2) ^ 2 *
      (deriv (fun r ↦ (γ r).1.1) t) ^ 2 = -E₀ / 2 := fun t ht ↦ by
    have hor := (horb t ht).1
    have h0 := h2d40 t ht
    have hsq : (γ t).1.1 * ((γ t).1.1 + Real.exp (γ t).1.2) =
        c₁ * (γ t).1.1 ^ 3 - (γ t).1.1 ^ 2 := by rw [hor]; ring
    rw [h0, show -2 * (γ t).1.1 ^ 2 * ((γ t).1.1 + Real.exp (γ t).1.2) ^ 2 *
        deriv (fun r ↦ (γ r).1.1) t ^ 2 =
      -2 * ((γ t).1.1 * ((γ t).1.1 + Real.exp (γ t).1.2)) ^ 2 *
        deriv (fun r ↦ (γ r).1.1) t ^ 2 by ring, hsq]; ring
  refine ⟨hE_neg, c₁, horb, h2d42, fun σ hσ hsgn ↦ ?_⟩
  set K := σ * Real.sqrt (-2 / E₀)
  refine ⟨t_ref - K * ((c₁ / 4) * (γ t_ref).1.1 ^ 4 - (γ t_ref).1.1 ^ 3 / 3), fun t ht ↦ ?_⟩
  have hc : t - K * ((c₁ / 4) * (γ t).1.1 ^ 4 - (γ t).1.1 ^ 3 / 3) =
      t_ref - K * ((c₁ / 4) * (γ t_ref).1.1 ^ 4 - (γ t_ref).1.1 ^ 3 / 3) := by
    refine hconn.eq_of_hasDerivWithinAt_zero
      (f := fun r ↦ r - K * ((c₁ / 4) * (γ r).1.1 ^ 4 - (γ r).1.1 ^ 3 / 3))
      (fun r hr ↦ ?_) ht ht_ref
    have hdx := (hx_diff r hr).hasDerivAt
    have hpol : HasDerivAt (fun x : ℝ ↦ (c₁ / 4) * x ^ 4 - x ^ 3 / 3)
        (c₁ * (γ r).1.1 ^ 3 - (γ r).1.1 ^ 2) (γ r).1.1 := by
      have h1 := (hasDerivAt_pow 4 (γ r).1.1).const_mul (c₁ / 4)
      have h2 := (hasDerivAt_pow 3 (γ r).1.1).div_const 3
      convert h1.sub h2 using 1; ring
    have hd_comp := (hpol.comp r hdx).const_mul K
    have hd_full := (hasDerivAt_id' r).sub hd_comp
    have hmul : K * ((c₁ * (γ r).1.1 ^ 3 - (γ r).1.1 ^ 2) * deriv (fun u ↦ (γ u).1.1) r) = 1 := by
      rw [hsgn r hr]
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hsqrt : Real.sqrt (-2 / E₀) * Real.sqrt (-E₀ / 2) = 1 := by
        have hpos1 : 0 ≤ -2 / E₀ := div_nonneg_of_nonpos (by norm_num) hE_neg.le
        rw [← Real.sqrt_mul hpos1]
        have hid : (-2 / E₀) * (-E₀ / 2) = 1 := by field_simp [hE]
        rw [hid, Real.sqrt_one]
      calc K * (σ * Real.sqrt (-E₀ / 2))
          = (σ * σ) * (Real.sqrt (-2 / E₀) * Real.sqrt (-E₀ / 2)) := by dsimp only [K]; ring
        _ = 1 := by rw [hσ2, hsqrt, mul_one]
    have hd0 : 1 - K * ((c₁ * (γ r).1.1 ^ 3 - (γ r).1.1 ^ 2) * deriv (fun u ↦ (γ u).1.1) r) =
        0 := by linarith
    convert hd_full.hasDerivWithinAt using 1
    · rfl
    · linarith
  linarith

/-- **Remark 2 (`main.tex:940-944`)**: at `E₀ = -1 / 2`, the reparameterization
`t(τ) = ± ((c₁ / 4) τ⁴ - τ³ / 3) * 2 + t₀` satisfies `dt / dτ = ± 2 τ² (c₁ τ - 1) = N(τ)`. -/
theorem kvFree_lapse_remark2 (c₁ t₀ σ τ : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ σ * Real.sqrt (-2 / (-1 / 2 : ℝ)) * ((c₁ / 4) * r ^ 4 - r ^ 3 / 3) + t₀)
      (σ * (2 * τ ^ 2 * (c₁ * τ - 1))) τ := by
  have hsq : Real.sqrt (-2 / (-1 / 2 : ℝ)) = 2 := by
    have h4 : (-2 / (-1 / 2 : ℝ)) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  have hp : HasDerivAt (fun r : ℝ ↦ (c₁ / 4) * r ^ 4 - r ^ 3 / 3) (c₁ * τ ^ 3 - τ ^ 2) τ := by
    convert ((hasDerivAt_pow 4 τ).const_mul (c₁ / 4)).sub ((hasDerivAt_pow 3 τ).div_const 3)
      using 1
    ring
  convert ((hp.const_mul (σ * 2)).add_const t₀) using 1
  ring

end KVFree

/-! ### 2. Section 6.3: Integrable 2D Lorentzian Toda Systems (`eq.2d44`–`eq.2d50`) -/

section Toda

/-- Conformal factor `f(x, y) = k₁ exp(√2 (b₁ x + (b₂ - b₁) y)) + k₂ exp((1/√2)(b₁ x + b₃ y))`
of the Lorentzian Toda system (`eq.2d44`). -/
def todaF (k₁ k₂ b₁ b₂ b₃ : ℝ) (p : ℝ × ℝ) : ℝ :=
  k₁ * Real.exp (Real.sqrt 2 * (b₁ * p.1 + (b₂ - b₁) * p.2)) +
    k₂ * Real.exp ((1 / Real.sqrt 2) * (b₁ * p.1 + b₃ * p.2))

theorem todaF_def (k₁ k₂ b₁ b₂ b₃ : ℝ) (p : ℝ × ℝ) :
    todaF k₁ k₂ b₁ b₂ b₃ p =
      k₁ * Real.exp (Real.sqrt 2 * (b₁ * p.1 + (b₂ - b₁) * p.2)) +
        k₂ * Real.exp ((1 / Real.sqrt 2) * (b₁ * p.1 + b₃ * p.2)) := by rfl

@[simp, grind =] theorem todaF_apply (k₁ k₂ b₁ b₂ b₃ x y : ℝ) :
    todaF k₁ k₂ b₁ b₂ b₃ (x, y) =
      k₁ * Real.exp (Real.sqrt 2 * (b₁ * x + (b₂ - b₁) * y)) +
        k₂ * Real.exp ((1 / Real.sqrt 2) * (b₁ * x + b₃ * y)) := by rfl

theorem contMDiff_todaF (k₁ k₂ b₁ b₂ b₃ : ℝ) (U : Opens (ℝ × ℝ)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (todaF k₁ k₂ b₁ b₂ b₃ ∘ Subtype.val : U → ℝ) := by
  have hc : ContDiff ℝ ∞ (todaF k₁ k₂ b₁ b₂ b₃) := by
    change ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦
      k₁ * Real.exp (Real.sqrt 2 * (b₁ * z.1 + (b₂ - b₁) * z.2)) +
        k₂ * Real.exp ((1 / Real.sqrt 2) * (b₁ * z.1 + b₃ * z.2)))
    fun_prop
  exact hc.contMDiff.comp contMDiff_subtype_val

/-- The 2D Lorentzian Jacobi metric `γ_{ab} = todaF [[0, 1], [1, 0]]` (`eq.2d45`). -/
def todaMetric (k₁ k₂ b₁ b₂ b₃ : ℝ) (U : Opens (ℝ × ℝ))
    (hU : ∀ p : U, todaF k₁ k₂ b₁ b₂ b₃ p.1 ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := U) :=
  offDiagConformalMetric U (todaF k₁ k₂ b₁ b₂ b₃) (contMDiff_todaF k₁ k₂ b₁ b₂ b₃ U) hU

theorem todaMetric_def (k₁ k₂ b₁ b₂ b₃ : ℝ) (U : Opens (ℝ × ℝ))
    (hU : ∀ p : U, todaF k₁ k₂ b₁ b₂ b₃ p.1 ≠ 0) :
    todaMetric k₁ k₂ b₁ b₂ b₃ U hU =
      offDiagConformalMetric U (todaF k₁ k₂ b₁ b₂ b₃) (contMDiff_todaF k₁ k₂ b₁ b₂ b₃ U) hU := by
  rfl

@[simp, grind =] theorem todaMetric_apply (k₁ k₂ b₁ b₂ b₃ : ℝ) (U : Opens (ℝ × ℝ))
    (hU : ∀ p : U, todaF k₁ k₂ b₁ b₂ b₃ p.1 ≠ 0) (p : U)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    todaMetric k₁ k₂ b₁ b₂ b₃ U hU p v w =
      todaF k₁ k₂ b₁ b₂ b₃ p.1 *
        ((offDiagCoord p v).1 * (offDiagCoord p w).2 +
          (offDiagCoord p v).2 * (offDiagCoord p w).1) :=
  offDiagConformalMetric_apply U (todaF k₁ k₂ b₁ b₂ b₃) _ hU p v w

private theorem hasFDerivAt_todaF (k₁ k₂ b₁ b₂ b₃ : ℝ) (z : ℝ × ℝ) :
    let E₁ := Real.exp (Real.sqrt 2 * (b₁ * z.1 + (b₂ - b₁) * z.2))
    let E₂ := Real.exp ((1 / Real.sqrt 2) * (b₁ * z.1 + b₃ * z.2))
    HasFDerivAt (todaF k₁ k₂ b₁ b₂ b₃)
      ((k₁ * Real.sqrt 2 * b₁ * E₁ + k₂ * (1 / Real.sqrt 2) * b₁ * E₂) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (k₁ * Real.sqrt 2 * (b₂ - b₁) * E₁ + k₂ * (1 / Real.sqrt 2) * b₃ * E₂) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  intro E₁ E₂
  have hx : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hy : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.sqrt 2 * (b₁ * w.1 + (b₂ - b₁) * w.2))
      ((Real.sqrt 2 * b₁) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.sqrt 2 * (b₂ - b₁)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have h := ((hx.const_mul b₁).add (hy.const_mul (b₂ - b₁))).const_mul (Real.sqrt 2)
    convert h using 1
    exact ContinuousLinearMap.ext fun v ↦ by simp; ring
  have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ (1 / Real.sqrt 2) * (b₁ * w.1 + b₃ * w.2))
      (((1 / Real.sqrt 2) * b₁) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 / Real.sqrt 2) * b₃) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have h := ((hx.const_mul b₁).add (hy.const_mul b₃)).const_mul (1 / Real.sqrt 2)
    convert h using 1
    exact ContinuousLinearMap.ext fun v ↦ by simp; ring
  have hE1 := ((Real.hasDerivAt_exp _).hasFDerivAt.comp z h1).const_mul k₁
  have hE2 := ((Real.hasDerivAt_exp _).hasFDerivAt.comp z h2).const_mul k₂
  convert hE1.add hE2 using 1
  · funext w
    exact congrArg₂ (· + ·) (congrArg (k₁ * Real.exp ·) (by ring))
      (congrArg (k₂ * Real.exp ·) (by simp only [one_div]))
  · exact ContinuousLinearMap.ext fun v ↦ by
      dsimp only [E₁, E₂]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring

theorem partialXOn_todaF (k₁ k₂ b₁ b₂ b₃ : ℝ) (U : Opens (ℝ × ℝ)) (p : U) :
    partialXOn U (todaF k₁ k₂ b₁ b₂ b₃) p =
      k₁ * Real.sqrt 2 * b₁ * Real.exp (Real.sqrt 2 * (b₁ * p.1.1 + (b₂ - b₁) * p.1.2)) +
        k₂ * (1 / Real.sqrt 2) * b₁ * Real.exp ((1 / Real.sqrt 2) * (b₁ * p.1.1 + b₃ * p.1.2)) := by
  rw [partialXOn_apply]
  exact (mvfderiv_comp_val_of_hasFDerivAt (hasFDerivAt_todaF k₁ k₂ b₁ b₂ b₃ p.1)
    (offDiagPartialX U p)).trans (by simp [offDiagCoord_offDiagPartialX])

theorem partialYOn_todaF (k₁ k₂ b₁ b₂ b₃ : ℝ) (U : Opens (ℝ × ℝ)) (p : U) :
    partialYOn U (todaF k₁ k₂ b₁ b₂ b₃) p =
      k₁ * Real.sqrt 2 * (b₂ - b₁) * Real.exp (Real.sqrt 2 * (b₁ * p.1.1 + (b₂ - b₁) * p.1.2)) +
        k₂ * (1 / Real.sqrt 2) * b₃ * Real.exp ((1 / Real.sqrt 2) * (b₁ * p.1.1 + b₃ * p.1.2)) := by
  rw [partialYOn_apply]
  exact (mvfderiv_comp_val_of_hasFDerivAt (hasFDerivAt_todaF k₁ k₂ b₁ b₂ b₃ p.1)
    (offDiagPartialY U p)).trans (by simp [offDiagCoord_offDiagPartialY])

theorem partialXYOn_todaF (k₁ k₂ b₁ b₂ b₃ : ℝ) (U : Opens (ℝ × ℝ)) (p : U) :
    partialXYOn U (todaF k₁ k₂ b₁ b₂ b₃) p =
      k₁ * 2 * b₁ * (b₂ - b₁) * Real.exp (Real.sqrt 2 * (b₁ * p.1.1 + (b₂ - b₁) * p.1.2)) +
        k₂ * (1 / 2 : ℝ) * b₁ * b₃ * Real.exp ((1 / Real.sqrt 2) * (b₁ * p.1.1 + b₃ * p.1.2)) := by
  have hfn : partialXOn U (todaF k₁ k₂ b₁ b₂ b₃) =
      (fun z : ℝ × ℝ ↦
        k₁ * Real.sqrt 2 * b₁ * Real.exp (Real.sqrt 2 * (b₁ * z.1 + (b₂ - b₁) * z.2)) +
          k₂ * (1 / Real.sqrt 2) * b₁ * Real.exp ((1 / Real.sqrt 2) * (b₁ * z.1 + b₃ * z.2))) ∘
        (Subtype.val : U → ℝ × ℝ) := funext fun q ↦ partialXOn_todaF k₁ k₂ b₁ b₂ b₃ U q
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by rw [inv_pow, hs2, one_div]
  set E₁ := Real.exp (Real.sqrt 2 * (b₁ * p.1.1 + (b₂ - b₁) * p.1.2))
  set E₂ := Real.exp ((1 / Real.sqrt 2) * (b₁ * p.1.1 + b₃ * p.1.2))
  have hfd : HasFDerivAt
      (fun z : ℝ × ℝ ↦
        k₁ * Real.sqrt 2 * b₁ * Real.exp (Real.sqrt 2 * (b₁ * z.1 + (b₂ - b₁) * z.2)) +
          k₂ * (1 / Real.sqrt 2) * b₁ * Real.exp ((1 / Real.sqrt 2) * (b₁ * z.1 + b₃ * z.2)))
      ((k₁ * 2 * b₁ ^ 2 * E₁ + k₂ * (1 / 2 : ℝ) * b₁ ^ 2 * E₂) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (k₁ * 2 * b₁ * (b₂ - b₁) * E₁ + k₂ * (1 / 2 : ℝ) * b₁ * b₃ * E₂) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p.1 := by
    have hx : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p.1 :=
      hasFDerivAt_fst
    have hy : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p.1 :=
      hasFDerivAt_snd
    have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.sqrt 2 * (b₁ * w.1 + (b₂ - b₁) * w.2))
        ((Real.sqrt 2 * b₁) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (Real.sqrt 2 * (b₂ - b₁)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p.1 := by
      have h := ((hx.const_mul b₁).add (hy.const_mul (b₂ - b₁))).const_mul (Real.sqrt 2)
      convert h using 1
      exact ContinuousLinearMap.ext fun v ↦ by simp; ring
    have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ (1 / Real.sqrt 2) * (b₁ * w.1 + b₃ * w.2))
        (((1 / Real.sqrt 2) * b₁) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((1 / Real.sqrt 2) * b₃) • ContinuousLinearMap.snd ℝ ℝ ℝ) p.1 := by
      have h := ((hx.const_mul b₁).add (hy.const_mul b₃)).const_mul (1 / Real.sqrt 2)
      convert h using 1
      exact ContinuousLinearMap.ext fun v ↦ by simp; ring
    have hE1 := ((Real.hasDerivAt_exp _).hasFDerivAt.comp p.1 h1).const_mul (k₁ * Real.sqrt 2 * b₁)
    have hE2 := ((Real.hasDerivAt_exp _).hasFDerivAt.comp p.1 h2).const_mul
      (k₂ * (1 / Real.sqrt 2) * b₁)
    convert hE1.add hE2 using 1
    · funext w
      exact congrArg₂ (· + ·)
        (congrArg (k₁ * Real.sqrt 2 * b₁ * Real.exp ·) (by ring))
        (congrArg (k₂ * (1 / Real.sqrt 2) * b₁ * Real.exp ·) (by simp only [one_div]))
    · exact ContinuousLinearMap.ext fun v ↦ by
        dsimp only [E₁, E₂]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul, one_div]
        ring_nf; rw [hs2, hinv2]; ring
  rw [partialXYOn_apply, hfn]
  exact (mvfderiv_comp_val_of_hasFDerivAt hfd (offDiagPartialY U p)).trans
    (by simp [offDiagCoord_offDiagPartialY, E₁, E₂])

/-- **Flatness characterization of the Toda Jacobi metric (`main.tex:964`)**:
for `k₁, k₂, b₁ ≠ 0`, `todaMetric` is flat (`R = 0`) at a point `p : U` iff `b₃ = 2 (b₂ - b₁)`. -/
theorem scalarCurvature_todaMetric_eq_zero_iff {k₁ k₂ b₁ b₂ b₃ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hb₁ : b₁ ≠ 0) (U : Opens (ℝ × ℝ)) (hU : ∀ p : U, todaF k₁ k₂ b₁ b₂ b₃ p.1 ≠ 0) (p : U) :
    (todaMetric k₁ k₂ b₁ b₂ b₃ U hU).scalarCurvature
        (todaMetric k₁ k₂ b₁ b₂ b₃ U hU).leviCivitaConnection p = 0 ↔
      b₃ = 2 * (b₂ - b₁) := by
  rw [todaMetric_def, scalarCurvature_offDiagConformalMetric, offDiagCurvatureNum_apply,
    partialXYOn_todaF, partialXOn_todaF, partialYOn_todaF, todaF_def]
  set E₁ := Real.exp (Real.sqrt 2 * (b₁ * p.1.1 + (b₂ - b₁) * p.1.2))
  set E₂ := Real.exp ((1 / Real.sqrt 2) * (b₁ * p.1.1 + b₃ * p.1.2))
  have hf := hU p
  rw [todaF_def] at hf
  have hf' : k₁ * E₁ + k₂ * E₂ ≠ 0 := hf
  have hE1 : E₁ ≠ 0 := Real.exp_ne_zero _
  have hE2 : E₂ ≠ 0 := Real.exp_ne_zero _
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := by rw [sq, hs2]
  have hnum : (k₁ * 2 * b₁ * (b₂ - b₁) * E₁ + k₂ * (1 / 2 : ℝ) * b₁ * b₃ * E₂) -
      (k₁ * Real.sqrt 2 * b₁ * E₁ + k₂ * (1 / Real.sqrt 2) * b₁ * E₂) *
        (k₁ * Real.sqrt 2 * (b₂ - b₁) * E₁ + k₂ * (1 / Real.sqrt 2) * b₃ * E₂) /
        (k₁ * E₁ + k₂ * E₂) =
      k₁ * k₂ * E₁ * E₂ * (b₁ / 2) * (2 * (b₂ - b₁) - b₃) / (k₁ * E₁ + k₂ * E₂) := by
    field_simp [hf', hsne]; rw [hsq2]; ring
  rw [hnum]
  have hden : (k₁ * E₁ + k₂ * E₂) ^ 2 ≠ 0 := pow_ne_zero 2 hf
  have hfac : k₁ * k₂ * E₁ * E₂ * (b₁ / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hk₁ hk₂) hE1) hE2)
      (div_ne_zero hb₁ two_ne_zero)
  constructor
  · intro h
    have h0 : (-2 * (k₁ * k₂ * E₁ * E₂ * (b₁ / 2) * (2 * (b₂ - b₁) - b₃) / (k₁ * E₁ + k₂ * E₂))) /
        (k₁ * E₁ + k₂ * E₂) ^ 2 = 0 := h
    rw [div_eq_zero_iff] at h0
    have h1 := h0.resolve_right hden
    rw [neg_mul, neg_eq_zero, mul_eq_zero, div_eq_zero_iff] at h1
    have h2 := ((h1.resolve_left two_ne_zero).resolve_right hf)
    have h3 := (mul_eq_zero.mp h2).resolve_left hfac
    linarith
  · intro hb3
    rw [hb3, sub_self, mul_zero, zero_div, mul_zero, zero_div]

/-- PDE solution `(A₁ = 0, A₂(x) = exp(-√2 b₁ x), G(x,y) = (k₁ b₁ E₀/(b₁ - b₂)) exp(√2(b₂-b₁) y))`
(`eq.2d46`–`eq.2d48`). -/
theorem todaQFI_isOffDiagQFIPDESolution {k₁ k₂ b₁ b₂ b₃ : ℝ} (hbb : b₁ ≠ b₂) (U : Opens (ℝ × ℝ))
    (E₀ : ℝ) :
    IsOffDiagQFIPDESolution U (todaF k₁ k₂ b₁ b₂ b₃) E₀ 0 (fun x ↦ Real.exp (-Real.sqrt 2 * b₁ * x))
      (fun p ↦ (k₁ * b₁ * E₀ / (b₁ - b₂)) * Real.exp (Real.sqrt 2 * (b₂ - b₁) * p.1.2)) where
  smoothG := by
    have hc : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦
        (k₁ * b₁ * E₀ / (b₁ - b₂)) * Real.exp (Real.sqrt 2 * (b₂ - b₁) * z.2)) := by fun_prop
    exact hc.contMDiff.comp contMDiff_subtype_val
  smoothA₁ _ := contDiffAt_const
  smoothA₂ _ := (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  eq_Gx p := by
    have hfd : HasFDerivAt
        (fun z : ℝ × ℝ ↦ (k₁ * b₁ * E₀ / (b₁ - b₂)) * Real.exp (Real.sqrt 2 * (b₂ - b₁) * z.2))
        ((k₁ * b₁ * E₀ / (b₁ - b₂) * Real.sqrt 2 * (b₂ - b₁) *
            Real.exp (Real.sqrt 2 * (b₂ - b₁) * p.1.2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p.1 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (k₁ * b₁ * E₀ / (b₁ - b₂)) *
          Real.exp (Real.sqrt 2 * (b₂ - b₁) * y))
          (k₁ * b₁ * E₀ / (b₁ - b₂) * Real.sqrt 2 * (b₂ - b₁) *
            Real.exp (Real.sqrt 2 * (b₂ - b₁) * p.1.2)) p.1.2 := by
        convert ((hasDerivAt_id' p.1.2 |>.const_mul (Real.sqrt 2 * (b₂ - b₁))).exp).const_mul
          (k₁ * b₁ * E₀ / (b₁ - b₂)) using 1; ring
      convert h1.hasFDerivAt.comp p.1 hasFDerivAt_snd using 1
      · rfl
      · exact ContinuousLinearMap.ext fun v ↦ by simp; ring
    rw [show (fun p : U ↦ (k₁ * b₁ * E₀ / (b₁ - b₂)) * Real.exp (Real.sqrt 2 * (b₂ - b₁) * p.1.2)) =
        (fun z : ℝ × ℝ ↦ (k₁ * b₁ * E₀ / (b₁ - b₂)) *
          Real.exp (Real.sqrt 2 * (b₂ - b₁) * z.2)) ∘ (Subtype.val : U → ℝ × ℝ) from rfl,
      mvfderiv_comp_val_of_hasFDerivAt hfd, offDiagCoord_offDiagPartialX,
      show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl, deriv_const']
    simp only [smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, add_zero]
  eq_Gy p := by
    have hfd : HasFDerivAt
        (fun z : ℝ × ℝ ↦ (k₁ * b₁ * E₀ / (b₁ - b₂)) * Real.exp (Real.sqrt 2 * (b₂ - b₁) * z.2))
        ((k₁ * b₁ * E₀ / (b₁ - b₂) * Real.sqrt 2 * (b₂ - b₁) *
            Real.exp (Real.sqrt 2 * (b₂ - b₁) * p.1.2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p.1 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (k₁ * b₁ * E₀ / (b₁ - b₂)) *
          Real.exp (Real.sqrt 2 * (b₂ - b₁) * y))
          (k₁ * b₁ * E₀ / (b₁ - b₂) * Real.sqrt 2 * (b₂ - b₁) *
            Real.exp (Real.sqrt 2 * (b₂ - b₁) * p.1.2)) p.1.2 := by
        convert ((hasDerivAt_id' p.1.2 |>.const_mul (Real.sqrt 2 * (b₂ - b₁))).exp).const_mul
          (k₁ * b₁ * E₀ / (b₁ - b₂)) using 1; ring
      convert h1.hasFDerivAt.comp p.1 hasFDerivAt_snd using 1
      · rfl
      · exact ContinuousLinearMap.ext fun v ↦ by simp; ring
    have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-Real.sqrt 2 * b₁ * x))
        (-Real.sqrt 2 * b₁ * Real.exp (-Real.sqrt 2 * b₁ * p.1.1)) p.1.1 := by
      convert (hasDerivAt_id' p.1.1 |>.const_mul (-Real.sqrt 2 * b₁)).exp using 1; ring
    rw [show (fun p : U ↦ (k₁ * b₁ * E₀ / (b₁ - b₂)) * Real.exp (Real.sqrt 2 * (b₂ - b₁) * p.1.2)) =
        (fun z : ℝ × ℝ ↦ (k₁ * b₁ * E₀ / (b₁ - b₂)) *
          Real.exp (Real.sqrt 2 * (b₂ - b₁) * z.2)) ∘ (Subtype.val : U → ℝ × ℝ) from rfl,
      mvfderiv_comp_val_of_hasFDerivAt hfd, offDiagCoord_offDiagPartialY,
      partialXOn_todaF, todaF_def, hd.deriv]
    simp only [smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
    change (k₁ * b₁ * E₀ / (b₁ - b₂) * Real.sqrt 2 * (b₂ - b₁) *
        Real.exp (Real.sqrt 2 * (b₂ - b₁) * p.1.2)) * 1 = _
    rw [mul_one]
    have hbb' : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hbb
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have he1 : Real.exp (Real.sqrt 2 * (b₁ * p.1.1 + (b₂ - b₁) * p.1.2)) *
        Real.exp (-Real.sqrt 2 * b₁ * p.1.1) =
        Real.exp (Real.sqrt 2 * (b₂ - b₁) * p.1.2) := by rw [← Real.exp_add]; ring_nf
    have h0 : k₁ * b₁ * E₀ / (b₁ - b₂) * Real.sqrt 2 * (b₂ - b₁) =
        -Real.sqrt 2 * k₁ * b₁ * E₀ := by field_simp [hbb']; ring
    rw [h0]
    have hdiv_s2 : (1 / Real.sqrt 2) - (Real.sqrt 2 / 2) = 0 := by
      field_simp [hsne]; rw [hs2]; ring
    have hcoef_s2 : Real.sqrt 2 - Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
      field_simp [hsne]; rw [hs2]; ring
    calc -Real.sqrt 2 * k₁ * b₁ * E₀ * Real.exp (Real.sqrt 2 * (b₂ - b₁) * p.1.2)
        = -2 * E₀ * ((Real.sqrt 2 - Real.sqrt 2 / 2) * k₁ * b₁ *
            Real.exp (Real.sqrt 2 * (b₂ - b₁) * p.1.2)) := by
          rw [hcoef_s2]; field_simp [hsne]; rw [hs2]; ring
      _ = -2 * E₀ * ((k₁ * Real.sqrt 2 * b₁ *
              Real.exp (Real.sqrt 2 * (b₁ * p.1.1 + (b₂ - b₁) * p.1.2)) +
            k₂ * (1 / Real.sqrt 2) * b₁ *
              Real.exp ((1 / Real.sqrt 2) * (b₁ * p.1.1 + b₃ * p.1.2))) *
              Real.exp (-Real.sqrt 2 * b₁ * p.1.1) +
            ((k₁ * Real.exp (Real.sqrt 2 * (b₁ * p.1.1 + (b₂ - b₁) * p.1.2)) +
              k₂ * Real.exp ((1 / Real.sqrt 2) * (b₁ * p.1.1 + b₃ * p.1.2))) / 2) *
              (-Real.sqrt 2 * b₁ * Real.exp (-Real.sqrt 2 * b₁ * p.1.1))) := by
          congr 1
          calc (Real.sqrt 2 - Real.sqrt 2 / 2) * k₁ * b₁ *
                Real.exp (Real.sqrt 2 * (b₂ - b₁) * p.1.2)
              = (Real.sqrt 2 - Real.sqrt 2 / 2) * k₁ * b₁ *
                  (Real.exp (Real.sqrt 2 * (b₁ * p.1.1 + (b₂ - b₁) * p.1.2)) *
                    Real.exp (-Real.sqrt 2 * b₁ * p.1.1)) +
                ((1 / Real.sqrt 2) - (Real.sqrt 2 / 2)) * k₂ * b₁ *
                  Real.exp ((1 / Real.sqrt 2) * (b₁ * p.1.1 + b₃ * p.1.2)) *
                  Real.exp (-Real.sqrt 2 * b₁ * p.1.1) := by
                rw [he1, hdiv_s2]; ring
            _ = _ := by ring

/-- The conserved QFI `I₁ = f² exp(-√2 b₁ x) y'² + (k₁ b₁ E₀ / (b₁ - b₂)) exp(√2(b₂ - b₁) y)`
for the Lorentzian Toda metric (`eq.2d50`). -/
def todaQFI (k₁ k₂ b₁ b₂ b₃ E₀ : ℝ) (U : Opens (ℝ × ℝ)) (_t : ℝ) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) : ℝ :=
  todaF k₁ k₂ b₁ b₂ b₃ p.1 ^ 2 * Real.exp (-Real.sqrt 2 * b₁ * p.1.1) *
      (offDiagCoord p v).2 ^ 2 +
    (k₁ * b₁ * E₀ / (b₁ - b₂)) * Real.exp (Real.sqrt 2 * (b₂ - b₁) * p.1.2)

theorem todaQFI_def (k₁ k₂ b₁ b₂ b₃ E₀ : ℝ) (U : Opens (ℝ × ℝ)) :
    todaQFI k₁ k₂ b₁ b₂ b₃ E₀ U = fun _t p v ↦
      todaF k₁ k₂ b₁ b₂ b₃ p.1 ^ 2 * Real.exp (-Real.sqrt 2 * b₁ * p.1.1) *
          (offDiagCoord p v).2 ^ 2 +
        (k₁ * b₁ * E₀ / (b₁ - b₂)) * Real.exp (Real.sqrt 2 * (b₂ - b₁) * p.1.2) := by rfl

@[simp, grind =] theorem todaQFI_apply (k₁ k₂ b₁ b₂ b₃ E₀ : ℝ) (U : Opens (ℝ × ℝ)) (t : ℝ)
    (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    todaQFI k₁ k₂ b₁ b₂ b₃ E₀ U t p v =
      todaF k₁ k₂ b₁ b₂ b₃ p.1 ^ 2 * Real.exp (-Real.sqrt 2 * b₁ * p.1.1) *
          (offDiagCoord p v).2 ^ 2 +
        (k₁ * b₁ * E₀ / (b₁ - b₂)) * Real.exp (Real.sqrt 2 * (b₂ - b₁) * p.1.2) := by rfl

/-- Conservation of the Toda QFI `I₁` (`eq.2d50`) along constrained geodesics of `todaMetric`. -/
theorem todaQFI_isConstrainedQFI {k₁ k₂ b₁ b₂ b₃ : ℝ} (hbb : b₁ ≠ b₂) (U : Opens (ℝ × ℝ))
    (hU : ∀ p : U, todaF k₁ k₂ b₁ b₂ b₃ p.1 ≠ 0) (E₀ : ℝ) :
    IsConstrainedQFI (todaMetric k₁ k₂ b₁ b₂ b₃ U hU) (0 : U → ℝ) E₀
      (todaQFI k₁ k₂ b₁ b₂ b₃ E₀ U) := by
  have hqfi := (todaQFI_isOffDiagQFIPDESolution (k₂ := k₂) (b₃ := b₃) hbb U E₀).isConstrainedQFI
    (hf := contMDiff_todaF k₁ k₂ b₁ b₂ b₃ U) (hf_ne := hU)
  have hfn : offDiagQFI U (todaF k₁ k₂ b₁ b₂ b₃) 0
      (fun x ↦ Real.exp (-Real.sqrt 2 * b₁ * x))
      (fun p ↦ (k₁ * b₁ * E₀ / (b₁ - b₂)) * Real.exp (Real.sqrt 2 * (b₂ - b₁) * p.1.2)) =
      todaQFI k₁ k₂ b₁ b₂ b₃ E₀ U := by
    funext t p v
    simp only [offDiagQFI_apply, todaQFI_apply, Pi.zero_apply, zero_mul, zero_add]
    ring
  rwa [← hfn]

end Toda

end Papers.arxiv_2209_04700
