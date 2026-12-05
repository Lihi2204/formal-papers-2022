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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2209_04700.OffDiagConformalMetric
public import Papers.arxiv_2209_04700.OffDiagConformalSymmetries

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Constant-Curvature Off-Diagonal Conformal Metric `f(x, y) = k / (x + y)²` (Section 6.1)

Formalization of Section 6.1 (`f(x, y) = k / (x + y)²`, `eq.r2`–`eq.2d31`) of Mitsopoulos and
Tsamparlis (`arXiv:2209.04700v1`, Symmetry 14(9), 1870, 2022), proved under standard Lean axioms.

## Main declarations
- `constCurvDomain`, `constCurvF`, `constCurvMetric`, `constCurvF_satisfies_r2`,
  `scalarCurvature_constCurvMetric`: constant-curvature (`R = -4 / k`) metric (`eq.r2`–`eq.2d10`).
- `isConstrainedGeodesic_constCurvMetric_iff`, `isKillingField_offDiagCKVField_constCurvMetric_iff`,
  `constCurv_kv_sufficiency`, `constCurv_kv_necessity`, `constCurvKV₁`–`constCurvKV₃`,
  `constCurvLFI₁`–`constCurvLFI₃`, `constCurvLFIs_conserved`: Killing algebra and three LFIs
  (`eq.2d11.1`–`eq.2d24`).
- `constCurv_firstIntegrals_algebra`, `constCurvSolCaseA`,
  `constCurvSolCaseA_isConstrainedGeodesic`, `constCurvSolCaseB`,
  `constCurvSolCaseB_isConstrainedGeodesic`: complete algebraic reduction and
  explicit constrained geodesic integration (`eq.2d25.1`–`eq.2d31`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2209_04700

open TauCeti.Manifold

/-! ### Section 6.1: Constant-Curvature Metric `f(x, y) = k / (x + y)²` (`eq.r2`–`eq.2d31`) -/

section ConstantCurvature

/-- The open domain `{(x, y) : ℝ × ℝ | x + y ≠ 0}` for the constant-curvature metric `eq.2d10`. -/
def constCurvDomain : Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | p.1 + p.2 ≠ 0}, isOpen_ne.preimage (continuous_fst.add continuous_snd)⟩

theorem constCurvDomain_def :
    constCurvDomain =
      ⟨{p : ℝ × ℝ | p.1 + p.2 ≠ 0}, isOpen_ne.preimage (continuous_fst.add continuous_snd)⟩ := by
  rfl

@[simp, grind =] theorem mem_constCurvDomain_iff (p : ℝ × ℝ) :
    p ∈ constCurvDomain ↔ p.1 + p.2 ≠ 0 := by rfl

/-- The conformal factor `f(x, y) = k / (x + y)²` of `eq.2d10`. -/
def constCurvF (k : ℝ) (p : ℝ × ℝ) : ℝ := k / (p.1 + p.2) ^ 2

theorem constCurvF_def (k : ℝ) (p : ℝ × ℝ) : constCurvF k p = k / (p.1 + p.2) ^ 2 := by rfl

@[simp, grind =] theorem constCurvF_apply (k x y : ℝ) :
    constCurvF k (x, y) = k / (x + y) ^ 2 := by rfl

theorem constCurvF_ne {k : ℝ} (hk : k ≠ 0) {U : Opens (ℝ × ℝ)}
    (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0) (p : U) : constCurvF k p.1 ≠ 0 :=
  div_ne_zero hk (pow_ne_zero 2 (hU p))

theorem contMDiff_constCurvF (k : ℝ) (U : Opens (ℝ × ℝ)) (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (constCurvF k ∘ Subtype.val : U → ℝ) := fun p ↦ by
  have hc : ContDiffAt ℝ ∞ (constCurvF k) p.1 :=
    contDiffAt_const.div ((contDiffAt_fst.add contDiffAt_snd).pow 2) (pow_ne_zero 2 (hU p))
  exact hc.contMDiffAt.comp p (contMDiff_subtype_val p)

/-- The constant-curvature 2D Lorentzian metric `γ_{ab} = (k/(x+y)²) [[0,1],[1,0]]` (`eq.2d10`). -/
def constCurvMetric (k : ℝ) (hk : k ≠ 0) (U : Opens (ℝ × ℝ))
    (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := U) :=
  offDiagConformalMetric U (constCurvF k) (contMDiff_constCurvF k U hU) (constCurvF_ne hk hU)

theorem constCurvMetric_def (k : ℝ) (hk : k ≠ 0) (U : Opens (ℝ × ℝ))
    (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0) :
    constCurvMetric k hk U hU =
      offDiagConformalMetric U (constCurvF k) (contMDiff_constCurvF k U hU)
        (constCurvF_ne hk hU) := by rfl

@[simp, grind =] theorem constCurvMetric_apply (k : ℝ) (hk : k ≠ 0) (U : Opens (ℝ × ℝ))
    (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0) (p : U) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    constCurvMetric k hk U hU p v w =
      (k / (p.1.1 + p.1.2) ^ 2) *
        ((offDiagCoord p v).1 * (offDiagCoord p w).2 +
          (offDiagCoord p v).2 * (offDiagCoord p w).1) :=
  offDiagConformalMetric_apply U (constCurvF k) _ (constCurvF_ne hk hU) p v w

private theorem hasFDerivAt_constCurvF {k : ℝ} {z : ℝ × ℝ} (hz : z.1 + z.2 ≠ 0) :
    HasFDerivAt (constCurvF k)
      ((-2 * k / (z.1 + z.2) ^ 3) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
  have hd : HasDerivAt (fun t : ℝ ↦ k / t ^ 2) (-2 * k / (z.1 + z.2) ^ 3) (z.1 + z.2) := by
    convert (hasDerivAt_const (z.1 + z.2) k).div (hasDerivAt_pow 2 (z.1 + z.2))
      (pow_ne_zero 2 hz) using 1
    field_simp [hz]; ring
  convert hd.hasFDerivAt.comp z (hasFDerivAt_fst.add hasFDerivAt_snd) using 1
  · funext w; simp [constCurvF]
  · exact ContinuousLinearMap.ext fun v ↦ by simp; ring

theorem partialXOn_constCurvF (k : ℝ) {U : Opens (ℝ × ℝ)} (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0)
    (p : U) : partialXOn U (constCurvF k) p = -2 * k / (p.1.1 + p.1.2) ^ 3 := by
  rw [partialXOn_apply]
  exact (mvfderiv_comp_val_of_hasFDerivAt (hasFDerivAt_constCurvF (hU p))
    (offDiagPartialX U p)).trans (by simp [offDiagCoord_offDiagPartialX])

theorem partialYOn_constCurvF (k : ℝ) {U : Opens (ℝ × ℝ)} (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0)
    (p : U) : partialYOn U (constCurvF k) p = -2 * k / (p.1.1 + p.1.2) ^ 3 := by
  rw [partialYOn_apply]
  exact (mvfderiv_comp_val_of_hasFDerivAt (hasFDerivAt_constCurvF (hU p))
    (offDiagPartialY U p)).trans (by simp [offDiagCoord_offDiagPartialY])

theorem partialXYOn_constCurvF (k : ℝ) {U : Opens (ℝ × ℝ)} (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0)
    (p : U) : partialXYOn U (constCurvF k) p = 6 * k / (p.1.1 + p.1.2) ^ 4 := by
  have hfn : partialXOn U (constCurvF k) =
      (fun z : ℝ × ℝ ↦ -2 * k / (z.1 + z.2) ^ 3) ∘ (Subtype.val : U → ℝ × ℝ) :=
    funext fun q ↦ partialXOn_constCurvF k hU q
  have hd : HasDerivAt (fun t : ℝ ↦ -2 * k / t ^ 3) (6 * k / (p.1.1 + p.1.2) ^ 4)
      (p.1.1 + p.1.2) := by
    convert (hasDerivAt_const (p.1.1 + p.1.2) (-2 * k)).div
      (hasDerivAt_pow 3 (p.1.1 + p.1.2)) (pow_ne_zero 3 (hU p)) using 1
    field_simp [hU p]; ring
  have hf := hd.hasFDerivAt.comp p.1 (hasFDerivAt_fst.add hasFDerivAt_snd)
  rw [partialXYOn_apply, hfn]
  exact (mvfderiv_comp_val_of_hasFDerivAt hf (offDiagPartialY U p)).trans
    (by simp [offDiagCoord_offDiagPartialY])

/-- Verification of the constant-curvature PDE `eq.r2`:
`f_{,xy} - f_{,x} f_{,y} / f - 2 f² / k = 0` for `f = k / (x + y)²`. -/
theorem constCurvF_satisfies_r2 {k : ℝ} (_hk : k ≠ 0) {U : Opens (ℝ × ℝ)}
    (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0) (p : U) :
    partialXYOn U (constCurvF k) p -
        partialXOn U (constCurvF k) p * partialYOn U (constCurvF k) p / constCurvF k p.1 -
        2 * constCurvF k p.1 ^ 2 / k = 0 := by
  have hs := hU p
  rw [partialXYOn_constCurvF k hU, partialXOn_constCurvF k hU, partialYOn_constCurvF k hU,
    constCurvF_def]
  field_simp [hs]; ring

/-- `constCurvMetric` has constant scalar curvature `R = -4 / k` (`eq.r1`–`eq.r2`). -/
theorem scalarCurvature_constCurvMetric {k : ℝ} (hk : k ≠ 0) {U : Opens (ℝ × ℝ)}
    (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0) (p : U) :
    (constCurvMetric k hk U hU).scalarCurvature
      (constCurvMetric k hk U hU).leviCivitaConnection p = -4 / k := by
  rw [constCurvMetric_def, scalarCurvature_offDiagConformalMetric, offDiagCurvatureNum_apply,
    partialXYOn_constCurvF k hU, partialXOn_constCurvF k hU, partialYOn_constCurvF k hU,
    constCurvF_def]
  have hs := hU p; field_simp [hs, hk]; ring

/-- **Constrained geodesic system (`eq.2d11.1`–`eq.2d11.3`)** for `f(x, y) = k / (x + y)²`. -/
theorem isConstrainedGeodesic_constCurvMetric_iff {k : ℝ} (hk : k ≠ 0) {U : Opens (ℝ × ℝ)}
    (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0) {γ : ℝ → U} {s : Set ℝ} (hs : IsOpen s) (E₀ : ℝ) :
    ((constCurvMetric k hk U hU).IsPseudoGeodesicCurveOn γ s ∧
        ∀ t ∈ s, (1 / 2 : ℝ) * constCurvMetric k hk U hU (γ t)
          (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t)
          (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) = E₀) ↔
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 2 γ s ∧
        ∀ t ∈ s,
          deriv (deriv (fun r ↦ (γ r).1.1)) t -
              (2 / ((γ t).1.1 + (γ t).1.2)) * (deriv (fun r ↦ (γ r).1.1) t) ^ 2 = 0 ∧
            deriv (deriv (fun r ↦ (γ r).1.2)) t -
              (2 / ((γ t).1.1 + (γ t).1.2)) * (deriv (fun r ↦ (γ r).1.2) t) ^ 2 = 0 ∧
            (k / ((γ t).1.1 + (γ t).1.2) ^ 2) *
              deriv (fun r ↦ (γ r).1.1) t * deriv (fun r ↦ (γ r).1.2) t = E₀ := by
  rw [constCurvMetric_def,
    isPseudoGeodesicCurveOn_offDiagConformalMetric_iff_of_isOpen (U := U) hs,
    and_assoc]
  refine and_congr_right fun hγ ↦ ?_
  have h_eq (t : ℝ) (ht : t ∈ s) :
      partialXOn U (constCurvF k) (γ t) / constCurvF k (γ t).1 =
        -(2 / ((γ t).1.1 + (γ t).1.2)) ∧
      partialYOn U (constCurvF k) (γ t) / constCurvF k (γ t).1 =
        -(2 / ((γ t).1.1 + (γ t).1.2)) := by
    rw [partialXOn_constCurvF k hU, partialYOn_constCurvF k hU, constCurvF_def]
    have hne := hU (γ t)
    exact ⟨by field_simp [hne, hk], by field_simp [hne, hk]⟩
  have h_ene (t : ℝ) (ht : t ∈ s) :
      (1 / 2 : ℝ) * offDiagConformalMetric U (constCurvF k) (contMDiff_constCurvF k U hU)
        (constCurvF_ne hk hU) (γ t) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t)
        (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) = E₀ ↔
        (k / ((γ t).1.1 + (γ t).1.2) ^ 2) *
          deriv (fun r ↦ (γ r).1.1) t * deriv (fun r ↦ (γ r).1.2) t = E₀ := by
    have he := (half_offDiagConformalMetric_curveVelocityWithin_eq_iff (U := U)
      (f := constCurvF k) (hf := contMDiff_constCurvF k U hU) (hf_ne := constCurvF_ne hk hU)
      (hγ.mdifferentiableOn (by decide) t ht) (hs.uniqueDiffWithinAt ht) E₀)
    have hnhds := hs.mem_nhds ht
    rw [derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds hnhds, constCurvF_def] at he
    simpa only [mul_assoc] using he
  constructor
  · rintro ⟨h1, h2⟩ t ht
    obtain ⟨hx, hy⟩ := h1 t ht
    obtain ⟨hx', hy'⟩ := h_eq t ht
    rw [hx'] at hx; rw [hy'] at hy
    exact ⟨by linarith, by linarith, (h_ene t ht).1 (h2 t ht)⟩
  · intro h
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ (h_ene t ht).2 (h t ht).2.2⟩
    obtain ⟨hx, hy, _⟩ := h t ht
    obtain ⟨hx', hy'⟩ := h_eq t ht
    rw [hx', hy']
    exact ⟨by linarith, by linarith⟩

/-- **Killing vector equation (`eq.2d21`)** for `f = k / (x + y)²`:
`x F₁'(y) + y F₂'(x) + (y F₁'(y) - 2 F₁(y)) + (x F₂'(x) - 2 F₂(x)) = 0`. -/
theorem isKillingField_offDiagCKVField_constCurvMetric_iff {k : ℝ} (hk : k ≠ 0)
    {U : Opens (ℝ × ℝ)} (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0) {F₁ F₂ : ℝ → ℝ}
    (hF₁ : ∀ p : U, ContDiffAt ℝ ∞ F₁ p.1.2) (hF₂ : ∀ p : U, ContDiffAt ℝ ∞ F₂ p.1.1) :
    (constCurvMetric k hk U hU).IsKillingField
        (constCurvMetric k hk U hU).leviCivitaConnection (offDiagCKVField U F₁ F₂) ↔
      ∀ p : U,
        p.1.1 * deriv F₁ p.1.2 + p.1.2 * deriv F₂ p.1.1 +
          (p.1.2 * deriv F₁ p.1.2 - 2 * F₁ p.1.2) +
          (p.1.1 * deriv F₂ p.1.1 - 2 * F₂ p.1.1) = 0 := by
  rw [constCurvMetric_def, isKillingField_offDiagCKVField_iff hF₁ hF₂]
  refine forall_congr' fun p ↦ ?_
  rw [partialXOn_constCurvF k hU, partialYOn_constCurvF k hU, constCurvF_def]
  have hs := hU p
  have hmul :
      (p.1.1 + p.1.2) ^ 3 / k *
          (F₂ p.1.1 * (-2 * k / (p.1.1 + p.1.2) ^ 3) +
            F₁ p.1.2 * (-2 * k / (p.1.1 + p.1.2) ^ 3) +
            k / (p.1.1 + p.1.2) ^ 2 * (deriv F₁ p.1.2 + deriv F₂ p.1.1)) =
        p.1.1 * deriv F₁ p.1.2 + p.1.2 * deriv F₂ p.1.1 +
          (p.1.2 * deriv F₁ p.1.2 - 2 * F₁ p.1.2) +
          (p.1.1 * deriv F₂ p.1.1 - 2 * F₂ p.1.1) := by
    field_simp [hs, hk]; ring
  constructor <;> intro h
  · rw [← hmul, h, mul_zero]
  · rw [h, mul_eq_zero] at hmul
    exact hmul.resolve_left (div_ne_zero (pow_ne_zero 3 hs) hk)

/-- **Sufficiency of `eq.2d22`–`eq.2d22.1`**: `F₁(y) = c₁ y² + c₂ y + c₃`,
`F₂(x) = -c₁ x² + c₂ x - c₃` gives a Killing vector field of `constCurvMetric`. -/
theorem constCurv_kv_sufficiency {k : ℝ} (hk : k ≠ 0) {U : Opens (ℝ × ℝ)}
    (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0) (c₁ c₂ c₃ : ℝ) :
    (constCurvMetric k hk U hU).IsKillingField
      (constCurvMetric k hk U hU).leviCivitaConnection
      (offDiagCKVField U (fun y ↦ c₁ * y ^ 2 + c₂ * y + c₃)
        (fun x ↦ -c₁ * x ^ 2 + c₂ * x - c₃)) := by
  have hF₁ : ContDiff ℝ ∞ (fun y : ℝ ↦ c₁ * y ^ 2 + c₂ * y + c₃) := by fun_prop
  have hF₂ : ContDiff ℝ ∞ (fun x : ℝ ↦ -c₁ * x ^ 2 + c₂ * x - c₃) := by fun_prop
  rw [isKillingField_offDiagCKVField_constCurvMetric_iff hk hU
    (fun p ↦ hF₁.contDiffAt) (fun p ↦ hF₂.contDiffAt)]
  intro p
  have hd1 : deriv (fun y : ℝ ↦ c₁ * y ^ 2 + c₂ * y + c₃) p.1.2 = 2 * c₁ * p.1.2 + c₂ := by
    have h := (((hasDerivAt_pow 2 p.1.2).const_mul c₁).add
      ((hasDerivAt_id' p.1.2).const_mul c₂)).add_const c₃
    convert h.deriv using 1; ring
  have hd2 : deriv (fun x : ℝ ↦ -c₁ * x ^ 2 + c₂ * x - c₃) p.1.1 = -2 * c₁ * p.1.1 + c₂ := by
    have h := (((hasDerivAt_pow 2 p.1.1).const_mul (-c₁)).add
      ((hasDerivAt_id' p.1.1).const_mul c₂)).sub_const c₃
    convert h.deriv using 1; ring
  rw [hd1, hd2]; ring

/-- **Necessity of `eq.2d22`–`eq.2d22.1`**: on any nonempty open rectangle
`Ioo x₀ x₁ ×ˢ Ioo y₀ y₁ ⊆ U`, every Killing field of the `offDiagCKVField U F₁ F₂` form
has `F₁(y) = c₁ y² + c₂ y + c₃` and `F₂(x) = -c₁ x² + c₂ x - c₃`. -/
theorem constCurv_kv_necessity {k : ℝ} (hk : k ≠ 0) {U : Opens (ℝ × ℝ)}
    (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0) {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁)
    (hrect : Ioo x₀ x₁ ×ˢ Ioo y₀ y₁ ⊆ (U : Set (ℝ × ℝ))) {F₁ F₂ : ℝ → ℝ}
    (hF₁ : ∀ p : U, ContDiffAt ℝ ∞ F₁ p.1.2) (hF₂ : ∀ p : U, ContDiffAt ℝ ∞ F₂ p.1.1)
    (hkv : (constCurvMetric k hk U hU).IsKillingField
      (constCurvMetric k hk U hU).leviCivitaConnection (offDiagCKVField U F₁ F₂)) :
    ∃ c₁ c₂ c₃ : ℝ,
      (∀ y ∈ Ioo y₀ y₁, F₁ y = c₁ * y ^ 2 + c₂ * y + c₃) ∧
        (∀ x ∈ Ioo x₀ x₁, F₂ x = -c₁ * x ^ 2 + c₂ * x - c₃) := by
  have heq := (isKillingField_offDiagCKVField_constCurvMetric_iff hk hU hF₁ hF₂).1 hkv
  set xm := (x₀ + x₁) / 2
  set ym := (y₀ + y₁) / 2
  have hxm : xm ∈ Ioo x₀ x₁ := by dsimp only [xm]; constructor <;> linarith
  have hym : ym ∈ Ioo y₀ y₁ := by dsimp only [ym]; constructor <;> linarith
  have hF₁cd : ∀ y ∈ Ioo y₀ y₁, ContDiffAt ℝ ∞ F₁ y := fun y hyy ↦
    hF₁ ⟨(xm, y), hrect (mk_mem_prod hxm hyy)⟩
  have hF₂cd : ∀ x ∈ Ioo x₀ x₁, ContDiffAt ℝ ∞ F₂ x := fun x hxx ↦
    hF₂ ⟨(x, ym), hrect (mk_mem_prod hxx hym)⟩
  have hdF₁_diff : ∀ y ∈ Ioo y₀ y₁, DifferentiableAt ℝ (deriv F₁) y := fun y hyy ↦ by
    have hcd : ContDiffAt ℝ 1 (deriv F₁) y := by
      rw [show deriv F₁ = fun r ↦ fderiv ℝ F₁ r 1 from funext fun r ↦ by
        rw [fderiv_eq_smul_deriv]; simp]
      exact ((hF₁cd y hyy).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
    exact hcd.differentiableAt (by decide)
  have hdF₂_diff : ∀ x ∈ Ioo x₀ x₁, DifferentiableAt ℝ (deriv F₂) x := fun x hxx ↦ by
    have hcd : ContDiffAt ℝ 1 (deriv F₂) x := by
      rw [show deriv F₂ = fun r ↦ fderiv ℝ F₂ r 1 from funext fun r ↦ by
        rw [fderiv_eq_smul_deriv]; simp]
      exact ((hF₂cd x hxx).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
    exact hcd.differentiableAt (by decide)
  have hH : ∀ x ∈ Ioo x₀ x₁, ∀ y ∈ Ioo y₀ y₁,
      (x + y) * (deriv F₁ y + deriv F₂ x) - 2 * (F₁ y + F₂ x) = 0 := fun x hxx y hyy ↦ by
    have h0 := heq ⟨(x, y), hrect (mk_mem_prod hxx hyy)⟩
    dsimp only at h0; linarith
  have hHx : ∀ x ∈ Ioo x₀ x₁, ∀ y ∈ Ioo y₀ y₁,
      deriv F₁ y - deriv F₂ x + (x + y) * deriv (deriv F₂) x = 0 := fun x hxx y hyy ↦ by
    let φ : ℝ → ℝ := fun r ↦ (r + y) * (deriv F₁ y + deriv F₂ r) - 2 * (F₁ y + F₂ r)
    have hd : HasDerivAt φ
        (1 * (deriv F₁ y + deriv F₂ x) + (x + y) * deriv (deriv F₂) x - 2 * deriv F₂ x) x := by
      have hf2 := ((hF₂cd x hxx).differentiableAt (by simp)).hasDerivAt
      have hdf2 := (hdF₂_diff x hxx).hasDerivAt
      convert (((hasDerivAt_id' x).add_const y).mul (hdf2.const_add (deriv F₁ y))).sub
        ((hf2.const_add (F₁ y)).const_mul 2) using 1
    have hzero : φ =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxx) fun r hr ↦ hH r hr y hyy
    have hdz : deriv φ x = 0 := by rw [hzero.deriv_eq]; simp
    have hdval : deriv φ x = deriv F₁ y - deriv F₂ x + (x + y) * deriv (deriv F₂) x := by
      rw [hd.deriv]; ring
    linarith
  have hHxy : ∀ x ∈ Ioo x₀ x₁, ∀ y ∈ Ioo y₀ y₁,
      deriv (deriv F₁) y + deriv (deriv F₂) x = 0 := fun x hxx y hyy ↦ by
    let ψ : ℝ → ℝ := fun r ↦ deriv F₁ r - deriv F₂ x + (x + r) * deriv (deriv F₂) x
    have hd : HasDerivAt ψ (deriv (deriv F₁) y + 1 * deriv (deriv F₂) x) y := by
      have hdf1 := (hdF₁_diff y hyy).hasDerivAt
      convert (hdf1.sub_const (deriv F₂ x)).add
        (((hasDerivAt_id' y).const_add x).mul_const (deriv (deriv F₂) x)) using 1
    have hzero : ψ =ᶠ[𝓝 y] 0 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hyy) fun r hr ↦ hHx x hxx r hr
    have hdz : deriv ψ y = 0 := by rw [hzero.deriv_eq]; simp
    have hdval : deriv ψ y = deriv (deriv F₁) y + deriv (deriv F₂) x := by rw [hd.deriv]; ring
    linarith
  set c₁ : ℝ := -(deriv (deriv F₂) xm) / 2
  have hc₁ : 2 * c₁ = -deriv (deriv F₂) xm := by simp only [c₁]; ring
  have hd2F₁ : ∀ y ∈ Ioo y₀ y₁, deriv (deriv F₁) y = 2 * c₁ := fun y hyy ↦ by
    have h := hHxy xm hxm y hyy; linarith
  have hd2F₂ : ∀ x ∈ Ioo x₀ x₁, deriv (deriv F₂) x = -2 * c₁ := fun x hxx ↦ by
    have h := hHxy x hxx ym hym; have hm := hd2F₁ ym hym; linarith
  set c₂ : ℝ := deriv F₁ ym - 2 * c₁ * ym
  have hdF₁_eq : ∀ y ∈ Ioo y₀ y₁, deriv F₁ y = 2 * c₁ * y + c₂ := fun y hyy ↦ by
    have hconst : (fun r ↦ deriv F₁ r - 2 * c₁ * r) y =
        (fun r ↦ deriv F₁ r - 2 * c₁ * r) ym :=
      isPreconnected_Ioo.eq_of_hasDerivWithinAt_zero
        (f := fun r ↦ deriv F₁ r - 2 * c₁ * r) (fun r hr ↦ by
          refine (((hdF₁_diff r hr).hasDerivAt.sub
            ((hasDerivAt_id' r).const_mul (2 * c₁))).hasDerivWithinAt).congr_deriv ?_
          rw [hd2F₁ r hr]; ring) hyy hym
    dsimp only at hconst; linarith
  set c₃ : ℝ := F₁ ym - (c₁ * ym ^ 2 + c₂ * ym)
  have hF₁_eq : ∀ y ∈ Ioo y₀ y₁, F₁ y = c₁ * y ^ 2 + c₂ * y + c₃ := fun y hyy ↦ by
    have hconst : (fun r ↦ F₁ r - (c₁ * r ^ 2 + c₂ * r)) y =
        (fun r ↦ F₁ r - (c₁ * r ^ 2 + c₂ * r)) ym :=
      isPreconnected_Ioo.eq_of_hasDerivWithinAt_zero
        (f := fun r ↦ F₁ r - (c₁ * r ^ 2 + c₂ * r)) (fun r hr ↦ by
          have hf := ((hF₁cd r hr).differentiableAt (by simp)).hasDerivAt
          have hq := ((hasDerivAt_pow 2 r).const_mul c₁).add ((hasDerivAt_id' r).const_mul c₂)
          refine ((hf.sub hq).hasDerivWithinAt).congr_deriv ?_
          rw [hdF₁_eq r hr]; simp; ring) hyy hym
    dsimp only at hconst; linarith
  set d₂ : ℝ := deriv F₂ xm + 2 * c₁ * xm
  have hdF₂_eq : ∀ x ∈ Ioo x₀ x₁, deriv F₂ x = -2 * c₁ * x + d₂ := fun x hxx ↦ by
    have hconst : (fun r ↦ deriv F₂ r + 2 * c₁ * r) x =
        (fun r ↦ deriv F₂ r + 2 * c₁ * r) xm :=
      isPreconnected_Ioo.eq_of_hasDerivWithinAt_zero
        (f := fun r ↦ deriv F₂ r + 2 * c₁ * r) (fun r hr ↦ by
          refine (((hdF₂_diff r hr).hasDerivAt.add
            ((hasDerivAt_id' r).const_mul (2 * c₁))).hasDerivWithinAt).congr_deriv ?_
          rw [hd2F₂ r hr]; ring) hxx hxm
    dsimp only at hconst; linarith
  set d₃ : ℝ := F₂ xm - (-c₁ * xm ^ 2 + d₂ * xm)
  have hF₂_eq : ∀ x ∈ Ioo x₀ x₁, F₂ x = -c₁ * x ^ 2 + d₂ * x + d₃ := fun x hxx ↦ by
    have hconst : (fun r ↦ F₂ r - (-c₁ * r ^ 2 + d₂ * r)) x =
        (fun r ↦ F₂ r - (-c₁ * r ^ 2 + d₂ * r)) xm :=
      isPreconnected_Ioo.eq_of_hasDerivWithinAt_zero
        (f := fun r ↦ F₂ r - (-c₁ * r ^ 2 + d₂ * r)) (fun r hr ↦ by
          have hf := ((hF₂cd r hr).differentiableAt (by simp)).hasDerivAt
          have hq := ((hasDerivAt_pow 2 r).const_mul (-c₁)).add ((hasDerivAt_id' r).const_mul d₂)
          refine ((hf.sub hq).hasDerivWithinAt).congr_deriv ?_
          rw [hdF₂_eq r hr]; simp; ring) hxx hxm
    dsimp only at hconst; linarith
  have hlin : ∀ y ∈ Ioo y₀ y₁, (d₂ - c₂) * (y - xm) - 2 * (c₃ + d₃) = 0 := fun y hyy ↦ by
    have h := hH xm hxm y hyy
    rw [hdF₁_eq y hyy, hdF₂_eq xm hxm, hF₁_eq y hyy, hF₂_eq xm hxm] at h
    linarith
  have h1 := hlin ((2 * y₀ + y₁) / 3) ⟨by linarith, by linarith⟩
  have h2 := hlin ((y₀ + 2 * y₁) / 3) ⟨by linarith, by linarith⟩
  have hd2_eq : d₂ = c₂ := by
    have hdiff : (d₂ - c₂) * ((y₁ - y₀) / 3) = 0 := by linarith
    have hne : (y₁ - y₀) / 3 ≠ 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)
  have hd3_eq : d₃ = -c₃ := by rw [hd2_eq] at h1; linarith
  refine ⟨c₁, c₂, c₃, hF₁_eq, fun x hxx ↦ ?_⟩
  rw [hF₂_eq x hxx, hd2_eq, hd3_eq]; ring

/-- First Killing field `L_{(1)} = -x² ∂_x + y² ∂_y` of `constCurvMetric` (`eq.2d23`). -/
def constCurvKV₁ (U : Opens (ℝ × ℝ)) (p : U) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  offDiagCKVField U (fun y ↦ y ^ 2) (fun x ↦ -x ^ 2) p

theorem constCurvKV₁_def (U : Opens (ℝ × ℝ)) (p : U) :
    constCurvKV₁ U p = offDiagCKVField U (fun y ↦ y ^ 2) (fun x ↦ -x ^ 2) p := by rfl

@[simp, grind =] theorem offDiagCoord_constCurvKV₁ (U : Opens (ℝ × ℝ)) (p : U) :
    offDiagCoord p (constCurvKV₁ U p) = (-p.1.1 ^ 2, p.1.2 ^ 2) :=
  offDiagCoord_offDiagCKVField U (fun y ↦ y ^ 2) (fun x ↦ -x ^ 2) p

/-- Second Killing field `L_{(2)} = x ∂_x + y ∂_y` of `constCurvMetric` (`eq.2d23`). -/
def constCurvKV₂ (U : Opens (ℝ × ℝ)) (p : U) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  offDiagCKVField U (fun y ↦ y) (fun x ↦ x) p

theorem constCurvKV₂_def (U : Opens (ℝ × ℝ)) (p : U) :
    constCurvKV₂ U p = offDiagCKVField U (fun y ↦ y) (fun x ↦ x) p := by rfl

@[simp, grind =] theorem offDiagCoord_constCurvKV₂ (U : Opens (ℝ × ℝ)) (p : U) :
    offDiagCoord p (constCurvKV₂ U p) = (p.1.1, p.1.2) :=
  offDiagCoord_offDiagCKVField U (fun y ↦ y) (fun x ↦ x) p

/-- Third Killing field `L_{(3)} = -∂_x + ∂_y` of `constCurvMetric` (`eq.2d23`). -/
def constCurvKV₃ (U : Opens (ℝ × ℝ)) (p : U) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  offDiagCKVField U (fun _ ↦ 1) (fun _ ↦ -1) p

theorem constCurvKV₃_def (U : Opens (ℝ × ℝ)) (p : U) :
    constCurvKV₃ U p = offDiagCKVField U (fun _ ↦ 1) (fun _ ↦ -1) p := by rfl

@[simp, grind =] theorem offDiagCoord_constCurvKV₃ (U : Opens (ℝ × ℝ)) (p : U) :
    offDiagCoord p (constCurvKV₃ U p) = (-1, 1) :=
  offDiagCoord_offDiagCKVField U (fun _ ↦ 1) (fun _ ↦ -1) p

theorem isKillingField_constCurvKV₁ {k : ℝ} (hk : k ≠ 0) {U : Opens (ℝ × ℝ)}
    (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0) :
    (constCurvMetric k hk U hU).IsKillingField
      (constCurvMetric k hk U hU).leviCivitaConnection (constCurvKV₁ U) := by
  rw [show constCurvKV₁ U = offDiagCKVField U (fun y ↦ y ^ 2) (fun x ↦ -x ^ 2) from
    funext (constCurvKV₁_def U)]
  convert constCurv_kv_sufficiency hk hU 1 0 0 using 2 <;> funext z <;> ring

theorem isKillingField_constCurvKV₂ {k : ℝ} (hk : k ≠ 0) {U : Opens (ℝ × ℝ)}
    (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0) :
    (constCurvMetric k hk U hU).IsKillingField
      (constCurvMetric k hk U hU).leviCivitaConnection (constCurvKV₂ U) := by
  rw [show constCurvKV₂ U = offDiagCKVField U (fun y ↦ y) (fun x ↦ x) from
    funext (constCurvKV₂_def U)]
  convert constCurv_kv_sufficiency hk hU 0 1 0 using 2 <;> funext z <;> ring

theorem isKillingField_constCurvKV₃ {k : ℝ} (hk : k ≠ 0) {U : Opens (ℝ × ℝ)}
    (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0) :
    (constCurvMetric k hk U hU).IsKillingField
      (constCurvMetric k hk U hU).leviCivitaConnection (constCurvKV₃ U) := by
  rw [show constCurvKV₃ U = offDiagCKVField U (fun _ ↦ 1) (fun _ ↦ -1) from
    funext (constCurvKV₃_def U)]
  convert constCurv_kv_sufficiency hk hU 0 0 1 using 2 <;> funext z <;> ring

/-- Linear first integral `I₁ = (k/(x+y)²) (y² x' - x² y')` (`eq.2d24`). -/
def constCurvLFI₁ (k : ℝ) (U : Opens (ℝ × ℝ)) (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) : ℝ :=
  (k / (p.1.1 + p.1.2) ^ 2) * (p.1.2 ^ 2 * (offDiagCoord p v).1 - p.1.1 ^ 2 * (offDiagCoord p v).2)

theorem constCurvLFI₁_def (k : ℝ) (U : Opens (ℝ × ℝ)) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    constCurvLFI₁ k U p v =
      (k / (p.1.1 + p.1.2) ^ 2) *
        (p.1.2 ^ 2 * (offDiagCoord p v).1 - p.1.1 ^ 2 * (offDiagCoord p v).2) := by rfl

@[simp, grind =] theorem constCurvLFI₁_apply (k : ℝ) (U : Opens (ℝ × ℝ)) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    constCurvLFI₁ k U p v =
      (k / (p.1.1 + p.1.2) ^ 2) *
        (p.1.2 ^ 2 * (offDiagCoord p v).1 - p.1.1 ^ 2 * (offDiagCoord p v).2) := by rfl

/-- Linear first integral `I₂ = (k/(x+y)²) (y x' + x y')` (`eq.2d24`). -/
def constCurvLFI₂ (k : ℝ) (U : Opens (ℝ × ℝ)) (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) : ℝ :=
  (k / (p.1.1 + p.1.2) ^ 2) * (p.1.2 * (offDiagCoord p v).1 + p.1.1 * (offDiagCoord p v).2)

theorem constCurvLFI₂_def (k : ℝ) (U : Opens (ℝ × ℝ)) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    constCurvLFI₂ k U p v =
      (k / (p.1.1 + p.1.2) ^ 2) *
        (p.1.2 * (offDiagCoord p v).1 + p.1.1 * (offDiagCoord p v).2) := by rfl

@[simp, grind =] theorem constCurvLFI₂_apply (k : ℝ) (U : Opens (ℝ × ℝ)) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    constCurvLFI₂ k U p v =
      (k / (p.1.1 + p.1.2) ^ 2) *
        (p.1.2 * (offDiagCoord p v).1 + p.1.1 * (offDiagCoord p v).2) := by rfl

/-- Linear first integral `I₃ = (k/(x+y)²) (x' - y')` (`eq.2d24`). -/
def constCurvLFI₃ (k : ℝ) (U : Opens (ℝ × ℝ)) (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) : ℝ :=
  (k / (p.1.1 + p.1.2) ^ 2) * ((offDiagCoord p v).1 - (offDiagCoord p v).2)

theorem constCurvLFI₃_def (k : ℝ) (U : Opens (ℝ × ℝ)) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    constCurvLFI₃ k U p v =
      (k / (p.1.1 + p.1.2) ^ 2) * ((offDiagCoord p v).1 - (offDiagCoord p v).2) := by rfl

@[simp, grind =] theorem constCurvLFI₃_apply (k : ℝ) (U : Opens (ℝ × ℝ)) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    constCurvLFI₃ k U p v =
      (k / (p.1.1 + p.1.2) ^ 2) * ((offDiagCoord p v).1 - (offDiagCoord p v).2) := by rfl

private theorem isKillingField_conserved_along_pseudoGeodesic {U : Opens (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ)} {hf_ne : ∀ p : U, f p.1 ≠ 0}
    {F₁ F₂ : ℝ → ℝ} (hF₁ : ∀ p : U, ContDiffAt ℝ ∞ F₁ p.1.2)
    (hF₂ : ∀ p : U, ContDiffAt ℝ ∞ F₂ p.1.1)
    (hkv : (offDiagConformalMetric U f hf hf_ne).IsKillingField
      (offDiagConformalMetric U f hf hf_ne).leviCivitaConnection (offDiagCKVField U F₁ F₂))
    {γ : ℝ → U} {s : Set ℝ} (hconn : IsPreconnected s)
    (hγ : (offDiagConformalMetric U f hf hf_ne).IsPseudoGeodesicCurveOn γ s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    offDiagConformalMetric U f hf hf_ne (γ t₁) (offDiagCKVField U F₁ F₂ (γ t₁))
        (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t₁) =
      offDiagConformalMetric U f hf hf_ne (γ t₂) (offDiagCKVField U F₁ F₂ (γ t₂))
        (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t₂) := by
  let g := offDiagConformalMetric U f hf hf_ne
  let X := offDiagCKVField U F₁ F₂
  have hXsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (X q)) := by
    have hXeq : (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (X q)) =
        fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q
          (offDiagVecField U (fun r ↦ (F₂ r.1.1, F₁ r.1.2)) q) :=
      funext fun q ↦ by simp [X, offDiagCKVField_def]
    rw [hXeq, contMDiff_offDiagVecField_iff]
    exact fun p ↦
      (((hF₂ p).contMDiffAt.comp p.1 (contDiff_fst.contMDiff p.1)).comp p
        (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := U) p)).prodMk_space
      (((hF₁ p).contMDiffAt.comp p.1 (contDiff_snd.contMDiff p.1)).comp p
        (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := U) p))
  have hckv : g.IsConformalKillingFieldWith 0 X :=
    (g.isConformalKillingFieldWith_zero_iff X).2 ⟨hXsm, hkv⟩
  have hsym := ((g.isConformalKillingFieldWith_iff_symmCovDerivOneForm 0 X).1 hckv).2
  have hK₁ : IsSmoothTimeDepOneForm (I := 𝓘(ℝ, ℝ × ℝ)) (fun _ p ↦ g p (X p)) :=
    IsSmoothTimeDepOneForm.const (g.contMDiff.clm_bundle_apply hckv.contMDiff)
  have hg0 : lorentzGrad g (0 : U → ℝ) = 0 := lorentzGrad_const g 0
  let E₀ : ℝ :=
    (1 / 2 : ℝ) * g (γ t₁) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t₁)
      (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t₁)
  have hsol : IsDirectQFISolution g (0 : U → ℝ) E₀
      (fun _ _ ↦ 0) (fun _ p ↦ g p (X p)) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
    { smooth₂ := IsSmoothTimeDepBilin.zero
      smooth₁ := hK₁
      smooth₀ := IsSmoothTimeDepScalar.zero
      smoothψ := IsSmoothTimeDepScalar.zero
      smoothX := IsSmoothTimeDepOneForm.zero
      symm₂ := fun _ _ _ _ ↦ rfl
      eq_ckt := fun _ ↦ g.isConformalKillingTensor2With_zero
      eq_symm_deriv := fun t p u v ↦ by
        have htd := (IsSmoothTimeDepBilin.zero (I := 𝓘(ℝ, ℝ × ℝ)) (M := U)).timeDeriv_apply
          t p u v
        rw [show (fun τ : ℝ ↦ (0 : TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ]
          TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ) u v) = fun _ ↦ 0 from rfl,
          deriv_const'] at htd
        rw [htd, hsym p, Pi.zero_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
          zero_mul, sub_zero]
      eq_grad_scalar := fun t p u ↦ by
        have htd := hK₁.timeDeriv_apply t p u
        rw [deriv_const'] at htd
        rw [htd, hg0]
        simp only [mvfderiv_const, Pi.zero_apply, _root_.zero_apply, map_zero, mul_zero,
          sub_zero, add_zero]
      eq_time_scalar := fun t p ↦ by
        rw [deriv_const', hg0]
        simp only [Pi.zero_apply, map_zero, mul_zero, add_zero] }
  have hcon : IsConstrainedTrajectoryOn g (0 : U → ℝ) E₀ γ s :=
    ⟨isConservativeTrajectoryOn_zero_iff_isPseudoGeodesicCurveOn.2 hγ, fun t ht ↦ by
      rw [totalEnergyAt_apply, Pi.zero_apply, add_zero,
        hγ.apply_curveVelocityWithin_eq_of_isPreconnected hconn ht ht₁]⟩
  simpa only [evalQuadraticForm_apply, _root_.zero_apply, zero_add, add_zero] using
    (isConstrainedQFI_iff g 0 E₀ _).1 hsol.isConstrainedQFI hconn hcon ht₁ ht₂

/-- **Superintegrability of `eq.2d11.1`–`eq.2d11.3`**: all three LFIs `I₁, I₂, I₃` (`eq.2d24`)
are conserved along every connected pseudo-geodesic of `constCurvMetric`. -/
theorem constCurvLFIs_conserved {k : ℝ} (hk : k ≠ 0) {U : Opens (ℝ × ℝ)}
    (hU : ∀ p : U, p.1.1 + p.1.2 ≠ 0) {γ : ℝ → U} {s : Set ℝ} (hconn : IsPreconnected s)
    (hγ : (constCurvMetric k hk U hU).IsPseudoGeodesicCurveOn γ s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s)
    (ht₂ : t₂ ∈ s) :
    constCurvLFI₁ k U (γ t₁) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t₁) =
        constCurvLFI₁ k U (γ t₂) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t₂) ∧
      constCurvLFI₂ k U (γ t₁) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t₁) =
        constCurvLFI₂ k U (γ t₂) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t₂) ∧
      constCurvLFI₃ k U (γ t₁) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t₁) =
        constCurvLFI₃ k U (γ t₂) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t₂) := by
  have h1 := isKillingField_conserved_along_pseudoGeodesic
    (fun p ↦ (by fun_prop : ContDiff ℝ ∞ (fun y : ℝ ↦ y ^ 2)).contDiffAt)
    (fun p ↦ (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ ↦ -x ^ 2)).contDiffAt)
    (isKillingField_constCurvKV₁ hk hU) hconn hγ ht₁ ht₂
  have h2 := isKillingField_conserved_along_pseudoGeodesic
    (fun p ↦ (by fun_prop : ContDiff ℝ ∞ (fun y : ℝ ↦ y)).contDiffAt)
    (fun p ↦ (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ ↦ x)).contDiffAt)
    (isKillingField_constCurvKV₂ hk hU) hconn hγ ht₁ ht₂
  have h3 := isKillingField_conserved_along_pseudoGeodesic
    (fun p ↦ contDiffAt_const) (fun p ↦ contDiffAt_const)
    (isKillingField_constCurvKV₃ hk hU) hconn hγ ht₁ ht₂
  have hid1 (t : ℝ) : constCurvMetric k hk U hU (γ t) (constCurvKV₁ U (γ t))
      (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) =
      constCurvLFI₁ k U (γ t) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) := by
    rw [constCurvMetric_apply, offDiagCoord_constCurvKV₁, constCurvLFI₁_apply]; ring
  have hid2 (t : ℝ) : constCurvMetric k hk U hU (γ t) (constCurvKV₂ U (γ t))
      (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) =
      constCurvLFI₂ k U (γ t) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) := by
    rw [constCurvMetric_apply, offDiagCoord_constCurvKV₂, constCurvLFI₂_apply]; ring
  have hid3 (t : ℝ) : constCurvMetric k hk U hU (γ t) (constCurvKV₃ U (γ t))
      (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) =
      constCurvLFI₃ k U (γ t) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) := by
    rw [constCurvMetric_apply, offDiagCoord_constCurvKV₃, constCurvLFI₃_apply]; ring
  exact ⟨by rwa [← hid1 t₁, ← hid1 t₂], by rwa [← hid2 t₁, ← hid2 t₂],
    by rwa [← hid3 t₁, ← hid3 t₂]⟩

/-- **Algebraic reduction of constrained geodesics (`eq.2d25.1`–`eq.2d29`)**:
from the energy constraint and three LFIs `(a₀, a₁, a₂, a₃)` with `x + y ≠ 0` and `a₀ ≠ 0`. -/
theorem constCurv_firstIntegrals_algebra {x y dx dy a₀ a₁ a₂ a₃ : ℝ} (hxy : x + y ≠ 0)
    (ha₀ : a₀ ≠ 0) (he0 : a₀ * (x + y) ^ 2 = dx * dy)
    (he1 : a₁ * (x + y) ^ 2 = y ^ 2 * dx - x ^ 2 * dy)
    (he2 : a₂ * (x + y) ^ 2 = y * dx + x * dy) (he3 : a₃ * (x + y) ^ 2 = dx - dy) :
    dx = (a₂ + a₃ * x) * (x + y) ∧ dy = (a₂ - a₃ * y) * (x + y) ∧
      a₀ = (a₂ - a₃ * y) * (a₂ + a₃ * x) ∧
      (a₃ * x + a₂) * y ^ 2 + (a₃ * x ^ 2 - a₁) * y - x * (a₂ * x + a₁) = 0 ∧
      a₃ * x + a₂ ≠ 0 ∧ y = (a₂ * x + a₁) / (a₃ * x + a₂) ∧
      a₀ = a₂ ^ 2 - a₁ * a₃ ∧ dx = a₃ * x ^ 2 + 2 * a₂ * x + a₁ := by
  have hdx_eq : dx = (a₂ + a₃ * x) * (x + y) := by
    have hmul : (x + y) * dx = (x + y) * ((a₂ + a₃ * x) * (x + y)) := by
      linear_combination -he2 - x * he3
    exact mul_left_cancel₀ hxy hmul
  have hdy_eq : dy = (a₂ - a₃ * y) * (x + y) := by
    have hmul : (x + y) * dy = (x + y) * ((a₂ - a₃ * y) * (x + y)) := by
      linear_combination -he2 + y * he3
    exact mul_left_cancel₀ hxy hmul
  have ha0_eq : a₀ = (a₂ - a₃ * y) * (a₂ + a₃ * x) := by
    have hmul : (x + y) ^ 2 * a₀ = (x + y) ^ 2 * ((a₂ - a₃ * y) * (a₂ + a₃ * x)) := by
      rw [mul_comm _ a₀, he0, hdx_eq, hdy_eq]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hxy) hmul
  have hquad : (a₃ * x + a₂) * y ^ 2 + (a₃ * x ^ 2 - a₁) * y - x * (a₂ * x + a₁) = 0 := by
    have h := he1
    rw [hdx_eq, hdy_eq] at h
    have hmul : (x + y) *
        ((a₃ * x + a₂) * y ^ 2 + (a₃ * x ^ 2 - a₁) * y - x * (a₂ * x + a₁)) = 0 := by
      linear_combination -h
    exact (mul_eq_zero.mp hmul).resolve_left hxy
  have hden : a₃ * x + a₂ ≠ 0 := fun hzero ↦ by
    have hz : a₂ + a₃ * x = 0 := by linarith
    rw [hz, mul_zero] at ha0_eq; exact ha₀ ha0_eq
  have hy_eq : y = (a₂ * x + a₁) / (a₃ * x + a₂) := by
    have hfac : (x + y) * ((a₃ * x + a₂) * y - (a₂ * x + a₁)) = 0 := by
      linear_combination hquad
    have hlin := (mul_eq_zero.mp hfac).resolve_left hxy
    exact eq_div_of_mul_eq hden (by linarith)
  have ha0_rel : a₀ = a₂ ^ 2 - a₁ * a₃ := by
    rw [ha0_eq, hy_eq]; field_simp [hden]; ring
  have hode : dx = a₃ * x ^ 2 + 2 * a₂ * x + a₁ := by
    rw [hdx_eq, hy_eq]; field_simp [hden]; ring
  exact ⟨hdx_eq, hdy_eq, ha0_eq, hquad, hden, hy_eq, ha0_rel, hode⟩

/-- Parametric Case a (`a₃ = 0`, `eq.2d30`) geodesic curve:
`x(t) = c₁ exp(2 a₂ t) - a₁ / (2 a₂)`, `y(t) = c₁ exp(2 a₂ t) + a₁ / (2 a₂)`. -/
def constCurvSolCaseA (a₁ a₂ c₁ t : ℝ) : ℝ × ℝ :=
  (c₁ * Real.exp (2 * a₂ * t) - a₁ / (2 * a₂), c₁ * Real.exp (2 * a₂ * t) + a₁ / (2 * a₂))

theorem constCurvSolCaseA_def (a₁ a₂ c₁ t : ℝ) :
    constCurvSolCaseA a₁ a₂ c₁ t =
      (c₁ * Real.exp (2 * a₂ * t) - a₁ / (2 * a₂),
        c₁ * Real.exp (2 * a₂ * t) + a₁ / (2 * a₂)) := by rfl

@[simp, grind =] theorem constCurvSolCaseA_apply (a₁ a₂ c₁ t : ℝ) :
    constCurvSolCaseA a₁ a₂ c₁ t =
      (c₁ * Real.exp (2 * a₂ * t) - a₁ / (2 * a₂),
        c₁ * Real.exp (2 * a₂ * t) + a₁ / (2 * a₂)) := by rfl

theorem constCurvSolCaseA_mem_domain {a₁ a₂ c₁ : ℝ} (ha₂ : a₂ ≠ 0) (hc₁ : c₁ ≠ 0) (t : ℝ) :
    constCurvSolCaseA a₁ a₂ c₁ t ∈ constCurvDomain := by
  rw [mem_constCurvDomain_iff, constCurvSolCaseA_apply]
  have hsum : (c₁ * Real.exp (2 * a₂ * t) - a₁ / (2 * a₂)) +
      (c₁ * Real.exp (2 * a₂ * t) + a₁ / (2 * a₂)) = 2 * c₁ * Real.exp (2 * a₂ * t) := by
    field_simp [ha₂]; ring
  rw [hsum]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hc₁) (Real.exp_ne_zero _)

private theorem offDiagCoord_curveVelocityWithin_opens {U : Opens (ℝ × ℝ)} {γ : ℝ → U}
    {s : Set ℝ} {t : ℝ} (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ s t)
    (hs : UniqueDiffWithinAt ℝ s t) :
    offDiagCoord (γ t) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) =
      derivWithin (fun r ↦ (γ r).1) s t := by
  have hsub : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : U → ℝ × ℝ) (γ t) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := U) (n := ∞)).mdifferentiable (by simp) (γ t)
  have hcomp := curveVelocityWithin_map (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
    (f := (Subtype.val : U → ℝ × ℝ)) hsub hs hγ
  rw [mfderiv_subtype_val] at hcomp
  rw [offDiagCoord_def]
  change (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (γ t)).toContinuousLinearMap
    (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) = _
  rw [← hcomp, curveVelocityWithin_eq_derivWithin]
  rfl

/-- Parametric Case a (`eq.2d30`) yields an all-time constrained geodesic of `constCurvMetric`
on `constCurvDomain` with `E₀ = k a₂²` (`a₀ = a₂² ≠ 0`) and LFIs `(k a₁, k a₂, 0)`. -/
theorem constCurvSolCaseA_isConstrainedGeodesic {k a₁ a₂ c₁ : ℝ} (hk : k ≠ 0) (ha₂ : a₂ ≠ 0)
    (hc₁ : c₁ ≠ 0) :
    let γ : ℝ → constCurvDomain := fun t ↦
      ⟨constCurvSolCaseA a₁ a₂ c₁ t, constCurvSolCaseA_mem_domain ha₂ hc₁ t⟩
    let g := constCurvMetric k hk constCurvDomain fun p ↦ (mem_constCurvDomain_iff p.1).1 p.2
    g.IsPseudoGeodesicCurve γ ∧
      (∀ t : ℝ, (1 / 2 : ℝ) * g (γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t)
        (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t) = k * a₂ ^ 2) ∧
      (∀ t : ℝ, constCurvLFI₁ k constCurvDomain (γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t) = k * a₁ ∧
        constCurvLFI₂ k constCurvDomain (γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t) = k * a₂ ∧
        constCurvLFI₃ k constCurvDomain (γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t) = 0) := by
  intro γ g
  have hsum (t : ℝ) : (γ t).1.1 + (γ t).1.2 = 2 * c₁ * Real.exp (2 * a₂ * t) := by
    change (c₁ * Real.exp (2 * a₂ * t) - a₁ / (2 * a₂)) +
      (c₁ * Real.exp (2 * a₂ * t) + a₁ / (2 * a₂)) = _; ring
  have hexp (t : ℝ) : HasDerivAt (fun r ↦ c₁ * Real.exp (2 * a₂ * r))
      (2 * a₂ * c₁ * Real.exp (2 * a₂ * t)) t := by
    convert ((hasDerivAt_id' t |>.const_mul (2 * a₂)).exp).const_mul c₁ using 1; ring
  have hdx_at (t : ℝ) : HasDerivAt (fun r ↦ (γ r).1.1) (2 * a₂ * c₁ * Real.exp (2 * a₂ * t)) t :=
    (hexp t).sub_const _
  have hdy_at (t : ℝ) : HasDerivAt (fun r ↦ (γ r).1.2) (2 * a₂ * c₁ * Real.exp (2 * a₂ * t)) t :=
    (hexp t).add_const _
  have hdx_eq : (deriv fun r ↦ (γ r).1.1) = fun t ↦ 2 * a₂ * c₁ * Real.exp (2 * a₂ * t) :=
    funext fun t ↦ (hdx_at t).deriv
  have hdy_eq : (deriv fun r ↦ (γ r).1.2) = fun t ↦ 2 * a₂ * c₁ * Real.exp (2 * a₂ * t) :=
    funext fun t ↦ (hdy_at t).deriv
  have hd2x (t : ℝ) : deriv (deriv fun r ↦ (γ r).1.1) t =
      4 * a₂ ^ 2 * c₁ * Real.exp (2 * a₂ * t) := by
    rw [hdx_eq]
    have h : HasDerivAt (fun r ↦ 2 * a₂ * c₁ * Real.exp (2 * a₂ * r))
        (4 * a₂ ^ 2 * c₁ * Real.exp (2 * a₂ * t)) t := by
      convert ((hasDerivAt_id' t |>.const_mul (2 * a₂)).exp).const_mul (2 * a₂ * c₁) using 1
      ring
    exact h.deriv
  have hd2y (t : ℝ) : deriv (deriv fun r ↦ (γ r).1.2) t =
      4 * a₂ ^ 2 * c₁ * Real.exp (2 * a₂ * t) := by
    rw [hdy_eq]; rw [hdx_eq] at hd2x; exact hd2x t
  have hc2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 2 γ :=
    ((ContMDiff.subtypeVal_comp_iff constCurvDomain γ).1 <|
      ContDiff.contMDiff <| by
        have hx : ContDiff ℝ ∞ (fun r ↦ c₁ * Real.exp (2 * a₂ * r) - a₁ / (2 * a₂)) := by fun_prop
        have hy : ContDiff ℝ ∞ (fun r ↦ c₁ * Real.exp (2 * a₂ * r) + a₁ / (2 * a₂)) := by fun_prop
        exact hx.prodMk hy).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hsys := (isConstrainedGeodesic_constCurvMetric_iff hk
    (fun p ↦ (mem_constCurvDomain_iff p.1).1 p.2) isOpen_univ (k * a₂ ^ 2)).2
    ⟨hc2.contMDiffOn, fun t _ ↦ by
      refine ⟨?_, ?_, ?_⟩
      · rw [hd2x t, hdx_eq, hsum t]; dsimp only
        field_simp [hc₁, Real.exp_ne_zero (2 * a₂ * t)]; ring
      · rw [hd2y t, hdy_eq, hsum t]; dsimp only
        field_simp [hc₁, Real.exp_ne_zero (2 * a₂ * t)]; ring
      · rw [hdx_eq, hdy_eq, hsum t]; dsimp only
        field_simp [hc₁, Real.exp_ne_zero (2 * a₂ * t)]⟩
  refine ⟨hsys.1, fun t ↦ by rw [← curveVelocityWithin_univ]; exact hsys.2 t (mem_univ t),
    fun t ↦ ?_⟩
  have hvel : offDiagCoord (γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t) =
      (2 * a₂ * c₁ * Real.exp (2 * a₂ * t), 2 * a₂ * c₁ * Real.exp (2 * a₂ * t)) := by
    rw [← curveVelocityWithin_univ,
      offDiagCoord_curveVelocityWithin_opens
        ((hc2.mdifferentiable (by simp) t).mdifferentiableWithinAt)
        (uniqueDiffOn_univ t (mem_univ t)),
      derivWithin_univ]
    exact ((hdx_at t).prodMk (hdy_at t)).deriv
  simp only [constCurvLFI₁_apply, constCurvLFI₂_apply, constCurvLFI₃_apply, hvel, hsum t]
  change (k / (2 * c₁ * Real.exp (2 * a₂ * t)) ^ 2) *
      ((c₁ * Real.exp (2 * a₂ * t) + a₁ / (2 * a₂)) ^ 2 * (2 * a₂ * c₁ * Real.exp (2 * a₂ * t)) -
        (c₁ * Real.exp (2 * a₂ * t) - a₁ / (2 * a₂)) ^ 2 * (2 * a₂ * c₁ * Real.exp (2 * a₂ * t))) =
      k * a₁ ∧
    (k / (2 * c₁ * Real.exp (2 * a₂ * t)) ^ 2) *
      ((c₁ * Real.exp (2 * a₂ * t) + a₁ / (2 * a₂)) * (2 * a₂ * c₁ * Real.exp (2 * a₂ * t)) +
        (c₁ * Real.exp (2 * a₂ * t) - a₁ / (2 * a₂)) * (2 * a₂ * c₁ * Real.exp (2 * a₂ * t))) =
      k * a₂ ∧
    (k / (2 * c₁ * Real.exp (2 * a₂ * t)) ^ 2) *
      (2 * a₂ * c₁ * Real.exp (2 * a₂ * t) - 2 * a₂ * c₁ * Real.exp (2 * a₂ * t)) = 0
  refine ⟨by field_simp [hc₁, ha₂, Real.exp_ne_zero (2 * a₂ * t)]; ring,
    by field_simp [hc₁, Real.exp_ne_zero (2 * a₂ * t)]; ring, by ring⟩

/-- Parametric Case b (`a₃ ≠ 0`, `a₀ < 0`, `eq.2d31`) geodesic curve:
`x(t) = (√(-a₀)/a₃) tan(√(-a₀) t + c₀) - a₂ / a₃`,
`y(t) = (√(-a₀)/a₃) / tan(√(-a₀) t + c₀) + a₂ / a₃`. -/
def constCurvSolCaseB (a₀ a₂ a₃ c₀ t : ℝ) : ℝ × ℝ :=
  ((Real.sqrt (-a₀) / a₃) * Real.tan (Real.sqrt (-a₀) * t + c₀) - a₂ / a₃,
    (Real.sqrt (-a₀) / a₃) / Real.tan (Real.sqrt (-a₀) * t + c₀) + a₂ / a₃)

theorem constCurvSolCaseB_def (a₀ a₂ a₃ c₀ t : ℝ) :
    constCurvSolCaseB a₀ a₂ a₃ c₀ t =
      ((Real.sqrt (-a₀) / a₃) * Real.tan (Real.sqrt (-a₀) * t + c₀) - a₂ / a₃,
        (Real.sqrt (-a₀) / a₃) / Real.tan (Real.sqrt (-a₀) * t + c₀) + a₂ / a₃) := by rfl

@[simp, grind =] theorem constCurvSolCaseB_apply (a₀ a₂ a₃ c₀ t : ℝ) :
    constCurvSolCaseB a₀ a₂ a₃ c₀ t =
      ((Real.sqrt (-a₀) / a₃) * Real.tan (Real.sqrt (-a₀) * t + c₀) - a₂ / a₃,
        (Real.sqrt (-a₀) / a₃) / Real.tan (Real.sqrt (-a₀) * t + c₀) + a₂ / a₃) := by rfl

theorem constCurvSolCaseB_mem_domain {a₀ a₂ a₃ c₀ t : ℝ} (ha₀ : a₀ < 0) (ha₃ : a₃ ≠ 0)
    (hsin : Real.sin (Real.sqrt (-a₀) * t + c₀) ≠ 0)
    (hcos : Real.cos (Real.sqrt (-a₀) * t + c₀) ≠ 0) :
    constCurvSolCaseB a₀ a₂ a₃ c₀ t ∈ constCurvDomain := by
  rw [mem_constCurvDomain_iff, constCurvSolCaseB_apply, Real.tan_eq_sin_div_cos]
  have hsq : Real.sqrt (-a₀) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr ha₀)).ne'
  have hsum : (Real.sqrt (-a₀) / a₃) * (Real.sin (Real.sqrt (-a₀) * t + c₀) /
        Real.cos (Real.sqrt (-a₀) * t + c₀)) - a₂ / a₃ +
      ((Real.sqrt (-a₀) / a₃) / (Real.sin (Real.sqrt (-a₀) * t + c₀) /
        Real.cos (Real.sqrt (-a₀) * t + c₀)) + a₂ / a₃) =
      Real.sqrt (-a₀) / (a₃ * Real.sin (Real.sqrt (-a₀) * t + c₀) *
        Real.cos (Real.sqrt (-a₀) * t + c₀)) := by
    have h1 : Real.sin (Real.sqrt (-a₀) * t + c₀) ^ 2 + Real.cos (Real.sqrt (-a₀) * t + c₀) ^ 2 =
        1 := Real.sin_sq_add_cos_sq _
    field_simp [ha₃, hsin, hcos]; linear_combination Real.sqrt (-a₀) * h1
  rw [hsum]
  exact div_ne_zero hsq (mul_ne_zero (mul_ne_zero ha₃ hsin) hcos)

/-- Parametric Case b (`eq.2d31`) yields a constrained geodesic of `constCurvMetric` on any open
set `s` avoiding zeros of `sin(√(-a₀) t + c₀)` and `cos(√(-a₀) t + c₀)`, with energy
`E₀ = k a₀` and LFIs `(k a₁, k a₂, k a₃)` where `a₁ = a₂² / a₃ - a₀ / a₃`. -/
theorem constCurvSolCaseB_isConstrainedGeodesic {k a₀ a₂ a₃ c₀ : ℝ} (hk : k ≠ 0) (ha₀ : a₀ < 0)
    (ha₃ : a₃ ≠ 0) {s : Set ℝ} (hs : IsOpen s)
    (hsin : ∀ t ∈ s, Real.sin (Real.sqrt (-a₀) * t + c₀) ≠ 0)
    (hcos : ∀ t ∈ s, Real.cos (Real.sqrt (-a₀) * t + c₀) ≠ 0) :
    let γ : ℝ → constCurvDomain := fun t ↦
      if ht : Real.sin (Real.sqrt (-a₀) * t + c₀) ≠ 0 ∧ Real.cos (Real.sqrt (-a₀) * t + c₀) ≠ 0
      then ⟨constCurvSolCaseB a₀ a₂ a₃ c₀ t, constCurvSolCaseB_mem_domain ha₀ ha₃ ht.1 ht.2⟩
      else ⟨(1, 0), (mem_constCurvDomain_iff _).2 (by norm_num)⟩
    let g := constCurvMetric k hk constCurvDomain fun p ↦ (mem_constCurvDomain_iff p.1).1 p.2
    let a₁ := a₂ ^ 2 / a₃ - a₀ / a₃
    g.IsPseudoGeodesicCurveOn γ s ∧
      (∀ t ∈ s, (1 / 2 : ℝ) * g (γ t) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t)
        (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) = k * a₀) ∧
      (∀ t ∈ s,
        constCurvLFI₁ k constCurvDomain (γ t) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) =
          k * a₁ ∧
        constCurvLFI₂ k constCurvDomain (γ t) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) = k * a₂ ∧
        constCurvLFI₃ k constCurvDomain (γ t) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) =
          k * a₃) := by
  intro γ g a₁
  set om := Real.sqrt (-a₀)
  have hom2 : om ^ 2 = -a₀ := Real.sq_sqrt (neg_pos.mpr ha₀).le
  have hom_ne : om ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr ha₀)).ne'
  have hval_eq : Set.EqOn (fun r ↦ (γ r).1) (constCurvSolCaseB a₀ a₂ a₃ c₀) s := fun r hr ↦ by
    dsimp only [γ]
    split_ifs with ht
    · rfl
    · exact False.elim (ht ⟨by simpa [om] using hsin r hr, by simpa [om] using hcos r hr⟩)
  have hθ_smooth : ContDiff ℝ ∞ (fun r : ℝ ↦ om * r + c₀) := by fun_prop
  have htan_on : ContDiffOn ℝ ∞ (fun r ↦ Real.tan (om * r + c₀)) s := fun r hr ↦ by
    have htan : ContDiffAt ℝ ∞ (fun z ↦ Real.sin z / Real.cos z) (om * r + c₀) :=
      Real.contDiff_sin.contDiffAt.div Real.contDiff_cos.contDiffAt (hcos r hr)
    have htan' : ContDiffAt ℝ ∞ Real.tan (om * r + c₀) := htan.congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun z ↦ Real.tan_eq_sin_div_cos z
    exact (htan'.comp r hθ_smooth.contDiffAt).contDiffWithinAt
  have hx_smooth : ContDiffOn ℝ ∞ (fun r ↦ (γ r).1.1) s := by
    refine (((contDiffOn_const (c := om / a₃)).mul htan_on).sub
      (contDiffOn_const (c := a₂ / a₃))).congr fun r hr ↦ ?_
    have hpt := hval_eq hr
    dsimp only at hpt
    rw [hpt, constCurvSolCaseB_apply]
  have hy_smooth : ContDiffOn ℝ ∞ (fun r ↦ (γ r).1.2) s := by
    refine (((contDiffOn_const (c := om / a₃)).div htan_on fun r hr ↦ by
        rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero (hsin r hr) (hcos r hr)).add
      (contDiffOn_const (c := a₂ / a₃))).congr fun r hr ↦ ?_
    have hpt := hval_eq hr
    dsimp only at hpt
    rw [hpt, constCurvSolCaseB_apply]; rfl
  have hc2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 2 γ s :=
    (TauCeti.ContMDiffOn.subtypeVal_comp_iff constCurvDomain γ s).1
      ((hx_smooth.prodMk hy_smooth).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contMDiffOn
  have hdx_ev (t : ℝ) (ht : t ∈ s) :
      (deriv fun r ↦ (γ r).1.1) =ᶠ[𝓝 t]
        fun r ↦ -a₀ / (a₃ * Real.cos (om * r + c₀) ^ 2) := by
    refine Filter.eventually_of_mem (hs.mem_nhds ht) fun r hr ↦ ?_
    have hθ : HasDerivAt (fun u ↦ om * u + c₀) om r := by
      simpa using (hasDerivAt_id' r |>.const_mul om).add_const c₀
    have htan0 := (Real.hasDerivAt_tan (hcos r hr)).comp r hθ
    have htan : HasDerivAt (fun u ↦ Real.tan (om * u + c₀))
        (1 / Real.cos (om * r + c₀) ^ 2 * om) r := htan0
    have hfn : (fun u ↦ (γ u).1.1) =ᶠ[𝓝 r]
        fun u ↦ (om / a₃) * Real.tan (om * u + c₀) - a₂ / a₃ :=
      Filter.eventually_of_mem (hs.mem_nhds hr) fun u hu ↦ by
        have hpt := hval_eq hu
        dsimp only at hpt ⊢
        rw [hpt, constCurvSolCaseB_apply]
    rw [hfn.deriv_eq, ((htan.const_mul (om / a₃)).sub_const (a₂ / a₃)).deriv]
    field_simp [ha₃, hcos r hr]; nlinarith [hom2]
  have hdy_ev (t : ℝ) (ht : t ∈ s) :
      (deriv fun r ↦ (γ r).1.2) =ᶠ[𝓝 t]
        fun r ↦ a₀ / (a₃ * Real.sin (om * r + c₀) ^ 2) := by
    refine Filter.eventually_of_mem (hs.mem_nhds ht) fun r hr ↦ ?_
    have hθ : HasDerivAt (fun u ↦ om * u + c₀) om r := by
      simpa using (hasDerivAt_id' r |>.const_mul om).add_const c₀
    have hcot : HasDerivAt (fun u ↦ Real.cos (om * u + c₀) / Real.sin (om * u + c₀))
        ((-1 / Real.sin (om * r + c₀) ^ 2) * om) r := by
      have hc : HasDerivAt (fun z ↦ Real.cos z / Real.sin z)
          (-1 / Real.sin (om * r + c₀) ^ 2) (om * r + c₀) := by
        have hc' := (Real.hasDerivAt_cos (om * r + c₀)).div
          (Real.hasDerivAt_sin (om * r + c₀)) (hsin r hr)
        convert hc' using 1
        have hpy := Real.sin_sq_add_cos_sq (om * r + c₀)
        field_simp [hsin r hr]; linarith
      exact hc.comp r hθ
    have hfn : (fun u ↦ (γ u).1.2) =ᶠ[𝓝 r]
        fun u ↦ (om / a₃) * (Real.cos (om * u + c₀) / Real.sin (om * u + c₀)) + a₂ / a₃ :=
      Filter.eventually_of_mem (hs.mem_nhds hr) fun u hu ↦ by
        have hpt := hval_eq hu
        dsimp only at hpt ⊢
        rw [hpt, constCurvSolCaseB_apply, Real.tan_eq_sin_div_cos, div_div_eq_mul_div,
          div_eq_mul_inv, mul_div_assoc]
    rw [hfn.deriv_eq, ((hcot.const_mul (om / a₃)).add_const (a₂ / a₃)).deriv]
    field_simp [ha₃, hsin r hr]; nlinarith [hom2]
  have hd2x (t : ℝ) (ht : t ∈ s) :
      deriv (deriv fun r ↦ (γ r).1.1) t =
        -2 * a₀ * om * Real.sin (om * t + c₀) / (a₃ * Real.cos (om * t + c₀) ^ 3) := by
    rw [(hdx_ev t ht).deriv_eq]
    have hθ : HasDerivAt (fun u ↦ om * u + c₀) om t := by
      simpa using (hasDerivAt_id' t |>.const_mul om).add_const c₀
    have hcos_at0 := (Real.hasDerivAt_cos (om * t + c₀)).comp t hθ
    have hcos_at : HasDerivAt (fun u ↦ Real.cos (om * u + c₀))
        (-Real.sin (om * t + c₀) * om) t := hcos_at0
    have hden : HasDerivAt (fun u ↦ a₃ * Real.cos (om * u + c₀) ^ 2)
        (-2 * a₃ * om * Real.cos (om * t + c₀) * Real.sin (om * t + c₀)) t := by
      have h1 : HasDerivAt (fun u ↦ Real.cos (om * u + c₀) ^ 2)
          (↑2 * Real.cos (om * t + c₀) ^ (2 - 1) * (-Real.sin (om * t + c₀) * om)) t :=
        hcos_at.pow 2
      convert h1.const_mul a₃ using 1; norm_num; ring
    have hd := (hasDerivAt_const t (-a₀)).div hden (mul_ne_zero ha₃ (pow_ne_zero 2 (hcos t ht)))
    rw [show (fun r ↦ -a₀ / (a₃ * Real.cos (om * r + c₀) ^ 2)) =
      (fun _ ↦ -a₀) / fun u ↦ a₃ * Real.cos (om * u + c₀) ^ 2 from rfl, hd.deriv]
    field_simp [ha₃, hcos t ht]; ring
  have hd2y (t : ℝ) (ht : t ∈ s) :
      deriv (deriv fun r ↦ (γ r).1.2) t =
        -2 * a₀ * om * Real.cos (om * t + c₀) / (a₃ * Real.sin (om * t + c₀) ^ 3) := by
    rw [(hdy_ev t ht).deriv_eq]
    have hθ : HasDerivAt (fun u ↦ om * u + c₀) om t := by
      simpa using (hasDerivAt_id' t |>.const_mul om).add_const c₀
    have hsin_at0 := (Real.hasDerivAt_sin (om * t + c₀)).comp t hθ
    have hsin_at : HasDerivAt (fun u ↦ Real.sin (om * u + c₀))
        (Real.cos (om * t + c₀) * om) t := hsin_at0
    have hden : HasDerivAt (fun u ↦ a₃ * Real.sin (om * u + c₀) ^ 2)
        (2 * a₃ * om * Real.sin (om * t + c₀) * Real.cos (om * t + c₀)) t := by
      have h1 : HasDerivAt (fun u ↦ Real.sin (om * u + c₀) ^ 2)
          (↑2 * Real.sin (om * t + c₀) ^ (2 - 1) * (Real.cos (om * t + c₀) * om)) t :=
        hsin_at.pow 2
      convert h1.const_mul a₃ using 1; norm_num; ring
    have hd := (hasDerivAt_const t a₀).div hden (mul_ne_zero ha₃ (pow_ne_zero 2 (hsin t ht)))
    rw [show (fun r ↦ a₀ / (a₃ * Real.sin (om * r + c₀) ^ 2)) =
      (fun _ ↦ a₀) / fun u ↦ a₃ * Real.sin (om * u + c₀) ^ 2 from rfl, hd.deriv]
    field_simp [ha₃, hsin t ht]; ring
  have hsum (t : ℝ) (ht : t ∈ s) :
      (γ t).1.1 + (γ t).1.2 =
        om / (a₃ * Real.sin (om * t + c₀) * Real.cos (om * t + c₀)) := by
    have hpt := hval_eq ht; dsimp only at hpt
    rw [hpt, constCurvSolCaseB_apply, Real.tan_eq_sin_div_cos,
      show Real.sqrt (-a₀) = om from rfl]
    have hpy := Real.sin_sq_add_cos_sq (om * t + c₀)
    field_simp [ha₃, hsin t ht, hcos t ht]; linear_combination om * hpy
  have hsys := (isConstrainedGeodesic_constCurvMetric_iff hk
    (fun p ↦ (mem_constCurvDomain_iff p.1).1 p.2) hs (k * a₀)).2
    ⟨hc2, fun t ht ↦ by
      have hx1 := (hdx_ev t ht).eq_of_nhds
      have hy1 := (hdy_ev t ht).eq_of_nhds
      have ha₀_eq : a₀ = -om ^ 2 := by linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [hd2x t ht, hx1, hsum t ht, ha₀_eq]
        field_simp [ha₃, hsin t ht, hcos t ht, hom_ne]; ring
      · rw [hd2y t ht, hy1, hsum t ht, ha₀_eq]
        field_simp [ha₃, hsin t ht, hcos t ht, hom_ne]; ring
      · rw [hx1, hy1, hsum t ht, ha₀_eq]
        field_simp [ha₃, hsin t ht, hcos t ht, hom_ne]⟩
  refine ⟨hsys.1, hsys.2, fun t ht ↦ ?_⟩
  have hvel : offDiagCoord (γ t) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) =
      (deriv (fun r ↦ (γ r).1.1) t, deriv (fun r ↦ (γ r).1.2) t) := by
    rw [offDiagCoord_curveVelocityWithin_opens (hc2.mdifferentiableOn (by decide) t ht)
      (hs.uniqueDiffWithinAt ht), derivWithin_of_mem_nhds (hs.mem_nhds ht)]
    have hfst : HasDerivAt (fun r ↦ (γ r).1.1) (deriv (fun r ↦ (γ r).1.1) t) t :=
      (hx_smooth t ht).differentiableWithinAt (by simp) |>.differentiableAt (hs.mem_nhds ht)
        |>.hasDerivAt
    have hsnd : HasDerivAt (fun r ↦ (γ r).1.2) (deriv (fun r ↦ (γ r).1.2) t) t :=
      (hy_smooth t ht).differentiableWithinAt (by simp) |>.differentiableAt (hs.mem_nhds ht)
        |>.hasDerivAt
    exact (hfst.prodMk hsnd).deriv
  have hx1 := (hdx_ev t ht).eq_of_nhds
  have hy1 := (hdy_ev t ht).eq_of_nhds
  have hxy_t : (γ t).1 = constCurvSolCaseB a₀ a₂ a₃ c₀ t := hval_eq ht
  simp only [constCurvLFI₁_apply, constCurvLFI₂_apply, constCurvLFI₃_apply, hvel, hx1, hy1,
    hsum t ht]
  have hx_v : (γ t).1.1 =
      (om / a₃) * (Real.sin (om * t + c₀) / Real.cos (om * t + c₀)) - a₂ / a₃ := by
    rw [hxy_t, constCurvSolCaseB_apply, Real.tan_eq_sin_div_cos]
  have hy_v : (γ t).1.2 =
      (om / a₃) * (Real.cos (om * t + c₀) / Real.sin (om * t + c₀)) + a₂ / a₃ := by
    rw [hxy_t, constCurvSolCaseB_apply, Real.tan_eq_sin_div_cos, div_div_eq_mul_div,
      div_eq_mul_inv, mul_div_assoc]
  rw [hx_v, hy_v]
  have hpy := Real.sin_sq_add_cos_sq (om * t + c₀)
  have ha₀_eq : a₀ = -om ^ 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [a₁]
    have hid : (om * Real.cos (om * t + c₀) + a₂ * Real.sin (om * t + c₀)) ^ 2 +
        (om * Real.sin (om * t + c₀) - a₂ * Real.cos (om * t + c₀)) ^ 2 =
        om ^ 2 + a₂ ^ 2 := by
      calc _ = (om ^ 2 + a₂ ^ 2) * (Real.sin (om * t + c₀) ^ 2 + Real.cos (om * t + c₀) ^ 2) := by
              ring
        _ = om ^ 2 + a₂ ^ 2 := by rw [hpy, mul_one]
    rw [ha₀_eq]
    calc (k / (om / (a₃ * Real.sin (om * t + c₀) * Real.cos (om * t + c₀))) ^ 2) *
          ((om / a₃ * (Real.cos (om * t + c₀) / Real.sin (om * t + c₀)) + a₂ / a₃) ^ 2 *
              (-(-om ^ 2) / (a₃ * Real.cos (om * t + c₀) ^ 2)) -
            (om / a₃ * (Real.sin (om * t + c₀) / Real.cos (om * t + c₀)) - a₂ / a₃) ^ 2 *
              (-om ^ 2 / (a₃ * Real.sin (om * t + c₀) ^ 2)))
        = (k / a₃) * ((om * Real.cos (om * t + c₀) + a₂ * Real.sin (om * t + c₀)) ^ 2 +
            (om * Real.sin (om * t + c₀) - a₂ * Real.cos (om * t + c₀)) ^ 2) := by
          field_simp [ha₃, hsin t ht, hcos t ht, hom_ne]; ring
      _ = k * (a₂ ^ 2 / a₃ - -om ^ 2 / a₃) := by rw [hid]; ring
  · have hid : Real.sin (om * t + c₀) *
          (om * Real.cos (om * t + c₀) + a₂ * Real.sin (om * t + c₀)) -
        Real.cos (om * t + c₀) *
          (om * Real.sin (om * t + c₀) - a₂ * Real.cos (om * t + c₀)) = a₂ := by
      calc _ = a₂ * (Real.sin (om * t + c₀) ^ 2 + Real.cos (om * t + c₀) ^ 2) := by ring
        _ = a₂ := by rw [hpy, mul_one]
    rw [ha₀_eq]
    calc (k / (om / (a₃ * Real.sin (om * t + c₀) * Real.cos (om * t + c₀))) ^ 2) *
          ((om / a₃ * (Real.cos (om * t + c₀) / Real.sin (om * t + c₀)) + a₂ / a₃) *
              (-(-om ^ 2) / (a₃ * Real.cos (om * t + c₀) ^ 2)) +
            (om / a₃ * (Real.sin (om * t + c₀) / Real.cos (om * t + c₀)) - a₂ / a₃) *
              (-om ^ 2 / (a₃ * Real.sin (om * t + c₀) ^ 2)))
        = k * (Real.sin (om * t + c₀) *
              (om * Real.cos (om * t + c₀) + a₂ * Real.sin (om * t + c₀)) -
            Real.cos (om * t + c₀) *
              (om * Real.sin (om * t + c₀) - a₂ * Real.cos (om * t + c₀))) := by
          field_simp [ha₃, hsin t ht, hcos t ht, hom_ne]; ring
      _ = k * a₂ := by rw [hid]
  · rw [ha₀_eq]
    calc (k / (om / (a₃ * Real.sin (om * t + c₀) * Real.cos (om * t + c₀))) ^ 2) *
          (-(-om ^ 2) / (a₃ * Real.cos (om * t + c₀) ^ 2) -
            -om ^ 2 / (a₃ * Real.sin (om * t + c₀) ^ 2))
        = k * a₃ * (Real.sin (om * t + c₀) ^ 2 + Real.cos (om * t + c₀) ^ 2) := by
          field_simp [ha₃, hsin t ht, hcos t ht, hom_ne]; ring
      _ = k * a₃ := by rw [hpy, mul_one]

end ConstantCurvature

end Papers.arxiv_2209_04700
