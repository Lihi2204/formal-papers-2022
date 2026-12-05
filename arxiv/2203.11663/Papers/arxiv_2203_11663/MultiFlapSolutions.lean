module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Aram Karakhanyan, Enrico
   Valdinoci, "Classification of global solutions of a free boundary problem in the plane",
   arXiv:2203.11663, https://arxiv.org/abs/2203.11663, DOI: https://doi.org/10.4171/ifb/494.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2203_11663.ExplicitSolutions
public import Papers.arxiv_2203_11663.ODEAnalysis

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Multi-Flap, Implicit-Sector, and Counterexample Homogeneous Solutions

This module formalizes the multi-flap resonance solutions and global counterexample profiles of
Serena Dipierro, Aram Karakhanyan, and Enrico Valdinoci, *Classification of global solutions of a
free boundary problem in the plane* (`arXiv:2203.11663`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations and source correspondence

In `namespace Papers.arxiv_2203_11663`:
* Section 1 & Section 7 Remark 7.2:
  `solExample111`, `solExample111Sector`, `solExample111Sector_polarPoint`, and boundary-regularity
  sharpness `not_isFracContDiffOn_solExample111Sector` (showing violation of `\eqref{LA23ureg}`).
* Section 1 (, Figure 4 `z.pdf`): rotated resonance cones
  `rotSolCone`, the two-flap solution `solTwoFlap`, and the countable-flap superposition
  `countableFlapAngle`, `countableFlapC`, `solCountableFlap`.
* Section 1 / Theorem 1.1 counterexample profiles: the non-radial `C^∞`-on-`{0}ᶜ` elliptic profile
  `solEllipticExample` (`a = 2, γ = 1`) and the asymmetric two-half-plane profile
  `solAsymmetricHalfPlanes`.
-/

public section

namespace Papers.arxiv_2203_11663

open Filter InnerProductSpace Laplacian MeasureTheory Set Metric
open scoped NNReal ENNReal Topology ContDiff

/-! ### Private Geometry, Calculus, and Hölder Helpers -/

private lemma contDiff_coord (i : Fin 2) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private lemma laplacian_quad2D (A B C : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ A * y 0 ^ 2 + B * y 0 * y 1 + C * y 1 ^ 2) x =
      2 * A + 2 * C := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ A * y 0 ^ 2 + B * y 0 * y 1 + C * y 1 ^ 2
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    ((2 * A) • p0 + B • p1).smulRight p0 + (B • p0 + (2 * C) • p1).smulRight p1
  have hfd1 : ∀ y : EuclideanSpace ℝ (Fin 2), fderiv ℝ q y = H y := fun y ↦ by
    have h00 := ((p0.hasFDerivAt (x := y)).pow 2).const_mul A
    have h01 := ((p0.hasFDerivAt (x := y)).mul (p1.hasFDerivAt (x := y))).const_mul B
    have h11 := ((p1.hasFDerivAt (x := y)).pow 2).const_mul C
    have hq : HasFDerivAt q _ y := ((h00.add h01).add h11).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by dsimp [q, p0, p1]; ring)
    rw [hq.fderiv]; ext v; simp [H, p0, p1]; ring
  have hfd2 : fderiv ℝ (fderiv ℝ q) x = H := by rw [funext hfd1]; exact H.fderiv
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  change Δ q x = 2 * A + 2 * C
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis q b]
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, hfd2]
  simp [H, b, p0, p1, EuclideanSpace.basisFun_apply]

private lemma exists_polarPoint_Ioo_zero_pi {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 1) :
    ∃ θ ∈ Ioo 0 Real.pi, polarPoint ‖x‖ θ = x ∧ 0 < ‖x‖ := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨θ₀, hθ₀⟩ := exists_polarPoint x
  let k : ℤ := Int.floor (θ₀ / (2 * Real.pi))
  have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  let θ : ℝ := θ₀ - k * (2 * Real.pi)
  have hθ_mem : θ ∈ Ico 0 (2 * Real.pi) :=
    ⟨by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (θ₀ / (2 * Real.pi)))],
     by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ₀ / (2 * Real.pi)))]⟩
  have hθ_eq : polarPoint ‖x‖ θ = x := by
    rw [← hθ₀]; refine vec2_ext ?_ ?_ <;> simp [θ, polarPoint_apply_zero, polarPoint_apply_one,
      Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hsin : 0 < Real.sin θ := by
    rw [← hθ_eq, polarPoint_apply_one] at hx; exact pos_of_mul_pos_right hx hr0.le
  have hθ_lt : θ < Real.pi := by
    by_contra! hge
    have hsp := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by linarith [hθ_mem.2] : θ - 2 * Real.pi ≤ 0) (by linarith)
    rw [Real.sin_sub_two_pi] at hsp; linarith
  exact ⟨θ, ⟨lt_of_le_of_ne hθ_mem.1 (fun h0 ↦ by simp [← h0] at hsin), hθ_lt⟩, hθ_eq, hr0⟩

private lemma polarSector_disjoint {θ₀ θ₁ φ₀ φ₁ : ℝ} (h1 : θ₁ ≤ φ₀)
    (h2 : φ₁ ≤ θ₀ + 2 * Real.pi) : Disjoint (polarSector θ₀ θ₁) (polarSector φ₀ φ₁) := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  rcases mem_polarSector.mp hx1 with ⟨r₁, hr₁, θ, hθ, rfl⟩
  rcases mem_polarSector.mp hx2 with ⟨r₂, hr₂, φ, hφ, hpol⟩
  have hr_eq : r₁ = r₂ := by
    simpa [norm_polarPoint hr₁.le, norm_polarPoint hr₂.le] using congrArg norm hpol
  subst hr_eq
  have hcos : Real.cos θ = Real.cos φ :=
    mul_left_cancel₀ hr₁.ne' (by simpa [polarPoint_apply_zero] using congrArg (fun v ↦ v 0) hpol)
  have hsin : Real.sin θ = Real.sin φ :=
    mul_left_cancel₀ hr₁.ne' (by simpa [polarPoint_apply_one] using congrArg (fun v ↦ v 1) hpol)
  have hcos1 : Real.cos (φ - θ) = 1 := by
    rw [Real.cos_sub, ← hcos, ← hsin]; simpa [pow_two] using Real.cos_sq_add_sin_sq θ
  have heq : φ - θ = 0 := (Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [hθ.1, hθ.2, hφ.1, Real.pi_pos]) (by linarith [hθ.1, hφ.2])).mp hcos1
  linarith [hθ.2, hφ.1]

private lemma isCkHolderOn1D_const_mul {k : ℕ} {α : ℝ≥0} (c : ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsCkHolderOn1D k α f (Icc a b)) :
    IsCkHolderOn1D k α (fun t ↦ c * f t) (Icc a b) := by
  rcases isCkHolderOn1D_iff.mp hf with ⟨hcd, C, hC⟩
  refine isCkHolderOn1D_iff.mpr ⟨contDiffOn_const.mul hcd, ‖c‖₊ * C, fun x hx y hy ↦ ?_⟩
  rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_const_mul_field, edist_dist,
    Real.dist_eq, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg c),
    ENNReal.coe_mul, mul_assoc]
  have hc : ENNReal.ofReal |c| = (‖c‖₊ : ℝ≥0∞) := by
    rw [← Real.norm_eq_abs, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  rw [hc]; gcongr; simpa [edist_dist, Real.dist_eq] using hC x hx y hy

private lemma isCkHolderOn1D_congr {k : ℕ} {α : ℝ≥0} {f g : ℝ → ℝ} {a b : ℝ}
    (hfg : EqOn f g (Icc a b)) (hf : IsCkHolderOn1D k α f (Icc a b)) :
    IsCkHolderOn1D k α g (Icc a b) := by
  rcases isCkHolderOn1D_iff.mp hf with ⟨hcd, C, hC⟩
  refine isCkHolderOn1D_iff.mpr ⟨hcd.congr hfg.symm, C, fun x hx y hy ↦ ?_⟩
  rw [iteratedDerivWithin_congr hfg.symm hx, iteratedDerivWithin_congr hfg.symm hy]
  exact hC x hx y hy

/-! ### Explicit Sector Solution `(x₂² + 2 x₁ x₂) / 2` and Boundary Regularity Sharpness -/

/-- The quadratic homogeneous solution `(x₁, x₂) ↦ (x₂² + 2 x₁ x₂) / 2` for `a = 2, γ = 1`,
solving `Δ u = 1` globally on `ℝ²` while changing sign across `x₂ = 0` and `x₂ = -2 x₁`. -/
noncomputable def solExample111 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 1 ^ 2 + 2 * x 0 * x 1) / 2

/-- Definitional unfolding of `solExample111`. -/
theorem solExample111_def :
    solExample111 = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 ^ 2 + 2 * x 0 * x 1) / 2 := by rfl

/-- Pointwise evaluation of `solExample111`. -/
@[simp] theorem solExample111_apply (x : EuclideanSpace ℝ (Fin 2)) :
    solExample111 x = (x 1 ^ 2 + 2 * x 0 * x 1) / 2 := by rfl

/-- Smoothness `ContDiff ℝ ∞` of `solExample111` on `ℝ²`. -/
theorem contDiff_solExample111 : ContDiff ℝ ∞ solExample111 :=
  (((contDiff_coord 1).pow 2).add
    ((contDiff_const.mul (contDiff_coord 0)).mul (contDiff_coord 1))).div_const 2

/-- Continuity of `solExample111` on `ℝ²`. -/
theorem continuous_solExample111 : Continuous solExample111 :=
  contDiff_solExample111.continuous

/-- Positive `2`-homogeneity of `solExample111`. -/
theorem solExample111_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    solExample111 (r • x) = r ^ (2 : ℝ) * solExample111 x := by
  rw [solExample111_apply, solExample111_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, Real.rpow_two]; ring

/-- Global PDE satisfaction `Δ solExample111 x = 1` on `ℝ²`. -/
theorem laplacian_solExample111 (x : EuclideanSpace ℝ (Fin 2)) : Δ solExample111 x = 1 := by
  have heq : solExample111 =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ 0 * y 0 ^ 2 + 1 * y 0 * y 1 + (1 / 2) * y 1 ^ 2 := by
    ext y; simp [solExample111_apply]; ring
  rw [heq, laplacian_quad2D]; norm_num

/-- Positivity set `{x | 0 < solExample111 x} = {x | 0 < x 1 * (x 1 + 2 * x 0)}`. -/
theorem pos_set_solExample111 :
    {x : EuclideanSpace ℝ (Fin 2) | 0 < solExample111 x} = {x | 0 < x 1 * (x 1 + 2 * x 0)} := by
  ext x; simp only [mem_ofPred_eq, solExample111_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Single-sector nonnegative truncation `(x₂)_+ (x₂ + 2 x₁)_+ / 2` of `solExample111`. -/
noncomputable def solExample111Sector (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (max 0 (x 1) * max 0 (x 1 + 2 * x 0)) / 2

/-- Definitional unfolding of `solExample111Sector`. -/
theorem solExample111Sector_def :
    solExample111Sector =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (max 0 (x 1) * max 0 (x 1 + 2 * x 0)) / 2 := by rfl

/-- Pointwise evaluation of `solExample111Sector`. -/
@[simp] theorem solExample111Sector_apply (x : EuclideanSpace ℝ (Fin 2)) :
    solExample111Sector x = (max 0 (x 1) * max 0 (x 1 + 2 * x 0)) / 2 := by rfl

/-- Continuity of `solExample111Sector` on `ℝ²`. -/
theorem continuous_solExample111Sector : Continuous solExample111Sector :=
  ((continuous_const.max (EuclideanSpace.proj (1 : Fin 2)).continuous).mul
    (continuous_const.max ((EuclideanSpace.proj (1 : Fin 2)).continuous.add
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.const_mul 2)))).div_const 2

/-- Nonnegativity of `solExample111Sector` on `ℝ²`. -/
theorem solExample111Sector_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ solExample111Sector x :=
  div_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _)) zero_le_two

/-- Positive `2`-homogeneity of `solExample111Sector`. -/
theorem solExample111Sector_smul {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin 2)) :
    solExample111Sector (r • x) = r ^ (2 : ℝ) * solExample111Sector x := by
  rw [solExample111Sector_apply, solExample111Sector_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, show r * x 1 + 2 * (r * x 0) = r * (x 1 + 2 * x 0) by ring,
    ← mul_zero r, ← mul_max_of_nonneg _ _ hr, ← mul_max_of_nonneg _ _ hr, mul_zero,
    Real.rpow_two]; ring

private lemma two_mul_tStar_two_one_eq : 2 * tStar 2 1 = Real.pi / 2 + Real.arctan (1 / 2) := by
  rw [tStar_two_eq zero_lt_one, Real.sqrt_one, mul_one]; ring

private lemma two_mul_tStar_two_one_lt_pi : 2 * tStar 2 1 < Real.pi := by
  rw [two_mul_tStar_two_one_eq]; linarith [Real.arctan_lt_pi_div_two (1 / 2)]

/-- Sector characterization `x ∈ polarSector 0 (2 * tStar 2 1) ↔ 0 < x 1 ∧ 0 < x 1 + 2 * x 0`. -/
theorem mem_polarSector_two_tStar_two_one_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ polarSector 0 (2 * tStar 2 1) ↔ 0 < x 1 ∧ 0 < x 1 + 2 * x 0 := by
  let β : ℝ := Real.arctan (1 / 2)
  have hβ_mem : β ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr (by norm_num), Real.arctan_lt_pi_div_two _⟩
  have hT_eq : 2 * tStar 2 1 = Real.pi / 2 + β := two_mul_tStar_two_one_eq
  have hcosβ : 0 < Real.cos β := Real.cos_arctan_pos _
  have htanβ : Real.sin β = (1 / 2) * Real.cos β := by rw [Real.sin_arctan, Real.cos_arctan]; ring
  have htrig (θ : ℝ) : Real.cos β * (Real.sin θ + 2 * Real.cos θ) = 2 * Real.cos (θ - β) := by
    rw [Real.cos_sub, htanβ]; ring
  rw [mem_polarSector]; constructor
  · rintro ⟨r, hr, θ, hθ, rfl⟩
    have hcos_sub : 0 < Real.cos (θ - β) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, hβ_mem.2], by rw [hT_eq] at hθ; linarith [hθ.2]⟩
    have hcomb : 0 < Real.sin θ + 2 * Real.cos θ :=
      pos_of_mul_pos_right (by rw [htrig]; positivity) hcosβ.le
    rw [polarPoint_apply_one, polarPoint_apply_zero]
    exact ⟨mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1
      (hθ.2.trans two_mul_tStar_two_one_lt_pi)), by nlinarith⟩
  · rintro ⟨hx1, hx2⟩
    obtain ⟨θ, hθ_pi, hθ_eq, hr0⟩ := exists_polarPoint_Ioo_zero_pi hx1
    rw [← hθ_eq, polarPoint_apply_one, polarPoint_apply_zero] at hx2
    have hcomb : 0 < Real.sin θ + 2 * Real.cos θ :=
      pos_of_mul_pos_right (by linarith : 0 < ‖x‖ * (Real.sin θ + 2 * Real.cos θ)) hr0.le
    have hcos_sub : 0 < Real.cos (θ - β) := by
      have hm := mul_pos hcosβ hcomb; rw [htrig] at hm; linarith
    have hlt_T : θ < 2 * tStar 2 1 := by
      by_contra! hge; rw [hT_eq] at hge
      have hlo : Real.pi / 2 ≤ θ - β := by linarith
      have hnonpos : Real.cos (θ - β) ≤ 0 := by
        simpa [Real.cos_pi_div_two] using Real.strictAntiOn_cos.antitoneOn
          ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [hθ_pi.2, hβ_mem.1]⟩ hlo
      linarith
    exact ⟨‖x‖, hr0, θ, ⟨hθ_pi.1, hlt_T⟩, hθ_eq.symm⟩

/-- Positivity set `{x | 0 < solExample111Sector x} = polarSector 0 (2 * tStar 2 1)`. -/
theorem pos_set_solExample111Sector :
    {x : EuclideanSpace ℝ (Fin 2) | 0 < solExample111Sector x} = polarSector 0 (2 * tStar 2 1) := by
  ext x; rw [mem_ofPred_eq, solExample111Sector_apply, mem_polarSector_two_tStar_two_one_iff]
  constructor
  · intro h
    have hm1 := pos_of_mul_pos_left (by linarith : 0 < max 0 (x 1) * max 0 (x 1 + 2 * x 0))
      (le_max_left 0 (x 1 + 2 * x 0))
    have hm2 := pos_of_mul_pos_right (by linarith : 0 < max 0 (x 1) * max 0 (x 1 + 2 * x 0))
      (le_max_left 0 (x 1))
    exact ⟨by by_contra! hle; rw [max_eq_left hle] at hm1; exact lt_irrefl 0 hm1,
           by by_contra! hle; rw [max_eq_left hle] at hm2; exact lt_irrefl 0 hm2⟩
  · rintro ⟨h1, h2⟩; rw [max_eq_right h1.le, max_eq_right h2.le]; positivity

private lemma solExample111Sector_eqOn_sector :
    EqOn solExample111Sector solExample111 (polarSector 0 (2 * tStar 2 1)) := fun x hx ↦ by
  rcases mem_polarSector_two_tStar_two_one_iff.mp hx with ⟨h1, h2⟩
  rw [solExample111Sector_apply, solExample111_apply, max_eq_right h1.le, max_eq_right h2.le]
  ring

/-- Interior `C^2` regularity of `solExample111Sector` on `polarSector 0 (2 * tStar 2 1)`. -/
theorem contDiffOn_solExample111Sector :
    ContDiffOn ℝ 2 solExample111Sector (polarSector 0 (2 * tStar 2 1)) :=
  (contDiff_solExample111.of_le (by simp)).contDiffOn.congr solExample111Sector_eqOn_sector

/-- PDE satisfaction `Δ solExample111Sector x = 1` on `polarSector 0 (2 * tStar 2 1)`. -/
theorem laplacian_solExample111Sector {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ polarSector 0 (2 * tStar 2 1)) : Δ solExample111Sector x = 1 := by
  have hev : solExample111Sector =ᶠ[𝓝 x] solExample111 :=
    Filter.eventually_of_mem ((isOpen_polarSector 0 (2 * tStar 2 1)).mem_nhds hx)
      solExample111Sector_eqOn_sector
  rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_solExample111]

/-- Polar expression of `solExample111Sector` via `upsilon 2 1`
on `polarSector 0 (2 * tStar 2 1)`. -/
theorem solExample111Sector_polarPoint {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 (2 * tStar 2 1)) :
    solExample111Sector (polarPoint r θ) =
      ((2 : ℝ) ^ (2 / 2 : ℝ) / (2 : ℝ) ^ (2 : ℝ)) * r ^ 2 * upsilon 2 1 θ ^ 2 := by
  have hpol : polarPoint r θ ∈ polarSector 0 (2 * tStar 2 1) :=
    mem_polarSector.mpr ⟨r, hr, θ, hθ, rfl⟩
  rw [solExample111Sector_eqOn_sector hpol, solExample111_apply, polarPoint_apply_zero,
    polarPoint_apply_one, upsilon_two_eq zero_lt_one ⟨hθ.1.le, hθ.2.le⟩]
  have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    linarith [Real.cos_two_mul' θ, Real.sin_sq_add_cos_sq θ]
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hpos : 0 ≤ (1 - Real.cos (2 * θ)) / 2 + Real.sqrt 1 * Real.sin (2 * θ) := by
    have hmem := mem_polarSector_two_tStar_two_one_iff.mp hpol
    rw [polarPoint_apply_zero, polarPoint_apply_one] at hmem
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1
      (hθ.2.trans two_mul_tStar_two_one_lt_pi)
    have hsc : 0 < Real.sin θ + 2 * Real.cos θ :=
      pos_of_mul_pos_right (by linarith : 0 < r * (Real.sin θ + 2 * Real.cos θ)) hr.le
    rw [Real.sqrt_one, one_mul, hcos2, hsin2]; nlinarith
  rw [Real.sq_sqrt hpos, Real.sqrt_one, one_mul, hcos2, hsin2]; norm_num; ring

/-- Failure of `C^ξ` boundary regularity beyond `ξ = 1 / 2` for `solExample111Sector^{1 / 2}`:
for every `ξ > 1 / 2`, `solExample111Sector^{1 / 2} ∉ C^ξ(\overline{S})`. -/
theorem not_isFracContDiffOn_solExample111Sector {ξ : ℝ} (hξ : 1 / 2 < ξ)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ polarSector 0 (2 * tStar 2 1)) :
    ¬ IsFracContDiffOn ξ (fun x ↦ solExample111Sector x ^ (1 / 2 : ℝ))
      (closure (connectedComponentIn
        ((Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < solExample111Sector x}) x₀)) := by
  intro hf
  let T : ℝ := 2 * tStar 2 1
  have hT_pos : 0 < T := by
    rw [show T = 2 * tStar 2 1 from rfl, two_mul_tStar_two_one_eq]
    linarith [Real.pi_pos, Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)]
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ polarSector 0 T
  rw [show (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩
    {x | 0 < solExample111Sector x} = U from by rw [pos_set_solExample111Sector]] at hf
  have hU_img : (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) '' (Ico (1 / 2) 2 ×ˢ Ioo 0 T) = U := by
    ext x; constructor
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, hθ⟩, rfl⟩
      exact ⟨⟨by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint (by linarith : 0 ≤ r)]
          using hr2,
        by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint (by linarith : 0 ≤ r)]
          using hr1⟩, mem_polarSector.mpr ⟨r, by linarith, θ, hθ, rfl⟩⟩
    · rintro ⟨⟨hx2, hx1⟩, hxS⟩
      rcases mem_polarSector.mp hxS with ⟨r, hr, θ, hθ, rfl⟩
      simp only [Metric.mem_ball, dist_zero_right, not_lt, norm_polarPoint hr.le] at hx1 hx2
      exact ⟨⟨r, θ⟩, ⟨⟨hx1, hx2⟩, hθ⟩, rfl⟩
  have hU_pre : IsPreconnected U := by
    rw [← hU_img]
    exact ((convex_Ico (1 / 2 : ℝ) 2).isPreconnected.prod
      (convex_Ioo 0 T).isPreconnected).image _ continuous_polarPoint.continuousOn
  rw [hU_pre.connectedComponentIn hx₀] at hf
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ polarPoint 1 t
  have hγ_cd : ContDiffOn ℝ ∞ γ (Icc 0 T) :=
    (contDiff_polarPoint.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  have hγ_ioo : MapsTo γ (Ioo 0 T) U := fun t ht ↦
    ⟨⟨by rw [Metric.mem_ball, dist_zero_right, norm_polarPoint zero_le_one]; norm_num,
      by rw [Metric.mem_ball, dist_zero_right, norm_polarPoint zero_le_one, not_lt]; norm_num⟩,
      mem_polarSector.mpr ⟨1, zero_lt_one, t, ht, rfl⟩⟩
  have hγ_icc : MapsTo γ (Icc 0 T) (closure U) := fun t ht ↦
    (image_closure_subset_closure_image (continuous_polarPoint.comp
      (continuous_const.prodMk continuous_id))).trans (closure_mono hγ_ioo.image_subset)
      (mem_image_of_mem γ (by rwa [closure_Ioo hT_pos.ne]))
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    (Metric.ball 0 2 \ Metric.closedBall 0 (1 / 2)) ∩ polarSector 0 T
  have hV_sub : V ⊆ closure U := fun x hx ↦
    subset_closure ⟨⟨hx.1.1, fun hb ↦ hx.1.2 (Metric.ball_subset_closedBall hb)⟩, hx.2⟩
  have hV_open : IsOpen V :=
    (isOpen_ball.sdiff isClosed_closedBall).inter (isOpen_polarSector 0 T)
  have hγ_int : MapsTo γ (Ioo 0 T) (interior (closure U)) := fun t ht ↦
    interior_maximal hV_sub hV_open
      ⟨⟨by rw [Metric.mem_ball, dist_zero_right, norm_polarPoint zero_le_one]; norm_num,
        by rw [Metric.mem_closedBall, dist_zero_right, norm_polarPoint zero_le_one, not_le]
           norm_num⟩, mem_polarSector.mpr ⟨1, zero_lt_one, t, ht, rfl⟩⟩
  obtain ⟨k, α, _, hα1, htk, hcomp⟩ := hf.exists_isCkHolderOn1D_comp_of_mapsTo_interior
    (by norm_num : (0 : ℝ) < 1 / 2) hξ hγ_cd hγ_icc hγ_int
  have hu0 : upsilon 2 1 0 = 0 := upsilon_zero (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
  have huT : upsilon 2 1 T = 0 :=
    upsilon_two_tStar (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
  have hcomp_eq : EqOn ((fun x ↦ solExample111Sector x ^ (1 / 2 : ℝ)) ∘ γ)
      (fun t ↦ (1 / Real.sqrt 2) * upsilon 2 1 t) (Icc 0 T) := fun t ht ↦ by
    dsimp only [Function.comp_def]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [γ, hu0, solExample111Sector_apply]
    · rcases eq_or_lt_of_le ht.2 with rfl | htT
      · have harg : (γ T) 1 + 2 * (γ T) 0 = 0 := by
          simp only [γ, polarPoint_apply_one, polarPoint_apply_zero, one_mul, T]
          rw [two_mul_tStar_two_one_eq, Real.sin_add, Real.cos_add, Real.sin_pi_div_two,
            Real.cos_pi_div_two, Real.cos_arctan, Real.sin_arctan]; ring
        simp [solExample111Sector_apply, harg, huT]
      · have hu_nn := upsilon_nonneg (by norm_num) (by norm_num) (fun _ ↦ by norm_num) ht
        rw [show γ t = polarPoint 1 t from rfl, solExample111Sector_polarPoint zero_lt_one
            ⟨ht0, htT⟩, one_pow, mul_one,
          show ((2 : ℝ) ^ (2 / 2 : ℝ) / (2 : ℝ) ^ (2 : ℝ)) = 1 / 2 by norm_num,
          Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (upsilon 2 1 t) 2,
          ← Real.rpow_mul hu_nn, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
          ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hu_hold : IsCkHolderOn1D k α (upsilon 2 1) (Icc 0 T) :=
    isCkHolderOn1D_congr (fun t _ ↦ by field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne'])
      (isCkHolderOn1D_const_mul (Real.sqrt 2) (isCkHolderOn1D_congr hcomp_eq hcomp))
  obtain ⟨α', hα'_gt, hα'_lt, hhold'⟩ := hu_hold.lower_to_target (k₀ := 0) (β₀ := 1 / 2)
    (by norm_num) (by norm_num) hα1 (by simpa using htk)
  have hnot_nat : ¬ ∃ n : ℕ, (n : ℝ) = (α' : ℝ) := fun ⟨n, hn⟩ ↦ by
    rcases n with _ | n
    · rw [Nat.cast_zero] at hn; linarith
    · have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      linarith
  exact not_isFracContDiffOn_upsilon_of_one_lt (a := 2) (m := 1) (by norm_num) (by norm_num)
    hα'_gt ((isFracContDiffOn_of_not_nat α'.coe_nonneg hnot_nat).mpr <| by
      simpa [Nat.floor_eq_zero.mpr hα'_lt] using isCkHolderOn1D_iff_isCkHolderOn.mp hhold')

/-! ### Rotated Resonance Cones, Two-Flap, and Countable-Flap Solutions (`a = 1/2, γ = -2`) -/

/-- Resonance cone solution rotated counterclockwise by `θ₀`: `x ↦ solCone c (rot2D (-θ₀) x)`. -/
noncomputable def rotSolCone (θ₀ c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  solCone c (rot2D (-θ₀) x)

/-- Definitional unfolding of `rotSolCone`. -/
theorem rotSolCone_def (θ₀ c : ℝ) :
    rotSolCone θ₀ c = fun x ↦ solCone c (rot2D (-θ₀) x) := by rfl

/-- Pointwise evaluation of `rotSolCone`. -/
@[simp] theorem rotSolCone_apply (θ₀ c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotSolCone θ₀ c x = solCone c (rot2D (-θ₀) x) := by rfl

/-- Continuity of `rotSolCone θ₀ c` on `ℝ²`. -/
theorem continuous_rotSolCone (θ₀ c : ℝ) : Continuous (rotSolCone θ₀ c) :=
  (continuous_solCone c).comp (rot2D (-θ₀)).continuous

/-- Nonnegativity of `rotSolCone θ₀ c` on `ℝ²`. -/
theorem rotSolCone_nonneg (θ₀ c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ rotSolCone θ₀ c x :=
  solCone_nonneg c _

/-- Positive `(1 / 2)`-homogeneity of `rotSolCone θ₀ c`. -/
theorem rotSolCone_smul (θ₀ c : ℝ) {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin 2)) :
    rotSolCone θ₀ c (r • x) = r ^ (1 / 2 : ℝ) * rotSolCone θ₀ c x := by
  rw [rotSolCone_apply, map_smul, solCone_smul c hr, rotSolCone_apply]

/-- Positivity set `{x | 0 < rotSolCone θ₀ c x} = polarSector θ₀ (θ₀ + coneOpening c)`
for `c ≠ 0`. -/
theorem pos_set_rotSolCone {θ₀ c : ℝ} (hc : c ≠ 0) :
    {x : EuclideanSpace ℝ (Fin 2) | 0 < rotSolCone θ₀ c x} =
      polarSector θ₀ (θ₀ + coneOpening c) := by
  ext x; rw [mem_ofPred_eq, rotSolCone_apply]
  have hpos : 0 < solCone c (rot2D (-θ₀) x) ↔ rot2D (-θ₀) x ∈ coneC c := by
    simpa [mem_ofPred_eq] using Set.ext_iff.mp (pos_set_solCone hc) (rot2D (-θ₀) x)
  rw [hpos, mem_coneC_iff_polarSector, mem_polarSector, mem_polarSector]
  constructor
  · rintro ⟨r, hr, θ, hθ, hpol⟩
    exact ⟨r, hr, θ + θ₀, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
      by simpa [rot2D_polarPoint] using congrArg (rot2D θ₀) hpol⟩
  · rintro ⟨r, hr, φ, hφ, rfl⟩
    exact ⟨r, hr, φ - θ₀, ⟨by linarith [hφ.1], by linarith [hφ.2]⟩,
      by rw [rot2D_polarPoint]; ring_nf⟩

/-- PDE satisfaction `Δ (rotSolCone θ₀ c) x = (-2) * (rotSolCone θ₀ c x)^{-3}` on the rotated
open sector `polarSector θ₀ (θ₀ + coneOpening c)` for `c ≠ 0`. -/
theorem laplacian_rotSolCone {θ₀ c : ℝ} (hc : c ≠ 0) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ polarSector θ₀ (θ₀ + coneOpening c)) :
    Δ (rotSolCone θ₀ c) x = (-2 : ℝ) * rotSolCone θ₀ c x ^ (-3 : ℝ) := by
  rcases mem_polarSector.mp hx with ⟨r, hr, φ, hφ, rfl⟩
  have hrot : rot2D (-θ₀) (polarPoint r φ) ∈ coneC c :=
    mem_coneC_iff_polarSector.mpr (mem_polarSector.mpr
      ⟨r, hr, φ - θ₀, ⟨by linarith [hφ.1], by linarith [hφ.2]⟩,
        by rw [rot2D_polarPoint]; ring_nf⟩)
  have hcomp : rotSolCone θ₀ c = solCone c ∘ rot2D (-θ₀) := rfl
  rw [hcomp, congrFun (laplacian_comp_rot2D (-θ₀) (solCone c)) (polarPoint r φ)]
  dsimp only [Function.comp_def]
  rw [laplacian_solCone hc hrot]

private lemma solCone_eq_zero_of_not_mem {c : ℝ} (hc : c ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ coneC c) : solCone c x = 0 := by
  rcases eq_or_lt_of_le (solCone_nonneg c x) with h0 | hpos
  · exact h0.symm
  · exact absurd ((Set.ext_iff.mp (pos_set_solCone hc) x).mp hpos) hx

private lemma rotSolCone_eq_zero_of_not_mem {θ₀ c : ℝ} (hc : c ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ polarSector θ₀ (θ₀ + coneOpening c)) :
    rotSolCone θ₀ c x = 0 := by
  rcases eq_or_lt_of_le (rotSolCone_nonneg θ₀ c x) with h0 | hpos
  · exact h0.symm
  · exact absurd ((Set.ext_iff.mp (pos_set_rotSolCone hc) x).mp hpos) hx

/-- Two-flap superposition solution with `c = -1 / 2` in `(0, T_{-1/2})` and `c = -2` in
`(π, π + T_{-2})` for `a = 1 / 2, γ = -2`. -/
noncomputable def solTwoFlap (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  solCone (-1 / 2) x + solCone (-2) (rot2D (-Real.pi) x)

/-- Definitional unfolding of `solTwoFlap`. -/
theorem solTwoFlap_def :
    solTwoFlap = fun x ↦ solCone (-1 / 2) x + solCone (-2) (rot2D (-Real.pi) x) := by rfl

/-- Pointwise evaluation of `solTwoFlap`. -/
@[simp] theorem solTwoFlap_apply (x : EuclideanSpace ℝ (Fin 2)) :
    solTwoFlap x = solCone (-1 / 2) x + solCone (-2) (rot2D (-Real.pi) x) := by rfl

/-- Continuity of `solTwoFlap` on `ℝ²`. -/
theorem continuous_solTwoFlap : Continuous solTwoFlap :=
  (continuous_solCone (-1 / 2)).add ((continuous_solCone (-2)).comp (rot2D (-Real.pi)).continuous)

/-- Nonnegativity of `solTwoFlap` on `ℝ²`. -/
theorem solTwoFlap_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ solTwoFlap x :=
  add_nonneg (solCone_nonneg _ _) (solCone_nonneg _ _)

/-- Positive `(1 / 2)`-homogeneity of `solTwoFlap`. -/
theorem solTwoFlap_smul {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin 2)) :
    solTwoFlap (r • x) = r ^ (1 / 2 : ℝ) * solTwoFlap x := by
  rw [solTwoFlap_apply, solTwoFlap_apply, map_smul, solCone_smul (-1 / 2) hr,
    solCone_smul (-2) hr]; ring

/-- Nontriviality of `solTwoFlap`. -/
theorem solTwoFlap_nontrivial : ∃ x, solTwoFlap x ≠ 0 := by
  obtain ⟨x, hx⟩ := solCone_nontrivial (-1 / 2)
  have h1 : 0 < solCone (-1 / 2) x := lt_of_le_of_ne (solCone_nonneg _ _) (Ne.symm hx)
  exact ⟨x, ne_of_gt (add_pos_of_pos_of_nonneg h1 (solCone_nonneg _ _))⟩

private lemma coneOpening_neg_half_lt_pi : coneOpening (-1 / 2) < Real.pi :=
  (coneOpening_mem_Ioo_zero_pi (by norm_num : (-1 / 2 : ℝ) < 0)).2

private lemma coneOpening_neg_two_lt_pi : coneOpening (-2) < Real.pi :=
  (coneOpening_mem_Ioo_zero_pi (by norm_num : (-2 : ℝ) < 0)).2

/-- Disjointness of the two open positivity flaps of `solTwoFlap`. -/
theorem disjoint_twoFlap_sectors :
    Disjoint (coneC (-1 / 2)) (polarSector Real.pi (Real.pi + coneOpening (-2))) := by
  rw [coneC_def]
  exact polarSector_disjoint coneOpening_neg_half_lt_pi.le
    (by linarith [coneOpening_neg_two_lt_pi])

/-- The closures of the two flaps of `solTwoFlap` meet only at the origin `{0}`. -/
theorem closure_inter_twoFlap_sectors :
    closure (coneC (-1 / 2)) ∩ closure (polarSector Real.pi (Real.pi + coneOpening (-2))) =
      {0} := by
  have hc1 : (-1 / 2 : ℝ) ≠ 0 := by norm_num
  have hcl1 : closure (coneC (-1 / 2)) ⊆ {x : EuclideanSpace ℝ (Fin 2) |
      0 ≤ x 1 ∧ 0 ≤ x 1 + (1 / 2) * x 0 - (1 / 2) * ‖x‖} := by
    refine closure_minimal (fun x hx ↦ ?_) ((isClosed_Ici.preimage
      (EuclideanSpace.proj (1 : Fin 2)).continuous).inter (isClosed_Ici.preimage
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.add
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.const_mul (1 / 2))).sub
        (continuous_norm.const_mul (1 / 2)))))
    rcases mem_polarSector.mp (mem_coneC_iff_polarSector.mp hx) with ⟨r, hr, θ, hθ, rfl⟩
    have hx1 : 0 ≤ (polarPoint r θ) 1 := by
      rw [polarPoint_apply_one]
      exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le
        (hθ.2.le.trans coneOpening_neg_half_lt_pi.le))
    exact ⟨hx1, by linarith [(mem_coneC_iff hc1).mp hx]⟩
  have hcl2 : closure (polarSector Real.pi (Real.pi + coneOpening (-2))) ⊆
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ x 1 ≤ 0} := by
    refine closure_minimal (fun x hx ↦ ?_)
      ((isClosed_Iic.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isClosed_Iic.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous))
    rcases mem_polarSector.mp hx with ⟨r, hr, θ, hθ, rfl⟩
    have hT2_le : coneOpening (-2) ≤ Real.pi / 2 := by
      rw [coneOpening_neg (by norm_num : (-2 : ℝ) < 0), show (1 / (-2 : ℝ)) = -(1 / 2) by norm_num,
        Real.arctan_neg]
      linarith [Real.arctan_mono (by norm_num : (1 / 2 : ℝ) ≤ 1), Real.arctan_one]
    have hcos_nn : 0 ≤ Real.cos (θ - Real.pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, hT2_le]⟩
    have hsin_nn : 0 ≤ Real.sin (θ - Real.pi) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hθ.1]) (by linarith [hθ.2, hT2_le, Real.pi_pos])
    have hcos : Real.cos θ ≤ 0 := by
      rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.cos_add_pi]; linarith
    have hsin : Real.sin θ ≤ 0 := by
      rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.sin_add_pi]; linarith
    exact ⟨by rw [polarPoint_apply_zero]; exact mul_nonpos_of_nonneg_of_nonpos hr.le hcos,
           by rw [polarPoint_apply_one]; exact mul_nonpos_of_nonneg_of_nonpos hr.le hsin⟩
  ext x; constructor
  · rintro ⟨hx1, hx2⟩
    rcases hcl1 hx1 with ⟨hy_nn, hineq⟩; rcases hcl2 hx2 with ⟨hx_np, hy_np⟩
    have hy0 : x 1 = 0 := le_antisymm hy_np hy_nn
    rw [hy0, zero_add] at hineq
    exact mem_singleton_iff.mpr (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg x)))
  · intro hx; rw [mem_singleton_iff.mp hx]
    have hzero {θ₀ θ₁ : ℝ} (hθ : θ₀ < θ₁) :
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure (polarSector θ₀ θ₁) := by
      let θm : ℝ := (θ₀ + θ₁) / 2
      have ht : Tendsto (fun n : ℕ ↦ polarPoint (1 / ((n : ℝ) + 1)) θm) atTop (𝓝 0) := by
        rw [← polarPoint_zero_radius θm]
        exact (continuous_polarPoint.tendsto (0, θm)).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds)
      exact mem_closure_of_tendsto ht (Eventually.of_forall fun n ↦
        mem_polarSector.mpr ⟨1 / ((n : ℝ) + 1), by positivity, θm,
          ⟨by dsimp [θm]; linarith, by dsimp [θm]; linarith⟩, rfl⟩)
    exact ⟨coneC_def (-1 / 2) ▸ hzero (coneOpening_gt_zero hc1),
           hzero (by linarith [coneOpening_gt_zero (by norm_num : (-2 : ℝ) ≠ 0)])⟩

/-- Positivity set `{x | 0 < solTwoFlap x}` as the disjoint union of the two flaps. -/
theorem pos_set_solTwoFlap :
    {x : EuclideanSpace ℝ (Fin 2) | 0 < solTwoFlap x} =
      coneC (-1 / 2) ∪ polarSector Real.pi (Real.pi + coneOpening (-2)) := by
  ext x
  have hpos1 : 0 < solCone (-1 / 2) x ↔ x ∈ coneC (-1 / 2) := by
    simpa [mem_ofPred_eq] using Set.ext_iff.mp (pos_set_solCone (by norm_num : (-1 / 2 : ℝ) ≠ 0)) x
  have hpos2 : 0 < solCone (-2) (rot2D (-Real.pi) x) ↔
      x ∈ polarSector Real.pi (Real.pi + coneOpening (-2)) := by
    simpa [mem_ofPred_eq, rotSolCone_apply] using
      Set.ext_iff.mp (pos_set_rotSolCone (θ₀ := Real.pi) (by norm_num : (-2 : ℝ) ≠ 0)) x
  rw [mem_ofPred_eq, mem_union, ← hpos1, ← hpos2, solTwoFlap_apply]
  have hn1 := solCone_nonneg (-1 / 2) x
  have hn2 := solCone_nonneg (-2) (rot2D (-Real.pi) x)
  exact ⟨fun h ↦ by by_contra! hnot; linarith, fun h ↦ by rcases h with h | h <;> linarith⟩

/-- PDE satisfaction `Δ solTwoFlap x = (-2) * solTwoFlap x ^ (-3)` on `{x | 0 < solTwoFlap x}`. -/
theorem laplacian_solTwoFlap {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 < solTwoFlap y}) :
    Δ solTwoFlap x = (-2 : ℝ) * solTwoFlap x ^ (-3 : ℝ) := by
  rw [pos_set_solTwoFlap] at hx
  rcases hx with h1 | h2
  · have hev : solTwoFlap =ᶠ[𝓝 x] solCone (-1 / 2) :=
      Filter.eventually_of_mem ((isOpen_coneC (-1 / 2)).mem_nhds h1) fun y hy ↦ by
        rw [solTwoFlap_apply, show solCone (-2) (rot2D (-Real.pi) y) = rotSolCone Real.pi (-2) y
          from rfl, rotSolCone_eq_zero_of_not_mem (by norm_num)
          (Set.disjoint_left.mp disjoint_twoFlap_sectors hy), add_zero]
    rw [hev.eq_of_nhds, (laplacian_congr_nhds hev).eq_of_nhds]
    exact laplacian_solCone (by norm_num) h1
  · have hev : solTwoFlap =ᶠ[𝓝 x] rotSolCone Real.pi (-2) :=
      Filter.eventually_of_mem ((isOpen_polarSector _ _).mem_nhds h2) fun y hy ↦ by
        rw [solTwoFlap_apply, solCone_eq_zero_of_not_mem (by norm_num)
          (Set.disjoint_right.mp disjoint_twoFlap_sectors hy), zero_add, rotSolCone_apply]
    rw [hev.eq_of_nhds, (laplacian_congr_nhds hev).eq_of_nhds]
    exact laplacian_rotSolCone (by norm_num) h2

/-- Starting angle `θ_n = π (1 - (1 / 2)^n)` of the `n`-th flap in the countable-flap
superposition. -/
noncomputable def countableFlapAngle (n : ℕ) : ℝ :=
  Real.pi * (1 - (1 / 2 : ℝ) ^ n)

/-- Definitional unfolding of `countableFlapAngle`. -/
theorem countableFlapAngle_def (n : ℕ) :
    countableFlapAngle n = Real.pi * (1 - (1 / 2 : ℝ) ^ n) := by rfl

/-- Pointwise evaluation of `countableFlapAngle`. -/
@[simp] theorem countableFlapAngle_apply (n : ℕ) :
    countableFlapAngle n = Real.pi * (1 - (1 / 2 : ℝ) ^ n) := by rfl

/-- Negative parameter `c_n = -1 / tan(π / 2^{n + 2})` of the `n`-th flap. -/
noncomputable def countableFlapC (n : ℕ) : ℝ :=
  -(1 / Real.tan (Real.pi / 2 ^ (n + 2)))

/-- Definitional unfolding of `countableFlapC`. -/
theorem countableFlapC_def (n : ℕ) :
    countableFlapC n = -(1 / Real.tan (Real.pi / 2 ^ (n + 2))) := by rfl

/-- Pointwise evaluation of `countableFlapC`. -/
@[simp] theorem countableFlapC_apply (n : ℕ) :
    countableFlapC n = -(1 / Real.tan (Real.pi / 2 ^ (n + 2))) := by rfl

private lemma pi_div_pow_two_mem (k : ℕ) (hk : 2 ≤ k) :
    Real.pi / (2 : ℝ) ^ k ∈ Ioo 0 (Real.pi / 2) := by
  have h2k : (2 : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast (by
      have h4 : 4 ≤ 2 ^ k := Nat.le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
      omega : 2 < 2 ^ k)
  exact ⟨div_pos Real.pi_pos (by positivity), div_lt_div_of_pos_left Real.pi_pos zero_lt_two h2k⟩

/-- Strict negativity `countableFlapC n < 0` for all `n : ℕ`. -/
theorem countableFlapC_neg (n : ℕ) : countableFlapC n < 0 := by
  have hmem := pi_div_pow_two_mem (n + 2) (by omega)
  rw [countableFlapC_apply]
  exact neg_lt_zero.mpr (one_div_pos.mpr (Real.tan_pos_of_pos_of_lt_pi_div_two hmem.1 hmem.2))

/-- Angular opening `coneOpening (countableFlapC n) = π / 2^{n + 1}` for all `n : ℕ`. -/
theorem coneOpening_countableFlapC (n : ℕ) :
    coneOpening (countableFlapC n) = Real.pi / 2 ^ (n + 1) := by
  have hmem := pi_div_pow_two_mem (n + 2) (by omega)
  have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  rw [coneOpening_neg (countableFlapC_neg n), countableFlapC_apply, div_neg, one_div_div, div_one,
    Real.arctan_neg, Real.arctan_tan (by linarith [hmem.1, Real.pi_pos]) hmem.2,
    show n + 2 = (n + 1) + 1 by rfl, pow_succ]
  field_simp [h2]

/-- Exact tiling identity `countableFlapAngle n + coneOpening (countableFlapC n) =
countableFlapAngle (n + 1)`. -/
theorem countableFlapAngle_add_opening (n : ℕ) :
    countableFlapAngle n + coneOpening (countableFlapC n) = countableFlapAngle (n + 1) := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [countableFlapAngle_apply, coneOpening_countableFlapC, countableFlapAngle_apply,
    pow_succ, pow_succ, one_div_pow]
  field_simp [h2]; ring

private lemma countableFlapAngle_nonneg (n : ℕ) : 0 ≤ countableFlapAngle n :=
  mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))

private lemma countableFlapAngle_lt_pi (n : ℕ) : countableFlapAngle n < Real.pi := by
  rw [countableFlapAngle_apply]; have : 0 < (1 / 2 : ℝ) ^ n := by positivity
  nlinarith [Real.pi_pos]

private lemma countableFlapAngle_strictMono : StrictMono countableFlapAngle := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [← countableFlapAngle_add_opening n, coneOpening_countableFlapC]
  linarith [div_pos Real.pi_pos (by positivity : (0 : ℝ) < 2 ^ (n + 1))]

/-- Pairwise disjointness of the open flaps `polarSector (countableFlapAngle n)
(countableFlapAngle (n + 1))`. -/
theorem pairwise_disjoint_countableFlapSectors :
    Pairwise fun m n ↦ Disjoint
      (polarSector (countableFlapAngle m) (countableFlapAngle (m + 1)))
      (polarSector (countableFlapAngle n) (countableFlapAngle (n + 1))) := by
  intro m n hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact polarSector_disjoint (countableFlapAngle_strictMono.monotone (Nat.succ_le_of_lt hlt))
      (by linarith [countableFlapAngle_lt_pi (n + 1), countableFlapAngle_nonneg m, Real.pi_pos])
  · exact (polarSector_disjoint (countableFlapAngle_strictMono.monotone (Nat.succ_le_of_lt hgt))
      (by linarith [countableFlapAngle_lt_pi (m + 1), countableFlapAngle_nonneg n,
        Real.pi_pos])).symm

/-- Countable-flap superposition `∑' n, rotSolCone (countableFlapAngle n) (countableFlapC n) x`
for `a = 1 / 2, γ = -2`. -/
noncomputable def solCountableFlap (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑' n : ℕ, rotSolCone (countableFlapAngle n) (countableFlapC n) x

/-- Definitional unfolding of `solCountableFlap`. -/
theorem solCountableFlap_def :
    solCountableFlap =
      fun x ↦ ∑' n : ℕ, rotSolCone (countableFlapAngle n) (countableFlapC n) x := by rfl

/-- Pointwise evaluation of `solCountableFlap`. -/
@[simp] theorem solCountableFlap_apply (x : EuclideanSpace ℝ (Fin 2)) :
    solCountableFlap x =
      ∑' n : ℕ, rotSolCone (countableFlapAngle n) (countableFlapC n) x := by rfl

private lemma rotSolCone_countable_eq_zero_of_not_mem {n : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ polarSector (countableFlapAngle n) (countableFlapAngle (n + 1))) :
    rotSolCone (countableFlapAngle n) (countableFlapC n) x = 0 :=
  rotSolCone_eq_zero_of_not_mem (countableFlapC_neg n).ne (countableFlapAngle_add_opening n ▸ hx)

/-- On each `n`-th open flap, `solCountableFlap x` reduces to the single `n`-th term. -/
theorem solCountableFlap_eq_rotSolCone_of_mem {n : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ polarSector (countableFlapAngle n) (countableFlapAngle (n + 1))) :
    solCountableFlap x = rotSolCone (countableFlapAngle n) (countableFlapC n) x :=
  tsum_eq_single n fun _ hm ↦ rotSolCone_countable_eq_zero_of_not_mem
    ((Set.disjoint_right.mp (pairwise_disjoint_countableFlapSectors hm)) hx)

/-- Outside the union of all open flaps, `solCountableFlap x = 0`. -/
theorem solCountableFlap_eq_zero_of_not_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ n : ℕ, x ∉ polarSector (countableFlapAngle n) (countableFlapAngle (n + 1))) :
    solCountableFlap x = 0 := by
  rw [solCountableFlap_apply]; simp_rw [fun n ↦ rotSolCone_countable_eq_zero_of_not_mem (hx n)]
  exact tsum_zero

private lemma countableFlap_term_bound (n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball 0 R) :
    ‖rotSolCone (countableFlapAngle n) (countableFlapC n) x‖ ≤
      (2 : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt R * (1 / Real.sqrt 2) ^ n := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  rw [Real.norm_of_nonneg (rotSolCone_nonneg _ _ _)]
  by_cases hmem : x ∈ polarSector (countableFlapAngle n) (countableFlapAngle (n + 1))
  · rcases mem_polarSector.mp hmem with ⟨r, hr, θ, _, rfl⟩
    have hr_le : r ≤ R := by simpa [norm_polarPoint hr.le] using hx.le
    let φ : ℝ := θ - countableFlapAngle n
    let c : ℝ := countableFlapC n
    let α : ℝ := Real.pi / 2 ^ (n + 2)
    have hrot_eq : rotSolCone (countableFlapAngle n) c (polarPoint r θ) =
        (2 : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (max 0 (r * (Real.sin φ + c * (1 - Real.cos φ)))) := by
      rw [rotSolCone_apply, rot2D_polarPoint, solCone_apply, polarPoint_apply_one,
        polarPoint_apply_zero, norm_polarPoint hr.le, show θ + -countableFlapAngle n = φ by ring,
        show r * Real.sin φ - c * (r * Real.cos φ) + c * r =
          r * (Real.sin φ + c * (1 - Real.cos φ)) by ring]
    have hcs : Real.sin φ - c * Real.cos φ ≤ Real.sqrt (c ^ 2 + 1) := by
      calc Real.sin φ - c * Real.cos φ ≤ |Real.sin φ - c * Real.cos φ| := le_abs_self _
        _ = Real.sqrt ((Real.sin φ - c * Real.cos φ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (c ^ 2 + 1) := Real.sqrt_le_sqrt <| by
          have := Real.sin_sq_add_cos_sq φ; nlinarith [sq_nonneg (c * Real.sin φ + Real.cos φ)]
    have hα_mem : α ∈ Ioo 0 (Real.pi / 2) := pi_div_pow_two_mem (n + 2) (by omega)
    have hsinα : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα_mem.1 (by linarith [hα_mem.2, Real.pi_pos])
    have hc_eq : c = -Real.cos α / Real.sin α := by
      dsimp [c]; rw [countableFlapC_apply, Real.tan_eq_sin_div_cos, one_div_div]; ring
    have hsqrt_c : Real.sqrt (c ^ 2 + 1) = 1 / Real.sin α := by
      rw [hc_eq, div_pow, neg_sq, div_add_one (pow_ne_zero 2 hsinα.ne'),
        Real.cos_sq_add_sin_sq α, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hsinα.le]
    have htrig_id : c + Real.sqrt (c ^ 2 + 1) = Real.tan (α / 2) := by
      rw [hsqrt_c, hc_eq, show -Real.cos α / Real.sin α + 1 / Real.sin α =
          (1 - Real.cos α) / Real.sin α by ring, Real.tan_eq_sin_div_cos]
      have hsin_eq : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
        simpa [show 2 * (α / 2) = α by ring] using Real.sin_two_mul (α / 2)
      have hcos_eq : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
        have := Real.cos_two_mul' (α / 2); have hsc := Real.sin_sq_add_cos_sq (α / 2)
        rw [show 2 * (α / 2) = α by ring] at this; linarith
      have hch := (Real.cos_pos_of_mem_Ioo (x := α / 2)
        ⟨by linarith [hα_mem.1, Real.pi_pos], by linarith [hα_mem.2, Real.pi_pos]⟩).ne'
      have hsh := (Real.sin_pos_of_pos_of_lt_pi (x := α / 2) (by linarith [hα_mem.1])
        (by linarith [hα_mem.2, Real.pi_pos])).ne'
      rw [hsin_eq, hcos_eq]; field_simp [hch, hsh]
    have htan_le : Real.tan (α / 2) ≤ (1 / 2 : ℝ) ^ n := by
      have hcos_ge : 1 / 2 ≤ Real.cos (α / 2) := by
        have hle : α / 2 ≤ Real.pi / 3 := by linarith [hα_mem.2, Real.pi_pos]
        simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [hα_mem.1], by linarith [hle, Real.pi_pos]⟩
          ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
      rw [Real.tan_eq_sin_div_cos]
      calc Real.sin (α / 2) / Real.cos (α / 2) ≤ (α / 2) / (1 / 2) :=
            div_le_div₀ (by linarith [hα_mem.1]) (Real.sin_le (by linarith [hα_mem.1]))
              (by norm_num) hcos_ge
        _ = (Real.pi / 4) * (1 / 2 : ℝ) ^ n := by
            have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
            dsimp [α]; rw [pow_add, pow_two, one_div_pow]; field_simp [h2n]; ring
        _ ≤ 1 * (1 / 2 : ℝ) ^ n := by gcongr; linarith [Real.pi_le_four]
        _ = (1 / 2 : ℝ) ^ n := one_mul _
    have hmax_le : max 0 (r * (Real.sin φ + c * (1 - Real.cos φ))) ≤ R * (1 / 2 : ℝ) ^ n := by
      refine max_le (by positivity) ?_
      rcases le_total 0 (Real.sin φ + c * (1 - Real.cos φ)) with hnn | hnp
      · exact mul_le_mul hr_le (by linarith [hcs, htrig_id, htan_le]) hnn hR
      · exact (mul_nonpos_of_nonneg_of_nonpos hr.le hnp).trans (by positivity)
    have hsqrt_pow : ∀ m : ℕ, Real.sqrt ((1 / 2 : ℝ) ^ m) = (1 / Real.sqrt 2) ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ, Real.sqrt_div zero_le_one,
            Real.sqrt_one]
    rw [hrot_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
    calc Real.sqrt (max 0 (r * (Real.sin φ + c * (1 - Real.cos φ))))
        ≤ Real.sqrt (R * (1 / 2 : ℝ) ^ n) := Real.sqrt_le_sqrt hmax_le
      _ = Real.sqrt R * (1 / Real.sqrt 2) ^ n := by rw [Real.sqrt_mul hR, hsqrt_pow]
  · rw [rotSolCone_countable_eq_zero_of_not_mem hmem]; positivity

/-- Global continuity of `solCountableFlap` on `ℝ²`. -/
theorem continuous_solCountableFlap : Continuous solCountableFlap := by
  rw [continuous_iff_continuousAt]; intro x
  let R : ℝ := ‖x‖ + 1
  have hcon : ContinuousOn solCountableFlap (Metric.ball 0 R) := by
    refine continuousOn_tsum (fun n ↦ (continuous_rotSolCone _ _).continuousOn) ?_
      fun n _ hy ↦ countableFlap_term_bound n (by positivity : 0 ≤ R) hy
    have hq : (1 / Real.sqrt 2 : ℝ) < 1 := (div_lt_one (Real.sqrt_pos.mpr zero_lt_two)).mpr
      (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two)
    exact (summable_geometric_of_lt_one (by positivity) hq).mul_left _
  exact hcon.continuousAt (isOpen_ball.mem_nhds (by simp [R, Metric.mem_ball, dist_zero_right]))

/-- Nonnegativity of `solCountableFlap` on `ℝ²`. -/
theorem solCountableFlap_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ solCountableFlap x :=
  tsum_nonneg fun _ ↦ rotSolCone_nonneg _ _ _

/-- Positive `(1 / 2)`-homogeneity of `solCountableFlap`. -/
theorem solCountableFlap_smul {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin 2)) :
    solCountableFlap (r • x) = r ^ (1 / 2 : ℝ) * solCountableFlap x := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have h0 : solCountableFlap 0 = 0 := solCountableFlap_eq_zero_of_not_mem fun n hmem ↦ by
      rcases mem_polarSector.mp hmem with ⟨s, hs, θ, _, h⟩
      have hn := congrArg norm h
      rw [norm_zero, norm_polarPoint hs.le] at hn; linarith
    rw [zero_smul, h0, Real.zero_rpow (by norm_num), zero_mul]
  · by_cases hex : ∃ n : ℕ, x ∈ polarSector (countableFlapAngle n) (countableFlapAngle (n + 1))
    · obtain ⟨n, hn⟩ := hex
      have hsm : r • x ∈ polarSector (countableFlapAngle n) (countableFlapAngle (n + 1)) := by
        rcases mem_polarSector.mp hn with ⟨s, hs, θ, hθ, rfl⟩
        exact mem_polarSector.mpr ⟨r * s, mul_pos hr_pos hs, θ, hθ, by
          ext i; fin_cases i <;> simp [polarPoint_apply_zero, polarPoint_apply_one] <;> ring⟩
      rw [solCountableFlap_eq_rotSolCone_of_mem hsm, solCountableFlap_eq_rotSolCone_of_mem hn,
        rotSolCone_smul _ _ hr]
    · push Not at hex
      have hsm : ∀ n : ℕ,
          r • x ∉ polarSector (countableFlapAngle n) (countableFlapAngle (n + 1)) := by
        intro n hmem; apply hex n
        rcases mem_polarSector.mp hmem with ⟨s, hs, θ, hθ, hpol⟩
        rw [show x = r⁻¹ • (r • x) by rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul], hpol]
        exact mem_polarSector.mpr ⟨r⁻¹ * s, mul_pos (inv_pos.mpr hr_pos) hs, θ, hθ, by
          ext i; fin_cases i <;> simp [polarPoint_apply_zero, polarPoint_apply_one] <;> ring⟩
      rw [solCountableFlap_eq_zero_of_not_mem hsm, solCountableFlap_eq_zero_of_not_mem hex,
        mul_zero]

/-- Nontriviality of `solCountableFlap`. -/
theorem solCountableFlap_nontrivial : ∃ x, solCountableFlap x ≠ 0 := by
  let θ := (countableFlapAngle 0 + countableFlapAngle 1) / 2
  have hlt : countableFlapAngle 0 < countableFlapAngle 1 :=
    countableFlapAngle_strictMono zero_lt_one
  have hmem : polarPoint 1 θ ∈ polarSector (countableFlapAngle 0) (countableFlapAngle 1) :=
    mem_polarSector.mpr
      ⟨1, zero_lt_one, θ, ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩, rfl⟩
  refine ⟨polarPoint 1 θ, ?_⟩
  rw [solCountableFlap_eq_rotSolCone_of_mem hmem]
  have he := Set.ext_iff.mp (pos_set_rotSolCone (θ₀ := countableFlapAngle 0)
    (countableFlapC_neg 0).ne) (polarPoint 1 θ)
  rw [countableFlapAngle_add_opening 0] at he; exact (he.mpr hmem).ne'

/-- Positivity set `{x | 0 < solCountableFlap x}` as the countable union of pairwise disjoint
acute flaps in `(0, π)`. -/
theorem pos_set_solCountableFlap :
    {x : EuclideanSpace ℝ (Fin 2) | 0 < solCountableFlap x} =
      ⋃ n : ℕ, polarSector (countableFlapAngle n) (countableFlapAngle (n + 1)) := by
  ext x; rw [mem_ofPred_eq, mem_iUnion]; constructor
  · intro h; by_contra! hnot
    rw [solCountableFlap_eq_zero_of_not_mem hnot] at h; exact lt_irrefl 0 h
  · rintro ⟨n, hn⟩
    rw [solCountableFlap_eq_rotSolCone_of_mem hn]
    have he := Set.ext_iff.mp (pos_set_rotSolCone (θ₀ := countableFlapAngle n)
      (countableFlapC_neg n).ne) x
    rw [countableFlapAngle_add_opening n] at he; exact he.mpr hn

/-- PDE satisfaction `Δ solCountableFlap x = (-2) * solCountableFlap x ^ (-3)` on
`{x | 0 < solCountableFlap x}`. -/
theorem laplacian_solCountableFlap {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 < solCountableFlap y}) :
    Δ solCountableFlap x = (-2 : ℝ) * solCountableFlap x ^ (-3 : ℝ) := by
  rw [pos_set_solCountableFlap, mem_iUnion] at hx
  obtain ⟨n, hn⟩ := hx
  have hev : solCountableFlap =ᶠ[𝓝 x] rotSolCone (countableFlapAngle n) (countableFlapC n) :=
    Filter.eventually_of_mem ((isOpen_polarSector _ _).mem_nhds hn)
      fun _ hy ↦ solCountableFlap_eq_rotSolCone_of_mem hy
  rw [hev.eq_of_nhds, (laplacian_congr_nhds hev).eq_of_nhds]
  exact laplacian_rotSolCone (countableFlapC_neg n).ne (countableFlapAngle_add_opening n ▸ hn)

/-! ### Global Counterexample Profiles (`solEllipticExample`, `solAsymmetricHalfPlanes`) -/

/-- Non-radial homogeneous elliptic profile `(3 x₁² + x₂²) / 8` for `a = 2, γ = 1` solving
`Δ u = 1` globally on `ℝ²` and satisfying `u^{1/2} ∈ C^n` away from `0` for every `n : ℕ`. -/
noncomputable def solEllipticExample (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 * x 0 ^ 2 + x 1 ^ 2) / 8

/-- Definitional unfolding of `solEllipticExample`. -/
theorem solEllipticExample_def :
    solEllipticExample = fun x : EuclideanSpace ℝ (Fin 2) ↦ (3 * x 0 ^ 2 + x 1 ^ 2) / 8 := by rfl

/-- Pointwise evaluation of `solEllipticExample`. -/
@[simp] theorem solEllipticExample_apply (x : EuclideanSpace ℝ (Fin 2)) :
    solEllipticExample x = (3 * x 0 ^ 2 + x 1 ^ 2) / 8 := by rfl

/-- Smoothness `ContDiff ℝ ∞` of `solEllipticExample` on `ℝ²`. -/
theorem contDiff_solEllipticExample : ContDiff ℝ ∞ solEllipticExample :=
  ((contDiff_const.mul ((contDiff_coord 0).pow 2)).add ((contDiff_coord 1).pow 2)).div_const 8

/-- Continuity of `solEllipticExample` on `ℝ²`. -/
theorem continuous_solEllipticExample : Continuous solEllipticExample :=
  contDiff_solEllipticExample.continuous

/-- Nonnegativity of `solEllipticExample` on `ℝ²`. -/
theorem solEllipticExample_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ solEllipticExample x := by
  rw [solEllipticExample_apply]; positivity

/-- Positive `2`-homogeneity of `solEllipticExample`. -/
theorem solEllipticExample_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    solEllipticExample (r • x) = r ^ (2 : ℝ) * solEllipticExample x := by
  rw [solEllipticExample_apply, solEllipticExample_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, Real.rpow_two]; ring

/-- Positivity set `{x | 0 < solEllipticExample x} = {0}ᶜ`. -/
theorem pos_set_solEllipticExample :
    {x : EuclideanSpace ℝ (Fin 2) | 0 < solEllipticExample x} = ({0} : Set _)ᶜ := by
  ext x; simp only [mem_ofPred_eq, solEllipticExample_apply, mem_compl_iff, mem_singleton_iff]
  constructor
  · intro h hx; subst hx; norm_num at h
  · intro hx
    rcases (by by_contra! hboth; exact hx (vec2_ext hboth.1 hboth.2) :
        x 0 ≠ 0 ∨ x 1 ≠ 0) with h0 | h1
    · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (x 1)]
    · have := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg (x 0)]

/-- PDE satisfaction `Δ solEllipticExample x = 1 * solEllipticExample x ^ (1 - 1)` on `{0}ᶜ`. -/
theorem laplacian_solEllipticExample {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) :
    Δ solEllipticExample x = (1 : ℝ) * solEllipticExample x ^ ((1 : ℝ) - 1) := by
  have heq : solEllipticExample =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (3 / 8) * y 0 ^ 2 + 0 * y 0 * y 1 + (1 / 8) * y 1 ^ 2 := by
    ext y; simp [solEllipticExample_apply]; ring
  have hpos : 0 < solEllipticExample x := (Set.ext_iff.mp pos_set_solEllipticExample x).mpr hx
  rw [Real.rpow_sub hpos, Real.rpow_one, div_self hpos.ne', mul_one, heq, laplacian_quad2D]
  norm_num

/-- Higher regularity `solEllipticExample^{1 / 2} ∈ C^n(\overline{S})` for every `n : ℕ` on every
connected component `S` of `(B_2 \ B_{1/2}) ∩ {u > 0}`. -/
theorem isFracContDiffOn_solEllipticExample_nat {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < solEllipticExample x})
    (n : ℕ) :
    IsFracContDiffOn (n : ℝ) (fun x ↦ solEllipticExample x ^ (1 / 2 : ℝ))
      (closure (connectedComponentIn
        ((Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < solEllipticExample x}) x₀)) := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2 \ Metric.ball 0 (1 / 2)
  have hA_eq : A ∩ {x | 0 < solEllipticExample x} = A := by
    rw [pos_set_solEllipticExample]
    exact inter_eq_left.mpr fun x ⟨_, hx1⟩ h0 ↦ by subst h0; simp [Metric.mem_ball] at hx1
  have hA_img : (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) '' (Ico (1 / 2) 2 ×ˢ Set.univ) = A := by
    ext x; constructor
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, _⟩, rfl⟩
      exact ⟨by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint (by linarith : 0 ≤ r)]
          using hr2,
        by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint (by linarith : 0 ≤ r)]
          using hr1⟩
    · rintro ⟨hx2, hx1⟩; simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx1 hx2
      obtain ⟨θ, hθ⟩ := exists_polarPoint x; exact ⟨⟨‖x‖, θ⟩, ⟨⟨hx1, hx2⟩, trivial⟩, hθ⟩
  have hA_pre : IsPreconnected A := by
    rw [← hA_img]
    exact ((convex_Ico (1 / 2 : ℝ) 2).isPreconnected.prod convex_univ.isPreconnected).image _
      continuous_polarPoint.continuousOn
  rw [hA_eq, hA_pre.connectedComponentIn hx₀.1]
  have hsub : closure A ⊆ ({0} : Set _)ᶜ := by
    have hcl : closure A ⊆ Metric.closedBall 0 2 \ Metric.ball 0 (1 / 2) :=
      closure_minimal (fun x hx ↦ ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩)
        (isClosed_closedBall.sdiff isOpen_ball)
    intro x hx h0; subst h0; have := (hcl hx).2; simp [Metric.mem_ball] at this
  have hcd : ContDiffOn ℝ ∞ (fun x ↦ solEllipticExample x ^ (1 / 2 : ℝ)) ({0} : Set _)ᶜ :=
    contDiff_solEllipticExample.contDiffOn.rpow_const_of_ne fun x hx ↦
      ((Set.ext_iff.mp pos_set_solEllipticExample x).mpr hx).ne'
  exact isFracContDiffOn_natCast.mpr ((contDiffOn_infty.mp hcd n).mono hsub)

/-- Non-radiality of `solEllipticExample`: `u(1, 0) ≠ u(0, 1)`. -/
theorem not_radial_solEllipticExample :
    solEllipticExample (vec2 1 0) ≠ solEllipticExample (vec2 0 1) := by
  simp [solEllipticExample_apply]; norm_num

/-- Asymmetric two-half-plane profile `solHalfPlane a x + 2^a solHalfPlane a (refl2D x)`. -/
noncomputable def solAsymmetricHalfPlanes (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  solHalfPlane a x + 2 ^ a * solHalfPlane a (refl2D x)

/-- Definitional unfolding of `solAsymmetricHalfPlanes`. -/
theorem solAsymmetricHalfPlanes_def (a : ℝ) :
    solAsymmetricHalfPlanes a =
      fun x ↦ solHalfPlane a x + 2 ^ a * solHalfPlane a (refl2D x) := by rfl

/-- Pointwise evaluation of `solAsymmetricHalfPlanes`. -/
@[simp] theorem solAsymmetricHalfPlanes_apply (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    solAsymmetricHalfPlanes a x = solHalfPlane a x + 2 ^ a * solHalfPlane a (refl2D x) := by rfl

/-- Continuity of `solAsymmetricHalfPlanes a` on `ℝ²` for `a ≥ 0`. -/
theorem continuous_solAsymmetricHalfPlanes {a : ℝ} (ha : 0 ≤ a) :
    Continuous (solAsymmetricHalfPlanes a) :=
  (continuous_solHalfPlane ha).add
    (continuous_const.mul ((continuous_solHalfPlane ha).comp refl2D.continuous))

/-- Nonnegativity of `solAsymmetricHalfPlanes a` on `ℝ²` for `a ≥ 0`. -/
theorem solAsymmetricHalfPlanes_nonneg {a : ℝ} (ha : 0 ≤ a) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ solAsymmetricHalfPlanes a x :=
  add_nonneg (solHalfPlane_nonneg ha x)
    (mul_nonneg (Real.rpow_nonneg zero_le_two a) (solHalfPlane_nonneg ha _))

/-- Positive `a`-homogeneity of `solAsymmetricHalfPlanes a`. -/
theorem solAsymmetricHalfPlanes_smul (a : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    solAsymmetricHalfPlanes a (r • x) = r ^ a * solAsymmetricHalfPlanes a x := by
  rw [solAsymmetricHalfPlanes_apply, solAsymmetricHalfPlanes_apply, map_smul,
    solHalfPlane_smul a hr, solHalfPlane_smul a hr]; ring

/-- Nontriviality of `solAsymmetricHalfPlanes a` for `a > 0`. -/
theorem solAsymmetricHalfPlanes_nontrivial {a : ℝ} (ha : 0 < a) :
    ∃ x, solAsymmetricHalfPlanes a x ≠ 0 := by
  refine ⟨vec2 0 1, ne_of_gt ?_⟩
  have h1 : 0 < solHalfPlane a (vec2 0 1) := by
    rw [solHalfPlane_apply, vec2_apply_one, max_eq_right zero_le_one, Real.one_rpow, mul_one]
    exact div_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos ha _)
  have h2 := mul_nonneg (Real.rpow_nonneg zero_le_two a)
    (solHalfPlane_nonneg ha.le (refl2D (vec2 0 1)))
  rw [solAsymmetricHalfPlanes_apply]; linarith

/-- Positivity set `{x | 0 < solAsymmetricHalfPlanes a x} = {x | x 1 ≠ 0}` for `a > 0`. -/
theorem pos_set_solAsymmetricHalfPlanes {a : ℝ} (ha : 0 < a) :
    {x : EuclideanSpace ℝ (Fin 2) | 0 < solAsymmetricHalfPlanes a x} = {x | x 1 ≠ 0} := by
  ext x
  have hpos1 : 0 < solHalfPlane a x ↔ 0 < x 1 := by
    simpa [mem_ofPred_eq] using Set.ext_iff.mp (pos_set_solHalfPlane ha) x
  have hpos2 : 0 < solHalfPlane a (refl2D x) ↔ x 1 < 0 := by
    simpa [mem_ofPred_eq, refl2D_apply_one, neg_pos] using
      Set.ext_iff.mp (pos_set_solHalfPlane ha) (refl2D x)
  rw [mem_ofPred_eq, mem_ofPred_eq, solAsymmetricHalfPlanes_apply]
  have hn1 := solHalfPlane_nonneg ha.le x
  have hn2 := mul_nonneg (Real.rpow_nonneg zero_le_two a) (solHalfPlane_nonneg ha.le (refl2D x))
  constructor
  · intro h hx1
    simp [solHalfPlane_apply, refl2D_apply_one, hx1, Real.zero_rpow ha.ne'] at h
  · intro hx1; rcases lt_or_gt_of_ne hx1 with hneg | hpos
    · exact add_pos_of_nonneg_of_pos hn1
        (mul_pos (Real.rpow_pos_of_pos zero_lt_two a) (hpos2.mpr hneg))
    · exact add_pos_of_pos_of_nonneg (hpos1.mpr hpos) hn2

/-- PDE satisfaction on the upper half-plane `{x | 0 < x 1}` for `solAsymmetricHalfPlanes a`. -/
theorem laplacian_solAsymmetricHalfPlanes_upper {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1}) :
    let γ := 2 * (a - 1) / a
    Δ (solAsymmetricHalfPlanes a) x = γ * solAsymmetricHalfPlanes a x ^ (γ - 1) := by
  intro γ
  have hup_open : IsOpen {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hev : solAsymmetricHalfPlanes a =ᶠ[𝓝 x] solHalfPlane a := by
    filter_upwards [hup_open.mem_nhds hx] with y hy
    have hy' : 0 < y 1 := mem_ofPred_eq.mp hy
    simp [solAsymmetricHalfPlanes_apply, solHalfPlane_apply, refl2D_apply_one,
      max_eq_left (neg_nonpos.mpr hy'.le), Real.zero_rpow ha.ne']
  rw [hev.eq_of_nhds, (laplacian_congr_nhds hev).eq_of_nhds]; exact laplacian_solHalfPlane ha hx

/-- Higher regularity `solAsymmetricHalfPlanes^{1 / a} ∈ C^n(\overline{S})` for every `n : ℕ`
on every connected component `S` of `(B_2 \ B_{1/2}) ∩ {u > 0}`. -/
theorem isFracContDiffOn_solAsymmetricHalfPlanes_nat {a : ℝ} (ha : 0 < a)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩
      {x | 0 < solAsymmetricHalfPlanes a x})
    (n : ℕ) :
    IsFracContDiffOn (n : ℝ) (fun x ↦ solAsymmetricHalfPlanes a x ^ (1 / a))
      (closure (connectedComponentIn
        ((Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩
          {x | 0 < solAsymmetricHalfPlanes a x}) x₀)) := by
  let F := (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩
    {x | 0 < solAsymmetricHalfPlanes a x}
  have hx₀_ne : x₀ 1 ≠ 0 := (Set.ext_iff.mp (pos_set_solAsymmetricHalfPlanes ha) x₀).mp hx₀.2
  have hU_open : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hV_open : IsOpen {x : EuclideanSpace ℝ (Fin 2) | x 1 < 0} :=
    isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
  have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} {x | x 1 < 0} :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ lt_asymm (mem_ofPred_eq.mp h1) (mem_ofPred_eq.mp h2)
  have hcov : connectedComponentIn F x₀ ⊆
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} ∪ {x | x 1 < 0} := fun x hx ↦
    (lt_or_gt_of_ne ((Set.ext_iff.mp (pos_set_solAsymmetricHalfPlanes ha) x).mp
      (connectedComponentIn_subset F x₀ hx).2)).symm
  have hrpow_base (y : ℝ) (hy : 0 ≤ y) :
      ((2 ^ (a / 2) / a ^ a) * y ^ a) ^ (1 / a) = (Real.sqrt 2 / a) * y := by
    rw [Real.mul_rpow (div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha.le _))
        (Real.rpow_nonneg hy _),
      Real.div_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha.le _),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul ha.le, ← Real.rpow_mul hy,
      mul_one_div_cancel ha.ne', Real.rpow_one, Real.rpow_one,
      show a / 2 * (1 / a) = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow]
  have hfinish (c : ℝ) (heq : EqOn (fun x ↦ solAsymmetricHalfPlanes a x ^ (1 / a))
      (fun x ↦ c * x 1) (closure (connectedComponentIn F x₀))) :
      IsFracContDiffOn (n : ℝ) (fun x ↦ solAsymmetricHalfPlanes a x ^ (1 / a))
        (closure (connectedComponentIn F x₀)) := by
    have hg : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ c * x 1) :=
      contDiff_const.mul (contDiff_coord 1)
    exact isFracContDiffOn_natCast.mpr
      (((contDiffOn_infty.mp hg.contDiffOn n).mono (subset_univ _)).congr heq)
  rcases lt_or_gt_of_ne hx₀_ne with hx_neg | hx_pos
  · have hcc := isPreconnected_connectedComponentIn.subset_right_of_subset_union hU_open hV_open
      hdisj hcov ⟨x₀, mem_connectedComponentIn hx₀, hx_neg⟩
    have hcl := closure_minimal (fun x (hx : x ∈ connectedComponentIn F x₀) ↦
      (mem_ofPred_eq.mp (hcc hx)).le)
      (isClosed_Iic.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
    refine hfinish (-(2 * Real.sqrt 2 / a)) fun x hx ↦ ?_
    have hx1 : x 1 ≤ 0 := mem_ofPred_eq.mp (hcl hx)
    dsimp only
    rw [solAsymmetricHalfPlanes_apply, solHalfPlane_apply, solHalfPlane_apply, refl2D_apply_one,
      max_eq_left hx1, Real.zero_rpow ha.ne', mul_zero, zero_add,
      max_eq_right (neg_nonneg.mpr hx1),
      Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (mul_nonneg (div_nonneg
        (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha.le _))
        (Real.rpow_nonneg (neg_nonneg.mpr hx1) _)),
      ← Real.rpow_mul zero_le_two, mul_one_div_cancel ha.ne', Real.rpow_one,
      hrpow_base (-x 1) (neg_nonneg.mpr hx1)]; ring
  · have hcc := isPreconnected_connectedComponentIn.subset_left_of_subset_union hU_open hV_open
      hdisj hcov ⟨x₀, mem_connectedComponentIn hx₀, hx_pos⟩
    have hcl := closure_minimal (fun x (hx : x ∈ connectedComponentIn F x₀) ↦
      (mem_ofPred_eq.mp (hcc hx)).le)
      (isClosed_Ici.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
    refine hfinish (Real.sqrt 2 / a) fun x hx ↦ ?_
    have hx1 : 0 ≤ x 1 := mem_ofPred_eq.mp (hcl hx)
    dsimp only
    rw [solAsymmetricHalfPlanes_apply, solHalfPlane_apply, solHalfPlane_apply, refl2D_apply_one,
      max_eq_left (neg_nonpos.mpr hx1), Real.zero_rpow ha.ne', mul_zero, mul_zero, add_zero,
      max_eq_right hx1, hrpow_base (x 1) hx1]

end Papers.arxiv_2203_11663
