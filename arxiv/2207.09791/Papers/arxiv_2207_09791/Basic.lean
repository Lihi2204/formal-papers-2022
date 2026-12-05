/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Gander, Hui Zhang, "Schwarz
   methods by domain truncation", arXiv:2207.09791v1, https://arxiv.org/abs/2207.09791, DOI:
   https://doi.org/10.1017/s0962492922000034. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RobinTransmission
public import PaperLib.Analysis.Variational.WeierstrassCounterexample
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundational PDE Setups, Variational Principles, Error Linearity, and Fourier Decoupling

Foundational PDE operators, domain and strip decompositions, variational principles, linearity of
Schwarz error systems, and vertical Fourier mode decoupling from Sections 1–3 of M. J. Gander and
H. Zhang (2022), *Schwarz methods by domain truncation* (`arXiv:2207.09791v1`), formalized under
standard Lean axioms.

## Main declarations

* Partials, elliptic ops & domains: `partialX`, `partialY`, `partialXX`, `partialYY`, `laplacian2D`,
  `ellipticOp`, `screenedLaplaceOp`, `helmholtzOp`, `helmholtzOp_eq_neg_ellipticOp`,
  `ellipticOp_ofReal`, `rectDomain`, `leftSubdomain`, `rightSubdomain`, `stripLeft`, `stripRight`,
  `stripWidth`, `stripSubdomain`, `stripRight_last`, `iUnion_stripInterval_eq_Icc`,
  `iUnion_stripSubdomain_eq_Icc_prod`, `SweepDirection`.
* Variational principles: `weierstrass_counterexample_section1`, `dirichlet1D_eulerLagrange_iff`,
  `dirichletEnergy2D`, `hasDerivAt_dirichletEnergy2D`,
  `hasDerivAt_dirichletEnergy2D_eq_neg_two_mul_integral_laplacian`.
* Boundary ops, error linearity & Fourier decoupling: `robinLeftOp`, `robinRightOp`,
  `ventcellLeftOp`, `ventcellRightOp`, `alternatingSchwarz_error_system`,
  `parallelSchwarz_interface_error`, `fourierFreq`, `fourierFreq_one_pos`, `fourierFreq_one_le`,
  `cosineMode`, `sineMode`, `ellipticOp_separated`, `ellipticOp_cosineMode`, `ellipticOp_sineMode`,
  `helmholtzOp_cosineMode`, `helmholtzOp_sineMode`, `partialY_cosineMode_zero`,
  `partialY_cosineMode_top`, `sineMode_top`, `ventcellTangential_cosineMode`,
  `ventcellRightOp_cosineMode`, `ventcellLeftOp_cosineMode`, `ellipticOp_cosineMode_eq_zero_iff`,
  `ellipticOp_sineMode_eq_zero_iff`, `fourierMode_decoupling_witness_positive`,
  `fourierMode_decoupling_witness_negative`, `stripSubdomain_cover_witness_positive`,
  `stripSubdomain_cover_witness_negative`.

## Source correspondence

Read against `paper.tex` (`arXiv:2207.09791v1`):
* Sec. 1, Weierstrass (lines
  156–184): `weierstrass_counterexample_section1`, `dirichlet1D_eulerLagrange_iff`,
  `dirichletEnergy2D`, `hasDerivAt_dirichletEnergy2D`,
  `hasDerivAt_dirichletEnergy2D_eq_neg_two_mul_integral_laplacian`.
* Sec. 1–2, `\label{SMDTerror}` (lines 194–239, 744–832):
  `rectDomain`, `leftSubdomain`, `rightSubdomain`, `ellipticOp`, `screenedLaplaceOp`, `robinLeftOp`,
  `robinRightOp`, `ventcellLeftOp`, `ventcellRightOp`, `alternatingSchwarz_error_system`,
  `parallelSchwarz_interface_error`.
* Sec. 2, line 1020,
  `\label{SMDTerrorFH}` (lines 837–871, 1230–1257): `fourierFreq`, `fourierFreq_one_le`,
  `cosineMode`, `sineMode`, `ellipticOp_cosineMode`, `ellipticOp_sineMode`, `helmholtzOp`,
  `helmholtzOp_cosineMode`, `helmholtzOp_sineMode`, `partialY_cosineMode_zero`,
  `partialY_cosineMode_top`, `sineMode_top`, `ventcellTangential_cosineMode`,
  `ventcellRightOp_cosineMode`, `ventcellLeftOp_cosineMode`, `ellipticOp_cosineMode_eq_zero_iff`,
  `ellipticOp_sineMode_eq_zero_iff`.
* Sec. 3, strip decomposition (lines 1842–1853): `stripLeft`, `stripRight`, `stripWidth`,
  `stripSubdomain`, `stripRight_last`, `iUnion_stripInterval_eq_Icc`,
  `iUnion_stripSubdomain_eq_Icc_prod`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_09791

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### 1. Planar Partial Derivatives, Elliptic Operators, and Domain Decompositions -/

section PartialAndElliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First partial derivative `∂_x u` of `u : ℝ × ℝ → E`. -/
noncomputable def partialX (u : ℝ × ℝ → E) (p : ℝ × ℝ) : E := deriv (fun x ↦ u (x, p.2)) p.1
/-- First partial derivative `∂_y u` of `u : ℝ × ℝ → E`. -/
noncomputable def partialY (u : ℝ × ℝ → E) (p : ℝ × ℝ) : E := deriv (fun y ↦ u (p.1, y)) p.2
/-- Second partial derivative `∂_xx u` of `u : ℝ × ℝ → E`. -/
noncomputable def partialXX (u : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  deriv (fun x ↦ partialX u (x, p.2)) p.1
/-- Second partial derivative `∂_yy u` of `u : ℝ × ℝ → E`. -/
noncomputable def partialYY (u : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  deriv (fun y ↦ partialY u (p.1, y)) p.2
/-- Two-dimensional Laplacian `Δ u = ∂_xx u + ∂_yy u`. -/
noncomputable def laplacian2D (u : ℝ × ℝ → E) (p : ℝ × ℝ) : E := partialXX u p + partialYY u p

theorem partialX_def (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialX u p = deriv (fun x ↦ u (x, p.2)) p.1 := rfl
theorem partialY_def (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialY u p = deriv (fun y ↦ u (p.1, y)) p.2 := rfl
theorem partialXX_def (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialXX u p = deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1 := rfl
theorem partialYY_def (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    partialYY u p = deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2 := rfl
theorem laplacian2D_def (u : ℝ × ℝ → E) (p : ℝ × ℝ) :
    laplacian2D u p = partialXX u p + partialYY u p := rfl

@[simp] theorem partialX_const (c : E) (p : ℝ × ℝ) : partialX (fun _ ↦ c) p = 0 := by
  simp [partialX_def]
@[simp] theorem partialY_const (c : E) (p : ℝ × ℝ) : partialY (fun _ ↦ c) p = 0 := by
  simp [partialY_def]
@[simp] theorem laplacian2D_const (c : E) (p : ℝ × ℝ) : laplacian2D (fun _ ↦ c) p = 0 := by
  simp [laplacian2D_def, partialXX_def, partialYY_def]

private lemma contDiffAt_sliceX {n : WithTop ℕ∞} {u : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ n u p) : ContDiffAt ℝ n (fun x ↦ u (x, p.2)) p.1 :=
  hu.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

private lemma contDiffAt_sliceY {n : WithTop ℕ∞} {u : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ n u p) : ContDiffAt ℝ n (fun y ↦ u (p.1, y)) p.2 :=
  hu.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)

private lemma contDiffAt_deriv_of_two {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (deriv f) x :=
  (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const

private lemma deriv_linear_comb_twice {f g : ℝ → E} {x : ℝ} (a b : ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun t ↦ a • f t + b • g t)) x =
      a • deriv (deriv f) x + b • deriv (deriv g) x := by
  have hev : deriv (fun t ↦ a • f t + b • g t) =ᶠ[𝓝 x]
      fun t ↦ a • deriv f t + b • deriv g t := by
    filter_upwards [(hf.eventually (by decide)).and (hg.eventually (by decide))] with t ⟨hft, hgt⟩
    exact (((hft.differentiableAt (by norm_num)).hasDerivAt.const_smul a).add
      ((hgt.differentiableAt (by norm_num)).hasDerivAt.const_smul b)).deriv
  rw [hev.deriv_eq]
  exact ((((contDiffAt_deriv_of_two hf).differentiableAt one_ne_zero).hasDerivAt.const_smul a).add
    (((contDiffAt_deriv_of_two hg).differentiableAt one_ne_zero).hasDerivAt.const_smul b)).deriv

private lemma contDiff_partialX {u : ℝ × ℝ → E} {n : ℕ} (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (partialX u) := by
  rw [show partialX u = fun p ↦ fderiv ℝ u p (1, 0) from funext fun p ↦
    ((hu.differentiable (by positivity) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv]
  exact (hu.fderiv_right le_rfl).clm_apply contDiff_const

private lemma contDiff_partialY {u : ℝ × ℝ → E} {n : ℕ} (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (partialY u) := by
  rw [show partialY u = fun p ↦ fderiv ℝ u p (0, 1) from funext fun p ↦
    ((hu.differentiable (by positivity) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv]
  exact (hu.fderiv_right le_rfl).clm_apply contDiff_const

/-- Linearity of `partialX` under subtraction for functions `C¹` at `p`. -/
theorem partialX_sub {u v : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 1 u p) (hv : ContDiffAt ℝ 1 v p) :
    partialX (fun q ↦ u q - v q) p = partialX u p - partialX v p :=
  deriv_sub ((contDiffAt_sliceX hu).differentiableAt one_ne_zero)
    ((contDiffAt_sliceX hv).differentiableAt one_ne_zero)

/-- Linearity of `partialYY` under subtraction for functions `C²` at `p`. -/
theorem partialYY_sub {u v : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    partialYY (fun q ↦ u q - v q) p = partialYY u p - partialYY v p := by
  rw [partialYY_def, partialYY_def, partialYY_def]
  simpa [sub_eq_add_neg] using
    deriv_linear_comb_twice (1 : ℝ) (-1 : ℝ) (contDiffAt_sliceY hu) (contDiffAt_sliceY hv)

/-- Additivity of `laplacian2D` for functions `C²` at `p`. -/
theorem laplacian2D_add {u v : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    laplacian2D (fun q ↦ u q + v q) p = laplacian2D u p + laplacian2D v p := by
  have hx := deriv_linear_comb_twice (1 : ℝ) (1 : ℝ) (contDiffAt_sliceX hu) (contDiffAt_sliceX hv)
  have hy := deriv_linear_comb_twice (1 : ℝ) (1 : ℝ) (contDiffAt_sliceY hu) (contDiffAt_sliceY hv)
  simp only [one_smul] at hx hy
  rw [laplacian2D_def, partialXX_def, partialYY_def, hx, hy, laplacian2D_def, laplacian2D_def,
    partialXX_def, partialXX_def, partialYY_def, partialYY_def]; abel

/-- Linearity of `laplacian2D` under subtraction for functions `C²` at `p`. -/
theorem laplacian2D_sub {u v : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    laplacian2D (fun q ↦ u q - v q) p = laplacian2D u p - laplacian2D v p := by
  have hxx : partialXX (fun q ↦ u q - v q) p = partialXX u p - partialXX v p := by
    rw [partialXX_def, partialXX_def, partialXX_def]
    simpa [sub_eq_add_neg] using
      deriv_linear_comb_twice (1 : ℝ) (-1 : ℝ) (contDiffAt_sliceX hu) (contDiffAt_sliceX hv)
  rw [laplacian2D_def, hxx, partialYY_sub hu hv, laplacian2D_def, laplacian2D_def]; abel

private lemma deriv_mul_const_complex (f : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    deriv (fun t ↦ f t * c) x = deriv f x * c := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (hf.hasDerivAt.mul_const c).deriv
  · rw [deriv_zero_of_not_differentiableAt hf, zero_mul]
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact deriv_zero_of_not_differentiableAt fun H ↦
        hf (by simpa [mul_inv_cancel_right₀ hc] using H.mul_const c⁻¹)

private lemma deriv_const_mul_complex (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun t ↦ c * f t) x = c * deriv f x := by
  rw [show (fun t ↦ c * f t) = fun t ↦ f t * c from funext fun _ ↦ mul_comm _ _,
    deriv_mul_const_complex, mul_comm]

/-- Complex 2D elliptic operator `(η - Δ) u`, covering screened Laplace (`η ≥ 0`) and Helmholtz
(`η = -ω^2`). -/
noncomputable def ellipticOp (η : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := η * u p - laplacian2D u p
/-- Real 2D screened Laplace operator `(η - Δ) u`. -/
noncomputable def screenedLaplaceOp (η : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  η * u p - laplacian2D u p
/-- Complex 2D Helmholtz operator `(Δ + ω^2) u`. -/
noncomputable def helmholtzOp (ω : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  laplacian2D u p + ω ^ 2 * u p

theorem ellipticOp_def (η : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    ellipticOp η u p = η * u p - laplacian2D u p := rfl
theorem screenedLaplaceOp_def (η : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    screenedLaplaceOp η u p = η * u p - laplacian2D u p := rfl
theorem helmholtzOp_def (ω : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    helmholtzOp ω u p = laplacian2D u p + ω ^ 2 * u p := rfl

/-- The Helmholtz operator `(Δ + ω^2) u` equals `-ellipticOp (-ω^2) u`. -/
theorem helmholtzOp_eq_neg_ellipticOp (ω : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    helmholtzOp ω u p = -ellipticOp (-(ω ^ 2)) u p := by rw [helmholtzOp_def, ellipticOp_def]; ring

/-- Real-to-complex bridge: `ellipticOp` on a real `C²` map coerces from `screenedLaplaceOp`. -/
theorem ellipticOp_ofReal (η : ℝ) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p) :
    ellipticOp (η : ℂ) (fun q ↦ (u q : ℂ)) p = (screenedLaplaceOp η u p : ℂ) := by
  have h1 : ∀ {f : ℝ → ℝ} {t : ℝ}, DifferentiableAt ℝ f t →
      deriv (fun s ↦ (f s : ℂ)) t = Complex.ofReal (deriv f t) := fun hf ↦ by
    simpa [Function.comp_def, Complex.real_smul] using
      (Complex.ofRealCLM.hasDerivAt.scomp _ hf.hasDerivAt).deriv
  have h2 : ∀ {f : ℝ → ℝ} {t : ℝ}, ContDiffAt ℝ 2 f t →
      deriv (deriv (fun s ↦ (f s : ℂ))) t = Complex.ofReal (deriv (deriv f) t) := by
    intro f t hf
    have hev : deriv (fun s ↦ (f s : ℂ)) =ᶠ[𝓝 t] fun s ↦ Complex.ofReal (deriv f s) := by
      filter_upwards [hf.eventually (by decide)] with s hs
      exact h1 (hs.differentiableAt (by norm_num))
    rw [hev.deriv_eq, h1 ((contDiffAt_deriv_of_two hf).differentiableAt one_ne_zero)]
  rw [ellipticOp_def, screenedLaplaceOp_def, laplacian2D_def, laplacian2D_def, partialXX_def,
    partialXX_def, partialYY_def, partialYY_def, h2 (contDiffAt_sliceX hu),
    h2 (contDiffAt_sliceY hu)]; push_cast; ring

/-- Additivity of `ellipticOp η` for complex-valued functions `C²` at `p`. -/
theorem ellipticOp_add (η : ℂ) {u v : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    ellipticOp η (fun q ↦ u q + v q) p = ellipticOp η u p + ellipticOp η v p := by
  rw [ellipticOp_def, ellipticOp_def, ellipticOp_def, laplacian2D_add hu hv]; ring

/-- Linearity of `ellipticOp η` under subtraction for complex-valued functions `C²` at `p`. -/
theorem ellipticOp_sub (η : ℂ) {u v : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    ellipticOp η (fun q ↦ u q - v q) p = ellipticOp η u p - ellipticOp η v p := by
  rw [ellipticOp_def, ellipticOp_def, ellipticOp_def, laplacian2D_sub hu hv]; ring

/-- Pointwise complex scalar homogeneity `ellipticOp η (c * u) p = c * ellipticOp η u p`. -/
theorem ellipticOp_const_mul (η c : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    ellipticOp η (fun q ↦ c * u q) p = c * ellipticOp η u p := by
  rw [ellipticOp_def, ellipticOp_def, laplacian2D_def, laplacian2D_def, partialXX_def,
    partialXX_def, partialYY_def, partialYY_def]; simp_rw [deriv_const_mul_complex]; ring

/-- Linearity of `screenedLaplaceOp η` under subtraction for real-valued functions `C²` at `p`. -/
theorem screenedLaplaceOp_sub (η : ℝ) {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    screenedLaplaceOp η (fun q ↦ u q - v q) p =
      screenedLaplaceOp η u p - screenedLaplaceOp η v p := by
  rw [screenedLaplaceOp_def, screenedLaplaceOp_def, screenedLaplaceOp_def, laplacian2D_sub hu hv]
  ring

end PartialAndElliptic

section Domains

/-- Open rectangular domain `(0, X) × (0, Y)`. -/
def rectDomain (X Y : ℝ) : Set (ℝ × ℝ) := Ioo 0 X ×ˢ Ioo 0 Y
/-- Left overlapping subdomain `(0, X1r) × (0, Y)`. -/
def leftSubdomain (X1r Y : ℝ) : Set (ℝ × ℝ) := Ioo 0 X1r ×ˢ Ioo 0 Y
/-- Right overlapping subdomain `(X2l, X) × (0, Y)`. -/
def rightSubdomain (X2l X Y : ℝ) : Set (ℝ × ℝ) := Ioo X2l X ×ˢ Ioo 0 Y
/-- Left endpoint `X_j^l = j * H` of the `j`-th strip (`0`-indexed). -/
def stripLeft (H : ℝ) (j : ℕ) : ℝ := (j : ℝ) * H
/-- Right endpoint `X_j^r = (j + 1) * H + 2 * L` of the `j`-th strip (`0`-indexed). -/
def stripRight (H L : ℝ) (j : ℕ) : ℝ := ((j : ℝ) + 1) * H + 2 * L
/-- Core width `H = (X - 2 * L) / N` of an `N`-subdomain strip decomposition. -/
noncomputable def stripWidth (X L : ℝ) (N : ℕ) : ℝ := (X - 2 * L) / (N : ℝ)
/-- Closed `j`-th strip subdomain `[X_j^l, X_j^r] × [0, Y]` (`0`-indexed). -/
def stripSubdomain (H L : ℝ) (j : ℕ) (Y : ℝ) : Set (ℝ × ℝ) :=
  Icc (stripLeft H j) (stripRight H L j) ×ˢ Icc 0 Y

theorem rectDomain_def (X Y : ℝ) : rectDomain X Y = Ioo 0 X ×ˢ Ioo 0 Y := rfl
theorem leftSubdomain_def (X1r Y : ℝ) : leftSubdomain X1r Y = Ioo 0 X1r ×ˢ Ioo 0 Y := rfl
theorem rightSubdomain_def (X2l X Y : ℝ) : rightSubdomain X2l X Y = Ioo X2l X ×ˢ Ioo 0 Y := rfl
theorem stripLeft_def (H : ℝ) (j : ℕ) : stripLeft H j = (j : ℝ) * H := rfl
theorem stripRight_def (H L : ℝ) (j : ℕ) : stripRight H L j = ((j : ℝ) + 1) * H + 2 * L := rfl
theorem stripWidth_def (X L : ℝ) (N : ℕ) : stripWidth X L N = (X - 2 * L) / (N : ℝ) := rfl
theorem stripSubdomain_def (H L : ℝ) (j : ℕ) (Y : ℝ) :
    stripSubdomain H L j Y = Icc (stripLeft H j) (stripRight H L j) ×ˢ Icc 0 Y := rfl

@[simp, grind =] theorem mem_rectDomain {X Y : ℝ} {p : ℝ × ℝ} :
    p ∈ rectDomain X Y ↔ (0 < p.1 ∧ p.1 < X) ∧ (0 < p.2 ∧ p.2 < Y) := Iff.rfl
@[simp, grind =] theorem mem_leftSubdomain {X1r Y : ℝ} {p : ℝ × ℝ} :
    p ∈ leftSubdomain X1r Y ↔ (0 < p.1 ∧ p.1 < X1r) ∧ (0 < p.2 ∧ p.2 < Y) := Iff.rfl
@[simp, grind =] theorem mem_rightSubdomain {X2l X Y : ℝ} {p : ℝ × ℝ} :
    p ∈ rightSubdomain X2l X Y ↔ (X2l < p.1 ∧ p.1 < X) ∧ (0 < p.2 ∧ p.2 < Y) := Iff.rfl
@[simp, grind =] theorem stripLeft_zero (H : ℝ) : stripLeft H 0 = 0 := by simp [stripLeft_def]
@[simp, grind =] theorem stripRight_sub_stripLeft_succ (H L : ℝ) (j : ℕ) :
    stripRight H L j - stripLeft H (j + 1) = 2 * L := by
  rw [stripRight_def, stripLeft_def]; push_cast; ring
@[simp, grind =] theorem mem_stripSubdomain {H L Y : ℝ} {j : ℕ} {p : ℝ × ℝ} :
    p ∈ stripSubdomain H L j Y ↔
      (stripLeft H j ≤ p.1 ∧ p.1 ≤ stripRight H L j) ∧ (0 ≤ p.2 ∧ p.2 ≤ Y) := Iff.rfl

/-- The left subdomain `(0, X1r) × (0, Y)` is contained in `(0, X) × (0, Y)` when `X1r ≤ X`. -/
theorem leftSubdomain_subset_rectDomain {X1r X Y : ℝ} (hX1r : X1r ≤ X) :
    leftSubdomain X1r Y ⊆ rectDomain X Y :=
  fun _ ⟨⟨h0, h1⟩, hy⟩ ↦ ⟨⟨h0, lt_of_lt_of_le h1 hX1r⟩, hy⟩

/-- The right subdomain `(X2l, X) × (0, Y)` is contained in `(0, X) × (0, Y)` when `0 ≤ X2l`. -/
theorem rightSubdomain_subset_rectDomain {X2l X Y : ℝ} (hX2l : 0 ≤ X2l) :
    rightSubdomain X2l X Y ⊆ rectDomain X Y :=
  fun _ ⟨⟨h1, h2⟩, hy⟩ ↦ ⟨⟨lt_of_le_of_lt hX2l h1, h2⟩, hy⟩

/-- Right endpoint of the final strip equals `X` whenever `N ≠ 0`. -/
theorem stripRight_last {X L : ℝ} {N : ℕ} (hN : N ≠ 0) :
    stripRight (stripWidth X L N) L (N - 1) = X := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [stripRight_def, stripWidth_def, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN)]
  push_cast; field_simp [hN0]; ring

/-- The `N` strip intervals `[X_j^l, X_j^r]` cover `[0, X]` when `0 < N`, `0 ≤ L`, `2 * L ≤ X`. -/
theorem iUnion_stripInterval_eq_Icc {X L : ℝ} {N : ℕ}
    (hN : 0 < N) (hL : 0 ≤ L) (hLX : 2 * L ≤ X) :
    (⋃ j < N, Icc (stripLeft (stripWidth X L N) j) (stripRight (stripWidth X L N) L j)) =
      Icc 0 X := by
  set H : ℝ := stripWidth X L N
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hH_nonneg : 0 ≤ H := div_nonneg (by linarith) (Nat.cast_nonneg N)
  have hNH : (N : ℝ) * H + 2 * L = X := by
    dsimp only [H]; rw [stripWidth_def]; field_simp [hN0]; ring
  ext x; simp only [mem_iUnion, mem_Icc, exists_prop]
  refine ⟨fun ⟨j, hj, hjl, hjr⟩ ↦ ?_, fun ⟨hx0, hxX⟩ ↦ ?_⟩
  · rw [stripLeft_def] at hjl; rw [stripRight_def] at hjr
    have hj1 : ((j : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hj
    exact ⟨le_trans (mul_nonneg (Nat.cast_nonneg j) hH_nonneg) hjl, le_trans hjr (by nlinarith)⟩
  · rcases eq_or_lt_of_le hH_nonneg with hH0 | hHpos
    · rw [← hH0, mul_zero, zero_add] at hNH
      exact ⟨0, hN, by rwa [stripLeft_zero], by simp [stripRight_def, ← hH0]; linarith⟩
    · by_cases htop : ((N - 1 : ℕ) : ℝ) * H ≤ x
      · exact ⟨N - 1, Nat.sub_lt hN zero_lt_one, by rwa [stripLeft_def],
          by rwa [stripRight_last hN.ne']⟩
      · push Not at htop
        have hdiv0 : 0 ≤ x / H := div_nonneg hx0 hHpos.le
        have hjlt := (Nat.floor_lt hdiv0).mpr ((div_lt_iff₀ hHpos).mpr htop)
        refine ⟨Nat.floor (x / H), lt_trans hjlt (Nat.sub_lt hN zero_lt_one),
          by rw [stripLeft_def]; exact (le_div_iff₀ hHpos).mp (Nat.floor_le hdiv0),
          by rw [stripRight_def]; linarith [(div_lt_iff₀ hHpos).mp (Nat.lt_floor_add_one (x / H))]⟩

/-- Two-dimensional cover of `[0, X] × [0, Y]` by the `N` closed strip subdomains. -/
theorem iUnion_stripSubdomain_eq_Icc_prod {X L Y : ℝ} {N : ℕ}
    (hN : 0 < N) (hL : 0 ≤ L) (hLX : 2 * L ≤ X) :
    (⋃ j < N, stripSubdomain (stripWidth X L N) L j Y) = Icc 0 X ×ˢ Icc 0 Y := by
  ext ⟨x, y⟩; have h1 := Set.ext_iff.mp (iUnion_stripInterval_eq_Icc hN hL hLX) x
  simp only [mem_iUnion, mem_stripSubdomain, mem_prod, mem_Icc, exists_prop] at h1 ⊢
  exact ⟨fun ⟨j, hj, hx, hy⟩ ↦ ⟨h1.mp ⟨j, hj, hx⟩, hy⟩,
    fun ⟨hx, hy⟩ ↦ let ⟨j, hj, hxj⟩ := h1.mpr hx; ⟨j, hj, hxj, hy⟩⟩


/-- The nine directional source sectors relative to a target checkerboard subdomain. -/
inductive SweepDirection : Type | l | r | b | t | bl | br | tl | tr | c deriving DecidableEq

/-- `Fintype` instance enumerating the nine directional source sectors. -/
instance instFintypeSweepDirection : Fintype SweepDirection where
  elems := {.l, .r, .b, .t, .bl, .br, .tl, .tr, .c}
  complete d := by cases d <;> simp

end Domains

/-! ### 2. Variational Foundations: Weierstrass Counterexample and Dirichlet First Variation -/

section Variational

/-- Weierstrass counterexample summary for distinct boundary values `a ≠ b`: infimum `0`,
non-attainment on `C¹([-1, 1])`, and smooth minimizing sequence converging to the step values. -/
theorem weierstrass_counterexample_section1 {a b : ℝ} (hab : a ≠ b) :
    sInf (Variational.weierstrassEnergy '' {u | Variational.IsWeierstrassAdmissible a b u}) = 0 ∧
      (¬ ∃ u, Variational.IsWeierstrassAdmissible a b u ∧
        IsMinOn Variational.weierstrassEnergy {v | Variational.IsWeierstrassAdmissible a b v} u) ∧
      Tendsto (fun ε ↦ Variational.weierstrassEnergy (Variational.weierstrassApprox a b ε))
        (𝓝[>] 0) (𝓝 0) ∧
      (∀ x < 0, Tendsto (fun ε ↦ Variational.weierstrassApprox a b ε x) (𝓝[>] 0) (𝓝 a)) ∧
      (∀ x > 0, Tendsto (fun ε ↦ Variational.weierstrassApprox a b ε x) (𝓝[>] 0) (𝓝 b)) :=
  ⟨Variational.sInf_weierstrassEnergy_eq_zero a b,
    Variational.not_exists_isMinOn_weierstrassEnergy hab,
    Variational.tendsto_weierstrassEnergy_weierstrassApprox a b,
    fun _ hx ↦ Variational.tendsto_weierstrassApprox_of_neg a b hx,
    fun _ hx ↦ Variational.tendsto_weierstrassApprox_of_pos a b hx⟩

/-- 1D Dirichlet first-variation Euler–Lagrange characterization on `[-1, 1]`. -/
theorem dirichlet1D_eulerLagrange_iff {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc (-1) 1)) (hv : ContDiffOn ℝ 1 v (Icc (-1) 1))
    (hv_neg : v (-1) = 0) (hv_pos : v 1 = 0) :
    deriv (fun ε ↦ Variational.dirichletEnergy1D (fun x ↦ u x + ε * v x)) 0 = 0 ↔
      (∫ x in (-1 : ℝ)..1, deriv (deriv u) x * v x) = 0 := by
  rw [(Variational.hasDerivAt_dirichletEnergy1D_eq_neg_two_mul_integral_deriv_deriv
    hu hv hv_neg hv_pos).deriv, mul_eq_zero]; norm_num

/-- Two-dimensional Dirichlet energy functional `∫_0^X ∫_0^Y ((∂_x u)^2 + (∂_y u)^2)`. -/
noncomputable def dirichletEnergy2D (X Y : ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y, (partialX u (x, y)) ^ 2 + (partialY u (x, y)) ^ 2

theorem dirichletEnergy2D_def (X Y : ℝ) (u : ℝ × ℝ → ℝ) :
    dirichletEnergy2D X Y u =
      ∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y,
        (partialX u (x, y)) ^ 2 + (partialY u (x, y)) ^ 2 := rfl
@[simp] theorem dirichletEnergy2D_const (X Y c : ℝ) :
    dirichletEnergy2D X Y (fun _ ↦ c) = 0 := by simp [dirichletEnergy2D_def]

private lemma intervalIntegral_swap_continuous {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y, f (x, y)) =
      ∫ y in (0 : ℝ)..Y, ∫ x in (0 : ℝ)..X, f (x, y) := by
  rw [intervalIntegral.integral_of_le hX, intervalIntegral.integral_of_le hY]
  simp_rw [intervalIntegral.integral_of_le hY, intervalIntegral.integral_of_le hX]
  refine MeasureTheory.integral_integral_swap ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← IntegrableOn]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma intervalIntegral_ibp_zero {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hga : g a = 0) (hgb : g b = 0) :
    (∫ t in a..b, deriv f t * deriv g t) = - ∫ t in a..b, deriv (deriv f) t * g t := by
  have hdf : ContDiff ℝ 1 (deriv f) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have h1 : IntervalIntegrable (fun t ↦ deriv (deriv f) t * g t) volume a b :=
    (((hdf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hg.continuous).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun t ↦ deriv f t * deriv g t) volume a b :=
    (hdf.continuous.mul
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)).intervalIntegrable a b
  have hftc : (∫ t in a..b, (deriv (deriv f) t * g t + deriv f t * deriv g t)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hdf.differentiable one_ne_zero t).hasDerivAt.mul
        (hg.differentiable one_ne_zero t).hasDerivAt) (h1.add h2)]
    dsimp only [Pi.mul_apply]; rw [hgb, hga]; ring
  rw [intervalIntegral.integral_add h1 h2] at hftc; linarith

private lemma doubleIntegral_add_continuous {X Y : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y, (f (x, y) + g (x, y))) =
      (∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y, f (x, y)) +
        (∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y, g (x, y)) := by
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..Y, (f (x, y) + g (x, y))) =
      (∫ y in (0 : ℝ)..Y, f (x, y)) + (∫ y in (0 : ℝ)..Y, g (x, y)) := fun x ↦
    intervalIntegral.integral_add
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Y)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Y)
  simp_rw [hinner]
  exact intervalIntegral.integral_add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ f (x, y)) hf 0 Y |>.intervalIntegrable 0 X)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ g (x, y)) hg 0 Y |>.intervalIntegrable 0 X)

/-- First variation of the 2D Dirichlet integral at `ε = 0` for `C¹` functions `u, v`. -/
theorem hasDerivAt_dirichletEnergy2D {X Y : ℝ} {u v : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    HasDerivAt (fun ε ↦ dirichletEnergy2D X Y (fun p ↦ u p + ε * v p))
      (2 * ∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y,
        (partialX u (x, y) * partialX v (x, y) + partialY u (x, y) * partialY v (x, y))) 0 := by
  have hux := (contDiff_partialX (n := 0) hu).continuous
  have huy := (contDiff_partialY (n := 0) hu).continuous
  have hvx := (contDiff_partialX (n := 0) hv).continuous
  have hvy := (contDiff_partialY (n := 0) hv).continuous
  set F0 : ℝ × ℝ → ℝ := fun p ↦ (partialX u p) ^ 2 + (partialY u p) ^ 2
  set F1 : ℝ × ℝ → ℝ := fun p ↦ partialX u p * partialX v p + partialY u p * partialY v p
  set F2 : ℝ × ℝ → ℝ := fun p ↦ (partialX v p) ^ 2 + (partialY v p) ^ 2
  have hF0 : Continuous F0 := (hux.pow 2).add (huy.pow 2)
  have hF1 : Continuous F1 := (hux.mul hvx).add (huy.mul hvy)
  have hF2 : Continuous F2 := (hvx.pow 2).add (hvy.pow 2)
  set B : ℝ := 2 * ∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y, F1 (x, y)
  have hquad : ∀ ε : ℝ, dirichletEnergy2D X Y (fun p ↦ u p + ε * v p) =
      dirichletEnergy2D X Y u + B * ε + dirichletEnergy2D X Y v * (ε * ε) := fun ε ↦ by
    have hpt : ∀ p : ℝ × ℝ, (partialX (fun q ↦ u q + ε * v q) p) ^ 2 +
          (partialY (fun q ↦ u q + ε * v q) p) ^ 2 = (F0 p + (2 * ε) * F1 p) + ε ^ 2 * F2 p :=
      fun p ↦ by
        rw [show partialX (fun q ↦ u q + ε * v q) p = partialX u p + ε * partialX v p from
            (((contDiffAt_sliceX hu.contDiffAt).differentiableAt one_ne_zero).hasDerivAt.add
              (((contDiffAt_sliceX hv.contDiffAt).differentiableAt one_ne_zero).hasDerivAt.const_mul
                ε)).deriv,
          show partialY (fun q ↦ u q + ε * v q) p = partialY u p + ε * partialY v p from
            (((contDiffAt_sliceY hu.contDiffAt).differentiableAt one_ne_zero).hasDerivAt.add
              (((contDiffAt_sliceY hv.contDiffAt).differentiableAt one_ne_zero).hasDerivAt.const_mul
                ε)).deriv]; dsimp only [F0, F1, F2]; ring
    rw [dirichletEnergy2D_def]; simp_rw [hpt]
    rw [doubleIntegral_add_continuous (hF0.fun_add (continuous_const.fun_mul hF1))
        (continuous_const.fun_mul hF2),
      doubleIntegral_add_continuous hF0 (continuous_const.fun_mul hF1)]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [← dirichletEnergy2D_def, ← dirichletEnergy2D_def]; dsimp only [B]; ring
  rw [show (fun ε ↦ dirichletEnergy2D X Y (fun p ↦ u p + ε * v p)) = _ from funext hquad]
  have h12 : HasDerivAt
      (fun ε : ℝ ↦ dirichletEnergy2D X Y u + B * ε + dirichletEnergy2D X Y v * (ε * ε))
      (B * 1 + dirichletEnergy2D X Y v * (1 * 0 + 0 * 1)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul B).const_add (dirichletEnergy2D X Y u)).add
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul (dirichletEnergy2D X Y v))
  rwa [show B * 1 + dirichletEnergy2D X Y v * (1 * 0 + 0 * 1) = B by ring] at h12

/-- Two-dimensional Euler–Lagrange first-variation identity on `[0, X] × [0, Y]`. -/
theorem hasDerivAt_dirichletEnergy2D_eq_neg_two_mul_integral_laplacian {X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hvx0 : ∀ y ∈ Icc 0 Y, v (0, y) = 0) (hvxX : ∀ y ∈ Icc 0 Y, v (X, y) = 0)
    (hvy0 : ∀ x ∈ Icc 0 X, v (x, 0) = 0) (hvyY : ∀ x ∈ Icc 0 X, v (x, Y) = 0) :
    HasDerivAt (fun ε ↦ dirichletEnergy2D X Y (fun p ↦ u p + ε * v p))
      (-2 * ∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y, laplacian2D u (x, y) * v (x, y)) 0 := by
  have hux := (contDiff_partialX (n := 1) hu).continuous
  have huy := (contDiff_partialY (n := 1) hu).continuous
  have huxx : Continuous (partialXX u) :=
    (contDiff_partialX (n := 0) (contDiff_partialX (n := 1) hu)).continuous
  have huyy : Continuous (partialYY u) :=
    (contDiff_partialY (n := 0) (contDiff_partialY (n := 1) hu)).continuous
  have hvx := (contDiff_partialX (n := 0) hv).continuous
  have hvy := (contDiff_partialY (n := 0) hv).continuous
  have hX_ibp : (∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y, partialX u (x, y) * partialX v (x, y)) =
      - ∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y, partialXX u (x, y) * v (x, y) := by
    rw [intervalIntegral_swap_continuous hX hY (hux.fun_mul hvx),
      intervalIntegral.integral_congr
        (g := fun y ↦ -(∫ x in (0 : ℝ)..X, partialXX u (x, y) * v (x, y))) fun y hy ↦ by
        rw [uIcc_of_le hY] at hy
        exact intervalIntegral_ibp_zero (f := fun t ↦ u (t, y)) (g := fun t ↦ v (t, y))
          (hu.comp (contDiff_id.prodMk contDiff_const))
          (hv.comp (contDiff_id.prodMk contDiff_const)) (hvx0 y hy) (hvxX y hy),
      intervalIntegral.integral_neg, intervalIntegral_swap_continuous hX hY
        (huxx.fun_mul hv.continuous)]
  have hY_ibp : (∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y, partialY u (x, y) * partialY v (x, y)) =
      - ∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y, partialYY u (x, y) * v (x, y) := by
    rw [intervalIntegral.integral_congr
        (g := fun x ↦ -(∫ y in (0 : ℝ)..Y, partialYY u (x, y) * v (x, y))) fun x hx ↦ by
        rw [uIcc_of_le hX] at hx
        exact intervalIntegral_ibp_zero (f := fun t ↦ u (x, t)) (g := fun t ↦ v (x, t))
          (hu.comp (contDiff_const.prodMk contDiff_id))
          (hv.comp (contDiff_const.prodMk contDiff_id)) (hvy0 x hx) (hvyY x hx),
      intervalIntegral.integral_neg]
  have h := hasDerivAt_dirichletEnergy2D (X := X) (Y := Y) (hu.of_le (by norm_num)) hv
  rw [doubleIntegral_add_continuous (hux.fun_mul hvx) (huy.fun_mul hvy), hX_ibp, hY_ibp,
    show - (∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y, partialXX u (x, y) * v (x, y)) +
        - (∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y, partialYY u (x, y) * v (x, y)) =
      - ∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y, laplacian2D u (x, y) * v (x, y) by
      rw [show (∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y, laplacian2D u (x, y) * v (x, y)) =
          ∫ x in (0 : ℝ)..X, ∫ y in (0 : ℝ)..Y,
            (partialXX u (x, y) * v (x, y) + partialYY u (x, y) * v (x, y)) by
          simp_rw [laplacian2D_def, add_mul],
        doubleIntegral_add_continuous (huxx.fun_mul hv.continuous) (huyy.fun_mul hv.continuous)]
      ring] at h
  simpa [mul_neg, neg_mul] using h

end Variational

/-! ### 3. Boundary Operators, Schwarz Error Linearity, and Fourier Mode Decoupling -/

section BoundaryAndFourier

/-- Outward-normal left Robin boundary operator `(-∂_x + p_l) u`. -/
noncomputable def robinLeftOp (p_l : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -partialX u p + p_l * u p
/-- Outward-normal right Robin boundary operator `(∂_x + p_r) u`. -/
noncomputable def robinRightOp (p_r : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  partialX u p + p_r * u p
/-- Outward-normal left Ventcell transmission operator `(-∂_x + p_v - q_v ∂_yy) u`. -/
noncomputable def ventcellLeftOp (p_v q_v : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -partialX u p + p_v * u p - q_v * partialYY u p
/-- Outward-normal right Ventcell transmission operator `(∂_x + p_v - q_v ∂_yy) u`. -/
noncomputable def ventcellRightOp (p_v q_v : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  partialX u p + p_v * u p - q_v * partialYY u p

theorem robinLeftOp_def (p_l : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    robinLeftOp p_l u p = -partialX u p + p_l * u p := rfl
theorem robinRightOp_def (p_r : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    robinRightOp p_r u p = partialX u p + p_r * u p := rfl
theorem ventcellLeftOp_def (p_v q_v : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    ventcellLeftOp p_v q_v u p = -partialX u p + p_v * u p - q_v * partialYY u p := rfl
theorem ventcellRightOp_def (p_v q_v : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    ventcellRightOp p_v q_v u p = partialX u p + p_v * u p - q_v * partialYY u p := rfl

@[simp, grind =] theorem ventcellLeftOp_zero_q (p_v : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    ventcellLeftOp p_v 0 u p = robinLeftOp p_v u p := by
  simp [ventcellLeftOp_def, robinLeftOp_def]
@[simp, grind =] theorem ventcellRightOp_zero_q (p_v : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    ventcellRightOp p_v 0 u p = robinRightOp p_v u p := by
  simp [ventcellRightOp_def, robinRightOp_def]

/-- Linearity of `robinLeftOp p_l` under subtraction for functions `C¹` at `p`. -/
theorem robinLeftOp_sub (p_l : ℂ) {u v : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 1 u p) (hv : ContDiffAt ℝ 1 v p) :
    robinLeftOp p_l (fun q ↦ u q - v q) p = robinLeftOp p_l u p - robinLeftOp p_l v p := by
  rw [robinLeftOp_def, robinLeftOp_def, robinLeftOp_def, partialX_sub hu hv]; ring

/-- Linearity of `robinRightOp p_r` under subtraction for functions `C¹` at `p`. -/
theorem robinRightOp_sub (p_r : ℂ) {u v : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 1 u p) (hv : ContDiffAt ℝ 1 v p) :
    robinRightOp p_r (fun q ↦ u q - v q) p = robinRightOp p_r u p - robinRightOp p_r v p := by
  rw [robinRightOp_def, robinRightOp_def, robinRightOp_def, partialX_sub hu hv]; ring

/-- Linearity of `ventcellLeftOp p_v q_v` under subtraction for functions `C²` at `p`. -/
theorem ventcellLeftOp_sub (p_v q_v : ℂ) {u v : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    ventcellLeftOp p_v q_v (fun q ↦ u q - v q) p =
      ventcellLeftOp p_v q_v u p - ventcellLeftOp p_v q_v v p := by
  rw [ventcellLeftOp_def, ventcellLeftOp_def, ventcellLeftOp_def,
    partialX_sub (hu.of_le (by norm_num)) (hv.of_le (by norm_num)), partialYY_sub hu hv]; ring

/-- Linearity of `ventcellRightOp p_v q_v` under subtraction for functions `C²` at `p`. -/
theorem ventcellRightOp_sub (p_v q_v : ℂ) {u v : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    ventcellRightOp p_v q_v (fun q ↦ u q - v q) p =
      ventcellRightOp p_v q_v u p - ventcellRightOp p_v q_v v p := by
  rw [ventcellRightOp_def, ventcellRightOp_def, ventcellRightOp_def,
    partialX_sub (hu.of_le (by norm_num)) (hv.of_le (by norm_num)), partialYY_sub hu hv]; ring

/-- Linearity of the two-subdomain alternating Schwarz error equations: `e_j^n = u - u_j^n` solves
the homogeneous error system with Ventcell (or Robin for `q = 0`) transmission conditions. -/
theorem alternatingSchwarz_error_system {η p_l p_r p1 q1 p2 q2 : ℂ} {X Y X1r X2l : ℝ}
    (hX1r : X1r ≤ X) (hX2l : 0 ≤ X2l) {f : ℝ × ℝ → ℂ} {g_l g_r g_b g_t : ℝ → ℂ}
    {Bb Bt : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℂ}
    (hBb : ∀ v w p, ContDiff ℝ 2 v → ContDiff ℝ 2 w → Bb (fun q ↦ v q - w q) p = Bb v p - Bb w p)
    (hBt : ∀ v w p, ContDiff ℝ 2 v → ContDiff ℝ 2 w → Bt (fun q ↦ v q - w q) p = Bt v p - Bt w p)
    {u : ℝ × ℝ → ℂ} {u1 u2 : ℕ → ℝ × ℝ → ℂ}
    (hu_cd : ContDiff ℝ 2 u) (hu1_cd : ∀ n, ContDiff ℝ 2 (u1 n)) (hu2_cd : ∀ n, ContDiff ℝ 2 (u2 n))
    (hu_pde : ∀ p ∈ rectDomain X Y, ellipticOp η u p = f p)
    (hu_l : ∀ y ∈ Ioo 0 Y, robinLeftOp p_l u (0, y) = g_l y)
    (hu_r : ∀ y ∈ Ioo 0 Y, robinRightOp p_r u (X, y) = g_r y)
    (hu_b : ∀ x ∈ Ioo 0 X, Bb u (x, 0) = g_b x) (hu_t : ∀ x ∈ Ioo 0 X, Bt u (x, Y) = g_t x)
    (h1_pde : ∀ n ≥ 1, ∀ p ∈ leftSubdomain X1r Y, ellipticOp η (u1 n) p = f p)
    (h2_pde : ∀ n ≥ 1, ∀ p ∈ rightSubdomain X2l X Y, ellipticOp η (u2 n) p = f p)
    (h1_tc : ∀ n ≥ 1, ∀ y ∈ Ioo 0 Y,
      ventcellRightOp p1 q1 (u1 n) (X1r, y) = ventcellRightOp p1 q1 (u2 (n - 1)) (X1r, y))
    (h2_tc : ∀ n ≥ 1, ∀ y ∈ Ioo 0 Y,
      ventcellLeftOp p2 q2 (u2 n) (X2l, y) = ventcellLeftOp p2 q2 (u1 n) (X2l, y))
    (h1_l : ∀ n ≥ 1, ∀ y ∈ Ioo 0 Y, robinLeftOp p_l (u1 n) (0, y) = g_l y)
    (h2_r : ∀ n ≥ 1, ∀ y ∈ Ioo 0 Y, robinRightOp p_r (u2 n) (X, y) = g_r y)
    (h1_b : ∀ n ≥ 1, ∀ x ∈ Ioo 0 X1r, Bb (u1 n) (x, 0) = g_b x)
    (h2_b : ∀ n ≥ 1, ∀ x ∈ Ioo X2l X, Bb (u2 n) (x, 0) = g_b x)
    (h1_t : ∀ n ≥ 1, ∀ x ∈ Ioo 0 X1r, Bt (u1 n) (x, Y) = g_t x)
    (h2_t : ∀ n ≥ 1, ∀ x ∈ Ioo X2l X, Bt (u2 n) (x, Y) = g_t x) (n : ℕ) (hn : 1 ≤ n) :
    let e1 : ℕ → ℝ × ℝ → ℂ := fun k q ↦ u q - u1 k q
    let e2 : ℕ → ℝ × ℝ → ℂ := fun k q ↦ u q - u2 k q
    (∀ p ∈ leftSubdomain X1r Y, ellipticOp η (e1 n) p = 0) ∧
    (∀ p ∈ rightSubdomain X2l X Y, ellipticOp η (e2 n) p = 0) ∧
    (∀ y ∈ Ioo 0 Y,
      ventcellRightOp p1 q1 (e1 n) (X1r, y) = ventcellRightOp p1 q1 (e2 (n - 1)) (X1r, y)) ∧
    (∀ y ∈ Ioo 0 Y,
      ventcellLeftOp p2 q2 (e2 n) (X2l, y) = ventcellLeftOp p2 q2 (e1 n) (X2l, y)) ∧
    (∀ y ∈ Ioo 0 Y, robinLeftOp p_l (e1 n) (0, y) = 0) ∧
    (∀ y ∈ Ioo 0 Y, robinRightOp p_r (e2 n) (X, y) = 0) ∧
    (∀ x ∈ Ioo 0 X1r, Bb (e1 n) (x, 0) = 0) ∧ (∀ x ∈ Ioo X2l X, Bb (e2 n) (x, 0) = 0) ∧
    (∀ x ∈ Ioo 0 X1r, Bt (e1 n) (x, Y) = 0) ∧ (∀ x ∈ Ioo X2l X, Bt (e2 n) (x, Y) = 0) := by
  dsimp only
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_,
    fun y hy ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [ellipticOp_sub η hu_cd.contDiffAt (hu1_cd n).contDiffAt,
      hu_pde p (leftSubdomain_subset_rectDomain hX1r hp), h1_pde n hn p hp, sub_self]
  · rw [ellipticOp_sub η hu_cd.contDiffAt (hu2_cd n).contDiffAt,
      hu_pde p (rightSubdomain_subset_rectDomain hX2l hp), h2_pde n hn p hp, sub_self]
  · rw [ventcellRightOp_sub p1 q1 hu_cd.contDiffAt (hu1_cd n).contDiffAt,
      ventcellRightOp_sub p1 q1 hu_cd.contDiffAt (hu2_cd (n - 1)).contDiffAt, h1_tc n hn y hy]
  · rw [ventcellLeftOp_sub p2 q2 hu_cd.contDiffAt (hu2_cd n).contDiffAt,
      ventcellLeftOp_sub p2 q2 hu_cd.contDiffAt (hu1_cd n).contDiffAt, h2_tc n hn y hy]
  · rw [robinLeftOp_sub p_l (hu_cd.of_le (by norm_num)).contDiffAt
      ((hu1_cd n).of_le (by norm_num)).contDiffAt, hu_l y hy, h1_l n hn y hy, sub_self]
  · rw [robinRightOp_sub p_r (hu_cd.of_le (by norm_num)).contDiffAt
      ((hu2_cd n).of_le (by norm_num)).contDiffAt, hu_r y hy, h2_r n hn y hy, sub_self]
  · rw [hBb u (u1 n) (x, 0) hu_cd (hu1_cd n),
      hu_b x ⟨hx.1, lt_of_lt_of_le hx.2 hX1r⟩, h1_b n hn x hx, sub_self]
  · rw [hBb u (u2 n) (x, 0) hu_cd (hu2_cd n),
      hu_b x ⟨lt_of_le_of_lt hX2l hx.1, hx.2⟩, h2_b n hn x hx, sub_self]
  · rw [hBt u (u1 n) (x, Y) hu_cd (hu1_cd n),
      hu_t x ⟨hx.1, lt_of_lt_of_le hx.2 hX1r⟩, h1_t n hn x hx, sub_self]
  · rw [hBt u (u2 n) (x, Y) hu_cd (hu2_cd n),
      hu_t x ⟨lt_of_le_of_lt hX2l hx.1, hx.2⟩, h2_t n hn x hx, sub_self]

/-- Parallel Schwarz interface transmission linearity on `x = X2l` using `u1 (n - 1)`. -/
theorem parallelSchwarz_interface_error {p2 q2 : ℂ} {X2l y : ℝ} {u u1_prev u2_cur : ℝ × ℝ → ℂ}
    (hu : ContDiffAt ℝ 2 u (X2l, y)) (hu1 : ContDiffAt ℝ 2 u1_prev (X2l, y))
    (hu2 : ContDiffAt ℝ 2 u2_cur (X2l, y))
    (htc : ventcellLeftOp p2 q2 u2_cur (X2l, y) = ventcellLeftOp p2 q2 u1_prev (X2l, y)) :
    ventcellLeftOp p2 q2 (fun q ↦ u q - u2_cur q) (X2l, y) =
      ventcellLeftOp p2 q2 (fun q ↦ u q - u1_prev q) (X2l, y) := by
  rw [ventcellLeftOp_sub p2 q2 hu hu2, ventcellLeftOp_sub p2 q2 hu hu1, htc]

/-- Discrete transverse Fourier frequency `k = m * π / Y` on `[0, Y]`. -/
noncomputable def fourierFreq (Y : ℝ) (m : ℕ) : ℝ := (m : ℝ) * Real.pi / Y
/-- Separated cosine Fourier mode `u(x, y) = e(x) * cos (k * y)`. -/
noncomputable def cosineMode (e : ℝ → ℂ) (k : ℂ) (p : ℝ × ℝ) : ℂ :=
  e p.1 * Complex.cos (k * (p.2 : ℂ))
/-- Separated sine Fourier mode `u(x, y) = e(x) * sin (k * y)`. -/
noncomputable def sineMode (e : ℝ → ℂ) (k : ℂ) (p : ℝ × ℝ) : ℂ :=
  e p.1 * Complex.sin (k * (p.2 : ℂ))

theorem fourierFreq_def (Y : ℝ) (m : ℕ) : fourierFreq Y m = (m : ℝ) * Real.pi / Y := rfl
theorem cosineMode_def (e : ℝ → ℂ) (k : ℂ) (p : ℝ × ℝ) :
    cosineMode e k p = e p.1 * Complex.cos (k * (p.2 : ℂ)) := rfl
theorem sineMode_def (e : ℝ → ℂ) (k : ℂ) (p : ℝ × ℝ) :
    sineMode e k p = e p.1 * Complex.sin (k * (p.2 : ℂ)) := rfl

@[simp, grind =] theorem fourierFreq_zero (Y : ℝ) : fourierFreq Y 0 = 0 := by
  simp [fourierFreq_def]
@[simp, grind =] theorem fourierFreq_one (Y : ℝ) : fourierFreq Y 1 = Real.pi / Y := by
  simp [fourierFreq_def]
@[simp, grind =] theorem cosineMode_zero_y (e : ℝ → ℂ) (k : ℂ) (x : ℝ) :
    cosineMode e k (x, 0) = e x := by simp [cosineMode_def]
@[simp, grind =] theorem sineMode_zero_y (e : ℝ → ℂ) (k : ℂ) (x : ℝ) :
    sineMode e k (x, 0) = 0 := by simp [sineMode_def]

/-- Smallest nonzero Dirichlet sine frequency `k_min = π / Y` is strictly positive for `0 < Y`. -/
theorem fourierFreq_one_pos {Y : ℝ} (hY : 0 < Y) : 0 < fourierFreq Y 1 := by
  rw [fourierFreq_one]; exact div_pos Real.pi_pos hY

/-- Every positive Dirichlet sine frequency (`1 ≤ m`) satisfies `π / Y ≤ fourierFreq Y m`. -/
theorem fourierFreq_one_le {Y : ℝ} (hY : 0 < Y) {m : ℕ} (hm : 1 ≤ m) :
    Real.pi / Y ≤ fourierFreq Y m := by
  rw [fourierFreq_def]
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hY.le

private lemma hasDerivAt_complex_trig_mul (k : ℂ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.cos (k * (t : ℂ))) (-(k * Complex.sin (k * (y : ℂ)))) y ∧
    HasDerivAt (fun t : ℝ ↦ Complex.sin (k * (t : ℂ))) (k * Complex.cos (k * (y : ℂ))) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ k * (t : ℂ)) k y := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul k
  have hc := (Complex.hasDerivAt_cos (k * (y : ℂ))).comp y h1
  have hs := (Complex.hasDerivAt_sin (k * (y : ℂ))).comp y h1
  change HasDerivAt (fun t : ℝ ↦ Complex.cos (k * (t : ℂ))) _ y at hc
  change HasDerivAt (fun t : ℝ ↦ Complex.sin (k * (t : ℂ))) _ y at hs
  exact ⟨by convert hc using 1; ring, by convert hs using 1; ring⟩

private lemma deriv_deriv_trig_mul (k : ℂ) (y : ℝ) :
    deriv (deriv (fun t : ℝ ↦ Complex.cos (k * (t : ℂ)))) y =
      -(k ^ 2) * Complex.cos (k * (y : ℂ)) ∧
    deriv (deriv (fun t : ℝ ↦ Complex.sin (k * (t : ℂ)))) y =
      -(k ^ 2) * Complex.sin (k * (y : ℂ)) :=
  ⟨by rw [show deriv (fun t : ℝ ↦ Complex.cos (k * (t : ℂ))) =
        fun t : ℝ ↦ (-k) * Complex.sin (k * (t : ℂ)) from
        funext fun t ↦ by rw [(hasDerivAt_complex_trig_mul k t).1.deriv]; ring,
      ((hasDerivAt_complex_trig_mul k y).2.const_mul (-k)).deriv]; ring,
   by rw [show deriv (fun t : ℝ ↦ Complex.sin (k * (t : ℂ))) =
        fun t : ℝ ↦ k * Complex.cos (k * (t : ℂ)) from
        funext fun t ↦ (hasDerivAt_complex_trig_mul k t).2.deriv,
      ((hasDerivAt_complex_trig_mul k y).1.const_mul k).deriv]; ring⟩

private lemma partial_sep (e ϕ : ℝ → ℂ) (x y : ℝ) :
    partialX (fun p ↦ e p.1 * ϕ p.2) (x, y) = deriv e x * ϕ y ∧
    partialXX (fun p ↦ e p.1 * ϕ p.2) (x, y) = deriv (deriv e) x * ϕ y ∧
    partialYY (fun p ↦ e p.1 * ϕ p.2) (x, y) = e x * deriv (deriv ϕ) y :=
  ⟨deriv_mul_const_complex e (ϕ y) x,
   by rw [partialXX_def, show (fun x' ↦ deriv (fun x'' ↦ e x'' * ϕ y) x') =
        fun x' ↦ deriv e x' * ϕ y from funext fun x' ↦ deriv_mul_const_complex e _ x']
      exact deriv_mul_const_complex (deriv e) (ϕ y) x,
   by rw [partialYY_def, show (fun y' ↦ deriv (fun y'' ↦ e x * ϕ y'') y') =
        fun y' ↦ e x * deriv ϕ y' from funext fun y' ↦ deriv_const_mul_complex (e x) ϕ y']
      exact deriv_const_mul_complex (e x) (deriv ϕ) y⟩

/-- General Sturm–Liouville separation of variables: if `-ϕ''(y) = ξ^2 * ϕ(y)`, then
`(η - Δ)(e(x) ϕ(y)) = (-e''(x) + (ξ^2 + η) e(x)) ϕ(y)`. -/
theorem ellipticOp_separated (η ξ : ℂ) (e ϕ : ℝ → ℂ) {x y : ℝ}
    (hϕ : -deriv (deriv ϕ) y = ξ ^ 2 * ϕ y) :
    ellipticOp η (fun p ↦ e p.1 * ϕ p.2) (x, y) =
      (-deriv (deriv e) x + (ξ ^ 2 + η) * e x) * ϕ y := by
  rw [ellipticOp_def, laplacian2D_def, (partial_sep e ϕ x y).2.1, (partial_sep e ϕ x y).2.2]
  linear_combination e x * hϕ

private lemma ventcell_sep (s p_v q_v k : ℂ) (e ϕ : ℝ → ℂ) {x y : ℝ}
    (hϕ : -deriv (deriv ϕ) y = k ^ 2 * ϕ y) :
    s * partialX (fun p ↦ e p.1 * ϕ p.2) (x, y) +
      p_v * (e x * ϕ y) - q_v * partialYY (fun p ↦ e p.1 * ϕ p.2) (x, y) =
    (s * deriv e x + (p_v + q_v * k ^ 2) * e x) * ϕ y := by
  rw [(partial_sep e ϕ x y).1, (partial_sep e ϕ x y).2.2]; linear_combination q_v * e x * hϕ

/-- Exact Fourier decoupling of `(η - Δ)` on a separated cosine mode `e(x) * cos (k * y)`. -/
theorem ellipticOp_cosineMode (η : ℂ) (e : ℝ → ℂ) (k : ℂ) (x y : ℝ) :
    ellipticOp η (cosineMode e k) (x, y) =
      (η * e x - deriv (deriv e) x + k ^ 2 * e x) * Complex.cos (k * (y : ℂ)) := by
  rw [show cosineMode e k = fun p ↦ e p.1 * (fun t : ℝ ↦ Complex.cos (k * (t : ℂ))) p.2 from rfl,
    ellipticOp_separated η k e (fun t : ℝ ↦ Complex.cos (k * (t : ℂ)))
      (by rw [(deriv_deriv_trig_mul k y).1]; ring)]; ring

/-- Exact Fourier decoupling of `(η - Δ)` on a separated sine mode `e(x) * sin (k * y)`. -/
theorem ellipticOp_sineMode (η : ℂ) (e : ℝ → ℂ) (k : ℂ) (x y : ℝ) :
    ellipticOp η (sineMode e k) (x, y) =
      (η * e x - deriv (deriv e) x + k ^ 2 * e x) * Complex.sin (k * (y : ℂ)) := by
  rw [show sineMode e k = fun p ↦ e p.1 * (fun t : ℝ ↦ Complex.sin (k * (t : ℂ))) p.2 from rfl,
    ellipticOp_separated η k e (fun t : ℝ ↦ Complex.sin (k * (t : ℂ)))
      (by rw [(deriv_deriv_trig_mul k y).2]; ring)]; ring

/-- Exact Fourier decoupling of `(Δ + ω^2)` on a cosine mode. -/
theorem helmholtzOp_cosineMode (ω : ℂ) (e : ℝ → ℂ) (k : ℂ) (x y : ℝ) :
    helmholtzOp ω (cosineMode e k) (x, y) =
      (deriv (deriv e) x + (ω ^ 2 - k ^ 2) * e x) * Complex.cos (k * (y : ℂ)) := by
  rw [helmholtzOp_eq_neg_ellipticOp, ellipticOp_cosineMode]; ring

/-- Exact Fourier decoupling of `(Δ + ω^2)` on a sine mode. -/
theorem helmholtzOp_sineMode (ω : ℂ) (e : ℝ → ℂ) (k : ℂ) (x y : ℝ) :
    helmholtzOp ω (sineMode e k) (x, y) =
      (deriv (deriv e) x + (ω ^ 2 - k ^ 2) * e x) * Complex.sin (k * (y : ℂ)) := by
  rw [helmholtzOp_eq_neg_ellipticOp, ellipticOp_sineMode]; ring

private lemma fourierFreq_mul_top {Y : ℝ} (hY : Y ≠ 0) (m : ℕ) :
    (fourierFreq Y m : ℂ) * (Y : ℂ) = (m : ℂ) * (Real.pi : ℂ) := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY
  rw [fourierFreq_def]; push_cast; field_simp [hY']

/-- Cosine modes satisfy the homogeneous Neumann BC at `y = 0`. -/
@[simp, grind =] theorem partialY_cosineMode_zero (e : ℝ → ℂ) (k : ℂ) (x : ℝ) :
    partialY (cosineMode e k) (x, 0) = 0 := by
  rw [partialY_def, show (fun y : ℝ ↦ cosineMode e k (x, y)) =
    fun y : ℝ ↦ e x * Complex.cos (k * (y : ℂ)) from rfl,
    ((hasDerivAt_complex_trig_mul k 0).1.const_mul (e x)).deriv]; simp

/-- Cosine modes at `k = m * π / Y` satisfy the homogeneous Neumann BC at `y = Y`. -/
theorem partialY_cosineMode_top (e : ℝ → ℂ) {Y : ℝ} (hY : Y ≠ 0) (m : ℕ) (x : ℝ) :
    partialY (cosineMode e (fourierFreq Y m : ℂ)) (x, Y) = 0 := by
  rw [partialY_def, show (fun y : ℝ ↦ cosineMode e (fourierFreq Y m : ℂ) (x, y)) =
    fun y : ℝ ↦ e x * Complex.cos ((fourierFreq Y m : ℂ) * (y : ℂ)) from rfl,
    ((hasDerivAt_complex_trig_mul _ Y).1.const_mul (e x)).deriv,
    fourierFreq_mul_top hY m, Complex.sin_nat_mul_pi]; simp

/-- Sine modes at `k = m * π / Y` satisfy the homogeneous Dirichlet BC at `y = Y`. -/
theorem sineMode_top (e : ℝ → ℂ) {Y : ℝ} (hY : Y ≠ 0) (m : ℕ) (x : ℝ) :
    sineMode e (fourierFreq Y m : ℂ) (x, Y) = 0 := by
  rw [sineMode_def, fourierFreq_mul_top hY m, Complex.sin_nat_mul_pi, mul_zero]

/-- Ventcell tangential symbol `(p - q ∂_yy)` acting on a cosine mode yields `(p + q k^2)`. -/
theorem ventcellTangential_cosineMode (p_v q_v : ℂ) (e : ℝ → ℂ) (k : ℂ) (x y : ℝ) :
    p_v * cosineMode e k (x, y) - q_v * partialYY (cosineMode e k) (x, y) =
      (p_v + q_v * k ^ 2) * e x * Complex.cos (k * (y : ℂ)) := by
  have h := ventcell_sep 0 p_v q_v k e (fun t : ℝ ↦ Complex.cos (k * (t : ℂ))) (x := x)
    (by rw [(deriv_deriv_trig_mul k y).1]; ring)
  rw [show cosineMode e k = fun p ↦ e p.1 * Complex.cos (k * (p.2 : ℂ)) from rfl]
  simpa [mul_assoc] using h

/-- Right Ventcell operator on a cosine mode decouples with symbol `p_v + q_v * k^2`. -/
theorem ventcellRightOp_cosineMode (p_v q_v : ℂ) (e : ℝ → ℂ) (k : ℂ) (x y : ℝ) :
    ventcellRightOp p_v q_v (cosineMode e k) (x, y) =
      (deriv e x + (p_v + q_v * k ^ 2) * e x) * Complex.cos (k * (y : ℂ)) := by
  have h := ventcell_sep 1 p_v q_v k e (fun t : ℝ ↦ Complex.cos (k * (t : ℂ))) (x := x)
    (by rw [(deriv_deriv_trig_mul k y).1]; ring)
  rw [ventcellRightOp_def,
    show cosineMode e k = fun p ↦ e p.1 * Complex.cos (k * (p.2 : ℂ)) from rfl]
  simpa using h

/-- Left Ventcell operator on a cosine mode decouples with symbol `p_v + q_v * k^2`. -/
theorem ventcellLeftOp_cosineMode (p_v q_v : ℂ) (e : ℝ → ℂ) (k : ℂ) (x y : ℝ) :
    ventcellLeftOp p_v q_v (cosineMode e k) (x, y) =
      (-deriv e x + (p_v + q_v * k ^ 2) * e x) * Complex.cos (k * (y : ℂ)) := by
  have h := ventcell_sep (-1) p_v q_v k e (fun t : ℝ ↦ Complex.cos (k * (t : ℂ))) (x := x)
    (by rw [(deriv_deriv_trig_mul k y).1]; ring)
  rw [ventcellLeftOp_def,
    show cosineMode e k = fun p ↦ e p.1 * Complex.cos (k * (p.2 : ℂ)) from rfl]
  simpa using h

/-- Right Ventcell operator on a sine mode decouples with symbol `p_v + q_v * k^2`. -/
theorem ventcellRightOp_sineMode (p_v q_v : ℂ) (e : ℝ → ℂ) (k : ℂ) (x y : ℝ) :
    ventcellRightOp p_v q_v (sineMode e k) (x, y) =
      (deriv e x + (p_v + q_v * k ^ 2) * e x) * Complex.sin (k * (y : ℂ)) := by
  have h := ventcell_sep 1 p_v q_v k e (fun t : ℝ ↦ Complex.sin (k * (t : ℂ))) (x := x)
    (by rw [(deriv_deriv_trig_mul k y).2]; ring)
  rw [ventcellRightOp_def,
    show sineMode e k = fun p ↦ e p.1 * Complex.sin (k * (p.2 : ℂ)) from rfl]
  simpa using h

/-- Left Ventcell operator on a sine mode decouples with symbol `p_v + q_v * k^2`. -/
theorem ventcellLeftOp_sineMode (p_v q_v : ℂ) (e : ℝ → ℂ) (k : ℂ) (x y : ℝ) :
    ventcellLeftOp p_v q_v (sineMode e k) (x, y) =
      (-deriv e x + (p_v + q_v * k ^ 2) * e x) * Complex.sin (k * (y : ℂ)) := by
  have h := ventcell_sep (-1) p_v q_v k e (fun t : ℝ ↦ Complex.sin (k * (t : ℂ))) (x := x)
    (by rw [(deriv_deriv_trig_mul k y).2]; ring)
  rw [ventcellLeftOp_def,
    show sineMode e k = fun p ↦ e p.1 * Complex.sin (k * (p.2 : ℂ)) from rfl]
  simpa using h

/-- Equivalence of the 2D homogeneous PDE on `(0, Y)` and the 1D Fourier ODE for cosine modes. -/
theorem ellipticOp_cosineMode_eq_zero_iff (η : ℂ) (e : ℝ → ℂ) {Y : ℝ} (hY : 0 < Y) (m : ℕ)
    (x : ℝ) :
    (∀ y ∈ Ioo 0 Y, ellipticOp η (cosineMode e (fourierFreq Y m : ℂ)) (x, y) = 0) ↔
      η * e x - deriv (deriv e) x + (fourierFreq Y m : ℂ) ^ 2 * e x = 0 := by
  refine ⟨fun hall ↦ ?_, fun hode y _ ↦ by rw [ellipticOp_cosineMode, hode, zero_mul]⟩
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set y₀ : ℝ := Y / (2 * ((m : ℝ) + 1))
  have hval := hall y₀ ⟨div_pos hY (by positivity),
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])⟩
  rw [ellipticOp_cosineMode, mul_eq_zero] at hval; refine hval.resolve_right ?_
  have harg : fourierFreq Y m * y₀ = ((m : ℝ) / ((m : ℝ) + 1)) * (Real.pi / 2) := by
    dsimp only [y₀]; rw [fourierFreq_def]; field_simp [hY.ne', hm1.ne']
  rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, harg]
  have hfrac : (m : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one hm1).mpr (by linarith)
  have hnn : 0 ≤ ((m : ℝ) / ((m : ℝ) + 1)) * (Real.pi / 2) := by positivity
  exact Complex.ofReal_ne_zero.mpr
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'

/-- Equivalence of the 2D homogeneous PDE on `(0, Y)` and the 1D Fourier ODE for sine modes. -/
theorem ellipticOp_sineMode_eq_zero_iff (η : ℂ) (e : ℝ → ℂ) {Y : ℝ} (hY : 0 < Y)
    {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (∀ y ∈ Ioo 0 Y, ellipticOp η (sineMode e (fourierFreq Y m : ℂ)) (x, y) = 0) ↔
      η * e x - deriv (deriv e) x + (fourierFreq Y m : ℂ) ^ 2 * e x = 0 := by
  refine ⟨fun hall ↦ ?_, fun hode y _ ↦ by rw [ellipticOp_sineMode, hode, zero_mul]⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set y₀ : ℝ := Y / (2 * (m : ℝ))
  have hy0 : y₀ ∈ Ioo 0 Y := ⟨div_pos hY (by positivity),
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩
  have hval := hall y₀ hy0
  rw [ellipticOp_sineMode, mul_eq_zero] at hval; refine hval.resolve_right ?_
  rw [← Complex.ofReal_mul, show fourierFreq Y m * y₀ = Real.pi / 2 by
    dsimp only [y₀]; rw [fourierFreq_def]; field_simp [hY.ne', (by linarith : (m : ℝ) ≠ 0)],
    ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  exact one_ne_zero

end BoundaryAndFourier

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma hasDerivAt_exp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  have h := (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t h1
  change HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) _ t at h; convert h using 1; ring


/-- Positive Fourier decoupling witness: harmonic cosine mode `exp (π x) cos (π y)` with Neumann
BCs and Ventcell symbol `1 + 2 π^2`, plus Helmholtz sine mode `cos (4 x) sin (3 y)`. -/
theorem fourierMode_decoupling_witness_positive :
    let e : ℝ → ℂ := fun x ↦ Complex.exp ((Real.pi : ℂ) * (x : ℂ))
    (∀ x y : ℝ, ellipticOp 0 (cosineMode e (fourierFreq 1 1 : ℂ)) (x, y) = 0) ∧
    (∀ x : ℝ, partialY (cosineMode e (fourierFreq 1 1 : ℂ)) (x, 0) = 0 ∧
      partialY (cosineMode e (fourierFreq 1 1 : ℂ)) (x, 1) = 0) ∧
    (∀ x y : ℝ, ventcellRightOp 1 2 (cosineMode e (fourierFreq 1 1 : ℂ)) (x, y) =
      ((Real.pi : ℂ) + (1 + 2 * (Real.pi : ℂ) ^ 2)) * e x *
        Complex.cos ((Real.pi : ℂ) * (y : ℂ))) ∧
    (∀ x y : ℝ, helmholtzOp 5 (sineMode (fun t : ℝ ↦ Complex.cos (4 * (t : ℂ))) 3) (x, y) = 0) := by
  dsimp only
  have he'' : ∀ x : ℝ, deriv (deriv (fun t : ℝ ↦ Complex.exp ((Real.pi : ℂ) * (t : ℂ)))) x =
      (Real.pi : ℂ) ^ 2 * Complex.exp ((Real.pi : ℂ) * (x : ℂ)) := fun x ↦ by
    rw [show deriv (fun t : ℝ ↦ Complex.exp ((Real.pi : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ (Real.pi : ℂ) * Complex.exp ((Real.pi : ℂ) * (t : ℂ)) from
      funext fun t ↦ (hasDerivAt_exp_mul (Real.pi : ℂ) t).deriv,
      ((hasDerivAt_exp_mul (Real.pi : ℂ) x).const_mul (Real.pi : ℂ)).deriv]; ring
  refine ⟨fun x y ↦ by rw [ellipticOp_cosineMode, he'' x, fourierFreq_one, div_one]; ring,
    fun x ↦ ⟨partialY_cosineMode_zero _ _ x, partialY_cosineMode_top _ one_ne_zero 1 x⟩,
    fun x y ↦ by
      rw [ventcellRightOp_cosineMode, (hasDerivAt_exp_mul (Real.pi : ℂ) x).deriv,
        fourierFreq_one, div_one]; ring,
    fun x y ↦ by rw [helmholtzOp_sineMode, (deriv_deriv_trig_mul 4 x).1]; ring⟩

/-- Negative Fourier mode witness: constant `e(x) = 1` at `k = π, η = 1` gives `ellipticOp ≠ 0`. -/
theorem fourierMode_decoupling_witness_negative :
    ellipticOp 1 (cosineMode (fun _ ↦ (1 : ℂ)) (fourierFreq 1 1 : ℂ)) (0, 0) ≠ 0 := by
  rw [ellipticOp_cosineMode, fourierFreq_one, div_one]
  simp only [deriv_const', deriv_const, Complex.ofReal_zero, mul_zero, Complex.cos_zero, mul_one,
    sub_zero]
  intro h0; have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, sq, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
  nlinarith [Real.pi_pos]

/-- Positive strip decomposition witness (`N = 3, X = 4, L = 1/2`): `H = 1`, exact endpoints,
overlap `2 * L = 1`, and exact union `[0, 4]`. -/
theorem stripSubdomain_cover_witness_positive :
    stripWidth 4 (1 / 2) 3 = 1 ∧ stripLeft 1 0 = 0 ∧
    stripRight (stripWidth 4 (1 / 2) 3) (1 / 2) 2 = 4 ∧
    stripRight 1 (1 / 2) 0 - stripLeft 1 1 = 1 ∧
    (⋃ j < 3, Icc (stripLeft (stripWidth 4 (1 / 2) 3) j)
      (stripRight (stripWidth 4 (1 / 2) 3) (1 / 2) j)) = Icc 0 4 :=
  ⟨by rw [stripWidth_def]; norm_num, stripLeft_zero 1,
    stripRight_last (by norm_num : (3 : ℕ) ≠ 0),
    by rw [stripRight_sub_stripLeft_succ]; norm_num,
    iUnion_stripInterval_eq_Icc (by norm_num) (by norm_num) (by norm_num)⟩

/-- Negative strip decomposition witness: `L = -1/4` (`N = 2, X = 2`) leaves a gap at `1`. -/
theorem stripSubdomain_cover_witness_negative :
    (1 : ℝ) ∈ Icc (0 : ℝ) 2 ∧
    (1 : ℝ) ∉ ⋃ j < 2, Icc (stripLeft (stripWidth 2 (-(1 / 4)) 2) j)
      (stripRight (stripWidth 2 (-(1 / 4)) 2) (-(1 / 4)) j) := by
  refine ⟨by norm_num, ?_⟩
  simp only [mem_iUnion, mem_Icc, exists_prop, not_exists, not_and, not_le]
  intro j hj hjl; rw [stripRight_def, stripWidth_def]
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · norm_num
  · rw [stripLeft_def, stripWidth_def] at hjl; norm_num at hjl


end Witnesses

end Papers.arxiv_2207_09791
