module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darryl D. Holm, Ruiao Hu, Oliver D. Street,
   "Coupling of waves to sea surface currents via horizontal density gradients",
   arXiv:2202.04446 (v1), https://arxiv.org/abs/2202.04446, DOI:
   https://doi.org/10.1007/978-3-031-18988-3_8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04446.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Calculus.Gradient

/-!
# Planar Eulerian Form Calculus and 2D Jacobian Identities

Reusable planar partial-derivative, `spatialDiff`, `jacobian2D`, `eulerianFormDeriv`, and
area-`2`-form exterior-derivative identities supporting Section 2.3 of Holm–Hu–Street
(`arXiv:2202.04446v1`).

## Main declarations

* `partialSpace_*`, `spatialDiff_*`, `jacobian2D_*`, `jacobian2D_jacobi`: algebraic, chain-rule,
  and Jacobi identities on `PlanarVec`.
* `partialTime_fderiv_eq`, `partialTime_partialSpace_eq`, `partialTime_gradient_eq`,
  `partialTime_jacobian2D`, `partialTime_divRhoGrad_eq`: space-time derivative commutation on
  $C^2$ and $C^3$ fields.
* `eulerianFormDeriv_add`, `eulerianFormDeriv_smul_eq`, `eulerianFormDeriv_spatialDiff`: Leibniz
  and exactness rules for $(\partial_t + \mathcal{L}_{\hat{\mathbf{v}}})$.
* `areaFormCoeff_extDeriv_lieDerivForm`, `partialTime_areaFormCoeff_extDeriv`,
  `areaFormCoeff_extDeriv_eulerianFormDeriv`: planar area-form vorticity transport identity
  $d((\partial_t + \mathcal{L}_{\nabla^\perp\psi})\alpha) = (\partial_t + J(\psi, \cdot)) d\alpha$.

## Source correspondence

* Section 2.3 (`\eqref{eq:momap-dyn wcifs}`, `\eqref{Q-PV-def}`, `\eqref{QFW-dyn}`,
  `\eqref{PV-sys-Bdyn}`, , ) of
  `main.tex` (`arXiv:2202.04446v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04446

open ContinuousAlternatingMap MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Gradient InnerProductSpace Topology

/-! ### Section 1: Spatial Derivatives, `spatialDiff`, and `jacobian2D` Calculus -/

lemma partialSpace_const (c : ℝ) (r : PlanarVec) (i : Fin 2) :
    partialSpace i (fun _ ↦ c) r = 0 := by simp [partialSpace_apply]

lemma partialSpace_add {f g : PlanarVec → ℝ} {r : PlanarVec} {i : Fin 2}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    partialSpace i (fun y ↦ f y + g y) r = partialSpace i f r + partialSpace i g r := by
  simp only [partialSpace_apply, fderiv_fun_add hf hg, _root_.add_apply]

lemma partialSpace_sub {f g : PlanarVec → ℝ} {r : PlanarVec} {i : Fin 2}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    partialSpace i (fun y ↦ f y - g y) r = partialSpace i f r - partialSpace i g r := by
  simp only [partialSpace_apply, fderiv_fun_sub hf hg, _root_.sub_apply]

lemma partialSpace_neg (f : PlanarVec → ℝ) (r : PlanarVec) (i : Fin 2) :
    partialSpace i (fun y ↦ -f y) r = -partialSpace i f r := by
  simp [partialSpace_apply, fderiv_fun_neg]

lemma partialSpace_const_mul (c : ℝ) {f : PlanarVec → ℝ} {r : PlanarVec} {i : Fin 2}
    (hf : DifferentiableAt ℝ f r) :
    partialSpace i (fun y ↦ c * f y) r = c * partialSpace i f r := by
  simp only [partialSpace_apply, fderiv_const_mul hf, _root_.smul_apply, smul_eq_mul]

lemma partialSpace_mul {f g : PlanarVec → ℝ} {r : PlanarVec} {i : Fin 2}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    partialSpace i (fun y ↦ f y * g y) r = f r * partialSpace i g r + g r * partialSpace i f r := by
  simp only [partialSpace_apply, fderiv_fun_mul hf hg, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul]

lemma partialSpace_sq {f : PlanarVec → ℝ} {r : PlanarVec} {i : Fin 2}
    (hf : DifferentiableAt ℝ f r) :
    partialSpace i (fun y ↦ f y ^ 2) r = 2 * f r * partialSpace i f r := by
  have heq : (fun y ↦ f y ^ 2) = fun y ↦ f y * f y := by funext y; ring
  rw [heq, partialSpace_mul hf hf]; ring

lemma partialSpace_comp_real {φ : ℝ → ℝ} {g : PlanarVec → ℝ} {r : PlanarVec} {i : Fin 2}
    (hφ : DifferentiableAt ℝ φ (g r)) (hg : DifferentiableAt ℝ g r) :
    partialSpace i (fun y ↦ φ (g y)) r = deriv φ (g r) * partialSpace i g r := by
  have hc : HasFDerivAt (fun y ↦ φ (g y)) (fderiv ℝ φ (g r) ∘L fderiv ℝ g r) r :=
    hφ.hasFDerivAt.comp r hg.hasFDerivAt
  rw [partialSpace_apply, hc.fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv]
  simp [partialSpace_apply, smul_eq_mul, mul_comm]

lemma partialSpace_div {f g : PlanarVec → ℝ} {r : PlanarVec} {i : Fin 2}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) (hg0 : g r ≠ 0) :
    partialSpace i (fun y ↦ f y / g y) r =
      (partialSpace i f r * g r - f r * partialSpace i g r) / g r ^ 2 := by
  have heq : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := by funext y; ring
  rw [heq, partialSpace_mul hf (hg.fun_inv hg0),
    partialSpace_comp_real (φ := Inv.inv) (differentiableAt_inv hg0) hg, deriv_inv]
  field_simp [hg0]; ring

lemma spatialDiff_add {f g : PlanarVec → ℝ} {r : PlanarVec}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    spatialDiff (fun y ↦ f y + g y) r = spatialDiff f r + spatialDiff g r := by
  ext ξ; simp [spatialDiff_apply, fderiv_fun_add hf hg]

lemma spatialDiff_sub {f g : PlanarVec → ℝ} {r : PlanarVec}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    spatialDiff (fun y ↦ f y - g y) r = spatialDiff f r - spatialDiff g r := by
  ext ξ; simp [spatialDiff_apply, fderiv_fun_sub hf hg]

lemma spatialDiff_neg (f : PlanarVec → ℝ) (r : PlanarVec) :
    spatialDiff (fun y ↦ -f y) r = -spatialDiff f r := by
  ext ξ; simp [spatialDiff_apply, fderiv_fun_neg]

lemma spatialDiff_const_mul (c : ℝ) {f : PlanarVec → ℝ} {r : PlanarVec}
    (hf : DifferentiableAt ℝ f r) :
    spatialDiff (fun y ↦ c * f y) r = c • spatialDiff f r := by
  ext ξ; simp [spatialDiff_apply, fderiv_const_mul hf]

lemma spatialDiff_mul {f g : PlanarVec → ℝ} {r : PlanarVec}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) :
    spatialDiff (fun y ↦ f y * g y) r = f r • spatialDiff g r + g r • spatialDiff f r := by
  ext ξ; simp [spatialDiff_apply, fderiv_fun_mul hf hg]

lemma spatialDiff_sq {f : PlanarVec → ℝ} {r : PlanarVec} (hf : DifferentiableAt ℝ f r) :
    spatialDiff (fun y ↦ f y ^ 2) r = (2 * f r) • spatialDiff f r := by
  have heq : (fun y ↦ f y ^ 2) = fun y ↦ f y * f y := by funext y; ring
  rw [heq, spatialDiff_mul hf hf, ← add_smul, two_mul]

lemma jacobian2D_congr_nhds {f₁ f₂ g₁ g₂ : PlanarVec → ℝ} {r : PlanarVec}
    (hf : f₁ =ᶠ[𝓝 r] f₂) (hg : g₁ =ᶠ[𝓝 r] g₂) :
    jacobian2D f₁ g₁ r = jacobian2D f₂ g₂ r := by
  simp only [jacobian2D_eq_partials, partialSpace_apply, hf.fderiv_eq, hg.fderiv_eq]

lemma jacobian2D_add_left {f₁ f₂ g : PlanarVec → ℝ} {r : PlanarVec}
    (hf₁ : DifferentiableAt ℝ f₁ r) (hf₂ : DifferentiableAt ℝ f₂ r) :
    jacobian2D (fun y ↦ f₁ y + f₂ y) g r = jacobian2D f₁ g r + jacobian2D f₂ g r := by
  simp only [jacobian2D_eq_partials, partialSpace_add hf₁ hf₂]; ring

lemma jacobian2D_sub_left {f₁ f₂ g : PlanarVec → ℝ} {r : PlanarVec}
    (hf₁ : DifferentiableAt ℝ f₁ r) (hf₂ : DifferentiableAt ℝ f₂ r) :
    jacobian2D (fun y ↦ f₁ y - f₂ y) g r = jacobian2D f₁ g r - jacobian2D f₂ g r := by
  simp only [jacobian2D_eq_partials, partialSpace_sub hf₁ hf₂]; ring

lemma jacobian2D_neg_left (f g : PlanarVec → ℝ) (r : PlanarVec) :
    jacobian2D (fun y ↦ -f y) g r = -jacobian2D f g r := by
  simp only [jacobian2D_eq_partials, partialSpace_neg]; ring

lemma jacobian2D_add_right {f g₁ g₂ : PlanarVec → ℝ} {r : PlanarVec}
    (hg₁ : DifferentiableAt ℝ g₁ r) (hg₂ : DifferentiableAt ℝ g₂ r) :
    jacobian2D f (fun y ↦ g₁ y + g₂ y) r = jacobian2D f g₁ r + jacobian2D f g₂ r := by
  simp only [jacobian2D_eq_partials, partialSpace_add hg₁ hg₂]; ring

lemma jacobian2D_sub_right {f g₁ g₂ : PlanarVec → ℝ} {r : PlanarVec}
    (hg₁ : DifferentiableAt ℝ g₁ r) (hg₂ : DifferentiableAt ℝ g₂ r) :
    jacobian2D f (fun y ↦ g₁ y - g₂ y) r = jacobian2D f g₁ r - jacobian2D f g₂ r := by
  simp only [jacobian2D_eq_partials, partialSpace_sub hg₁ hg₂]; ring

lemma jacobian2D_neg_right (f g : PlanarVec → ℝ) (r : PlanarVec) :
    jacobian2D f (fun y ↦ -g y) r = -jacobian2D f g r := by
  simp only [jacobian2D_eq_partials, partialSpace_neg]; ring

lemma jacobian2D_const_mul_left (c : ℝ) {f g : PlanarVec → ℝ} {r : PlanarVec}
    (hf : DifferentiableAt ℝ f r) : jacobian2D (fun y ↦ c * f y) g r = c * jacobian2D f g r := by
  simp only [jacobian2D_eq_partials, partialSpace_const_mul c hf]; ring

lemma jacobian2D_const_mul_right (c : ℝ) {f g : PlanarVec → ℝ} {r : PlanarVec}
    (hg : DifferentiableAt ℝ g r) : jacobian2D f (fun y ↦ c * g y) r = c * jacobian2D f g r := by
  simp only [jacobian2D_eq_partials, partialSpace_const_mul c hg]; ring

lemma jacobian2D_mul_left {f₁ f₂ g : PlanarVec → ℝ} {r : PlanarVec}
    (hf₁ : DifferentiableAt ℝ f₁ r) (hf₂ : DifferentiableAt ℝ f₂ r) :
    jacobian2D (fun y ↦ f₁ y * f₂ y) g r =
      f₁ r * jacobian2D f₂ g r + f₂ r * jacobian2D f₁ g r := by
  simp only [jacobian2D_eq_partials, partialSpace_mul hf₁ hf₂]; ring

lemma jacobian2D_mul_right {f g₁ g₂ : PlanarVec → ℝ} {r : PlanarVec}
    (hg₁ : DifferentiableAt ℝ g₁ r) (hg₂ : DifferentiableAt ℝ g₂ r) :
    jacobian2D f (fun y ↦ g₁ y * g₂ y) r =
      g₁ r * jacobian2D f g₂ r + g₂ r * jacobian2D f g₁ r := by
  simp only [jacobian2D_eq_partials, partialSpace_mul hg₁ hg₂]; ring

lemma jacobian2D_comp_real_right {f : PlanarVec → ℝ} {φ : ℝ → ℝ} {g : PlanarVec → ℝ}
    {r : PlanarVec} (hφ : DifferentiableAt ℝ φ (g r)) (hg : DifferentiableAt ℝ g r) :
    jacobian2D f (fun y ↦ φ (g y)) r = deriv φ (g r) * jacobian2D f g r := by
  simp only [jacobian2D_eq_partials, partialSpace_comp_real hφ hg]; ring

lemma jacobian2D_comp_real_left {φ : ℝ → ℝ} {f g : PlanarVec → ℝ}
    {r : PlanarVec} (hφ : DifferentiableAt ℝ φ (f r)) (hf : DifferentiableAt ℝ f r) :
    jacobian2D (fun y ↦ φ (f y)) g r = deriv φ (f r) * jacobian2D f g r := by
  rw [jacobian2D_swap, jacobian2D_comp_real_right hφ hf, jacobian2D_swap g f r]; ring

private lemma partialSpace_partialSpace_eq {u : PlanarVec → ℝ} {r : PlanarVec}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) r) (i j : Fin 2) :
    partialSpace i (partialSpace j u) r =
      fderiv ℝ (fderiv ℝ u) r (planarBasis i) (planarBasis j) := by
  let ev := ContinuousLinearMap.apply ℝ ℝ (planarBasis j)
  have heq : partialSpace j u = ev ∘ fderiv ℝ u := by
    funext y; simp [partialSpace_apply, planarBasis_def, ev]
  rw [partialSpace_def, heq, (ev.hasFDerivAt.comp r hu.hasFDerivAt).fderiv]; rfl

private lemma differentiableAt_partialSpace {u : PlanarVec → ℝ} {r : PlanarVec}
    (hu : ContDiffAt ℝ 2 u r) (j : Fin 2) : DifferentiableAt ℝ (partialSpace j u) r := by
  let ev := ContinuousLinearMap.apply ℝ ℝ (planarBasis j)
  have heq : partialSpace j u = ev ∘ fderiv ℝ u := by
    funext y; simp [partialSpace_apply, planarBasis_def, ev]
  rw [heq]
  exact ev.differentiableAt.comp r
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma partialSpace_jacobian2D_eq {u v : PlanarVec → ℝ} {r : PlanarVec}
    (hu : ContDiffAt ℝ 2 u r) (hv : ContDiffAt ℝ 2 v r) (i : Fin 2) :
    partialSpace i (jacobian2D u v) r =
      partialSpace i (partialSpace 0 u) r * partialSpace 1 v r +
        partialSpace 0 u r * partialSpace i (partialSpace 1 v) r -
      (partialSpace i (partialSpace 1 u) r * partialSpace 0 v r +
        partialSpace 1 u r * partialSpace i (partialSpace 0 v) r) := by
  have heq : jacobian2D u v = fun y ↦
      partialSpace 0 u y * partialSpace 1 v y - partialSpace 1 u y * partialSpace 0 v y := by
    funext y; exact jacobian2D_eq_partials u v y
  have hu0 := differentiableAt_partialSpace hu 0; have hu1 := differentiableAt_partialSpace hu 1
  have hv0 := differentiableAt_partialSpace hv 0; have hv1 := differentiableAt_partialSpace hv 1
  rw [heq, partialSpace_sub (hu0.fun_mul hv1) (hu1.fun_mul hv0), partialSpace_mul hu0 hv1,
    partialSpace_mul hu1 hv0]; ring

/-- Jacobi identity for the canonical 2D Poisson bracket `jacobian2D`:
$J(\psi, J(f, g)) = J(J(\psi, f), g) + J(f, J(\psi, g))$. -/
theorem jacobian2D_jacobi {ψ f g : PlanarVec → ℝ} {r : PlanarVec}
    (hψ : ContDiffAt ℝ 2 ψ r) (hf : ContDiffAt ℝ 2 f r) (hg : ContDiffAt ℝ 2 g r) :
    jacobian2D ψ (jacobian2D f g) r =
      jacobian2D (jacobian2D ψ f) g r + jacobian2D f (jacobian2D ψ g) r := by
  have hsym (u : PlanarVec → ℝ) (hu : ContDiffAt ℝ 2 u r) :
      partialSpace 0 (partialSpace 1 u) r = partialSpace 1 (partialSpace 0 u) r := by
    have hd : DifferentiableAt ℝ (fderiv ℝ u) r :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [partialSpace_partialSpace_eq hd, partialSpace_partialSpace_eq hd]
    exact (hu.isSymmSndFDerivAt (by norm_num)).eq (planarBasis 0) (planarBasis 1)
  simp only [jacobian2D_eq_partials, partialSpace_jacobian2D_eq hψ hf,
    partialSpace_jacobian2D_eq hψ hg, partialSpace_jacobian2D_eq hf hg,
    hsym ψ hψ, hsym f hf, hsym g hg]; ring

/-! ### Section 2: Space-Time Regularity, Mixed Partials, and Derivative Commutation -/

lemma contDiffAt_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → PlanarVec → G} {n : WithTop ℕ∞} {t : ℝ} {r : PlanarVec}
    (hF : ContDiffAt ℝ n (Function.uncurry F) (t, r)) : ContDiffAt ℝ n (F t) r :=
  hF.comp r ((contDiffAt_const (c := t)).prodMk contDiffAt_id)

private lemma differentiableAt_uncurry_ev {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → PlanarVec → G} {m : ℕ} {t : ℝ} {r : PlanarVec}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) (Function.uncurry F) (t, r)) :
    ∀ᶠ p in 𝓝 (t, r), DifferentiableAt ℝ (Function.uncurry F) p := by
  filter_upwards [hF.eventually (by norm_num)] with p hp
  exact hp.differentiableAt (by positivity)

private lemma fderiv_slice_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → PlanarVec → G} {p : ℝ × PlanarVec}
    (hp : DifferentiableAt ℝ (Function.uncurry F) p) :
    fderiv ℝ (F p.1) p.2 =
      (fderiv ℝ (Function.uncurry F) p).comp (ContinuousLinearMap.inr ℝ ℝ PlanarVec) := by
  have hinr : HasFDerivAt (fun y : PlanarVec ↦ (p.1, y))
      (ContinuousLinearMap.inr ℝ ℝ PlanarVec) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hcomp : F p.1 = Function.uncurry F ∘ fun y : PlanarVec ↦ (p.1, y) := rfl
  rw [hcomp]; exact (hp.hasFDerivAt.comp p.2 hinr).fderiv

private lemma partialTime_eventuallyEq_fderiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → PlanarVec → G} {m : ℕ} {t : ℝ} {r : PlanarVec}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) (Function.uncurry F) (t, r)) :
    partialTime F t =ᶠ[𝓝 r] fun y ↦ fderiv ℝ (Function.uncurry F) (t, y) (1, 0) := by
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
    (differentiableAt_uncurry_ev hF)] with y hy
  have hts : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  rw [partialTime_apply]; exact (hy.hasFDerivAt.comp_hasDerivAt t hts).deriv

lemma differentiableAt_gradient {f : PlanarVec → ℝ} {r : PlanarVec}
    (hf : ContDiffAt ℝ 2 f r) : DifferentiableAt ℝ (gradient f) r :=
  ((InnerProductSpace.toDual ℝ PlanarVec).symm.toContinuousLinearMap.differentiableAt).comp
    r ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

lemma contDiffAt_gradient {f : PlanarVec → ℝ} {m : ℕ} {r : PlanarVec}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f r) : ContDiffAt ℝ m (gradient f) r :=
  ((InnerProductSpace.toDual ℝ PlanarVec).symm.toContinuousLinearMap.contDiff.contDiffAt).comp r
    (hf.fderiv_right (by exact_mod_cast le_rfl))

lemma contDiffAt_uncurry_gradient {f : ℝ → PlanarVec → ℝ} {m : ℕ} {t : ℝ} {r : PlanarVec}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) (Function.uncurry f) (t, r)) :
    ContDiffAt ℝ m (Function.uncurry (fun s y ↦ gradient (f s) y)) (t, r) := by
  let L : (ℝ × PlanarVec →L[ℝ] ℝ) →L[ℝ] PlanarVec :=
    (InnerProductSpace.toDual ℝ PlanarVec).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ ℝ PlanarVec))
  have hslice : Function.uncurry (fun s y ↦ gradient (f s) y) =ᶠ[𝓝 (t, r)]
      fun p : ℝ × PlanarVec ↦ L (fderiv ℝ (Function.uncurry f) p) := by
    filter_upwards [differentiableAt_uncurry_ev hf] with p hp
    change gradient (f p.1) p.2 = _; rw [gradient, fderiv_slice_eq hp]; rfl
  refine ContDiffAt.congr_of_eventuallyEq ?_ hslice
  exact L.contDiff.contDiffAt.comp (t, r) (hf.fderiv_right (by exact_mod_cast le_rfl))

lemma differentiableAt_perpGrad2D {f : PlanarVec → ℝ} {r : PlanarVec}
    (hf : ContDiffAt ℝ 2 f r) : DifferentiableAt ℝ (perpGrad2D f) r := by
  have heq : perpGrad2D f = EuclideanSpace.rotQuarterFinTwoₗᵢ ∘ gradient f := by
    funext y; rw [perpGrad2D_def]; rfl
  rw [heq]; exact EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.differentiableAt.comp r
    (differentiableAt_gradient hf)

lemma contDiffAt_perpGrad2D {f : PlanarVec → ℝ} {m : ℕ} {r : PlanarVec}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f r) : ContDiffAt ℝ m (perpGrad2D f) r := by
  have heq : perpGrad2D f =
      EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap ∘ gradient f := by
    funext y; rw [perpGrad2D_def]; rfl
  rw [heq]; exact EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.contDiff.contDiffAt.comp
    r (contDiffAt_gradient hf)

lemma contDiffAt_uncurry_perpGrad2D {ψ : ℝ → PlanarVec → ℝ} {m : ℕ} {t : ℝ} {r : PlanarVec}
    (hψ : ContDiffAt ℝ (m + 1 : ℕ) (Function.uncurry ψ) (t, r)) :
    ContDiffAt ℝ m (Function.uncurry (fun s ↦ perpGrad2D (ψ s))) (t, r) := by
  have heq : Function.uncurry (fun s ↦ perpGrad2D (ψ s)) =
      fun p : ℝ × PlanarVec ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ (gradient (ψ p.1) p.2) := by
    ext p i; simp [Function.uncurry, perpGrad2D_def]
  rw [heq]; exact EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.contDiff.contDiffAt.comp
    (t, r) (contDiffAt_uncurry_gradient hψ)

lemma differentiableAt_sharpOneForm {v : PlanarVec → PlanarVec} {r : PlanarVec}
    (hv : DifferentiableAt ℝ v r) : DifferentiableAt ℝ (sharpOneForm v) r := by
  have hsh : sharpOneForm v = fun y ↦
      (ofSubsingletonLIE (𝕜 := ℝ) (E := PlanarVec) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
        (innerSL ℝ (v y)) := by funext y; rw [sharpOneForm_def]; rfl
  rw [hsh]; exact ContinuousLinearMap.differentiableAt _ |>.comp r
    ((innerSL ℝ).differentiableAt.comp r hv)

lemma differentiableAt_sharpOneForm_time {v : ℝ → PlanarVec → PlanarVec}
    {t : ℝ} {r : PlanarVec} (hv : DifferentiableAt ℝ (fun s ↦ v s r) t) :
    DifferentiableAt ℝ (fun s ↦ sharpOneForm (v s) r) t := by
  have hsh : (fun s ↦ sharpOneForm (v s) r) = fun s ↦
      (ofSubsingletonLIE (𝕜 := ℝ) (E := PlanarVec) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
        (innerSL ℝ (v s r)) := by funext s; rw [sharpOneForm_def]; rfl
  rw [hsh]; exact ContinuousLinearMap.differentiableAt _ |>.comp t
    ((innerSL ℝ).differentiableAt.comp t hv)

lemma contDiffAt_uncurry_sharpOneForm {v : ℝ → PlanarVec → PlanarVec} {m : ℕ}
    {t : ℝ} {r : PlanarVec} (hv : ContDiffAt ℝ m (Function.uncurry v) (t, r)) :
    ContDiffAt ℝ m (Function.uncurry (fun s y ↦ sharpOneForm (v s) y)) (t, r) := by
  let L : PlanarVec →L[ℝ] (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := PlanarVec) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap.comp
      (innerSL ℝ)
  have heq : Function.uncurry (fun s y ↦ sharpOneForm (v s) y) =
      fun p : ℝ × PlanarVec ↦ L (v p.1 p.2) := by
    funext p; rw [Function.uncurry, sharpOneForm_def]; rfl
  rw [heq]; exact L.contDiff.contDiffAt.comp (t, r) hv

lemma differentiableAt_spatialDiff {f : PlanarVec → ℝ} {r : PlanarVec}
    (hf : ContDiffAt ℝ 2 f r) : DifferentiableAt ℝ (spatialDiff f) r := by
  rw [spatialDiff_eq_sharpOneForm_gradient]
  exact differentiableAt_sharpOneForm (differentiableAt_gradient hf)

lemma contDiffAt_uncurry_spatialDiff {f : ℝ → PlanarVec → ℝ} {m : ℕ}
    {t : ℝ} {r : PlanarVec} (hf : ContDiffAt ℝ (m + 1 : ℕ) (Function.uncurry f) (t, r)) :
    ContDiffAt ℝ m (Function.uncurry (fun s y ↦ spatialDiff (f s) y)) (t, r) := by
  have heq : Function.uncurry (fun s y ↦ spatialDiff (f s) y) =
      Function.uncurry (fun s y ↦ sharpOneForm (gradient (f s)) y) := by
    funext p; simp [spatialDiff_eq_sharpOneForm_gradient]
  rw [heq]; exact contDiffAt_uncurry_sharpOneForm (contDiffAt_uncurry_gradient hf)

lemma partialTime_fderiv_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → PlanarVec → G} {t : ℝ} {r : PlanarVec}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (t, r)) (w : PlanarVec) :
    DifferentiableAt ℝ (fun s ↦ fderiv ℝ (F s) r) t ∧
      deriv (fun s ↦ fderiv ℝ (F s) r w) t = fderiv ℝ (fun y ↦ partialTime F t y) r w := by
  let U := Function.uncurry F
  have hU_ev := differentiableAt_uncurry_ev (m := 1) hF
  have hdf : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) (t, r)) (t, r) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hs_ev : ∀ᶠ s in 𝓝 t,
      fderiv ℝ (F s) r = (fderiv ℝ U (s, r)).comp (ContinuousLinearMap.inr ℝ ℝ PlanarVec) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hU_ev] with s hs
    exact fderiv_slice_eq hs
  let pre : (ℝ × PlanarVec →L[ℝ] G) →L[ℝ] (PlanarVec →L[ℝ] G) :=
    ContinuousLinearMap.precomp G (ContinuousLinearMap.inr ℝ ℝ PlanarVec)
  have hs1 : HasDerivAt (fun s : ℝ ↦ (s, r)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t r)
  have hpre := pre.hasFDerivAt.comp (t, r) hdf
  have hcomp_s : HasDerivAt (fun s ↦ (fderiv ℝ U (s, r)).comp
      (ContinuousLinearMap.inr ℝ ℝ PlanarVec))
      ((fderiv ℝ (fderiv ℝ U) (t, r) (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ PlanarVec)) t := by
    exact hpre.comp_hasDerivAt t hs1
  have hd_s := hcomp_s.congr_of_eventuallyEq hs_ev
  refine ⟨hd_s.differentiableAt, ?_⟩
  have heval_s : deriv (fun s ↦ fderiv ℝ (F s) r w) t =
      fderiv ℝ (fderiv ℝ U) (t, r) (1, 0) (0, w) :=
    ((ContinuousLinearMap.apply ℝ G w).hasFDerivAt.comp_hasDerivAt t hd_s).deriv
  have hy1 : HasFDerivAt (fun y : PlanarVec ↦ (t, y))
      (ContinuousLinearMap.inr ℝ ℝ PlanarVec) r :=
    (hasFDerivAt_const t r).prodMk (hasFDerivAt_id r)
  have hcomp_y := (ContinuousLinearMap.apply ℝ G ((1 : ℝ), (0 : PlanarVec))).hasFDerivAt.comp r
    (hdf.comp r hy1)
  have hd_y := hcomp_y.congr_of_eventuallyEq (partialTime_eventuallyEq_fderiv (m := 1) hF)
  rw [heval_s, hd_y.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.inr_apply]
  exact (hF.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, w)

lemma differentiableAt_spatialDiff_time {f : ℝ → PlanarVec → ℝ}
    {t : ℝ} {r : PlanarVec} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t, r)) :
    DifferentiableAt ℝ (fun s ↦ spatialDiff (f s) r) t := by
  have heq : (fun s ↦ spatialDiff (f s) r) = fun s ↦
      (ofSubsingletonLIE (𝕜 := ℝ) (E := PlanarVec) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
        (fderiv ℝ (f s) r) := by funext s; ext ξ; simp [spatialDiff_apply, ofSubsingletonLIE]
  rw [heq]; exact ContinuousLinearMap.differentiableAt _ |>.comp t (partialTime_fderiv_eq hf 0).1

lemma contDiffAt_partialTime {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ → PlanarVec → G} {m : ℕ} {t : ℝ} {r : PlanarVec}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) (Function.uncurry F) (t, r)) :
    ContDiffAt ℝ m (partialTime F t) r := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (partialTime_eventuallyEq_fderiv hF)
  exact (ContinuousLinearMap.apply ℝ G ((1 : ℝ), (0 : PlanarVec))).contDiff.contDiffAt.comp r
    ((hF.fderiv_right (by exact_mod_cast le_rfl)).comp r
      ((contDiffAt_const (c := t)).prodMk contDiffAt_id))

lemma partialTime_partialSpace_eq {f : ℝ → PlanarVec → ℝ} {t : ℝ} {r : PlanarVec} (i : Fin 2)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t, r)) :
    DifferentiableAt ℝ (fun s ↦ partialSpace i (f s) r) t ∧
      partialTime (fun s y ↦ partialSpace i (f s) y) t r =
        partialSpace i (partialTime f t) r := by
  have hpf := partialTime_fderiv_eq hf (planarBasis i)
  let ev := ContinuousLinearMap.apply ℝ ℝ (planarBasis i)
  have heq : (fun s ↦ partialSpace i (f s) r) = ev ∘ (fun s ↦ fderiv ℝ (f s) r) := by
    funext s; simp [partialSpace_apply, planarBasis_def, ev]
  refine ⟨by rw [heq]; exact ev.differentiableAt.comp t hpf.1, ?_⟩
  simp only [partialTime_apply, partialSpace_def]; exact hpf.2

lemma partialTime_gradient_eq {f : ℝ → PlanarVec → ℝ} {t : ℝ} {r : PlanarVec}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t, r)) :
    DifferentiableAt ℝ (fun s ↦ gradient (f s) r) t ∧
      partialTime (fun s y ↦ gradient (f s) y) t r = gradient (partialTime f t) r := by
  have hd : DifferentiableAt ℝ (fun s ↦ gradient (f s) r) t :=
    ((InnerProductSpace.toDual ℝ PlanarVec).symm.toContinuousLinearMap.differentiableAt).comp t
      (partialTime_fderiv_eq hf 0).1
  refine ⟨hd, ?_⟩
  have hcoord (i : Fin 2) : partialTime (fun s y ↦ gradient (f s) y) t r i =
      gradient (partialTime f t) r i := by
    have hpr := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt
      t hd.hasDerivAt).deriv
    change deriv (fun s ↦ gradient (f s) r i) t = (deriv (fun s ↦ gradient (f s) r) t) i at hpr
    rw [partialTime_apply, ← hpr, gradient_coord (partialTime f t) r i,
      ← (partialTime_partialSpace_eq i hf).2, partialTime_apply]
    simp only [gradient_coord]
  exact planarVec_ext (hcoord 0) (hcoord 1)

lemma partialTime_jacobian2D {f g : ℝ → PlanarVec → ℝ} {t : ℝ} {r : PlanarVec}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t, r))
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (t, r)) :
    partialTime (fun s y ↦ jacobian2D (f s) (g s) y) t r =
      jacobian2D (partialTime f t) (g t) r + jacobian2D (f t) (partialTime g t) r := by
  have hf0 := partialTime_partialSpace_eq 0 hf; have hf1 := partialTime_partialSpace_eq 1 hf
  have hg0 := partialTime_partialSpace_eq 0 hg; have hg1 := partialTime_partialSpace_eq 1 hg
  have heq : (fun s ↦ jacobian2D (f s) (g s) r) = fun s ↦
      partialSpace 0 (f s) r * partialSpace 1 (g s) r -
        partialSpace 1 (f s) r * partialSpace 0 (g s) r := by
    funext s; exact jacobian2D_eq_partials (f s) (g s) r
  rw [partialTime_apply, heq, deriv_fun_sub (hf0.1.fun_mul hg1.1) (hf1.1.fun_mul hg0.1),
    deriv_fun_mul hf0.1 hg1.1, deriv_fun_mul hf1.1 hg0.1]
  simp only [← partialTime_apply, hf0.2, hf1.2, hg0.2, hg1.2, jacobian2D_eq_partials]; ring

lemma partialTime_divRhoGrad_eq {ρ ψ : ℝ → PlanarVec → ℝ} {t : ℝ} {r : PlanarVec}
    (hρ : ContDiffAt ℝ 2 (Function.uncurry ρ) (t, r))
    (hψ : ContDiffAt ℝ 3 (Function.uncurry ψ) (t, r)) :
    partialTime (fun s y ↦ divRhoGrad (ρ s) (ψ s) y) t r =
      divRhoGrad (partialTime ρ t) (ψ t) r + divRhoGrad (ρ t) (partialTime ψ t) r := by
  let F : ℝ → PlanarVec → PlanarVec := fun s y ↦ ρ s y • gradient (ψ s) y
  have hF : ContDiffAt ℝ 2 (Function.uncurry F) (t, r) :=
    hρ.smul (contDiffAt_uncurry_gradient hψ)
  have hd (i : Fin 2) := partialTime_fderiv_eq hF (planarBasis i)
  have hpart (i : Fin 2) : DifferentiableAt ℝ (fun s ↦ fderiv ℝ (F s) r (planarBasis i) i) t ∧
      deriv (fun s ↦ fderiv ℝ (F s) r (planarBasis i) i) t =
        fderiv ℝ (fun y ↦ partialTime F t y) r (planarBasis i) i := by
    let e0 := ContinuousLinearMap.apply ℝ PlanarVec (planarBasis i)
    let e1 := EuclideanSpace.proj (𝕜 := ℝ) i
    have hd_i := e0.differentiableAt.comp t (hd i).1
    refine ⟨e1.differentiableAt.comp t hd_i, ?_⟩
    have h1 := (e1.hasFDerivAt.comp_hasDerivAt t hd_i.hasDerivAt).deriv
    change deriv (fun s ↦ fderiv ℝ (F s) r (planarBasis i) i) t =
      (deriv (fun s ↦ fderiv ℝ (F s) r (planarBasis i)) t) i at h1
    rw [h1, (hd i).2]
  have hF_ev : partialTime F t =ᶠ[𝓝 r] fun y ↦
      partialTime ρ t y • gradient (ψ t) y + ρ t y • gradient (partialTime ψ t) y := by
    have hρ_ev : ∀ᶠ y in 𝓝 r, ContDiffAt ℝ 2 (Function.uncurry ρ) (t, y) :=
      (continuousAt_const.prodMk continuousAt_id).eventually (hρ.eventually (by norm_num))
    have hψ_ev : ∀ᶠ y in 𝓝 r, ContDiffAt ℝ 2 (Function.uncurry ψ) (t, y) :=
      (continuousAt_const.prodMk continuousAt_id).eventually
        ((hψ.of_le (by norm_num)).eventually (by norm_num))
    filter_upwards [hρ_ev, hψ_ev] with y hρy hψy
    have h1 : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have hρd := (hρy.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t h1
    have hρt : DifferentiableAt ℝ (fun s ↦ ρ s y) t := hρd.differentiableAt
    have hgr := partialTime_gradient_eq hψy
    rw [partialTime_apply]
    change deriv (fun s ↦ ρ s y • gradient (ψ s) y) t = _
    rw [deriv_fun_smul hρt hgr.1, ← partialTime_apply, ← partialTime_apply, hgr.2]; abel
  have hfd_add : fderiv ℝ (fun y ↦ partialTime F t y) r =
      fderiv ℝ (fun y ↦ partialTime ρ t y • gradient (ψ t) y) r +
      fderiv ℝ (fun y ↦ ρ t y • gradient (partialTime ψ t) y) r := by
    have h1 : DifferentiableAt ℝ (fun y ↦ partialTime ρ t y • gradient (ψ t) y) r :=
      ((contDiffAt_partialTime (m := 1) hρ).differentiableAt one_ne_zero).smul
        (differentiableAt_gradient ((contDiffAt_slice hψ).of_le (by norm_num)))
    have h2 : DifferentiableAt ℝ (fun y ↦ ρ t y • gradient (partialTime ψ t) y) r :=
      ((contDiffAt_slice hρ).differentiableAt (by norm_num)).smul
        (differentiableAt_gradient (contDiffAt_partialTime (m := 2) hψ))
    rw [hF_ev.fderiv_eq, fderiv_fun_add h1 h2]
  have hdiv_eq : (fun s ↦ divRhoGrad (ρ s) (ψ s) r) = fun s ↦
      fderiv ℝ (F s) r (planarBasis 0) 0 + fderiv ℝ (F s) r (planarBasis 1) 1 := by
    funext s; simp only [divRhoGrad_apply, pointwiseDiv_euclideanFinTwo_eq, planarBasis_def, F]
  rw [partialTime_apply, hdiv_eq, deriv_fun_add (hpart 0).1 (hpart 1).1, (hpart 0).2,
    (hpart 1).2, hfd_add]
  simp only [divRhoGrad_apply, pointwiseDiv_euclideanFinTwo_eq, planarBasis_def, _root_.add_apply,
    PiLp.add_apply]; ring

/-! ### Section 3: Eulerian Form Derivative and Area `2`-Form Commutation -/

lemma eulerianFormDeriv_add {v : ℝ → PlanarVec → PlanarVec}
    {ω₁ ω₂ : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ} {t : ℝ} {r : PlanarVec}
    (hω₁t : DifferentiableAt ℝ (fun s ↦ ω₁ s r) t)
    (hω₂t : DifferentiableAt ℝ (fun s ↦ ω₂ s r) t)
    (hω₁x : DifferentiableAt ℝ (ω₁ t) r) (hω₂x : DifferentiableAt ℝ (ω₂ t) r) :
    eulerianFormDeriv v (fun s y ↦ ω₁ s y + ω₂ s y) t r =
      eulerianFormDeriv v ω₁ t r + eulerianFormDeriv v ω₂ t r := by
  rw [eulerianFormDeriv_def, eulerianFormDeriv_def, eulerianFormDeriv_def,
    partialTimeForm_def, partialTimeForm_def, partialTimeForm_def, deriv_fun_add hω₁t hω₂t]
  change _ + lieDerivForm (v t) (ω₁ t + ω₂ t) r = _
  rw [lieDerivForm_add (V := v t) hω₁x hω₂x]; abel

lemma eulerianFormDeriv_smul_eq {v : ℝ → PlanarVec → PlanarVec}
    {f : ℝ → PlanarVec → ℝ} {ω : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ}
    {t : ℝ} {r : PlanarVec}
    (hft : DifferentiableAt ℝ (fun s ↦ f s r) t)
    (hωt : DifferentiableAt ℝ (fun s ↦ ω s r) t)
    (hfx : DifferentiableAt ℝ (f t) r) (hωx : DifferentiableAt ℝ (ω t) r) :
    eulerianFormDeriv v (fun s y ↦ f s y • ω s y) t r =
      materialDeriv v f t r • ω t r + f t r • eulerianFormDeriv v ω t r := by
  have hpt : partialTimeForm (fun s y ↦ f s y • ω s y) t r =
      partialTime f t r • ω t r + f t r • partialTimeForm ω t r := by
    rw [partialTimeForm_def, partialTimeForm_def, partialTime_apply, deriv_fun_smul hft hωt]; abel
  have hlie : lieDerivForm (v t) (fun y ↦ f t y • ω t y) r =
      ⟪v t r, gradient (f t) r⟫_ℝ • ω t r + f t r • lieDerivForm (v t) (ω t) r := by
    rw [lieDerivForm_def, lieDerivForm_def, fderiv_fun_smul hfx hωx]
    ext ξ; simp only [_root_.add_apply, _root_.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.smulRight_apply,
      fderivCompContinuousLinearMap_apply, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton]
    rw [real_inner_comm, inner_gradient_left]; ring
  rw [eulerianFormDeriv_def, hpt, hlie, eulerianFormDeriv_def, materialDeriv_apply, add_smul,
    smul_add]; abel

lemma eulerianFormDeriv_spatialDiff {v : ℝ → PlanarVec → PlanarVec}
    {f : ℝ → PlanarVec → ℝ} {t : ℝ} {r : PlanarVec}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t, r))
    (hft : ContDiffAt ℝ 2 (f t) r)
    (hv : DifferentiableAt ℝ (v t) r) :
    eulerianFormDeriv v (fun s y ↦ spatialDiff (f s) y) t r =
      spatialDiff (materialDeriv v f t) r := by
  have hωt := differentiableAt_spatialDiff_time hf
  have hωx := differentiableAt_spatialDiff hft
  have hpt : partialTimeForm (fun s y ↦ spatialDiff (f s) y) t r =
      spatialDiff (partialTime f t) r := by
    ext ξ; have hev : ξ = fun _ ↦ ξ 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hev, partialTimeForm_apply hωt (ξ 0)]; simp only [spatialDiff_apply_const]
    exact (partialTime_fderiv_eq hf (ξ 0)).2
  have hlie : lieDerivForm (v t) (spatialDiff (f t)) r =
      spatialDiff (fun y ↦ ⟪v t y, gradient (f t) y⟫_ℝ) r := by
    rw [lieDerivForm_eq_curryLeft_extDeriv_add hωx hv, extDeriv_spatialDiff_eq_zero hft]
    have hzero : ((0 : PlanarVec [⋀^Fin 2]→L[ℝ] ℝ).curryLeft (v t r)) = 0 := by ext ξ; simp
    rw [hzero, zero_add]
    have hcur_eq : (fun y ↦ (spatialDiff (f t) y).curryLeft (v t y)) =
        fun y ↦ constOfIsEmpty ℝ PlanarVec (Fin 0) ⟪v t y, gradient (f t) y⟫_ℝ := by
      funext y; ext ξ
      rw [ContinuousAlternatingMap.curryLeft_apply_apply, spatialDiff_apply, constOfIsEmpty_apply,
        real_inner_comm, inner_gradient_left]
      rfl
    rw [hcur_eq, spatialDiff_def, TauCeti.differentialOneForm_eq_extDeriv]
  have hdiff_pt : DifferentiableAt ℝ (partialTime f t) r :=
    (contDiffAt_partialTime (m := 1) hf).differentiableAt one_ne_zero
  have hdiff_adv : DifferentiableAt ℝ (fun y ↦ ⟪v t y, gradient (f t) y⟫_ℝ) r :=
    hv.inner ℝ (differentiableAt_gradient hft)
  rw [eulerianFormDeriv_def, hpt, hlie, ← spatialDiff_add hdiff_pt hdiff_adv]
  congr 1; funext y; rw [materialDeriv_apply]

lemma areaFormCoeff_extDeriv_congr_nhds
    {α β : PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ} {r : PlanarVec} (h : α =ᶠ[𝓝 r] β) :
    areaFormCoeff (extDeriv α) r = areaFormCoeff (extDeriv β) r := by
  simp only [areaFormCoeff_apply, h.extDeriv_eq]

lemma areaFormCoeff_extDeriv_add
    {α β : PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ} {r : PlanarVec}
    (hα : DifferentiableAt ℝ α r) (hβ : DifferentiableAt ℝ β r) :
    areaFormCoeff (extDeriv (fun y ↦ α y + β y)) r =
      areaFormCoeff (extDeriv α) r + areaFormCoeff (extDeriv β) r := by
  rw [areaFormCoeff_apply, extDeriv_fun_add hα hβ, ContinuousAlternatingMap.add_apply,
    areaFormCoeff_apply, areaFormCoeff_apply]

lemma areaFormCoeff_extDeriv_spatialDiff_eq_zero {f : PlanarVec → ℝ} {r : PlanarVec}
    (hf : ContDiffAt ℝ 2 f r) : areaFormCoeff (extDeriv (spatialDiff f)) r = 0 := by
  rw [areaFormCoeff_apply, extDeriv_spatialDiff_eq_zero hf]; rfl

lemma areaFormCoeff_extDeriv_smul_sharpOneForm_perpGrad2D {ρ ψ : PlanarVec → ℝ}
    {r : PlanarVec} (hρ : DifferentiableAt ℝ ρ r) (hψ : ContDiffAt ℝ 2 ψ r) :
    areaFormCoeff (extDeriv (fun y ↦ ρ y • sharpOneForm (perpGrad2D ψ) y)) r =
      fluidTpv ρ ψ r := by
  have hsm : (fun y ↦ ρ y • sharpOneForm (perpGrad2D ψ) y) =
      sharpOneForm (fun y ↦ ρ y • perpGrad2D ψ y) := by
    funext y; ext ξ; simp [sharpOneForm_apply, real_inner_smul_left]
  rw [hsm, areaFormCoeff_extDeriv_sharpOneForm (hρ.fun_smul (differentiableAt_perpGrad2D hψ)),
    ← divRhoGrad_eq_scalarCurl2D_smul_perpGrad2D hρ hψ, fluidTpv_apply]

lemma areaFormCoeff_extDeriv_smul_spatialDiff {f g : PlanarVec → ℝ} {r : PlanarVec}
    (hf : DifferentiableAt ℝ f r) (hg : ContDiffAt ℝ 2 g r) :
    areaFormCoeff (extDeriv (fun y ↦ f y • spatialDiff g y)) r = jacobian2D f g r := by
  have hdg := differentiableAt_spatialDiff hg
  have hfun : (fun y ↦ f y • spatialDiff g y) = f • spatialDiff g := rfl
  rw [areaFormCoeff_apply, hfun, extDeriv_function_smul hf hdg, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, extDeriv_spatialDiff_eq_zero hg]
  have hz : (0 : PlanarVec [⋀^Fin 2]→L[ℝ] ℝ) ![planarBasis 0, planarBasis 1] = 0 := rfl
  rw [hz, mul_zero, zero_add, alternatizeUncurryFin_apply_pair]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, spatialDiff_apply, jacobian2D_eq_partials, partialSpace_apply, planarBasis_def]

private lemma areaForm_eval_pair (β : PlanarVec [⋀^Fin 2]→L[ℝ] ℝ) (u w : PlanarVec) :
    β ![u, w] = β ![planarBasis 0, planarBasis 1] * (u 0 * w 1 - u 1 * w 0) := by
  have hu : u = u 0 • planarBasis 0 + u 1 • planarBasis 1 := by
    apply planarVec_ext <;> simp [planarBasis_def]
  have hw : w = w 0 • planarBasis 0 + w 1 • planarBasis 1 := by
    apply planarVec_ext <;> simp [planarBasis_def]
  have h00 : β ![planarBasis 0, planarBasis 0] = 0 :=
    β.map_eq_zero_of_eq ![planarBasis 0, planarBasis 0] (i := 0) (j := 1) rfl Fin.zero_ne_one
  have h11 : β ![planarBasis 1, planarBasis 1] = 0 :=
    β.map_eq_zero_of_eq ![planarBasis 1, planarBasis 1] (i := 0) (j := 1) rfl Fin.zero_ne_one
  have h10 : β ![planarBasis 1, planarBasis 0] = -β ![planarBasis 0, planarBasis 1] := by
    have h := β.map_swap ![planarBasis 0, planarBasis 1] Fin.zero_ne_one
    have hsw : ![planarBasis 0, planarBasis 1] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) =
        ![planarBasis 1, planarBasis 0] := by ext i; fin_cases i <;> rfl
    rw [← hsw]; exact h
  have hupd0 (x y z : PlanarVec) : Function.update ![x, z] 0 y = ![y, z] := by
    ext k; fin_cases k <;> rfl
  have hupd1 (x y z : PlanarVec) : Function.update ![x, z] 1 y = ![x, y] := by
    ext k; fin_cases k <;> rfl
  have hadd0 (a b c : PlanarVec) : β ![a + b, c] = β ![a, c] + β ![b, c] := by
    simpa only [hupd0] using β.map_update_add ![a, c] 0 a b
  have hadd1 (a b c : PlanarVec) : β ![a, b + c] = β ![a, b] + β ![a, c] := by
    simpa only [hupd1] using β.map_update_add ![a, b] 1 b c
  have hsm0 (s : ℝ) (a c : PlanarVec) : β ![s • a, c] = s * β ![a, c] := by
    simpa only [hupd0, smul_eq_mul] using β.map_update_smul ![a, c] 0 s a
  have hsm1 (s : ℝ) (a c : PlanarVec) : β ![a, s • c] = s * β ![a, c] := by
    simpa only [hupd1, smul_eq_mul] using β.map_update_smul ![a, c] 1 s c
  conv_lhs => rw [hu, hw]
  rw [hadd0, hadd1, hadd1, hsm0, hsm0, hsm0, hsm0, hsm1, hsm1, hsm1, hsm1, h00, h11, h10]; ring

private lemma contDiffAt_extDeriv_oneForm {α : PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ}
    {r : PlanarVec} (hα : ContDiffAt ℝ 2 α r) : ContDiffAt ℝ 1 (extDeriv α) r := by
  have heq : extDeriv α = fun y ↦ alternatizeUncurryFin (fderiv ℝ α y) := rfl
  rw [heq]; exact (alternatizeUncurryFinCLM ℝ PlanarVec ℝ (n := 1)).contDiff.contDiffAt.comp r
    (hα.fderiv_right (m := 1) (by norm_num))

private lemma contDiffAt_extDeriv_curryLeft {v : PlanarVec → PlanarVec}
    {α : PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ} {r : PlanarVec}
    (hv : ContDiffAt ℝ 2 v r) (hα : ContDiffAt ℝ 2 α r) :
    ContDiffAt ℝ 2 (fun y ↦ (α y).curryLeft (v y)) r ∧
      ContDiffAt ℝ 1 (extDeriv (fun z ↦ (α z).curryLeft (v z))) r := by
  let L := (curryLeftLI (𝕜 := ℝ) (E := PlanarVec) (F := ℝ) (n := 0)).toContinuousLinearMap
  have hcur : ContDiffAt ℝ 2 (fun y ↦ (α y).curryLeft (v y)) r :=
    (L.contDiff.contDiffAt.comp r hα).clm_apply hv
  refine ⟨hcur, ?_⟩
  have heq : extDeriv (fun z ↦ (α z).curryLeft (v z)) =
      fun y ↦ alternatizeUncurryFin (fderiv ℝ (fun z ↦ (α z).curryLeft (v z)) y) := rfl
  rw [heq]; exact (alternatizeUncurryFinCLM ℝ PlanarVec ℝ (n := 0)).contDiff.contDiffAt.comp r
    (hcur.fderiv_right (m := 1) (by norm_num))

private lemma lieDerivForm_eventuallyEq_cartan {v : PlanarVec → PlanarVec}
    {α : PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ} {r : PlanarVec}
    (hv : ContDiffAt ℝ 2 v r) (hα : ContDiffAt ℝ 2 α r) :
    lieDerivForm v α =ᶠ[𝓝 r]
      fun y ↦ (extDeriv α y).curryLeft (v y) + extDeriv (fun z ↦ (α z).curryLeft (v z)) y := by
  have hα_ev : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ α y := by
    filter_upwards [hα.eventually (by norm_num)] with y hy; exact hy.differentiableAt (by norm_num)
  have hv_ev : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ v y := by
    filter_upwards [hv.eventually (by norm_num)] with y hy; exact hy.differentiableAt (by norm_num)
  filter_upwards [hα_ev, hv_ev] with y hαy hvy
  exact lieDerivForm_eq_curryLeft_extDeriv_add hαy hvy

lemma areaFormCoeff_extDeriv_lieDerivForm {v : PlanarVec → PlanarVec}
    {α : PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ} {r : PlanarVec}
    (hv : ContDiffAt ℝ 2 v r) (hα : ContDiffAt ℝ 2 α r) :
    areaFormCoeff (extDeriv (lieDerivForm v α)) r =
      ⟪v r, gradient (areaFormCoeff (extDeriv α)) r⟫_ℝ +
        pointwiseDiv v r * areaFormCoeff (extDeriv α) r := by
  have hv1 : DifferentiableAt ℝ v r := hv.differentiableAt (by norm_num)
  have hdα_cd := contDiffAt_extDeriv_oneForm hα
  have hcur := contDiffAt_extDeriv_curryLeft hv hα
  have hlie_ev := lieDerivForm_eventuallyEq_cartan hv hα
  have hdd_zero : extDeriv (extDeriv (fun z ↦ (α z).curryLeft (v z))) r = 0 :=
    extDeriv_extDeriv_apply hcur.1 (by simp)
  have hd_cur : DifferentiableAt ℝ (fun y ↦ (extDeriv α y).curryLeft (v y)) r := by
    let L := (curryLeftLI (𝕜 := ℝ) (E := PlanarVec) (F := ℝ) (n := 1)).toContinuousLinearMap
    exact (L.differentiableAt.comp r (hdα_cd.differentiableAt one_ne_zero)).clm_apply hv1
  have hd_dd : DifferentiableAt ℝ (extDeriv (fun z ↦ (α z).curryLeft (v z))) r :=
    hcur.2.differentiableAt one_ne_zero
  have hcur_eval (j : Fin 2) (y : PlanarVec) :
      (extDeriv α y).curryLeft (v y) (fun _ ↦ planarBasis j) =
        areaFormCoeff (extDeriv α) y * (v y 0 * planarBasis j 1 - v y 1 * planarBasis j 0) := by
    rw [ContinuousAlternatingMap.curryLeft_apply_apply]
    have hvec : (extDeriv α y) (Matrix.vecCons (v y) (fun _ : Fin 1 ↦ planarBasis j)) =
        (extDeriv α y) ![v y, planarBasis j] := by congr 1; ext i; fin_cases i <;> rfl
    rw [hvec, areaForm_eval_pair, areaFormCoeff_apply]
  have hcur_eq : (fun y ↦ (extDeriv α y).curryLeft (v y) (fun _ ↦ planarBasis 1)) =
      fun y ↦ areaFormCoeff (extDeriv α) y * v y 0 := by
    funext y; rw [hcur_eval]; simp
  have hcur_eq0 : (fun y ↦ (extDeriv α y).curryLeft (v y) (fun _ ↦ planarBasis 0)) =
      fun y ↦ -(areaFormCoeff (extDeriv α) y * v y 1) := by
    funext y; rw [hcur_eval]; simp
  have hQ_diff : DifferentiableAt ℝ (areaFormCoeff (extDeriv α)) r := by
    let ev := ContinuousAlternatingMap.apply ℝ PlanarVec ℝ ![planarBasis 0, planarBasis 1]
    have heq : areaFormCoeff (extDeriv α) = ev ∘ extDeriv α := by
      funext y; rw [areaFormCoeff_def]; rfl
    rw [heq]; exact ev.differentiableAt.comp r (hdα_cd.differentiableAt one_ne_zero)
  have hcoord (i : Fin 2) :
      fderiv ℝ (fun y ↦ v y i) r = (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ v r) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp r hv1.hasFDerivAt).fderiv
  have hdiv_eq : pointwiseDiv v r =
      fderiv ℝ (fun y ↦ v y 0) r (planarBasis 0) +
        fderiv ℝ (fun y ↦ v y 1) r (planarBasis 1) := by
    rw [pointwiseDiv_euclideanFinTwo_eq, hcoord 0, hcoord 1]; simp [planarBasis_def]
  have hvd (i : Fin 2) : DifferentiableAt ℝ (fun y ↦ v y i) r :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp r hv1
  rw [areaFormCoeff_apply, hlie_ev.extDeriv_eq, extDeriv_fun_add hd_cur hd_dd,
    ContinuousAlternatingMap.add_apply, hdd_zero]
  have hz0 : (0 : PlanarVec [⋀^Fin 2]→L[ℝ] ℝ) ![planarBasis 0, planarBasis 1] = 0 := rfl
  rw [hz0, add_zero, extDeriv_apply_pair_of_differentiableAt hd_cur, hcur_eq, hcur_eq0,
    fderiv_fun_mul hQ_diff (hvd 0), fderiv_fun_neg, fderiv_fun_mul hQ_diff (hvd 1)]
  simp only [_root_.add_apply, _root_.neg_apply, _root_.smul_apply, smul_eq_mul]
  rw [inner_planarVec_eq, gradient_coord _ r 0, gradient_coord _ r 1,
    partialSpace_def, partialSpace_def, hdiv_eq]; ring

lemma partialTime_areaFormCoeff_extDeriv
    {α : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ} {t : ℝ} {r : PlanarVec}
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (t, r)) :
    areaFormCoeff (extDeriv (partialTimeForm α t)) r =
      partialTime (fun s y ↦ areaFormCoeff (extDeriv (α s)) y) t r := by
  have hα_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (α s) r := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (differentiableAt_uncurry_ev (m := 1) hα)] with s hs
    exact hs.comp r ((differentiableAt_const s).prodMk differentiableAt_id)
  have h_eq : ∀ᶠ s in 𝓝 t,
      areaFormCoeff (extDeriv (α s)) r =
        fderiv ℝ (α s) r (planarBasis 0) (fun _ ↦ planarBasis 1) -
          fderiv ℝ (α s) r (planarBasis 1) (fun _ ↦ planarBasis 0) := by
    filter_upwards [hα_ev] with s _; rw [areaFormCoeff_apply, extDeriv_apply_pair]
  have hpart (i j : Fin 2) :
      DifferentiableAt ℝ
        (fun s ↦ fderiv ℝ (α s) r (planarBasis i) (fun _ ↦ planarBasis j)) t ∧
      fderiv ℝ (partialTimeForm α t) r (planarBasis i) (fun _ ↦ planarBasis j) =
        deriv (fun s ↦ fderiv ℝ (α s) r (planarBasis i) (fun _ ↦ planarBasis j)) t := by
    have hd := partialTime_fderiv_eq hα (planarBasis i)
    let evj : (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousAlternatingMap.apply ℝ PlanarVec ℝ (fun _ ↦ planarBasis j)
    let ei : (PlanarVec →L[ℝ] (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ)) →L[ℝ]
        (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) := ContinuousLinearMap.apply ℝ _ (planarBasis i)
    have hdi : DifferentiableAt ℝ (fun s ↦ fderiv ℝ (α s) r (planarBasis i)) t :=
      ei.differentiableAt.comp t hd.1
    refine ⟨evj.differentiableAt.comp t hdi, ?_⟩
    have hpt_eq : partialTimeForm α t = partialTime α t := by
      funext y; rw [partialTimeForm_def, partialTime_apply]
    rw [hpt_eq, ← hd.2]
    exact (evj.hasFDerivAt.comp_hasDerivAt t hdi.hasDerivAt).deriv.symm
  rw [partialTime_apply, Filter.EventuallyEq.deriv_eq h_eq,
    deriv_fun_sub (hpart 0 1).1 (hpart 1 0).1, ← (hpart 0 1).2, ← (hpart 1 0).2,
    areaFormCoeff_apply, extDeriv_apply_pair]

lemma pointwiseDiv_perpGrad2D_eq_zero {f : PlanarVec → ℝ} {r : PlanarVec}
    (hf : ContDiffAt ℝ 2 f r) : pointwiseDiv (perpGrad2D f) r = 0 := by
  let rot := EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap
  let dual := (InnerProductSpace.toDual ℝ PlanarVec).symm.toContinuousLinearMap
  have hperp_eq : perpGrad2D f = rot ∘ gradient f := by funext y; rw [perpGrad2D_def]; rfl
  have hfd : fderiv ℝ (perpGrad2D f) r = rot.comp (fderiv ℝ (gradient f) r) := by
    rw [hperp_eq]; exact (rot.hasFDerivAt.comp r (differentiableAt_gradient hf).hasFDerivAt).fderiv
  have hgr_fd : fderiv ℝ (gradient f) r = dual.comp (fderiv ℝ (fderiv ℝ f) r) :=
    (dual.hasFDerivAt.comp r
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hdual (L : PlanarVec →L[ℝ] ℝ) (i : Fin 2) : dual L i = L (planarBasis i) := by
    have h1 : ⟪dual L, planarBasis i⟫_ℝ = L (planarBasis i) := InnerProductSpace.toDual_symm_apply
    rw [← h1, inner_planarVec_eq]; fin_cases i <;> simp [planarBasis_def]
  have hsymm := (hf.isSymmSndFDerivAt (by norm_num)).eq (planarBasis 0) (planarBasis 1)
  rw [pointwiseDiv_euclideanFinTwo_eq, hfd, ← planarBasis_def, ← planarBasis_def]
  change (EuclideanSpace.rotQuarterFinTwoₗᵢ (fderiv ℝ (gradient f) r (planarBasis 0))) 0 +
      (EuclideanSpace.rotQuarterFinTwoₗᵢ (fderiv ℝ (gradient f) r (planarBasis 1))) 1 = 0
  rw [EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one,
    hgr_fd]
  change -(dual (fderiv ℝ (fderiv ℝ f) r (planarBasis 0)) 1) +
      dual (fderiv ℝ (fderiv ℝ f) r (planarBasis 1)) 0 = 0
  rw [hdual, hdual, hsymm]; ring

/-- Planar area `2`-form commutation for a stream-function velocity $\nabla^\perp \psi$:
$d((\partial_t + \mathcal{L}_{\nabla^\perp\psi})\alpha) = (\partial_t + J(\psi, \cdot)) d\alpha$.
-/
theorem areaFormCoeff_extDeriv_eulerianFormDeriv {ψ : ℝ → PlanarVec → ℝ}
    {α : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ} {t : ℝ} {r : PlanarVec}
    (hψ : ContDiffAt ℝ 3 (Function.uncurry ψ) (t, r))
    (hα : ContDiffAt ℝ 2 (Function.uncurry α) (t, r)) :
    areaFormCoeff (extDeriv (eulerianFormDeriv (fun s ↦ perpGrad2D (ψ s)) α t)) r =
      partialTime (fun s y ↦ areaFormCoeff (extDeriv (α s)) y) t r +
        jacobian2D (ψ t) (areaFormCoeff (extDeriv (α t))) r := by
  have hvt : ContDiffAt ℝ 2 (perpGrad2D (ψ t)) r :=
    contDiffAt_slice (contDiffAt_uncurry_perpGrad2D hψ)
  have hαt : ContDiffAt ℝ 2 (α t) r := contDiffAt_slice hα
  have hpt_cd : ContDiffAt ℝ 1 (partialTimeForm α t) r := by
    have hpt_eq : partialTimeForm α t = partialTime α t := by
      funext y; rw [partialTimeForm_def, partialTime_apply]
    rw [hpt_eq]; exact contDiffAt_partialTime (m := 1) hα
  have hlie_cd : ContDiffAt ℝ 1 (lieDerivForm (perpGrad2D (ψ t)) (α t)) r := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ (lieDerivForm_eventuallyEq_cartan hvt hαt)
    let L := (curryLeftLI (𝕜 := ℝ) (E := PlanarVec) (F := ℝ) (n := 1)).toContinuousLinearMap
    have h1 := (L.contDiff.contDiffAt.comp r (contDiffAt_extDeriv_oneForm hαt)).clm_apply
      (hvt.of_le (by norm_num))
    exact h1.add (contDiffAt_extDeriv_curryLeft hvt hαt).2
  have hsplit : eulerianFormDeriv (fun s ↦ perpGrad2D (ψ s)) α t =
      fun y ↦ partialTimeForm α t y + lieDerivForm (perpGrad2D (ψ t)) (α t) y := by
    funext y; rw [eulerianFormDeriv_def]
  have hdiv := pointwiseDiv_perpGrad2D_eq_zero ((contDiffAt_slice hψ).of_le (by norm_num))
  rw [areaFormCoeff_apply, hsplit,
    extDeriv_fun_add (hpt_cd.differentiableAt one_ne_zero) (hlie_cd.differentiableAt one_ne_zero),
    ContinuousAlternatingMap.add_apply, ← areaFormCoeff_apply, ← areaFormCoeff_apply,
    partialTime_areaFormCoeff_extDeriv hα, areaFormCoeff_extDeriv_lieDerivForm hvt hαt, hdiv,
    zero_mul, add_zero, jacobian2D_apply]

end Papers.arxiv_2202_04446
