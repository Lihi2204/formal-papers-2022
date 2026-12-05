module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Mitchell, Abbie Natkin, Paige
   Robertson, Marika Sullivan, Xuechen Yu, Chenxin Zhu, "Decomposition and conformal mapping
   techniques for the quadrature of nearly singular integrals", arXiv:2210.09954,
   https://arxiv.org/abs/2210.09954, DOI: https://doi.org/10.1007/s10543-023-00984-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stokes Single-Layer Potential on a Slender Toroidal Fiber

Formalization in Lean with standard Lean axioms of Section 6 of William
Mitchell, Abbie Natkin, Paige Robertson, Marika Sullivan, Xuechen Yu, and Chenxin Zhu,
*Decomposition and conformal mapping techniques for the quadrature of nearly singular integrals*
(`arXiv:2210.09954`).

## Main declarations

* `Papers.arxiv_2210_09954.stokesKernel`, `Papers.arxiv_2210_09954.stokesSingleLayer`,
  `stokesSingleLayer_normal_eq_zero`: Stokes single-layer kernel, doubly periodic surface
  integral, and exact
  hydrostatic zero-velocity theorem via the curl vector potential.
* `Papers.arxiv_2210_09954.torusParam`, `Papers.arxiv_2210_09954.fiberAngle`,
  `Papers.arxiv_2210_09954.fiberCenterline`, `Papers.arxiv_2210_09954.fiberUnitTangent`,
  `Papers.arxiv_2210_09954.fiberNormal`, `Papers.arxiv_2210_09954.fiberBinormal`,
  `Papers.arxiv_2210_09954.fiberSurface`, `Papers.arxiv_2210_09954.fiberUnitNormal`:
  torus parameterization, closed centerline curve $\bm w(s)$, reference-axis orthonormal frame
  $\{\bm T, \bm N, \bm B\}$, and fiber surface $\bm y(s, t)$.
* `Papers.arxiv_2210_09954.crossProduct_fiberSurface_deriv`,
  `Papers.arxiv_2210_09954.fiberJacobianPaper`, `Papers.arxiv_2210_09954.fiberJacobianRepaired`,
  `Papers.arxiv_2210_09954.erratum4_jacobian_counterexample`: Darboux cross-product formula,
  counterexample to Eq. (55) (Erratum 4), and repaired surface Jacobian.
* `Papers.arxiv_2210_09954.innerSingularity`, `Papers.arxiv_2210_09954.IsOuterSingularity`,
  `sixteenPanelBreakpoint`: complex inner singularity $t^*$, outer singularity equation, and
  16-panel
  centerline decomposition.

## Source correspondence

* Section 6, Eqs. (49)–(60) (`\label{eq:slp}`–`\label{eq:outersing}`).
-/

public section

namespace Papers.arxiv_2210_09954

/-! ### Euclidean 3-space helpers -/

/-- Euclidean norm on $\mathbb{R}^3$. -/
noncomputable def euclidNorm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (dotProduct v v)

/-- Unfolding lemma for `euclidNorm`. -/
theorem euclidNorm_def (v : Fin 3 → ℝ) : euclidNorm v = Real.sqrt (dotProduct v v) := by
  simp only [euclidNorm]

@[simp]
theorem euclidNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ euclidNorm v := Real.sqrt_nonneg _

theorem dotProduct_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ dotProduct v v := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

@[simp]
theorem euclidNorm_sq (v : Fin 3 → ℝ) : euclidNorm v ^ 2 = dotProduct v v :=
  Real.sq_sqrt (dotProduct_self_nonneg v)

theorem euclidNorm_pos_iff (v : Fin 3 → ℝ) : 0 < euclidNorm v ↔ v ≠ 0 := by
  rw [euclidNorm_def, Real.sqrt_pos]; simp only [dotProduct, Fin.sum_univ_three]
  refine ⟨fun h hv ↦ by subst hv; simp at h, fun hv ↦ ?_⟩
  by_contra hle; push Not at hle
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  exact hv (by ext i; fin_cases i <;> assumption)

theorem euclidNorm_ne_zero_iff (v : Fin 3 → ℝ) : euclidNorm v ≠ 0 ↔ v ≠ 0 :=
  ⟨fun h hv ↦ h (by rw [hv, euclidNorm_def]; simp [dotProduct]),
   fun h ↦ ((euclidNorm_pos_iff v).mpr h).ne'⟩

private theorem dotProduct_crossProduct_left (u v : Fin 3 → ℝ) :
    dotProduct (crossProduct u v) u = 0 := by
  simp [dotProduct, crossProduct, Fin.sum_univ_three]; ring

private theorem dotProduct_crossProduct_right (u v : Fin 3 → ℝ) :
    dotProduct (crossProduct u v) v = 0 := by
  simp [dotProduct, crossProduct, Fin.sum_univ_three]; ring

private theorem crossProduct_self_norm_sq (u v : Fin 3 → ℝ) :
    dotProduct (crossProduct u v) (crossProduct u v) =
      dotProduct u u * dotProduct v v - dotProduct u v ^ 2 := by
  simp [dotProduct, crossProduct, Fin.sum_univ_three]; ring

/-! ### Stokes single-layer kernel and exact hydrostatic zero-velocity theorem -/

/-- Stokes single-layer kernel (without the $1/(8\pi)$ prefactor), matching Eq. (49). -/
noncomputable def stokesKernel (x y f : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (euclidNorm (x - y))⁻¹ • f + ((euclidNorm (x - y) ^ 3)⁻¹ * dotProduct (x - y) f) • (x - y)

/-- Unfolding lemma for `stokesKernel`. -/
theorem stokesKernel_def (x y f : Fin 3 → ℝ) :
    stokesKernel x y f = (euclidNorm (x - y))⁻¹ • f +
      ((euclidNorm (x - y) ^ 3)⁻¹ * dotProduct (x - y) f) • (x - y) := by
  simp only [stokesKernel]

theorem stokesKernel_smul_right (x y : Fin 3 → ℝ) (c : ℝ) (f : Fin 3 → ℝ) :
    stokesKernel x y (c • f) = c • stokesKernel x y f := by
  ext i; simp [stokesKernel_def, dotProduct, Fin.sum_univ_three]; ring

/-- Parametric Stokes single-layer potential over $[0, 2\pi]^2$, matching Eq. (56). -/
noncomputable def stokesSingleLayer (y f : ℝ → ℝ → (Fin 3 → ℝ))
    (J : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ ∫ s in (0 : ℝ)..(2 * Real.pi),
    ∫ t in (0 : ℝ)..(2 * Real.pi), (J s t • stokesKernel x (y s t) (f s t)) i

@[simp]
theorem stokesSingleLayer_apply (y f : ℝ → ℝ → (Fin 3 → ℝ))
    (J : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    stokesSingleLayer y f J x i =
      ∫ s in (0 : ℝ)..(2 * Real.pi),
        ∫ t in (0 : ℝ)..(2 * Real.pi), (J s t • stokesKernel x (y s t) (f s t)) i := by
  simp only [stokesSingleLayer]

private noncomputable def stokesPotentialVec (x y : Fin 3 → ℝ) (i : Fin 3) : Fin 3 → ℝ :=
  (euclidNorm (y - x))⁻¹ • crossProduct (Pi.single i (1 : ℝ)) (y - x)

private theorem stokesKernel_curl_algebra (x y u_s u_t : Fin 3 → ℝ) (hyx : y ≠ x) (i : Fin 3) :
    let u := y - x
    let r := euclidNorm u
    stokesKernel x y (crossProduct u_s u_t) i =
      r⁻¹ * (dotProduct (crossProduct (Pi.single i 1) u_s) u_t -
          dotProduct (crossProduct (Pi.single i 1) u_t) u_s) +
        (r ^ 3)⁻¹ * (dotProduct u u_t * dotProduct (crossProduct (Pi.single i 1) u) u_s -
          dotProduct u u_s * dotProduct (crossProduct (Pi.single i 1) u) u_t) := by
  intro u r
  have hr : r ≠ 0 := (euclidNorm_ne_zero_iff u).mpr (sub_ne_zero.mpr hyx)
  have hr2 : r ^ 2 = dotProduct u u := euclidNorm_sq u
  have hnorm : euclidNorm (x - y) = r := by
    simp [r, u, euclidNorm_def, dotProduct, Fin.sum_univ_three]; ring_nf
  rw [stokesKernel_def, hnorm, show x - y = -u by simp [u]]
  apply mul_left_cancel₀ (pow_ne_zero 3 hr)
  have h1 : r ^ 3 * r⁻¹ = r ^ 2 := by field_simp [hr]
  have h2 : r ^ 3 * (r ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hr)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  have hid : dotProduct u u * crossProduct u_s u_t i +
      dotProduct (-u) (crossProduct u_s u_t) * -u i =
      dotProduct u u * (dotProduct (crossProduct (Pi.single i 1) u_s) u_t -
        dotProduct (crossProduct (Pi.single i 1) u_t) u_s) +
      (dotProduct u u_t * dotProduct (crossProduct (Pi.single i 1) u) u_s -
        dotProduct u u_s * dotProduct (crossProduct (Pi.single i 1) u) u_t) := by
    fin_cases i <;> simp [dotProduct, crossProduct, Fin.sum_univ_three] <;> ring
  calc
    r ^ 3 * (r⁻¹ * crossProduct u_s u_t i +
        (r ^ 3)⁻¹ * dotProduct (-u) (crossProduct u_s u_t) * -u i)
      = (r ^ 3 * r⁻¹) * crossProduct u_s u_t i +
          (r ^ 3 * (r ^ 3)⁻¹) * dotProduct (-u) (crossProduct u_s u_t) * -u i := by ring
    _ = (r ^ 3 * r⁻¹) * (dotProduct (crossProduct (Pi.single i 1) u_s) u_t -
          dotProduct (crossProduct (Pi.single i 1) u_t) u_s) +
        (r ^ 3 * (r ^ 3)⁻¹) *
          (dotProduct u u_t * dotProduct (crossProduct (Pi.single i 1) u) u_s -
            dotProduct u u_s * dotProduct (crossProduct (Pi.single i 1) u) u_t) := by
        rw [h1, h2, hr2, one_mul, one_mul, hid]
    _ = r ^ 3 * (r⁻¹ * (dotProduct (crossProduct (Pi.single i 1) u_s) u_t -
          dotProduct (crossProduct (Pi.single i 1) u_t) u_s) +
        (r ^ 3)⁻¹ * (dotProduct u u_t * dotProduct (crossProduct (Pi.single i 1) u) u_s -
          dotProduct u u_s * dotProduct (crossProduct (Pi.single i 1) u) u_t)) := by ring

private theorem hasDerivAt_dotProduct {f g f' g' : ℝ → (Fin 3 → ℝ)} {s : ℝ}
    (hf : HasDerivAt f (f' s) s) (hg : HasDerivAt g (g' s) s) :
    HasDerivAt (fun r ↦ dotProduct (f r) (g r))
      (dotProduct (f' s) (g s) + dotProduct (f s) (g' s)) s := by
  simp only [dotProduct, Fin.sum_univ_three]
  have hf' := hasDerivAt_pi.mp hf; have hg' := hasDerivAt_pi.mp hg
  convert (((hf' 0).mul (hg' 0)).add ((hf' 1).mul (hg' 1))).add ((hf' 2).mul (hg' 2)) using 1
  ring

private theorem hasDerivAt_inv_euclidNorm {u u' : ℝ → (Fin 3 → ℝ)} {s : ℝ}
    (hu : HasDerivAt u (u' s) s) (hne : u s ≠ 0) :
    HasDerivAt (fun r ↦ (euclidNorm (u r))⁻¹)
      (-((euclidNorm (u s) ^ 3)⁻¹ * dotProduct (u s) (u' s))) s := by
  have hdot : HasDerivAt (fun r ↦ dotProduct (u r) (u r)) (2 * dotProduct (u s) (u' s)) s := by
    convert hasDerivAt_dotProduct hu hu using 1; simp [dotProduct, Fin.sum_univ_three]; ring
  have hr_ne : euclidNorm (u s) ≠ 0 := (euclidNorm_ne_zero_iff (u s)).mpr hne
  have hpos : dotProduct (u s) (u s) ≠ 0 := by rw [← euclidNorm_sq (u s)]; exact pow_ne_zero 2 hr_ne
  convert (hdot.sqrt hpos).inv hr_ne using 1
  · rfl
  · simp only [euclidNorm_def]
    have hr_ne' : Real.sqrt (dotProduct (u s) (u s)) ≠ 0 := by rwa [← euclidNorm_def]
    field_simp [hr_ne']

private theorem hasDerivAt_crossProduct_const_left (c : Fin 3 → ℝ)
    {u u' : ℝ → (Fin 3 → ℝ)} {s : ℝ} (hu : HasDerivAt u (u' s) s) :
    HasDerivAt (fun r ↦ crossProduct c (u r)) (crossProduct c (u' s)) s := by
  rw [hasDerivAt_pi] at hu ⊢; intro i; fin_cases i <;> simp only [crossProduct]
  · exact ((hu 2).const_mul _).sub ((hu 1).const_mul _)
  · exact ((hu 0).const_mul _).sub ((hu 2).const_mul _)
  · exact ((hu 1).const_mul _).sub ((hu 0).const_mul _)

private theorem hasDerivAt_curl_potential_term {x : Fin 3 → ℝ} (i : Fin 3)
    {z z' w w' : ℝ → (Fin 3 → ℝ)} {s : ℝ}
    (hz : HasDerivAt z (z' s) s) (hw : HasDerivAt w (w' s) s) (hzx : z s ≠ x) :
    HasDerivAt (fun r ↦ dotProduct (stokesPotentialVec x (z r) i) (w r))
      (-((euclidNorm (z s - x) ^ 3)⁻¹ * dotProduct (z s - x) (z' s)) *
          dotProduct (crossProduct (Pi.single i 1) (z s - x)) (w s) +
        (euclidNorm (z s - x))⁻¹ *
          (dotProduct (crossProduct (Pi.single i 1) (z' s)) (w s) +
            dotProduct (crossProduct (Pi.single i 1) (z s - x)) (w' s))) s := by
  have hu := hz.sub_const x
  convert (hasDerivAt_inv_euclidNorm hu (sub_ne_zero.mpr hzx)).mul
    (hasDerivAt_dotProduct (f := fun r ↦ crossProduct (Pi.single i (1 : ℝ)) (z r - x))
      (f' := fun _ ↦ crossProduct (Pi.single i (1 : ℝ)) (z' s)) (g := w) (g' := w')
      (hasDerivAt_crossProduct_const_left (Pi.single i (1 : ℝ)) hu) hw) using 1
  ext r; simp [stokesPotentialVec, dotProduct, Fin.sum_univ_three]; ring

private theorem continuous_curl_potential_term {u u₁ u₂ u₁₂ : ℝ × ℝ → (Fin 3 → ℝ)}
    (hu : Continuous u) (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) (hu₁₂ : Continuous u₁₂)
    (hne : ∀ p, u p ≠ 0) (i : Fin 3) :
    Continuous (fun p ↦
      -((euclidNorm (u p) ^ 3)⁻¹ * dotProduct (u p) (u₁ p)) *
          dotProduct (crossProduct (Pi.single i 1) (u p)) (u₂ p) +
        (euclidNorm (u p))⁻¹ *
          (dotProduct (crossProduct (Pi.single i 1) (u₁ p)) (u₂ p) +
            dotProduct (crossProduct (Pi.single i 1) (u p)) (u₁₂ p))) := by
  have hr_ne : ∀ p, euclidNorm (u p) ≠ 0 := fun p ↦ (euclidNorm_ne_zero_iff _).mpr (hne p)
  have hr_cont : Continuous (fun p ↦ euclidNorm (u p)) := by
    simp only [euclidNorm_def, dotProduct, Fin.sum_univ_three]; fun_prop
  have hdot : ∀ (f g : ℝ × ℝ → (Fin 3 → ℝ)),
      Continuous f → Continuous g → Continuous (fun p ↦ dotProduct (f p) (g p)) :=
    fun f g hf hg ↦ by simp only [dotProduct, Fin.sum_univ_three]; fun_prop
  have hcp : ∀ (f : ℝ × ℝ → (Fin 3 → ℝ)), Continuous f →
      Continuous (fun p ↦ crossProduct (Pi.single i (1 : ℝ)) (f p)) := fun f hf ↦ by
    rw [continuous_pi_iff]; intro j
    fin_cases j <;> simp only [crossProduct, LinearMap.mk₂_apply] <;> fun_prop
  have h1 := hdot _ _ hu hu₁; have h2 := hdot _ _ (hcp _ hu) hu₂
  have h3 := hdot _ _ (hcp _ hu₁) hu₂; have h4 := hdot _ _ (hcp _ hu) hu₁₂
  have hinv1 : Continuous (fun p ↦ (euclidNorm (u p))⁻¹) := hr_cont.inv₀ hr_ne
  have hinv3 : Continuous (fun p ↦ (euclidNorm (u p) ^ 3)⁻¹) :=
    (hr_cont.pow 3).inv₀ fun p ↦ pow_ne_zero 3 (hr_ne p)
  fun_prop

/-- Exact hydrostatic zero-velocity theorem (`template.tex` Section 6, line 552 & Eq. 56):
for any $C^2$ doubly $2\pi$-periodic surface $\bm y(s, t)$ avoiding $\bm x$ whose oriented area
element satisfies $J(s, t)\bm\nu(s, t) = -(\partial_s\bm y \times \partial_t\bm y)$, the Stokes
single-layer velocity at $\bm x$ vanishes identically. -/
theorem stokesSingleLayer_normal_eq_zero
    {y ν : ℝ → ℝ → (Fin 3 → ℝ)} {J : ℝ → ℝ → ℝ}
    (hy : ContDiff ℝ 2 (Function.uncurry y))
    (hys : ∀ s t, y (s + 2 * Real.pi) t = y s t)
    (hyt : ∀ s t, y s (t + 2 * Real.pi) = y s t)
    (harea : ∀ s t,
      J s t • ν s t = -crossProduct (deriv (fun s' ↦ y s' t) s) (deriv (fun t' ↦ y s t') t))
    {x : Fin 3 → ℝ} (hx : x ∉ Set.range (Function.uncurry y)) :
    stokesSingleLayer y ν J x = 0 := by
  let ys := fun s t ↦ deriv (fun s' ↦ y s' t) s
  let yt := fun s t ↦ deriv (fun t' ↦ y s t') t
  have hy_diff : Differentiable ℝ (Function.uncurry y) := hy.differentiable (by decide)
  have hys_eq : ∀ s t, ys s t = fderiv ℝ (Function.uncurry y) (s, t) (1, 0) := fun s t ↦ by
    have hd : HasDerivAt (Function.uncurry y ∘ fun s' ↦ (s', t))
        (fderiv ℝ (Function.uncurry y) (s, t) ((1 : ℝ), (0 : ℝ))) s :=
      (hy_diff (s, t)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
    exact hd.deriv
  have hyt_eq : ∀ s t, yt s t = fderiv ℝ (Function.uncurry y) (s, t) (0, 1) := fun s t ↦ by
    have hd : HasDerivAt (Function.uncurry y ∘ fun t' ↦ (s, t'))
        (fderiv ℝ (Function.uncurry y) (s, t) ((0 : ℝ), (1 : ℝ))) t :=
      (hy_diff (s, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))
    exact hd.deriv
  have hys_cont : Continuous (Function.uncurry ys) := by
    convert (hy.continuous_fderiv (by decide)).clm_apply
      (continuous_const : Continuous fun _ : ℝ × ℝ ↦ ((1 : ℝ), (0 : ℝ))) using 1
    ext ⟨s, t⟩ j; exact congrFun (hys_eq s t) j
  have hyt_cont : Continuous (Function.uncurry yt) := by
    convert (hy.continuous_fderiv (by decide)).clm_apply
      (continuous_const : Continuous fun _ : ℝ × ℝ ↦ ((0 : ℝ), (1 : ℝ))) using 1
    ext ⟨s, t⟩ j; exact congrFun (hyt_eq s t) j
  let yst := fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (Function.uncurry y)) p (1, 0) (0, 1)
  have h_mixed : ∀ s t,
      HasDerivAt (fun s' ↦ yt s' t) (yst (s, t)) s ∧
        HasDerivAt (fun t' ↦ ys s t') (yst (s, t)) t := by
    intro s t
    have hf1_diff : Differentiable ℝ (fderiv ℝ (Function.uncurry y)) :=
      (hy.fderiv_right (m := 1) (by decide)).differentiable (by decide)
    have hsymm : yst (s, t) = fderiv ℝ (fderiv ℝ (Function.uncurry y)) (s, t) (0, 1) (1, 0) :=
      (hy.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)
    have hd1 : HasDerivAt (fderiv ℝ (Function.uncurry y) ∘ fun s' ↦ (s', t))
        (fderiv ℝ (fderiv ℝ (Function.uncurry y)) (s, t) ((1 : ℝ), (0 : ℝ))) s :=
      (hf1_diff (s, t)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
    have hd2 : HasDerivAt (fderiv ℝ (Function.uncurry y) ∘ fun t' ↦ (s, t'))
        (fderiv ℝ (fderiv ℝ (Function.uncurry y)) (s, t) ((0 : ℝ), (1 : ℝ))) t :=
      (hf1_diff (s, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))
    refine ⟨?_, ?_⟩
    · convert hd1.clm_apply (hasDerivAt_const s ((0 : ℝ), (1 : ℝ))) using 1
      · ext s' j; exact congrFun (hyt_eq s' t) j
      · simp only [Function.comp_apply, ContinuousLinearMap.map_zero, add_zero]; rfl
    · convert hd2.clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : ℝ))) using 1
      · ext t' j; exact congrFun (hys_eq s t') j
      · simp only [Function.comp_apply, ContinuousLinearMap.map_zero, add_zero]; exact hsymm
  have hy_ne : ∀ s t, y s t ≠ x := fun s t h ↦ hx ⟨(s, t), h⟩
  ext i; simp only [stokesSingleLayer_apply, Pi.zero_apply]
  let Φ := fun s t ↦ dotProduct (stokesPotentialVec x (y s t) i) (yt s t)
  let Ψ := fun s t ↦ dotProduct (stokesPotentialVec x (y s t) i) (ys s t)
  let dsΦ := fun s t ↦
    -((euclidNorm (y s t - x) ^ 3)⁻¹ * dotProduct (y s t - x) (ys s t)) *
        dotProduct (crossProduct (Pi.single i 1) (y s t - x)) (yt s t) +
      (euclidNorm (y s t - x))⁻¹ * (dotProduct (crossProduct (Pi.single i 1) (ys s t)) (yt s t) +
        dotProduct (crossProduct (Pi.single i 1) (y s t - x)) (yst (s, t)))
  let dtΨ := fun s t ↦
    -((euclidNorm (y s t - x) ^ 3)⁻¹ * dotProduct (y s t - x) (yt s t)) *
        dotProduct (crossProduct (Pi.single i 1) (y s t - x)) (ys s t) +
      (euclidNorm (y s t - x))⁻¹ * (dotProduct (crossProduct (Pi.single i 1) (yt s t)) (ys s t) +
        dotProduct (crossProduct (Pi.single i 1) (y s t - x)) (yst (s, t)))
  have h_integrand : ∀ s t,
      (J s t • stokesKernel x (y s t) (ν s t)) i = dtΨ s t - dsΦ s t := fun s t ↦ by
    rw [← stokesKernel_smul_right, harea s t,
      show -crossProduct (ys s t) (yt s t) = (-1 : ℝ) • crossProduct (ys s t) (yt s t) by simp,
      stokesKernel_smul_right, Pi.smul_apply, smul_eq_mul,
      stokesKernel_curl_algebra x (y s t) (ys s t) (yt s t) (hy_ne s t) i]
    dsimp only [dtΨ, dsΦ]; ring
  have hΦ_deriv : ∀ s t, HasDerivAt (fun s' ↦ Φ s' t) (dsΦ s t) s := fun s t ↦ by
    have hys' : HasDerivAt (fun s' ↦ y s' t) (ys s t) s := by
      have hd : HasDerivAt (Function.uncurry y ∘ fun s' ↦ (s', t)) (ys s t) s :=
        ((hy_diff (s, t)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))).congr_deriv (hys_eq s t).symm
      exact hd
    exact hasDerivAt_curl_potential_term i (z' := fun _ ↦ ys s t)
      (w' := fun _ ↦ yst (s, t)) hys' (h_mixed s t).1 (hy_ne s t)
  have hΨ_deriv : ∀ s t, HasDerivAt (fun t' ↦ Ψ s t') (dtΨ s t) t := fun s t ↦ by
    have hyt' : HasDerivAt (fun t' ↦ y s t') (yt s t) t := by
      have hd : HasDerivAt (Function.uncurry y ∘ fun t' ↦ (s, t')) (yt s t) t :=
        ((hy_diff (s, t)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))).congr_deriv (hyt_eq s t).symm
      exact hd
    exact hasDerivAt_curl_potential_term i (z' := fun _ ↦ yt s t)
      (w' := fun _ ↦ yst (s, t)) hyt' (h_mixed s t).2 (hy_ne s t)
  have hΦ_per : ∀ t, Φ (2 * Real.pi) t = Φ 0 t := fun t ↦ by
    have hy0 : y (2 * Real.pi) t = y 0 t := by convert hys 0 t using 2; ring
    have h0 : (fun t' ↦ y (2 * Real.pi) t') = fun t' ↦ y 0 t' :=
      funext fun t' ↦ by convert hys 0 t' using 2; ring
    simp [Φ, stokesPotentialVec, yt, h0, hy0]
  have hΨ_per : ∀ s, Ψ s (2 * Real.pi) = Ψ s 0 := fun s ↦ by
    have hy0 : y s (2 * Real.pi) = y s 0 := by convert hyt s 0 using 2; ring
    have h0 : (fun s' ↦ y s' (2 * Real.pi)) = fun s' ↦ y s' 0 :=
      funext fun s' ↦ by convert hyt s' 0 using 2; ring
    simp [Ψ, stokesPotentialVec, ys, h0, hy0]
  have hyst_cont : Continuous yst :=
    (((hy.fderiv_right (m := 1) (by decide)).continuous_fderiv (by decide)).clm_apply
      continuous_const).clm_apply continuous_const
  have hdsΦ_cont : Continuous (Function.uncurry dsΦ) :=
    continuous_curl_potential_term (hy.continuous.sub continuous_const) hys_cont hyt_cont
      hyst_cont (fun p ↦ sub_ne_zero.mpr (hy_ne p.1 p.2)) i
  have hdtΨ_cont : Continuous (Function.uncurry dtΨ) :=
    continuous_curl_potential_term (hy.continuous.sub continuous_const) hyt_cont hys_cont
      hyst_cont (fun p ↦ sub_ne_zero.mpr (hy_ne p.1 p.2)) i
  have h_inner_Ψ : ∀ s, ∫ t in (0 : ℝ)..(2 * Real.pi), dtΨ s t = 0 := fun s ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hΨ_deriv s t)
      ((hdtΨ_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _),
      hΨ_per s, sub_self]
  have h_inner_Φ : ∀ t, ∫ s in (0 : ℝ)..(2 * Real.pi), dsΦ s t = 0 := fun t ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hΦ_deriv s t)
      ((hdsΦ_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _),
      hΦ_per t, sub_self]
  calc
    (∫ s in (0 : ℝ)..(2 * Real.pi),
        ∫ t in (0 : ℝ)..(2 * Real.pi), (J s t • stokesKernel x (y s t) (ν s t)) i)
      = ∫ s in (0 : ℝ)..(2 * Real.pi), -(∫ t in (0 : ℝ)..(2 * Real.pi), dsΦ s t) :=
        intervalIntegral.integral_congr
          (g := fun s ↦ -(∫ t in (0 : ℝ)..(2 * Real.pi), dsΦ s t)) fun s _ ↦ by
          have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
            ((hdtΨ_cont.comp ((continuous_const : Continuous fun _ : ℝ ↦ s).prodMk
              continuous_id)).intervalIntegrable 0 (2 * Real.pi))
            ((hdsΦ_cont.comp ((continuous_const : Continuous fun _ : ℝ ↦ s).prodMk
              continuous_id)).intervalIntegrable 0 (2 * Real.pi))
          calc
            (∫ t in (0 : ℝ)..(2 * Real.pi), (J s t • stokesKernel x (y s t) (ν s t)) i)
              = ∫ t in (0 : ℝ)..(2 * Real.pi), (dtΨ s t - dsΦ s t) :=
                intervalIntegral.integral_congr fun t _ ↦ h_integrand s t
            _ = (∫ t in (0 : ℝ)..(2 * Real.pi), dtΨ s t) -
                  (∫ t in (0 : ℝ)..(2 * Real.pi), dsΦ s t) := hsub
            _ = -(∫ t in (0 : ℝ)..(2 * Real.pi), dsΦ s t) := by rw [h_inner_Ψ s, zero_sub]
    _ = -(∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), dsΦ s t) :=
        intervalIntegral.integral_neg
    _ = 0 := by
        have hint_dsΦ : MeasureTheory.IntegrableOn (Function.uncurry dsΦ)
            (Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc 0 (2 * Real.pi)) := by
          rw [Set.uIoc_of_le (by positivity)]
          exact (hdsΦ_cont.continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hint_dsΦ]; simp [h_inner_Φ]

/-! ### Torus, closed centerline curve, orthonormal frame, fiber surface, and Erratum 4 -/

/-- Parameterization of a torus of major radius $1$ and minor radius $0.4 = 2/5$, matching
Eq. (50). -/
noncomputable def torusParam (θ φ : ℝ) : Fin 3 → ℝ :=
  ![(1 + (2 / 5 : ℝ) * Real.cos φ) * Real.cos θ,
    (1 + (2 / 5 : ℝ) * Real.cos φ) * Real.sin θ, (2 / 5 : ℝ) * Real.sin φ]

/-- Poloidal angle $\phi(s) = 2 e^{\cos(s + 1)} \cos(2s) + 2s$ along the fiber centerline,
matching Eq. (51). -/
noncomputable def fiberAngle (s : ℝ) : ℝ :=
  2 * Real.exp (Real.cos (s + 1)) * Real.cos (2 * s) + 2 * s

/-- Derivative $\phi'(s)$ of `fiberAngle`. -/
noncomputable def fiberAngleDeriv (s : ℝ) : ℝ :=
  2 * Real.exp (Real.cos (s + 1)) *
      (-Real.sin (s + 1) * Real.cos (2 * s) - 2 * Real.sin (2 * s)) + 2

/-- Closed centerline curve $\bm w(s) = \bm v(s, \phi(s))$ on the torus, matching Eq. (51). -/
noncomputable def fiberCenterline (s : ℝ) : Fin 3 → ℝ := torusParam s (fiberAngle s)

/-- Explicit velocity vector $\bm w'(s)$ of `fiberCenterline`. -/
noncomputable def fiberCenterlineDeriv (s : ℝ) : Fin 3 → ℝ :=
  ![-(1 + (2 / 5 : ℝ) * Real.cos (fiberAngle s)) * Real.sin s -
      (2 / 5 : ℝ) * Real.sin (fiberAngle s) * Real.cos s * fiberAngleDeriv s,
    (1 + (2 / 5 : ℝ) * Real.cos (fiberAngle s)) * Real.cos s -
      (2 / 5 : ℝ) * Real.sin (fiberAngle s) * Real.sin s * fiberAngleDeriv s,
    (2 / 5 : ℝ) * Real.cos (fiberAngle s) * fiberAngleDeriv s]

theorem hasDerivAt_fiberAngle (s : ℝ) : HasDerivAt fiberAngle (fiberAngleDeriv s) s := by
  have h1 : HasDerivAt (fun r ↦ Real.cos (r + 1)) (-Real.sin (s + 1) * 1) s :=
    HasDerivAt.comp (h₂ := Real.cos) s (Real.hasDerivAt_cos (s + 1))
      ((hasDerivAt_id' s).add_const 1)
  have h2 : HasDerivAt (fun r ↦ 2 * Real.exp (Real.cos (r + 1)))
      (2 * (Real.exp (Real.cos (s + 1)) * (-Real.sin (s + 1) * 1))) s :=
    (HasDerivAt.comp (h₂ := Real.exp) s (Real.hasDerivAt_exp (Real.cos (s + 1))) h1).const_mul 2
  have h3 : HasDerivAt (fun r ↦ Real.cos (2 * r)) (-Real.sin (2 * s) * 2) s :=
    HasDerivAt.comp (h₂ := Real.cos) s (Real.hasDerivAt_cos (2 * s))
      (by simpa using (hasDerivAt_id' s).const_mul 2)
  convert (h2.mul h3).add ((hasDerivAt_id' s).const_mul 2) using 1
  · ext r; simp [fiberAngle]
  · simp only [fiberAngleDeriv]; ring

theorem hasDerivAt_fiberCenterline (s : ℝ) :
    HasDerivAt fiberCenterline (fiberCenterlineDeriv s) s := by
  have hφ := hasDerivAt_fiberAngle s
  have hcosφ : HasDerivAt (fun r ↦ 1 + (2 / 5 : ℝ) * Real.cos (fiberAngle r))
      ((2 / 5 : ℝ) * (-Real.sin (fiberAngle s) * fiberAngleDeriv s)) s :=
    (((Real.hasDerivAt_cos (fiberAngle s)).comp s hφ).const_mul (2 / 5 : ℝ)).const_add 1
  have hsinφ : HasDerivAt (fun r ↦ (2 / 5 : ℝ) * Real.sin (fiberAngle r))
      ((2 / 5 : ℝ) * (Real.cos (fiberAngle s) * fiberAngleDeriv s)) s :=
    ((Real.hasDerivAt_sin (fiberAngle s)).comp s hφ).const_mul (2 / 5 : ℝ)
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · convert hcosφ.mul (Real.hasDerivAt_cos s) using 1
    · ext r; simp [fiberCenterline, torusParam, Pi.mul_apply]
    · simp [fiberCenterlineDeriv]; ring
  · convert hcosφ.mul (Real.hasDerivAt_sin s) using 1
    · ext r; simp [fiberCenterline, torusParam, Pi.mul_apply]
    · simp [fiberCenterlineDeriv]; ring
  · convert hsinφ using 1
    · ext r; simp [fiberCenterline, torusParam]
    · simp [fiberCenterlineDeriv]; ring

theorem fiberCenterline_add_two_pi (s : ℝ) :
    fiberCenterline (s + 2 * Real.pi) = fiberCenterline s := by
  have hcos2 : ∀ x, Real.cos (x + 2 * Real.pi * 2) = Real.cos x := fun x ↦ by
    rw [show x + 2 * Real.pi * 2 = (x + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  have hsin2 : ∀ x, Real.sin (x + 2 * Real.pi * 2) = Real.sin x := fun x ↦ by
    rw [show x + 2 * Real.pi * 2 = (x + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
  have hφ : fiberAngle (s + 2 * Real.pi) = fiberAngle s + 2 * Real.pi * 2 := by
    dsimp only [fiberAngle]
    rw [show s + 2 * Real.pi + 1 = (s + 1) + 2 * Real.pi by ring, Real.cos_add_two_pi,
      show 2 * (s + 2 * Real.pi) = 2 * s + 2 * Real.pi * 2 by ring, hcos2]; ring
  ext i; fin_cases i <;>
    simp [fiberCenterline, torusParam, hφ, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos2, hsin2]

theorem three_fifths_le_euclidNorm_fiberCenterlineDeriv (s : ℝ) :
    (3 / 5 : ℝ) ≤ euclidNorm (fiberCenterlineDeriv s) := by
  rw [euclidNorm_def]
  set a := 1 + (2 / 5 : ℝ) * Real.cos (fiberAngle s)
  set b := (2 / 5 : ℝ) * Real.sin (fiberAngle s) * fiberAngleDeriv s
  have ha : (3 / 5 : ℝ) ≤ a := by dsimp only [a]; linarith [Real.neg_one_le_cos (fiberAngle s)]
  have hid : dotProduct (fiberCenterlineDeriv s) (fiberCenterlineDeriv s) =
      a ^ 2 * (Real.sin s ^ 2 + Real.cos s ^ 2) + b ^ 2 * (Real.sin s ^ 2 + Real.cos s ^ 2) +
      ((2 / 5 : ℝ) * Real.cos (fiberAngle s) * fiberAngleDeriv s) ^ 2 := by
    simp only [a, b, dotProduct, fiberCenterlineDeriv, Fin.sum_univ_three, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply]; ring
  have hsq : (3 / 5 : ℝ) ^ 2 ≤ dotProduct (fiberCenterlineDeriv s) (fiberCenterlineDeriv s) := by
    rw [hid, Real.sin_sq_add_cos_sq s]
    nlinarith [sq_nonneg b, sq_nonneg ((2 / 5 : ℝ) * Real.cos (fiberAngle s) * fiberAngleDeriv s)]
  calc
    (3 / 5 : ℝ) = Real.sqrt ((3 / 5 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt (dotProduct (fiberCenterlineDeriv s) (fiberCenterlineDeriv s)) :=
        Real.sqrt_le_sqrt hsq

/-- Unit tangent vector $\bm T(s) = \bm w'(s) / |\bm w'(s)|$, matching Section 6. -/
noncomputable def fiberUnitTangent (w' : ℝ → (Fin 3 → ℝ)) (s : ℝ) : Fin 3 → ℝ :=
  (euclidNorm (w' s))⁻¹ • w' s

/-- Principal-type normal vector $\bm N(s) = (\bm T(s) \times \bm p) / |\bm T(s) \times \bm p|$,
matching Eq. (52). -/
noncomputable def fiberNormal (w' : ℝ → (Fin 3 → ℝ)) (p : Fin 3 → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  (euclidNorm (crossProduct (fiberUnitTangent w' s) p))⁻¹ • crossProduct (fiberUnitTangent w' s) p

/-- Binormal vector $\bm B(s) = \bm T(s) \times \bm N(s)$, matching Eq. (52). -/
noncomputable def fiberBinormal (w' : ℝ → (Fin 3 → ℝ)) (p : Fin 3 → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  crossProduct (fiberUnitTangent w' s) (fiberNormal w' p s)

/-- Tubular fiber surface parameterization $\bm y(s, t) = \bm w(s) + \varepsilon\cos(t)\bm N(s) +
\varepsilon\sin(t)\bm B(s)$, matching Eq. (53). -/
noncomputable def fiberSurface (w N B : ℝ → (Fin 3 → ℝ)) (ε s t : ℝ) : Fin 3 → ℝ :=
  w s + (ε * Real.cos t) • N s + (ε * Real.sin t) • B s

/-- Outward unit normal vector $\bm\nu(s, t) = \cos(t)\bm N(s) + \sin(t)\bm B(s)$, matching
Eq. (54). -/
noncomputable def fiberUnitNormal (N B : ℝ → (Fin 3 → ℝ)) (s t : ℝ) : Fin 3 → ℝ :=
  Real.cos t • N s + Real.sin t • B s

theorem dotProduct_fiberUnitTangent_self {w' : ℝ → (Fin 3 → ℝ)} {s : ℝ} (hw' : w' s ≠ 0) :
    dotProduct (fiberUnitTangent w' s) (fiberUnitTangent w' s) = 1 := by
  have hr : euclidNorm (w' s) ≠ 0 := (euclidNorm_ne_zero_iff (w' s)).mpr hw'
  simp only [fiberUnitTangent, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  have hsq : euclidNorm (w' s) ^ 2 = dotProduct (w' s) (w' s) := euclidNorm_sq (w' s)
  simp only [dotProduct, Fin.sum_univ_three] at hsq; field_simp [hr]; linarith

theorem dotProduct_fiberNormal_self {w' : ℝ → (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {s : ℝ}
    (hcp : crossProduct (fiberUnitTangent w' s) p ≠ 0) :
    dotProduct (fiberNormal w' p s) (fiberNormal w' p s) = 1 := by
  have hr : euclidNorm (crossProduct (fiberUnitTangent w' s) p) ≠ 0 :=
    (euclidNorm_ne_zero_iff _).mpr hcp
  simp only [fiberNormal, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  have hsq : euclidNorm (crossProduct (fiberUnitTangent w' s) p) ^ 2 =
      dotProduct (crossProduct (fiberUnitTangent w' s) p)
        (crossProduct (fiberUnitTangent w' s) p) := euclidNorm_sq _
  simp only [dotProduct, Fin.sum_univ_three] at hsq; field_simp [hr]; linarith

theorem dotProduct_fiberUnitTangent_fiberNormal (w' : ℝ → (Fin 3 → ℝ)) (p : Fin 3 → ℝ) (s : ℝ) :
    dotProduct (fiberUnitTangent w' s) (fiberNormal w' p s) = 0 := by
  simp only [fiberNormal, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  have h0 := dotProduct_crossProduct_left (fiberUnitTangent w' s) p
  simp only [dotProduct, Fin.sum_univ_three] at h0
  linear_combination (euclidNorm (crossProduct (fiberUnitTangent w' s) p))⁻¹ * h0

private theorem orthonormal_frame_basis (T N : Fin 3 → ℝ)
    (hTT : dotProduct T T = 1) (hNN : dotProduct N N = 1) (hTN : dotProduct T N = 0)
    (v : Fin 3 → ℝ) :
    v = dotProduct v T • T + dotProduct v N • N +
      dotProduct v (crossProduct T N) • crossProduct T N := by
  simp only [dotProduct, Fin.sum_univ_three] at hTT hNN hTN
  ext i; fin_cases i <;>
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, crossProduct, Fin.sum_univ_three]
  · linear_combination (v 0 * (N 0 ^ 2 - 1) + v 1 * (N 0 * N 1) + v 2 * (N 0 * N 2)) * hTT +
      (v 0 * (T 0 ^ 2 - (T 0 ^ 2 + T 1 ^ 2 + T 2 ^ 2)) +
        v 1 * (T 0 * T 1) + v 2 * (T 0 * T 2)) * hNN +
      (v 0 * (T 1 * N 1 + T 2 * N 2 - T 0 * N 0) -
        v 1 * (T 0 * N 1 + T 1 * N 0) - v 2 * (T 0 * N 2 + T 2 * N 0)) * hTN
  · linear_combination (v 1 * (N 1 ^ 2 - 1) + v 2 * (N 1 * N 2) + v 0 * (N 1 * N 0)) * hTT +
      (v 1 * (T 1 ^ 2 - (T 0 ^ 2 + T 1 ^ 2 + T 2 ^ 2)) +
        v 2 * (T 1 * T 2) + v 0 * (T 1 * T 0)) * hNN +
      (v 1 * (T 2 * N 2 + T 0 * N 0 - T 1 * N 1) -
        v 2 * (T 1 * N 2 + T 2 * N 1) - v 0 * (T 1 * N 0 + T 0 * N 1)) * hTN
  · linear_combination (v 2 * (N 2 ^ 2 - 1) + v 0 * (N 2 * N 0) + v 1 * (N 2 * N 1)) * hTT +
      (v 2 * (T 2 ^ 2 - (T 0 ^ 2 + T 1 ^ 2 + T 2 ^ 2)) +
        v 0 * (T 2 * T 0) + v 1 * (T 2 * T 1)) * hNN +
      (v 2 * (T 0 * N 0 + T 1 * N 1 - T 2 * N 2) -
        v 0 * (T 2 * N 0 + T 0 * N 2) - v 1 * (T 2 * N 1 + T 1 * N 2)) * hTN

private theorem dotProduct_fiberUnitNormal_self {T N B : ℝ → (Fin 3 → ℝ)} (s t : ℝ)
    (hTT : dotProduct (T s) (T s) = 1) (hNN : dotProduct (N s) (N s) = 1)
    (hTN : dotProduct (T s) (N s) = 0) (hB_eq : B s = crossProduct (T s) (N s)) :
    dotProduct (fiberUnitNormal N B s t) (fiberUnitNormal N B s t) = 1 := by
  have hBB : dotProduct (B s) (B s) = 1 := by
    rw [hB_eq, crossProduct_self_norm_sq, hTT, hNN, hTN]; ring
  have hNB : dotProduct (N s) (B s) = 0 := by
    rw [hB_eq, dotProduct_comm]; exact dotProduct_crossProduct_right (T s) (N s)
  simp only [fiberUnitNormal, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_three] at hNN hBB hNB ⊢
  linear_combination Real.cos t ^ 2 * hNN + Real.sin t ^ 2 * hBB +
    (2 * Real.cos t * Real.sin t) * hNB + Real.cos_sq_add_sin_sq t

/-- Exact Darboux cross-product formula for the tubular fiber surface $\bm y(s, t)$:
$\partial_s \bm y \times \partial_t \bm y = -\varepsilon(|\bm w'(s)| - \varepsilon\kappa_1\cos t -
\varepsilon\kappa_2\sin t)\,\bm\nu(s, t)$ where $\kappa_1 = \bm T'(s)\cdot\bm N(s)$ and
$\kappa_2 = \bm T'(s)\cdot\bm B(s)$. -/
theorem crossProduct_fiberSurface_deriv
    {w w' T T' N N' B B' : ℝ → (Fin 3 → ℝ)} {ε s t : ℝ}
    (hw : HasDerivAt w (w' s) s) (hT : HasDerivAt T (T' s) s)
    (hN : HasDerivAt N (N' s) s) (hB : HasDerivAt B (B' s) s)
    (hw'T : w' s = euclidNorm (w' s) • T s)
    (hTT : ∀ r, dotProduct (T r) (T r) = 1) (hNN : ∀ r, dotProduct (N r) (N r) = 1)
    (hTN : ∀ r, dotProduct (T r) (N r) = 0) (hB_eq : ∀ r, B r = crossProduct (T r) (N r)) :
    let ys := deriv (fun s' ↦ fiberSurface w N B ε s' t) s
    let yt := deriv (fun t' ↦ fiberSurface w N B ε s t') t
    let κ₁ := dotProduct (T' s) (N s)
    let κ₂ := dotProduct (T' s) (B s)
    crossProduct ys yt =
      (-ε * (euclidNorm (w' s) - ε * κ₁ * Real.cos t - ε * κ₂ * Real.sin t)) •
        fiberUnitNormal N B s t := by
  intro ys yt κ₁ κ₂
  have hys : ys = w' s + (ε * Real.cos t) • N' s + (ε * Real.sin t) • B' s :=
    ((hw.add (hN.const_smul (ε * Real.cos t))).add (hB.const_smul (ε * Real.sin t))).deriv
  have hyt : yt = (-ε * Real.sin t) • N s + (ε * Real.cos t) • B s := by
    have hd := ((hasDerivAt_const t (w s)).add
      (((Real.hasDerivAt_cos t).const_mul ε).smul_const (N s))).add
      (((Real.hasDerivAt_sin t).const_mul ε).smul_const (B s))
    have hfn : (((fun _ : ℝ ↦ w s) + fun y ↦ (ε * Real.cos y) • N s) +
        fun y ↦ (ε * Real.sin y) • B s) = fun t' ↦ fiberSurface w N B ε s t' := by
      ext t' i; simp [fiberSurface]
    rw [hfn] at hd; dsimp only [yt]; rw [hd.deriv]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
  have hdot_zero : ∀ {f f' : ℝ → (Fin 3 → ℝ)}, HasDerivAt f (f' s) s →
      (∀ r, dotProduct (f r) (f r) = 1) → dotProduct (f' s) (f s) = 0 := by
    intro f f' hf h1
    have heq := (hasDerivAt_dotProduct hf hf).unique
      ((funext h1 : (fun r ↦ dotProduct (f r) (f r)) = fun _ ↦ (1 : ℝ)) ▸ hasDerivAt_const s 1)
    simp only [dotProduct, Fin.sum_univ_three] at heq ⊢; linarith
  have hdot_orth : ∀ {f f' g g' : ℝ → (Fin 3 → ℝ)}, HasDerivAt f (f' s) s →
      HasDerivAt g (g' s) s → (∀ r, dotProduct (f r) (g r) = 0) →
      dotProduct (g' s) (f s) = -dotProduct (f' s) (g s) := by
    intro f f' g g' hf hg h0
    have heq := (hasDerivAt_dotProduct hf hg).unique
      ((funext h0 : (fun r ↦ dotProduct (f r) (g r)) = fun _ ↦ (0 : ℝ)) ▸ hasDerivAt_const s 0)
    simp only [dotProduct, Fin.sum_univ_three] at heq ⊢; linarith
  have hBB : ∀ r, dotProduct (B r) (B r) = 1 := fun r ↦ by
    rw [hB_eq r, crossProduct_self_norm_sq, hTT r, hNN r, hTN r]; ring
  have hN'_decomp : N' s = (-κ₁) • T s + dotProduct (N' s) (B s) • B s := by
    have h := orthonormal_frame_basis (T s) (N s) (hTT s) (hNN s) (hTN s) (N' s)
    rw [← hB_eq s, hdot_orth hT hN hTN, hdot_zero hN hNN, zero_smul, add_zero] at h; exact h
  have hB'_decomp : B' s = (-κ₂) • T s + (-dotProduct (N' s) (B s)) • N s := by
    have h := orthonormal_frame_basis (T s) (N s) (hTT s) (hNN s) (hTN s) (B' s)
    have hTB : ∀ r, dotProduct (T r) (B r) = 0 := fun r ↦ by
      rw [hB_eq r, dotProduct_comm]; exact dotProduct_crossProduct_left (T r) (N r)
    have hNB : ∀ r, dotProduct (N r) (B r) = 0 := fun r ↦ by
      rw [hB_eq r, dotProduct_comm]; exact dotProduct_crossProduct_right (T r) (N r)
    rw [← hB_eq s, hdot_orth hT hB hTB, hdot_orth hN hB hNB, hdot_zero hB hBB, zero_smul, add_zero]
      at h; exact h
  set τ := dotProduct (N' s) (B s)
  set α := euclidNorm (w' s) - ε * κ₁ * Real.cos t - ε * κ₂ * Real.sin t
  have hys_simp : w' s + (ε * Real.cos t) • N' s + (ε * Real.sin t) • B' s =
      α • T s + τ • ((-ε * Real.sin t) • N s + (ε * Real.cos t) • B s) := by
    rw [hw'T, hN'_decomp, hB'_decomp]; ext i; simp [α, τ]; ring
  have hTT0 := hTT s; have hTN0 := hTN s
  simp only [dotProduct, Fin.sum_univ_three] at hTT0 hTN0
  simp only [hys, hyt, hys_simp, fiberUnitNormal, hB_eq s, crossProduct, LinearMap.mk₂_apply]
  ext i; fin_cases i
  · change (α * T s 1 +
          τ * (-ε * Real.sin t * N s 1 + ε * Real.cos t * (T s 2 * N s 0 - T s 0 * N s 2))) *
        (-ε * Real.sin t * N s 2 + ε * Real.cos t * (T s 0 * N s 1 - T s 1 * N s 0)) -
      (α * T s 2 +
          τ * (-ε * Real.sin t * N s 2 + ε * Real.cos t * (T s 0 * N s 1 - T s 1 * N s 0))) *
        (-ε * Real.sin t * N s 1 + ε * Real.cos t * (T s 2 * N s 0 - T s 0 * N s 2)) =
      -ε * α * (Real.cos t * N s 0 + Real.sin t * (T s 1 * N s 2 - T s 2 * N s 1))
    linear_combination -(α * ε * Real.cos t * N s 0) * hTT0 + (α * ε * Real.cos t * T s 0) * hTN0
  · change (α * T s 2 +
          τ * (-ε * Real.sin t * N s 2 + ε * Real.cos t * (T s 0 * N s 1 - T s 1 * N s 0))) *
        (-ε * Real.sin t * N s 0 + ε * Real.cos t * (T s 1 * N s 2 - T s 2 * N s 1)) -
      (α * T s 0 +
          τ * (-ε * Real.sin t * N s 0 + ε * Real.cos t * (T s 1 * N s 2 - T s 2 * N s 1))) *
        (-ε * Real.sin t * N s 2 + ε * Real.cos t * (T s 0 * N s 1 - T s 1 * N s 0)) =
      -ε * α * (Real.cos t * N s 1 + Real.sin t * (T s 2 * N s 0 - T s 0 * N s 2))
    linear_combination -(α * ε * Real.cos t * N s 1) * hTT0 + (α * ε * Real.cos t * T s 1) * hTN0
  · change (α * T s 0 +
          τ * (-ε * Real.sin t * N s 0 + ε * Real.cos t * (T s 1 * N s 2 - T s 2 * N s 1))) *
        (-ε * Real.sin t * N s 1 + ε * Real.cos t * (T s 2 * N s 0 - T s 0 * N s 2)) -
      (α * T s 1 +
          τ * (-ε * Real.sin t * N s 1 + ε * Real.cos t * (T s 2 * N s 0 - T s 0 * N s 2))) *
        (-ε * Real.sin t * N s 0 + ε * Real.cos t * (T s 1 * N s 2 - T s 2 * N s 1)) =
      -ε * α * (Real.cos t * N s 2 + Real.sin t * (T s 0 * N s 1 - T s 1 * N s 0))
    linear_combination -(α * ε * Real.cos t * N s 2) * hTT0 + (α * ε * Real.cos t * T s 2) * hTN0

/-- Paper's stated surface Jacobian in Eq. (55) (`template.tex` line 592), which uses
$0.1 = 2\varepsilon$ and $\bm w'(s) \cdot \bm N(s)$, $\bm w'(s) \cdot \bm B(s)$ instead of
$\bm T'(s) \cdot \bm N(s)$, $\bm T'(s) \cdot \bm B(s)$. -/
noncomputable def fiberJacobianPaper (s t : ℝ) : ℝ :=
  (1 / 10 : ℝ) * (euclidNorm (fiberCenterlineDeriv s) -
    (1 / 10 : ℝ) *
      dotProduct (fiberCenterlineDeriv s) (fiberNormal fiberCenterlineDeriv ![10, 3, 6] s) *
      Real.cos t -
    (1 / 10 : ℝ) *
      dotProduct (fiberCenterlineDeriv s) (fiberBinormal fiberCenterlineDeriv ![10, 3, 6] s) *
      Real.sin t)

/-- Because $\bm w'(s)$ is parallel to $\bm T(s)$ and orthogonal to $\bm N(s)$ and $\bm B(s)$,
the paper's Eq. (55) collapses to $0.1 |\bm w'(s)|$ independent of $t$. -/
theorem fiberJacobianPaper_eq_tenth_norm (s t : ℝ) :
    fiberJacobianPaper s t = (1 / 10 : ℝ) * euclidNorm (fiberCenterlineDeriv s) := by
  have hinv : (euclidNorm (fiberCenterlineDeriv s))⁻¹ ≠ 0 :=
    inv_ne_zero ((euclidNorm_ne_zero_iff _).mpr fun h0 ↦ by
      have h35 := three_fifths_le_euclidNorm_fiberCenterlineDeriv s
      rw [h0, euclidNorm_def] at h35; simp [dotProduct] at h35; linarith)
  have hN0 : dotProduct (fiberCenterlineDeriv s)
      (fiberNormal fiberCenterlineDeriv ![10, 3, 6] s) = 0 := by
    have h1 := dotProduct_fiberUnitTangent_fiberNormal fiberCenterlineDeriv ![10, 3, 6] s
    simp only [fiberUnitTangent, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at h1 ⊢
    exact (mul_eq_zero.mp (by linear_combination h1 :
      (euclidNorm (fiberCenterlineDeriv s))⁻¹ * _ = 0)).resolve_left hinv
  have hB0 : dotProduct (fiberCenterlineDeriv s)
      (fiberBinormal fiberCenterlineDeriv ![10, 3, 6] s) = 0 := by
    have h1 := dotProduct_crossProduct_left (fiberUnitTangent fiberCenterlineDeriv s)
      (fiberNormal fiberCenterlineDeriv ![10, 3, 6] s)
    simp only [fiberBinormal, fiberUnitTangent, dotProduct, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_three] at h1 ⊢
    exact (mul_eq_zero.mp (by linear_combination h1 :
      (euclidNorm (fiberCenterlineDeriv s))⁻¹ * _ = 0)).resolve_left hinv
  simp [fiberJacobianPaper, hN0, hB0]

/-- Repaired surface integration weight $J(s, t) = \varepsilon(|\bm w'(s)| -
\varepsilon\kappa_1\cos t - \varepsilon\kappa_2\sin t)$ with $\kappa_1 = \bm T'(s)\cdot\bm N(s)$
and $\kappa_2 = \bm T'(s)\cdot\bm B(s)$. -/
noncomputable def fiberJacobianRepaired (w' T' N B : ℝ → (Fin 3 → ℝ)) (ε s t : ℝ) : ℝ :=
  ε * (euclidNorm (w' s) - ε * dotProduct (T' s) (N s) * Real.cos t -
    ε * dotProduct (T' s) (B s) * Real.sin t)

/-- Exact Euclidean norm of $\partial_s \bm y \times \partial_t \bm y$ equals
`fiberJacobianRepaired` when $\varepsilon \ge 0$ and the curvature factor is nonnegative. -/
theorem euclidNorm_fiberSurface_crossProduct
    {w w' T T' N N' B B' : ℝ → (Fin 3 → ℝ)} {ε s t : ℝ}
    (hw : HasDerivAt w (w' s) s) (hT : HasDerivAt T (T' s) s)
    (hN : HasDerivAt N (N' s) s) (hB : HasDerivAt B (B' s) s)
    (hw'T : w' s = euclidNorm (w' s) • T s)
    (hTT : ∀ r, dotProduct (T r) (T r) = 1) (hNN : ∀ r, dotProduct (N r) (N r) = 1)
    (hTN : ∀ r, dotProduct (T r) (N r) = 0) (hB_eq : ∀ r, B r = crossProduct (T r) (N r))
    (hε : 0 ≤ ε)
    (hcurv : 0 ≤ euclidNorm (w' s) - ε * dotProduct (T' s) (N s) * Real.cos t -
      ε * dotProduct (T' s) (B s) * Real.sin t) :
    euclidNorm (crossProduct
      (deriv (fun s' ↦ fiberSurface w N B ε s' t) s)
      (deriv (fun t' ↦ fiberSurface w N B ε s t') t)) =
      fiberJacobianRepaired w' T' N B ε s t := by
  rw [crossProduct_fiberSurface_deriv hw hT hN hB hw'T hTT hNN hTN hB_eq]
  set α := euclidNorm (w' s) - ε * dotProduct (T' s) (N s) * Real.cos t -
    ε * dotProduct (T' s) (B s) * Real.sin t
  have hν_sq := dotProduct_fiberUnitNormal_self s t (hTT s) (hNN s) (hTN s) (hB_eq s)
  have hdot : dotProduct ((-ε * α) • fiberUnitNormal N B s t)
      ((-ε * α) • fiberUnitNormal N B s t) = (ε * α) ^ 2 := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hν_sq ⊢
    linear_combination (ε * α) ^ 2 * hν_sq
  rw [euclidNorm_def, hdot, Real.sqrt_sq (mul_nonneg hε hcurv)]; rfl

/-- Erratum 4 counterexample: at $\varepsilon = 1/20$ (the value specified on line 585) and $s = 0$,
`fiberJacobianPaper 0 t` cannot match `euclidNorm (∂_s y 0 t × ∂_t y 0 t)` at both $t = 0$ and
$t = \pi$, because `fiberJacobianPaper 0 0 = fiberJacobianPaper 0 π = 0.1 * |w'(0)|` whereas
the true cross-product norm has scale factor $\varepsilon = 0.05$ and curvature modulation
$-\varepsilon\kappa_1(0)\cos t$. -/
theorem erratum4_jacobian_counterexample
    {T T' N N' B B' : ℝ → (Fin 3 → ℝ)}
    (hT : HasDerivAt T (T' 0) 0) (hN : HasDerivAt N (N' 0) 0) (hB : HasDerivAt B (B' 0) 0)
    (hw'T : fiberCenterlineDeriv 0 = euclidNorm (fiberCenterlineDeriv 0) • T 0)
    (hTT : ∀ r, dotProduct (T r) (T r) = 1) (hNN : ∀ r, dotProduct (N r) (N r) = 1)
    (hTN : ∀ r, dotProduct (T r) (N r) = 0) (hB_eq : ∀ r, B r = crossProduct (T r) (N r)) :
    let y := fiberSurface fiberCenterline N B (1 / 20)
    fiberJacobianPaper 0 0 ≠
        euclidNorm (crossProduct
          (deriv (fun s' ↦ y s' 0) 0) (deriv (fun t' ↦ y 0 t') 0)) ∨
      fiberJacobianPaper 0 Real.pi ≠
        euclidNorm (crossProduct
          (deriv (fun s' ↦ y s' Real.pi) 0) (deriv (fun t' ↦ y 0 t') Real.pi)) := by
  intro y; by_contra hboth; push Not at hboth; rcases hboth with ⟨h0, hpi⟩
  have hR : (3 / 5 : ℝ) ≤ euclidNorm (fiberCenterlineDeriv 0) :=
    three_fifths_le_euclidNorm_fiberCenterlineDeriv 0
  have hnorm_formula : ∀ t,
      euclidNorm (crossProduct (deriv (fun s' ↦ y s' t) 0) (deriv (fun t' ↦ y 0 t') t)) ^ 2 =
        ((1 / 20 : ℝ) * (euclidNorm (fiberCenterlineDeriv 0) -
          (1 / 20 : ℝ) * dotProduct (T' 0) (N 0) * Real.cos t -
          (1 / 20 : ℝ) * dotProduct (T' 0) (B 0) * Real.sin t)) ^ 2 := fun t ↦ by
    rw [crossProduct_fiberSurface_deriv
      (hasDerivAt_fiberCenterline 0) hT hN hB hw'T hTT hNN hTN hB_eq, euclidNorm_sq]
    set α := euclidNorm (fiberCenterlineDeriv 0) -
      (1 / 20 : ℝ) * dotProduct (T' 0) (N 0) * Real.cos t -
      (1 / 20 : ℝ) * dotProduct (T' 0) (B 0) * Real.sin t
    have h1 := dotProduct_fiberUnitNormal_self 0 t (hTT 0) (hNN 0) (hTN 0) (hB_eq 0)
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at h1 ⊢
    linear_combination ((1 / 20 : ℝ) * α) ^ 2 * h1
  have heq0 : ((1 / 10 : ℝ) * euclidNorm (fiberCenterlineDeriv 0)) ^ 2 =
      ((1 / 20 : ℝ) * (euclidNorm (fiberCenterlineDeriv 0) -
        (1 / 20 : ℝ) * dotProduct (T' 0) (N 0))) ^ 2 := by
    rw [← fiberJacobianPaper_eq_tenth_norm 0 0, h0]
    simpa [Real.cos_zero, Real.sin_zero] using hnorm_formula 0
  have heqpi : ((1 / 10 : ℝ) * euclidNorm (fiberCenterlineDeriv 0)) ^ 2 =
      ((1 / 20 : ℝ) * (euclidNorm (fiberCenterlineDeriv 0) +
        (1 / 20 : ℝ) * dotProduct (T' 0) (N 0))) ^ 2 := by
    rw [← fiberJacobianPaper_eq_tenth_norm 0 Real.pi, hpi]
    convert hnorm_formula Real.pi using 2; simp [Real.cos_pi, Real.sin_pi]
  ring_nf at heq0 heqpi
  have hprod : euclidNorm (fiberCenterlineDeriv 0) * dotProduct (T' 0) (N 0) = 0 := by linarith
  have hprod_sq : euclidNorm (fiberCenterlineDeriv 0) ^ 2 * dotProduct (T' 0) (N 0) ^ 2 = 0 := by
    linear_combination (euclidNorm (fiberCenterlineDeriv 0) * dotProduct (T' 0) (N 0)) * hprod
  nlinarith [sq_pos_of_pos (by linarith : 0 < euclidNorm (fiberCenterlineDeriv 0)),
    pow_pos (by linarith : 0 < euclidNorm (fiberCenterlineDeriv 0)) 4]

/-! ### Inner singularity, outer singularity equation, and 16-panel decomposition -/

/-- Complex inner singularity $t^*$ in the $t$-plane for fixed $s$, matching Eq. (59). -/
noncomputable def innerSingularity (w N B : ℝ → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) (ε s : ℝ) : ℂ :=
  let d := x - w s; let a := dotProduct d (N s); let b := dotProduct d (B s)
  let ρ := Real.sqrt (a ^ 2 + b ^ 2)
  (Complex.arg ((a : ℂ) + (b : ℂ) * Complex.I) : ℂ) +
    Complex.I * (Real.arcosh ((dotProduct d d + ε ^ 2) / (2 * ε * ρ)) : ℂ)

/-- Complexified squared distance $|\bm x - \bm y(s, t)|^2$ for complex $t \in \mathbb{C}$,
matching the denominator derivation in Section 6.2. -/
noncomputable def complexifiedFiberDistSq (w N B : ℝ → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) (ε s : ℝ) (t : ℂ) : ℂ :=
  let d := x - w s
  ((dotProduct d d + ε ^ 2 : ℝ) : ℂ) - 2 * (ε : ℂ) *
    (((dotProduct d (N s) : ℝ) : ℂ) * Complex.cos t +
      ((dotProduct d (B s) : ℝ) : ℂ) * Complex.sin t)

/-- When $\varepsilon > 0$, $\bm x$ does not lie on the fiber cross-section at $s$, and
$((\bm x - \bm w(s))\cdot\bm N(s))^2 + ((\bm x - \bm w(s))\cdot\bm B(s))^2 > 0$, the inner
singularity $t^*$ has strictly positive imaginary part and makes the complexified squared
distance vanish. -/
theorem innerSingularity_im_pos_and_vanishes
    {w N B : ℝ → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {ε s : ℝ}
    (hε : 0 < ε) (hNN : dotProduct (N s) (N s) = 1) (hBB : dotProduct (B s) (B s) = 1)
    (hNB : dotProduct (N s) (B s) = 0) (hx : x ∉ Set.range (fiberSurface w N B ε s))
    (hproj : 0 < dotProduct (x - w s) (N s) ^ 2 + dotProduct (x - w s) (B s) ^ 2) :
    0 < (innerSingularity w N B x ε s).im ∧
      complexifiedFiberDistSq w N B x ε s (innerSingularity w N B x ε s) = 0 := by
  set d := x - w s; set a := dotProduct d (N s); set b := dotProduct d (B s)
  set ρ := Real.sqrt (a ^ 2 + b ^ 2); set z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  set ξ := Complex.arg z; set α := (dotProduct d d + ε ^ 2) / (2 * ε * ρ)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hproj
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    have ha0 : a = 0 := by simpa [z] using congrArg Complex.re hz0
    have hb0 : b = 0 := by simpa [z] using congrArg Complex.im hz0
    rw [ha0, hb0] at hproj; norm_num at hproj
  have hz_norm : ‖z‖ = ρ := by
    have hsq : ‖z‖ ^ 2 = ρ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Real.sq_sqrt hproj.le]; simp [z]; ring
    nlinarith [norm_nonneg z, hρ_pos]
  have hcosξ : Real.cos ξ = a / ρ := by simpa [ξ, z, hz_norm] using Complex.cos_arg hz_ne
  have hsinξ : Real.sin ξ = b / ρ := by simpa [ξ, z, hz_norm] using Complex.sin_arg z
  have hα_gt_one : 1 < α := by
    have hpos : 0 < dotProduct (x - fiberSurface w N B ε s ξ) (x - fiberSurface w N B ε s ξ) := by
      rw [← euclidNorm_sq]
      exact pow_pos ((euclidNorm_pos_iff _).mpr (sub_ne_zero.mpr fun h ↦ hx ⟨ξ, h.symm⟩)) 2
    have ha_eq : a = ρ * Real.cos ξ := by field_simp [hρ_pos.ne'] at hcosξ ⊢; linarith
    have hb_eq : b = ρ * Real.sin ξ := by field_simp [hρ_pos.ne'] at hsinξ ⊢; linarith
    have hpyth : Real.cos ξ ^ 2 + Real.sin ξ ^ 2 = 1 := Real.cos_sq_add_sin_sq ξ
    have horth : dotProduct (Real.cos ξ • N s + Real.sin ξ • B s)
        (Real.cos ξ • N s + Real.sin ξ • B s) = 1 := by
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        at hNN hBB hNB ⊢
      linear_combination Real.cos ξ ^ 2 * hNN + Real.sin ξ ^ 2 * hBB +
        (2 * Real.cos ξ * Real.sin ξ) * hNB + hpyth
    have hdot_d : dotProduct d d - 2 * ε * (Real.cos ξ * a + Real.sin ξ * b) + ε ^ 2 =
        dotProduct (x - fiberSurface w N B ε s ξ) (x - fiberSurface w N B ε s ξ) := by
      have hd_sub : x - fiberSurface w N B ε s ξ =
          d - ε • (Real.cos ξ • N s + Real.sin ξ • B s) := by ext i; simp [d, fiberSurface]; ring
      have hdiff : dotProduct d d - 2 * ε * (Real.cos ξ * a + Real.sin ξ * b) + ε ^ 2 -
          dotProduct (d - ε • (Real.cos ξ • N s + Real.sin ξ • B s))
            (d - ε • (Real.cos ξ • N s + Real.sin ξ • B s)) =
          ε ^ 2 * (1 - dotProduct (Real.cos ξ • N s + Real.sin ξ • B s)
            (Real.cos ξ • N s + Real.sin ξ • B s)) := by
        simp only [a, b, dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_three]; ring
      rw [horth] at hdiff; rw [hd_sub]; linarith
    rw [← hdot_d, ha_eq, hb_eq] at hpos
    dsimp only [α]; rw [one_lt_div (by positivity)]
    have hfact : dotProduct d d - 2 * ε *
        (Real.cos ξ * (ρ * Real.cos ξ) + Real.sin ξ * (ρ * Real.sin ξ)) + ε ^ 2 =
        dotProduct d d + ε ^ 2 - 2 * ε * ρ := by linear_combination -(2 * ε * ρ) * hpyth
    rw [hfact] at hpos; linarith
  have him_pos : 0 < (innerSingularity w N B x ε s).im := by
    simp only [innerSingularity, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_add, one_mul, zero_mul]
    exact Real.arcosh_pos hα_gt_one
  refine ⟨him_pos, ?_⟩
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
  have htrig : (a : ℂ) * Complex.cos (innerSingularity w N B x ε s) +
      (b : ℂ) * Complex.sin (innerSingularity w N B x ε s) =
      (ρ : ℂ) * (Real.cosh (Real.arcosh α) : ℂ) := by
    have ht : innerSingularity w N B x ε s = (ξ : ℂ) + (Real.arcosh α : ℂ) * Complex.I := by
      simp [innerSingularity, d, a, b, ρ, z, ξ, α, mul_comm]
    rw [ht, Complex.cos_add, Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
      hcosξ, hsinξ]
    have hρ2 : a ^ 2 * Real.cosh (Real.arcosh α) + Real.cosh (Real.arcosh α) * b ^ 2 =
        Real.cosh (Real.arcosh α) * ρ ^ 2 := by
      linear_combination -Real.cosh (Real.arcosh α) * (Real.sq_sqrt hproj.le)
    push_cast; field_simp [hρ_ne]; ring_nf; exact_mod_cast hρ2
  dsimp only [complexifiedFiberDistSq, d, a, b]
  rw [htrig, Real.cosh_arcosh hα_gt_one.le]; dsimp only [α]
  have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  push_cast; field_simp [hε_ne, hρ_ne]; ring

/-- Outer singularity condition in the complex $s$-plane where $\mathrm{Im}\,t^*(s) = 0$,
matching Eq. (60) for general tube radius $\varepsilon$. -/
def IsOuterSingularity (w N B : ℝ → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (ε s : ℝ) : Prop :=
  (dotProduct (x - w s) (x - w s) + ε ^ 2) ^ 2 =
    4 * ε ^ 2 * (dotProduct (x - w s) (N s) ^ 2 + dotProduct (x - w s) (B s) ^ 2)

theorem isOuterSingularity_iff_ratio_eq_one
    {w N B : ℝ → (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {ε s : ℝ}
    (hε : 0 < ε) (hproj : 0 < dotProduct (x - w s) (N s) ^ 2 + dotProduct (x - w s) (B s) ^ 2) :
    IsOuterSingularity w N B x ε s ↔
      (dotProduct (x - w s) (x - w s) + ε ^ 2) /
        (2 * ε * Real.sqrt (dotProduct (x - w s) (N s) ^ 2 +
          dotProduct (x - w s) (B s) ^ 2)) = 1 := by
  set num := dotProduct (x - w s) (x - w s) + ε ^ 2
  set den := 2 * ε * Real.sqrt (dotProduct (x - w s) (N s) ^ 2 + dotProduct (x - w s) (B s) ^ 2)
  have hden : 0 < den := by positivity
  have hnum : 0 < num := by linarith [dotProduct_self_nonneg (x - w s), sq_pos_of_pos hε]
  have hden_sq : den ^ 2 =
      4 * ε ^ 2 * (dotProduct (x - w s) (N s) ^ 2 + dotProduct (x - w s) (B s) ^ 2) := by
    dsimp only [den]; rw [mul_pow, mul_pow, Real.sq_sqrt hproj.le]; ring
  rw [IsOuterSingularity, ← hden_sq]; change num ^ 2 = den ^ 2 ↔ num / den = 1
  rw [div_eq_one_iff_eq hden.ne']; exact ⟨fun h ↦ by nlinarith, fun h ↦ by rw [h]⟩

/-- Breakpoints of the 16-panel centerline subdivision on $[0, 2\pi]$, matching Section 6.1. -/
noncomputable def sixteenPanelBreakpoint : Fin 17 → ℝ :=
  ![0, 58 / 100, 121 / 100, 183 / 100, 235 / 100, 276 / 100, 319 / 100, 386 / 100,
    426 / 100, 465 / 100, 504 / 100, 524 / 100, 541 / 100, 557 / 100, 575 / 100, 605 / 100,
    2 * Real.pi]

theorem strictMono_sixteenPanelBreakpoint : StrictMono sixteenPanelBreakpoint := by
  rw [Fin.strictMono_iff_lt_succ]; intro i
  fin_cases i <;> simp only [sixteenPanelBreakpoint, Fin.castSucc_mk, Fin.succ_mk]
  all_goals norm_num
  linarith [Real.pi_gt_d2]

theorem integral_eq_sum_sixteenPanels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} (hg : Continuous g) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), g s) =
      ∑ k : Fin 16,
        ∫ s in sixteenPanelBreakpoint k.castSucc..sixteenPanelBreakpoint k.succ, g s := by
  let bp : ℕ → ℝ := fun k ↦ if hk : k < 17 then sixteenPanelBreakpoint ⟨k, hk⟩ else 0
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (μ := MeasureTheory.volume) (a := bp) (n := 16) (fun k _ ↦ hg.intervalIntegrable _ _)
  have hbp0 : bp 0 = 0 := by simp [bp, sixteenPanelBreakpoint]
  have hbp16 : bp 16 = 2 * Real.pi := by simp [bp, sixteenPanelBreakpoint]
  rw [hbp0, hbp16, ← Fin.sum_univ_eq_sum_range] at hsum
  refine hsum.symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hk1 : (k : ℕ) < 17 := Nat.lt_succ_of_lt k.isLt
  have hk2 : (k : ℕ) + 1 < 17 := Nat.succ_lt_succ k.isLt
  simp [bp, hk1, hk2, Fin.castSucc, Fin.succ]; congr 2

end Papers.arxiv_2210_09954

end
