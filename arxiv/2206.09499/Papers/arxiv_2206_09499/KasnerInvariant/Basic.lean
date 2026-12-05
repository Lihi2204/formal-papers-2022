module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Bisecting horn angles",
   arXiv:2206.09499 (v1), https://arxiv.org/abs/2206.09499, DOI:
   https://doi.org/10.1080/07468342.2020.1700745. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09499.HornAngle
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Arclength Curvature Derivative, Kasner Invariant, Similarity Invariance, and Complex Bridge

This module establishes the foundational definitions and elementary invariances for Section 3
(, line 224) of Sergiy Koshkin's *Bisecting horn angles* (`arXiv:2206.09499`):

- **Arclength derivative of signed curvature**: `arclengthDerivCurvature`, vanishing on
  generalized circles (`arclengthDerivCurvature_genCircleCurve`), differentiability of planar
  signed curvature along regular `C³` curves (`differentiableAt_planarSignedCurvature`), and
  orientation-preserving and orientation-reversing `C²` reparametrization invariance
  (`arclengthDerivCurvature_comp_of_pos`, `arclengthDerivCurvature_comp_of_neg`).
- **Kasner's conformal invariant**: `kasnerConformalInvariant`, antisymmetry
  (`kasnerConformalInvariant_symm`), and orientation-preserving, orientation-reversing, and
  independent-pair `C²` reparametrization invariance (`kasnerConformalInvariant_comp_of_pos`,
  `kasnerConformalInvariant_comp_of_neg`, `kasnerConformalInvariant_comp_of_pos_pair`).
- **Similarity invariance and failure of curvature difference**: scaling of `planarSignedCurvature`
  and `arclengthDerivCurvature` under direct similarities, `curvature_diff_not_conformal_invariant`,
  and similarity invariance `kasnerConformalInvariant_const_add_smul_planarRot`.
- **Complex plane bridge**: canonical linear isometry equivalence `planeToComplex` identifying
  `EuclideanSpace ℝ (Fin 2)` with `ℂ`, quarter-turn multiplication `planeToComplex_rot90`, and
  `planarCross_eq_im_conj_mul`.

## Main declarations

- `Papers.arxiv_2206_09499.arclengthDerivCurvature`,
  `Papers.arxiv_2206_09499.arclengthDerivCurvature_of_norm_deriv_eq_one`,
  `Papers.arxiv_2206_09499.deriv_planarSignedCurvature_genCircleCurve`,
  `Papers.arxiv_2206_09499.arclengthDerivCurvature_genCircleCurve`,
  `Papers.arxiv_2206_09499.arclengthDerivCurvature_sub_genCircleCurve_eq_zero`,
  `Papers.arxiv_2206_09499.differentiableAt_planarSignedCurvature`,
  `Papers.arxiv_2206_09499.arclengthDerivCurvature_comp_of_pos`,
  `Papers.arxiv_2206_09499.arclengthDerivCurvature_comp_of_neg`.
- `Papers.arxiv_2206_09499.kasnerConformalInvariant`,
  `Papers.arxiv_2206_09499.kasnerConformalInvariant_symm`,
  `Papers.arxiv_2206_09499.kasnerConformalInvariant_comp_of_pos`,
  `Papers.arxiv_2206_09499.kasnerConformalInvariant_comp_of_neg`,
  `Papers.arxiv_2206_09499.kasnerConformalInvariant_comp_of_pos_pair`.
- `Papers.arxiv_2206_09499.planarSignedCurvature_const_add_smul_planarRot`,
  `Papers.arxiv_2206_09499.curvature_diff_not_conformal_invariant`,
  `Papers.arxiv_2206_09499.arclengthDerivCurvature_const_add_smul_planarRot`,
  `Papers.arxiv_2206_09499.kasnerConformalInvariant_const_add_smul_planarRot`.
- `Papers.arxiv_2206_09499.planeToComplex`,
  `Papers.arxiv_2206_09499.planarCross_eq_im_conj_mul`.

## Source correspondence

- `main.tex` (`arXiv:2206.09499`), Section 3 (,
  line 224). All declarations are proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_09499

open EuclideanGeometry Filter Topology
open scoped Real InnerProductSpace EuclideanSpace

/-! ### Section 1: Arclength Derivative of Signed Curvature -/

section ArclengthDerivative

/-- The derivative `κ̇(t) = κ'(t) / ‖γ'(t)‖` of planar signed curvature with respect to arclength
along a planar curve `γ` at parameter `t`. -/
noncomputable def arclengthDerivCurvature (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  deriv (planarSignedCurvature γ) t / ‖deriv γ t‖

/-- Definitional unfolding of `arclengthDerivCurvature`. -/
theorem arclengthDerivCurvature_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    arclengthDerivCurvature γ t = deriv (planarSignedCurvature γ) t / ‖deriv γ t‖ := by
  rfl

/-- For a unit-speed curve (`‖deriv γ t‖ = 1`), the arclength derivative of signed curvature
reduces to the parameter derivative `deriv (planarSignedCurvature γ) t`. -/
theorem arclengthDerivCurvature_of_norm_deriv_eq_one
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (h : ‖deriv γ t‖ = 1) :
    arclengthDerivCurvature γ t = deriv (planarSignedCurvature γ) t := by
  rw [arclengthDerivCurvature_def, h, div_one]

/-- The parameter derivative of the signed curvature of any generalized circle
`genCircleCurve V u κ` vanishes identically. -/
@[simp]
theorem deriv_planarSignedCurvature_genCircleCurve {V u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (κ t : ℝ) :
    deriv (planarSignedCurvature (genCircleCurve V u κ)) t = 0 := by
  have hconst : planarSignedCurvature (genCircleCurve V u κ) = fun _ ↦ κ :=
    funext (planarSignedCurvature_genCircleCurve hu κ)
  rw [hconst, deriv_const]

/-- For lines and circles (`genCircleCurve V u κ`), the arclength derivative of signed curvature
vanishes identically (`κ̇ = 0`, `main.tex` line 224). -/
@[simp]
theorem arclengthDerivCurvature_genCircleCurve {V u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (κ t : ℝ) :
    arclengthDerivCurvature (genCircleCurve V u κ) t = 0 := by
  rw [arclengthDerivCurvature_def, deriv_planarSignedCurvature_genCircleCurve hu, zero_div]

/-- For any two generalized circles `genCircleCurve V u κ₁` and `genCircleCurve V u κ₂`, the
difference `κ̇₁ - κ̇₂` of arclength derivatives of curvature vanishes identically. -/
theorem arclengthDerivCurvature_sub_genCircleCurve_eq_zero {V u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (κ₁ κ₂ t : ℝ) :
    arclengthDerivCurvature (genCircleCurve V u κ₁) t -
      arclengthDerivCurvature (genCircleCurve V u κ₂) t = 0 := by
  rw [arclengthDerivCurvature_genCircleCurve hu, arclengthDerivCurvature_genCircleCurve hu,
    sub_zero]

/-- Along any regular `C³` planar curve `γ` at `t₀`, `planarSignedCurvature γ` is
differentiable at `t₀`. -/
theorem differentiableAt_planarSignedCurvature
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t₀) (hγ' : deriv γ t₀ ≠ 0) :
    DifferentiableAt ℝ (planarSignedCurvature γ) t₀ := by
  have hd1 : ContDiffAt ℝ 2 (deriv γ) t₀ := hγ.derivWithin (m := 2) (by norm_num)
  have hd2 : ContDiffAt ℝ 1 (deriv (deriv γ)) t₀ := hd1.derivWithin (m := 1) (by norm_num)
  have hdiff1 : DifferentiableAt ℝ (deriv γ) t₀ := hd1.differentiableAt (by norm_num)
  have hdiff2 : DifferentiableAt ℝ (deriv (deriv γ)) t₀ := hd2.differentiableAt one_ne_zero
  have hcross : DifferentiableAt ℝ (fun t ↦ planarCross (deriv γ t) (deriv (deriv γ) t)) t₀ := by
    have heq : (fun t ↦ planarCross (deriv γ t) (deriv (deriv γ) t)) =
        fun t ↦ ⟪rot90CLM (deriv γ t), deriv (deriv γ) t⟫_ℝ :=
      funext fun t ↦ by rw [planarCross_eq_inner_rot90, rot90CLM_apply]
    rw [heq]
    exact ((rot90CLM.hasFDerivAt.comp_hasDerivAt t₀ hdiff1.hasDerivAt).inner ℝ
      hdiff2.hasDerivAt).differentiableAt
  have hnorm : DifferentiableAt ℝ (fun t ↦ ‖deriv γ t‖) t₀ := by
    have hinner : HasDerivAt (fun t ↦ ⟪deriv γ t, deriv γ t⟫_ℝ)
        (2 * ⟪deriv γ t₀, deriv (deriv γ) t₀⟫_ℝ) t₀ := by
      convert hdiff1.hasDerivAt.inner ℝ hdiff1.hasDerivAt using 1
      rw [real_inner_comm (deriv (deriv γ) t₀) (deriv γ t₀)]; ring
    have hsqrt := (Real.hasDerivAt_sqrt (inner_self_ne_zero.mpr hγ')).comp t₀ hinner
    have heq : ((fun x : ℝ ↦ √x) ∘ fun t ↦ ⟪deriv γ t, deriv γ t⟫_ℝ) =
        fun t ↦ ‖deriv γ t‖ := funext fun t ↦ by simp [Real.sqrt_sq (norm_nonneg _)]
    rw [heq] at hsqrt
    exact hsqrt.differentiableAt
  rw [show planarSignedCurvature γ =
      (fun t ↦ planarCross (deriv γ t) (deriv (deriv γ) t)) / fun t ↦ ‖deriv γ t‖ ^ 3 from
    funext (planarSignedCurvature_def γ)]
  exact hcross.div (hnorm.pow 3) (pow_ne_zero 3 (norm_ne_zero_iff.mpr hγ'))

/-- **Orientation-preserving reparametrization invariance of `arclengthDerivCurvature` (`main.tex`
line 224)**: for any `C²` reparametrization `φ` with `φ'(s) = v > 0` and any regular `C³` planar
curve `γ` at `φ s`, `arclengthDerivCurvature (γ ∘ φ) s = arclengthDerivCurvature γ (φ s)`. -/
theorem arclengthDerivCurvature_comp_of_pos
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {v s : ℝ}
    (hφ' : HasDerivAt φ v s) (hv : 0 < v) (hφ : ContDiffAt ℝ 2 φ s)
    (hγ : ContDiffAt ℝ 3 γ (φ s)) (hγ' : deriv γ (φ s) ≠ 0) :
    arclengthDerivCurvature (γ ∘ φ) s = arclengthDerivCurvature γ (φ s) := by
  have hφ_ev : ∀ᶠ u in 𝓝 s, ContDiffAt ℝ 2 φ u := hφ.eventually (by norm_num)
  have hφ'_cont : ContinuousAt (deriv φ) s :=
    (hφ.derivWithin (m := 1) (by norm_num)).continuousAt
  have hφ'_pos_ev : ∀ᶠ u in 𝓝 s, 0 < deriv φ u :=
    hφ'_cont.eventually (Ioi_mem_nhds (by rw [hφ'.deriv]; exact hv))
  have hγ2 : ContDiffAt ℝ 2 γ (φ s) := hγ.of_le (by norm_num)
  have hγ_ev : ∀ᶠ u in 𝓝 s, ContDiffAt ℝ 2 γ (φ u) :=
    hφ.continuousAt.eventually (hγ2.eventually (by norm_num))
  have hcurv_ev :
      planarSignedCurvature (γ ∘ φ) =ᶠ[𝓝 s] fun u ↦ planarSignedCurvature γ (φ u) := by
    filter_upwards [hφ_ev, hφ'_pos_ev, hγ_ev] with u hφu hpos_u hγu
    exact planarSignedCurvature_comp_of_pos
      (hφu.differentiableAt (by norm_num)).hasDerivAt hpos_u hφu hγu
  have hκ_diff : DifferentiableAt ℝ (planarSignedCurvature γ) (φ s) :=
    differentiableAt_planarSignedCurvature hγ hγ'
  have hκ_comp : HasDerivAt (fun u ↦ planarSignedCurvature γ (φ u))
      (v * deriv (planarSignedCurvature γ) (φ s)) s :=
    (hκ_diff.hasDerivAt.scomp s hφ').congr_deriv (smul_eq_mul _ _)
  have hd_comp : deriv (γ ∘ φ) s = v • deriv γ (φ s) :=
    ((hγ.differentiableAt (by norm_num)).hasDerivAt.scomp s hφ').deriv
  rw [arclengthDerivCurvature_def, arclengthDerivCurvature_def, hcurv_ev.deriv_eq, hκ_comp.deriv,
    hd_comp, norm_smul, Real.norm_of_nonneg hv.le]
  field_simp [hv.ne']

/-- **Orientation-reversing reparametrization invariance of `arclengthDerivCurvature`
(`main.tex` line 224)**: for any `C²` reparametrization `φ` with `φ'(s) = v < 0` and any regular
`C³` planar curve `γ` at `φ s`, `arclengthDerivCurvature (γ ∘ φ) s =
  arclengthDerivCurvature γ (φ s)`. -/
theorem arclengthDerivCurvature_comp_of_neg
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {v s : ℝ}
    (hφ' : HasDerivAt φ v s) (hv : v < 0) (hφ : ContDiffAt ℝ 2 φ s)
    (hγ : ContDiffAt ℝ 3 γ (φ s)) (hγ' : deriv γ (φ s) ≠ 0) :
    arclengthDerivCurvature (γ ∘ φ) s = arclengthDerivCurvature γ (φ s) := by
  have hφ_ev : ∀ᶠ u in 𝓝 s, ContDiffAt ℝ 2 φ u := hφ.eventually (by norm_num)
  have hφ'_cont : ContinuousAt (deriv φ) s :=
    (hφ.derivWithin (m := 1) (by norm_num)).continuousAt
  have hφ'_neg_ev : ∀ᶠ u in 𝓝 s, deriv φ u < 0 :=
    hφ'_cont.eventually (Iio_mem_nhds (by rw [hφ'.deriv]; exact hv))
  have hγ2 : ContDiffAt ℝ 2 γ (φ s) := hγ.of_le (by norm_num)
  have hγ_ev : ∀ᶠ u in 𝓝 s, ContDiffAt ℝ 2 γ (φ u) :=
    hφ.continuousAt.eventually (hγ2.eventually (by norm_num))
  have hcurv_ev :
      planarSignedCurvature (γ ∘ φ) =ᶠ[𝓝 s] fun u ↦ -planarSignedCurvature γ (φ u) := by
    filter_upwards [hφ_ev, hφ'_neg_ev, hγ_ev] with u hφu hneg_u hγu
    exact planarSignedCurvature_comp_of_neg
      (hφu.differentiableAt (by norm_num)).hasDerivAt hneg_u hφu hγu
  have hκ_diff : DifferentiableAt ℝ (planarSignedCurvature γ) (φ s) :=
    differentiableAt_planarSignedCurvature hγ hγ'
  have hκ_comp : HasDerivAt (fun u ↦ -planarSignedCurvature γ (φ u))
      (-(v * deriv (planarSignedCurvature γ) (φ s))) s :=
    ((hκ_diff.hasDerivAt.scomp s hφ').congr_deriv (smul_eq_mul _ _)).neg
  have hd_comp : deriv (γ ∘ φ) s = v • deriv γ (φ s) :=
    ((hγ.differentiableAt (by norm_num)).hasDerivAt.scomp s hφ').deriv
  rw [arclengthDerivCurvature_def, arclengthDerivCurvature_def, hcurv_ev.deriv_eq, hκ_comp.deriv,
    hd_comp, norm_smul, Real.norm_of_nonpos hv.le]
  field_simp [hv.ne]

end ArclengthDerivative

/-! ### Section 2: Kasner's Conformal Invariant -/

section KasnerInvariantDef

/-- **Kasner's conformal invariant (`main.tex` line 224)**: for two smooth planar curves `γ₁, γ₂`,
the ratio `(κ₁(t) - κ₂(t)) ^ 2 / (κ̇₁(t) - κ̇₂(t))` of squared signed-curvature difference to
the difference of arclength derivatives of signed curvature. -/
noncomputable def kasnerConformalInvariant (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : ℝ :=
  (planarSignedCurvature γ₁ t - planarSignedCurvature γ₂ t) ^ 2 /
    (arclengthDerivCurvature γ₁ t - arclengthDerivCurvature γ₂ t)

/-- Definitional unfolding of `kasnerConformalInvariant`. -/
theorem kasnerConformalInvariant_def (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    kasnerConformalInvariant γ₁ γ₂ t =
      (planarSignedCurvature γ₁ t - planarSignedCurvature γ₂ t) ^ 2 /
        (arclengthDerivCurvature γ₁ t - arclengthDerivCurvature γ₂ t) := by
  rfl

/-- Antisymmetry of `kasnerConformalInvariant` under swapping the two curves. -/
theorem kasnerConformalInvariant_symm (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    kasnerConformalInvariant γ₁ γ₂ t = -kasnerConformalInvariant γ₂ γ₁ t := by
  simp only [kasnerConformalInvariant_def]
  have hnum : (planarSignedCurvature γ₁ t - planarSignedCurvature γ₂ t) ^ 2 =
      (planarSignedCurvature γ₂ t - planarSignedCurvature γ₁ t) ^ 2 := by ring
  have hden : arclengthDerivCurvature γ₁ t - arclengthDerivCurvature γ₂ t =
      -(arclengthDerivCurvature γ₂ t - arclengthDerivCurvature γ₁ t) := by ring
  rw [hnum, hden, div_neg]

/-- **Orientation-preserving reparametrization invariance of Kasner's invariant (`main.tex` line
224)**: under any `C²` reparametrization `φ` with `φ'(s) = v > 0` for two regular `C³` curves
`γ₁, γ₂` at `φ s`, `kasnerConformalInvariant (γ₁ ∘ φ) (γ₂ ∘ φ) s =
  kasnerConformalInvariant γ₁ γ₂ (φ s)`. -/
theorem kasnerConformalInvariant_comp_of_pos
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {v s : ℝ}
    (hφ' : HasDerivAt φ v s) (hv : 0 < v) (hφ : ContDiffAt ℝ 2 φ s)
    (hγ₁ : ContDiffAt ℝ 3 γ₁ (φ s)) (hγ₂ : ContDiffAt ℝ 3 γ₂ (φ s))
    (hγ₁' : deriv γ₁ (φ s) ≠ 0) (hγ₂' : deriv γ₂ (φ s) ≠ 0) :
    kasnerConformalInvariant (γ₁ ∘ φ) (γ₂ ∘ φ) s =
      kasnerConformalInvariant γ₁ γ₂ (φ s) := by
  simp only [kasnerConformalInvariant_def,
    planarSignedCurvature_comp_of_pos hφ' hv hφ (hγ₁.of_le (by norm_num)),
    planarSignedCurvature_comp_of_pos hφ' hv hφ (hγ₂.of_le (by norm_num)),
    arclengthDerivCurvature_comp_of_pos hφ' hv hφ hγ₁ hγ₁',
    arclengthDerivCurvature_comp_of_pos hφ' hv hφ hγ₂ hγ₂']

/-- **Orientation-reversing reparametrization invariance of Kasner's invariant (`main.tex` line
224)**: under any `C²` reparametrization `φ` with `φ'(s) = v < 0` for two regular `C³` curves
`γ₁, γ₂` at `φ s`, `kasnerConformalInvariant (γ₁ ∘ φ) (γ₂ ∘ φ) s =
  kasnerConformalInvariant γ₁ γ₂ (φ s)`. -/
theorem kasnerConformalInvariant_comp_of_neg
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {v s : ℝ}
    (hφ' : HasDerivAt φ v s) (hv : v < 0) (hφ : ContDiffAt ℝ 2 φ s)
    (hγ₁ : ContDiffAt ℝ 3 γ₁ (φ s)) (hγ₂ : ContDiffAt ℝ 3 γ₂ (φ s))
    (hγ₁' : deriv γ₁ (φ s) ≠ 0) (hγ₂' : deriv γ₂ (φ s) ≠ 0) :
    kasnerConformalInvariant (γ₁ ∘ φ) (γ₂ ∘ φ) s =
      kasnerConformalInvariant γ₁ γ₂ (φ s) := by
  simp only [kasnerConformalInvariant_def,
    planarSignedCurvature_comp_of_neg hφ' hv hφ (hγ₁.of_le (by norm_num)),
    planarSignedCurvature_comp_of_neg hφ' hv hφ (hγ₂.of_le (by norm_num)),
    arclengthDerivCurvature_comp_of_neg hφ' hv hφ hγ₁ hγ₁',
    arclengthDerivCurvature_comp_of_neg hφ' hv hφ hγ₂ hγ₂']
  ring

/-- **Independent orientation-preserving reparametrization invariance of Kasner's invariant
(`main.tex` line 224)**: under independent `C²` reparametrizations `φ₁, φ₂` with `φ₁ s = t₀`,
`φ₂ s = t₀`, `φ₁'(s) = v₁ > 0`, and `φ₂'(s) = v₂ > 0`,
`kasnerConformalInvariant (γ₁ ∘ φ₁) (γ₂ ∘ φ₂) s = kasnerConformalInvariant γ₁ γ₂ t₀`. -/
theorem kasnerConformalInvariant_comp_of_pos_pair
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ₁ φ₂ : ℝ → ℝ} {v₁ v₂ s t₀ : ℝ}
    (hφ₁_eq : φ₁ s = t₀) (hφ₂_eq : φ₂ s = t₀)
    (hφ₁' : HasDerivAt φ₁ v₁ s) (hv₁ : 0 < v₁) (hφ₁ : ContDiffAt ℝ 2 φ₁ s)
    (hφ₂' : HasDerivAt φ₂ v₂ s) (hv₂ : 0 < v₂) (hφ₂ : ContDiffAt ℝ 2 φ₂ s)
    (hγ₁ : ContDiffAt ℝ 3 γ₁ t₀) (hγ₂ : ContDiffAt ℝ 3 γ₂ t₀)
    (hγ₁' : deriv γ₁ t₀ ≠ 0) (hγ₂' : deriv γ₂ t₀ ≠ 0) :
    kasnerConformalInvariant (γ₁ ∘ φ₁) (γ₂ ∘ φ₂) s =
      kasnerConformalInvariant γ₁ γ₂ t₀ := by
  rcases hφ₁_eq with rfl
  have hγ₂_s : ContDiffAt ℝ 3 γ₂ (φ₂ s) := by rwa [hφ₂_eq]
  have hγ₂'_s : deriv γ₂ (φ₂ s) ≠ 0 := by rwa [hφ₂_eq]
  simp only [kasnerConformalInvariant_def,
    planarSignedCurvature_comp_of_pos hφ₁' hv₁ hφ₁ (hγ₁.of_le (by norm_num)),
    planarSignedCurvature_comp_of_pos hφ₂' hv₂ hφ₂ (hγ₂_s.of_le (by norm_num)),
    arclengthDerivCurvature_comp_of_pos hφ₁' hv₁ hφ₁ hγ₁ hγ₁',
    arclengthDerivCurvature_comp_of_pos hφ₂' hv₂ hφ₂ hγ₂_s hγ₂'_s,
    hφ₂_eq]

end KasnerInvariantDef

/-! ### Section 3: Non-Invariance of Curvature Difference and Similarity Invariance -/

section SimilarityInvariance

private lemma deriv_smul_const_fun (r : ℝ) (hr : r ≠ 0)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (fun s ↦ r • γ s) t = r • deriv γ t := by
  by_cases h : DifferentiableAt ℝ γ t
  · exact (h.hasDerivAt.const_smul r).deriv
  · have h' : ¬DifferentiableAt ℝ (fun s ↦ r • γ s) t := fun hc ↦ h <| by
      have heq : γ = fun s ↦ r⁻¹ • (r • γ s) :=
        funext fun s ↦ by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
      rw [heq]
      exact hc.const_smul r⁻¹
    rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h', smul_zero]

private lemma deriv_const_add_smul_planarRot (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : r ≠ 0)
    (θ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (fun s ↦ c + r • planarRot θ (γ s)) t = r • planarRot θ (deriv γ t) := by
  have heq : (fun s ↦ c + r • planarRot θ (γ s)) = fun s ↦ c + planarRot θ (r • γ s) :=
    funext fun s ↦ by rw [map_smul]
  rw [heq, deriv_const_add_planarRot, deriv_smul_const_fun r hr, map_smul]

/-- Under a direct similarity `p ↦ c + r • planarRot θ p` (`0 < r`), planar signed curvature
scales by `r⁻¹`. -/
theorem planarSignedCurvature_const_add_smul_planarRot
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarSignedCurvature (fun s ↦ c + r • planarRot θ (γ s)) t =
      r⁻¹ * planarSignedCurvature γ t := by
  have heq : (fun s ↦ c + r • planarRot θ (γ s)) = fun s ↦ c + planarRot θ (r • γ s) :=
    funext fun s ↦ by rw [map_smul]
  rw [heq, planarSignedCurvature_const_add_planarRot]
  have hd1 : deriv (fun s ↦ r • γ s) t = r • deriv γ t :=
    deriv_smul_const_fun r hr.ne' γ t
  have hd2 : deriv (deriv (fun s ↦ r • γ s)) t = r • deriv (deriv γ) t := by
    rw [show deriv (fun s ↦ r • γ s) = fun s ↦ r • deriv γ s from
      funext (deriv_smul_const_fun r hr.ne' γ)]
    exact deriv_smul_const_fun r hr.ne' (deriv γ) t
  rw [planarSignedCurvature_def, planarSignedCurvature_def, hd1, hd2,
    planarCross_smul_left, planarCross_smul_right, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
  by_cases hn : ‖deriv γ t‖ = 0
  · simp [hn]
  · field_simp [hr.ne', hn]

/-- **Failure of curvature difference to be conformally invariant (`main.tex` line 224)**:
for `0 < r` with `r ≠ 1` and distinct curvatures `κ₁ ≠ κ₂`, the signed curvature difference of
`genCircleCurve V u κ₁` and `genCircleCurve V u κ₂` changes strictly under the conformal
similarity `p ↦ c + r • planarRot θ p`. -/
theorem curvature_diff_not_conformal_invariant
    (V : EuclideanSpace ℝ (Fin 2)) {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {κ₁ κ₂ : ℝ} (hκ : κ₁ ≠ κ₂) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr_pos : 0 < r) (hr_ne : r ≠ 1) (θ t : ℝ) :
    planarSignedCurvature (fun s ↦ c + r • planarRot θ (genCircleCurve V u κ₁ s)) t -
      planarSignedCurvature (fun s ↦ c + r • planarRot θ (genCircleCurve V u κ₂ s)) t ≠
    planarSignedCurvature (genCircleCurve V u κ₁) t -
      planarSignedCurvature (genCircleCurve V u κ₂) t := by
  rw [planarSignedCurvature_const_add_smul_planarRot c hr_pos θ,
    planarSignedCurvature_const_add_smul_planarRot c hr_pos θ,
    planarSignedCurvature_genCircleCurve hu κ₁ t,
    planarSignedCurvature_genCircleCurve hu κ₂ t]
  intro heq
  have hsub : κ₁ - κ₂ ≠ 0 := sub_ne_zero.mpr hκ
  have hmul : (r⁻¹ - 1) * (κ₁ - κ₂) = 0 := by linear_combination heq
  have hinv : r⁻¹ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsub)
  exact hr_ne (inv_eq_one.mp hinv)

/-- Under a direct similarity `p ↦ c + r • planarRot θ p` (`0 < r`), the arclength derivative
`arclengthDerivCurvature` scales by `r⁻¹ ^ 2`. -/
theorem arclengthDerivCurvature_const_add_smul_planarRot
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    arclengthDerivCurvature (fun s ↦ c + r • planarRot θ (γ s)) t =
      r⁻¹ ^ 2 * arclengthDerivCurvature γ t := by
  have hcurv : planarSignedCurvature (fun s ↦ c + r • planarRot θ (γ s)) =
      fun s ↦ r⁻¹ * planarSignedCurvature γ s :=
    funext (planarSignedCurvature_const_add_smul_planarRot c hr θ γ)
  rw [arclengthDerivCurvature_def, arclengthDerivCurvature_def, hcurv, deriv_const_mul_field,
    deriv_const_add_smul_planarRot c hr.ne' θ γ t, norm_smul, Real.norm_of_nonneg hr.le,
    LinearIsometryEquiv.norm_map]
  by_cases hn : ‖deriv γ t‖ = 0
  · simp [hn]
  · field_simp [hr.ne', hn]

/-- **Similarity invariance of Kasner's conformal invariant**: `kasnerConformalInvariant` is
strictly invariant under all direct similarities `p ↦ c + r • planarRot θ p` (`0 < r`). -/
theorem kasnerConformalInvariant_const_add_smul_planarRot
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    kasnerConformalInvariant (fun s ↦ c + r • planarRot θ (γ₁ s))
      (fun s ↦ c + r • planarRot θ (γ₂ s)) t =
      kasnerConformalInvariant γ₁ γ₂ t := by
  simp only [kasnerConformalInvariant_def,
    planarSignedCurvature_const_add_smul_planarRot c hr θ,
    arclengthDerivCurvature_const_add_smul_planarRot c hr θ]
  have hnum : (r⁻¹ * planarSignedCurvature γ₁ t - r⁻¹ * planarSignedCurvature γ₂ t) ^ 2 =
      r⁻¹ ^ 2 * (planarSignedCurvature γ₁ t - planarSignedCurvature γ₂ t) ^ 2 := by ring
  have hden : r⁻¹ ^ 2 * arclengthDerivCurvature γ₁ t - r⁻¹ ^ 2 * arclengthDerivCurvature γ₂ t =
      r⁻¹ ^ 2 * (arclengthDerivCurvature γ₁ t - arclengthDerivCurvature γ₂ t) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hr.ne'))]

end SimilarityInvariance

/-! ### Section 4: Complex Plane Identification -/

section PlaneToComplex

/-- Canonical `ℝ`-linear isometry equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℂ`,
identifying `(x, y)` with `x + y * I`. -/
noncomputable def planeToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun v := ⟨v 0, v 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' u v := by apply Complex.ext <;> simp
  map_smul' r v := by apply Complex.ext <;> simp
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv z := by apply Complex.ext <;> rfl
  norm_map' v := by
    change ‖(⟨v 0, v 1⟩ : ℂ)‖ = ‖v‖
    have h1 : ‖(⟨v 0, v 1⟩ : ℂ)‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    have h2 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [sq]
    nlinarith [norm_nonneg (⟨v 0, v 1⟩ : ℂ), norm_nonneg v]

/-- Real part of `planeToComplex v`. -/
@[simp]
theorem planeToComplex_re (v : EuclideanSpace ℝ (Fin 2)) :
    (planeToComplex v).re = v 0 := by
  rfl

/-- Imaginary part of `planeToComplex v`. -/
@[simp]
theorem planeToComplex_im (v : EuclideanSpace ℝ (Fin 2)) :
    (planeToComplex v).im = v 1 := by
  rfl

/-- Coordinate evaluation of `planeToComplex`. -/
theorem planeToComplex_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex v = ⟨v 0, v 1⟩ := by
  rfl

/-- Coordinate evaluation of `planeToComplex.symm`. -/
@[simp]
theorem planeToComplex_symm_apply (z : ℂ) :
    planeToComplex.symm z = WithLp.toLp 2 ![z.re, z.im] := by
  rfl

/-- Quarter-turn rotation `rot90` corresponds to multiplication by `Complex.I` under
`planeToComplex`. -/
@[simp]
theorem planeToComplex_rot90 (v : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex (rot90 v) = Complex.I * planeToComplex v := by
  apply Complex.ext <;> simp

/-- Planar cross product expressed as the imaginary part of `star (planeToComplex v) *
planeToComplex w`. -/
theorem planarCross_eq_im_conj_mul (v w : EuclideanSpace ℝ (Fin 2)) :
    planarCross v w = (star (planeToComplex v) * planeToComplex w).im := by
  rw [planarCross_def, planeToComplex_apply, planeToComplex_apply]
  simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- First parameter derivative commutes with any `ℝ`-linear isometry equivalence. -/
theorem deriv_lie_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (γ : ℝ → E) (t : ℝ) :
    deriv (fun s ↦ e (γ s)) t = e (deriv γ t) := by
  by_cases h : DifferentiableAt ℝ γ t
  · exact (e.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      h.hasDerivAt).deriv
  · have h' : ¬DifferentiableAt ℝ (fun s ↦ e (γ s)) t := fun hc ↦ h <| by
      rw [show γ = fun s ↦ e.symm (e (γ s)) from funext fun s ↦ (e.symm_apply_apply _).symm]
      exact e.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp t hc
    rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt h', map_zero]

/-- Second parameter derivative commutes with any `ℝ`-linear isometry equivalence. -/
theorem deriv_deriv_lie_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (γ : ℝ → E) (t : ℝ) :
    deriv (deriv (fun s ↦ e (γ s))) t = e (deriv (deriv γ) t) := by
  rw [show deriv (fun s ↦ e (γ s)) = fun s ↦ e (deriv γ s) from funext (deriv_lie_comp e γ)]
  exact deriv_lie_comp e (deriv γ) t

/-- Signed curvature of `planeToComplex.symm ∘ w` in complex coordinates. -/
theorem planarSignedCurvature_symm_eq_complex (w : ℝ → ℂ) (t : ℝ) :
    planarSignedCurvature (fun s ↦ planeToComplex.symm (w s)) t =
      (star (deriv w t) * deriv (deriv w) t).im / ‖deriv w t‖ ^ 3 := by
  rw [planarSignedCurvature_def, deriv_lie_comp planeToComplex.symm,
    deriv_deriv_lie_comp planeToComplex.symm, planarCross_eq_im_conj_mul,
    LinearIsometryEquiv.norm_map, planeToComplex.apply_symm_apply,
    planeToComplex.apply_symm_apply]

/-- Derivative of `t ↦ ‖h t‖⁻¹` for a nonzero differentiable complex-valued function `h`. -/
theorem hasDerivAt_inv_norm_complex {h : ℝ → ℂ} {h' : ℂ} {t₀ : ℝ}
    (hh : HasDerivAt h h' t₀) (h0 : h t₀ ≠ 0) :
    HasDerivAt (fun t ↦ ‖h t‖⁻¹) (-(‖h t₀‖⁻¹ * (h' / h t₀).re)) t₀ := by
  have hre : HasDerivAt (fun t ↦ (h t).re) h'.re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hh
  have him : HasDerivAt (fun t ↦ (h t).im) h'.im t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hh
  have hsq_sum : HasDerivAt (fun t ↦ (h t).re ^ 2 + (h t).im ^ 2)
      (2 * (h t₀).re * h'.re + 2 * (h t₀).im * h'.im) t₀ := by
    convert (hre.pow 2).add (him.pow 2) using 1
    ring
  have hnorm_sq : ∀ t : ℝ, (h t).re ^ 2 + (h t).im ^ 2 = ‖h t‖ ^ 2 := fun t ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hn_pos : 0 < ‖h t₀‖ := norm_pos_iff.mpr h0
  have hsqrt := (Real.hasDerivAt_sqrt (by rw [hnorm_sq]; positivity)).comp t₀ hsq_sum
  have hnorm_deriv : HasDerivAt (fun t ↦ ‖h t‖)
      ((2 * (h t₀).re * h'.re + 2 * (h t₀).im * h'.im) * (1 / (2 * ‖h t₀‖))) t₀ := by
    convert hsqrt using 1
    · ext t; rw [Function.comp_apply, hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
    · rw [hnorm_sq, Real.sqrt_sq hn_pos.le]; ring
  refine (hnorm_deriv.inv hn_pos.ne').congr_deriv ?_
  have hdiv_re : (h' / h t₀).re = ((h t₀).re * h'.re + (h t₀).im * h'.im) / ‖h t₀‖ ^ 2 := by
    have hmul : h t₀ * star (h t₀) = ((‖h t₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hconj : h' / h t₀ = h' * star (h t₀) / ((‖h t₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hmul]; field_simp [h0]
    rw [hconj, Complex.div_ofReal_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]; ring
  rw [hdiv_re]; field_simp [hn_pos.ne']

end PlaneToComplex

end Papers.arxiv_2206_09499
