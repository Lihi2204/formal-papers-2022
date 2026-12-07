module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Tadej Kanduc, Maria Lucia
   Sampoli, Alessandra Sestini, "IgA-BEM for 3D Helmholtz problems on multi-patch domains using
   B-spline tailored numerical integration", arXiv:2204.03940 (v2),
   https://arxiv.org/abs/2204.03940. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03940.QuasiInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Regular B-Spline Quadrature Rules, Convergence Orders, and min-vs-max Analysis

This module formalizes Section 4.3 of `arXiv:2204.03940v2` under
standard Lean axioms:

1. **B-spline quadrature rules for regular integrals**: exact support integral
   `integral_tensor_bspline_paramRect` via volume-preserving Fubini reduction on `ℝ²`, matrix
   evaluation `regular_quadrature_matrix_eq` in the local product spline space, even-degree parity
   bonus `evenParityBonus`, regular quadrature error bound `regQuadErrorBound`, general transfer
   inequality `abs_regular_quadrature_sub_le`, unconditional clamped bi-linear quadrature error
   theorem `clampedLinear_regular_quadrature_errorbound`, and unconditional even-degree ($p_1 =
   p_2 = 0, r_1 = r_2 = 1$) midpoint B-spline superconvergence theorem
   `midpointDegZero_regular_quadrature_errorbound`. (Asymptotic convergence orders and
   `min`-vs-`max` counterexamples are proved in `QuadratureConvergence.lean`.)

## Main declarations

* `Papers.arxiv_2204_03940.setIntegral_paramRect_mul`,
  `Papers.arxiv_2204_03940.integral_tensor_bspline_paramRect`,
  `Papers.arxiv_2204_03940.regular_quadrature_matrix_eq`,
  `Papers.arxiv_2204_03940.evenParityBonus`, `Papers.arxiv_2204_03940.regQuadErrorBound`,
  `Papers.arxiv_2204_03940.abs_regular_quadrature_sub_le`,
  `Papers.arxiv_2204_03940.clampedLinear_regular_quadrature_errorbound`,
  `Papers.arxiv_2204_03940.midpointSubpoint`,
  `Papers.arxiv_2204_03940.midpointDegZeroQISpline`,
  `Papers.arxiv_2204_03940.midpointDegZero_regular_quadrature_errorbound`

## Source correspondence

`Main_rev_all.tex` (`arXiv:2204.03940v2`):
* Section 4.3 (, lines 541–574): , ,
  local product spline evaluation and support integral (lines 558–567), and .

## Formalization notes

None in this module (see `QuadratureConvergence.lean` and
`Papers/arxiv_2204_03940/README.md#formalization-notes` for the Section 4.3 `min`-vs-`max`
convergence-order notes).
-/

public section

namespace Papers.arxiv_2204_03940

open Filter InnerProductSpace MeasureTheory Metric Set WithLp
open scoped ContDiff Kronecker Matrix RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

noncomputable section

/-! ### 1. Regular B-Spline Quadrature Rules, Product Support Integral, and Superconvergence -/

private def euclidTwoEquivProd : ℝ² ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma measurePreserving_euclidTwoEquivProd_symm :
    MeasurePreserving euclidTwoEquivProd.symm volume volume :=
  ((volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))).symm

private lemma setIntegral_paramRect_eq_prod (a₁ a₂ H₁ H₂ : ℝ) (F : ℝ² → ℝ) :
    ∫ t in paramRect a₁ a₂ H₁ H₂, F t =
      ∫ z in Icc a₁ (a₁ + H₁) ×ˢ Icc a₂ (a₂ + H₂), F (euclidTwoEquivProd.symm z) := by
  have hpre : euclidTwoEquivProd.symm ⁻¹' paramRect a₁ a₂ H₁ H₂ =
      Icc a₁ (a₁ + H₁) ×ˢ Icc a₂ (a₂ + H₂) := by
    ext ⟨x, y⟩
    simp [euclidTwoEquivProd, mem_paramRect_iff]; tauto
  rw [← measurePreserving_euclidTwoEquivProd_symm.setIntegral_preimage_emb
    euclidTwoEquivProd.symm.measurableEmbedding F (paramRect a₁ a₂ H₁ H₂), hpre]

/-- Separable Fubini factorization over `paramRect a₁ a₂ H₁ H₂` on `ℝ²`: the 2D Lebesgue integral
of `t ↦ f₁ (t 0) * f₂ (t 1)` factors as the product of the 1D integrals over `[a₁, a₁ + H₁]` and
`[a₂, a₂ + H₂]`. -/
theorem setIntegral_paramRect_mul (a₁ a₂ H₁ H₂ : ℝ) (f₁ f₂ : ℝ → ℝ) :
    (∫ t in paramRect a₁ a₂ H₁ H₂, f₁ (t 0) * f₂ (t 1)) =
      (∫ x in Icc a₁ (a₁ + H₁), f₁ x) * ∫ y in Icc a₂ (a₂ + H₂), f₂ y := by
  rw [setIntegral_paramRect_eq_prod]
  have hfn : (fun z : ℝ × ℝ ↦ f₁ (euclidTwoEquivProd.symm z 0) *
      f₂ (euclidTwoEquivProd.symm z 1)) = fun z : ℝ × ℝ ↦ f₁ z.1 * f₂ z.2 := by
    ext ⟨x, y⟩; simp [euclidTwoEquivProd]
  rw [hfn, Measure.volume_eq_prod]
  exact setIntegral_prod_mul f₁ f₂ (Icc a₁ (a₁ + H₁)) (Icc a₂ (a₂ + H₂))

private lemma setIntegral_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    (∫ x in Icc a b, g x) = ∫ x in a..b, g x := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

/-- **Exact support integral of a bivariate tensor-product B-spline**: on monotone knot vectors
`k₁, k₂`, the integral of $\hat{B}_{m_1, r_1}(t_1) \hat{B}_{m_2, r_2}(t_2)$ over its support
rectangle $R_{\boldsymbol{\pi}}$ equals $|R_{\boldsymbol{\pi}}| / ((r_1 + 1)(r_2 + 1))$. -/
theorem integral_tensor_bspline_paramRect {k₁ k₂ : ℕ → ℝ} (hk₁ : Monotone k₁) (hk₂ : Monotone k₂)
    (r₁ r₂ m₁ m₂ : ℕ) :
    (∫ t in paramRect (k₁ m₁) (k₂ m₂)
        (k₁ (m₁ + r₁ + 1) - k₁ m₁) (k₂ (m₂ + r₂ + 1) - k₂ m₂),
        BSpline.basis k₁ r₁ m₁ (t 0) * BSpline.basis k₂ r₂ m₂ (t 1)) =
      ((k₁ (m₁ + r₁ + 1) - k₁ m₁) * (k₂ (m₂ + r₂ + 1) - k₂ m₂)) /
        (((r₁ + 1 : ℕ) : ℝ) * ((r₂ + 1 : ℕ) : ℝ)) := by
  rw [setIntegral_paramRect_mul, add_sub_cancel, add_sub_cancel,
    setIntegral_Icc_eq_intervalIntegral (hk₁ (by omega)),
    setIntegral_Icc_eq_intervalIntegral (hk₂ (by omega)),
    BSpline.integral_basis_eq hk₁ r₁ m₁, BSpline.integral_basis_eq hk₂ r₂ m₂, div_mul_div_comm]

private lemma integrableOn_finset_sum_and_eq {α : Type*} (s : Finset α) (g : α → ℝ² → ℝ)
    (R : Set ℝ²) (hg : ∀ k ∈ s, IntegrableOn (g k) R volume) :
    IntegrableOn (fun t ↦ ∑ k ∈ s, g k t) R volume ∧
      (∫ t in R, ∑ k ∈ s, g k t) = ∑ k ∈ s, ∫ t in R, g k t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : IntegrableOn (g a) R volume := hg a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih (fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))
    simp_rw [Finset.sum_insert ha]
    refine ⟨?_, ?_⟩
    · exact ha_int.add hs_int
    · rw [integral_add ha_int hs_int, hs_eq]

/-- **Matrix evaluation of the regular B-spline quadrature rule**: when the spline product
$\sigma_f(\mathbf{t}) \hat{B}_{\mathbf{j}, \mathbf{d}}(\mathbf{t})$ expands on $R_{\mathbf{j}}$ in
a local product spline basis `B_prod` via the Kronecker product transformation matrix
$G_{\mathbf{j}} = G_2 \otimes G_1$, its integral over $R_{\mathbf{j}}$ equals
$\mathbf{v}^\top G_{\mathbf{j}}^\top (\hat{C}^{(p)})^\top \mathbf{f}$. -/
theorem regular_quadrature_matrix_eq {N₁ N₂ J₁ J₂ K₁ K₂ : Type*}
    [Fintype N₁] [Fintype N₂] [Fintype J₁] [Fintype J₂] [Fintype K₁] [Fintype K₂]
    (A₁ B₁ : Matrix N₁ J₁ ℝ) (D₁ : Matrix N₁ N₁ ℝ)
    (A₂ B₂ : Matrix N₂ J₂ ℝ) (D₂ : Matrix N₂ N₂ ℝ)
    (G₁ : Matrix J₁ K₁ ℝ) (G₂ : Matrix J₂ K₂ ℝ)
    (B₁_hat : J₁ → ℝ → ℝ) (B₂_hat : J₂ → ℝ → ℝ)
    (B_trial : ℝ² → ℝ) (B_prod : K₂ × K₁ → ℝ² → ℝ) {R_j : Set ℝ²} (hR_j : MeasurableSet R_j)
    (f_vec : N₂ × N₁ → ℝ) {v : K₂ × K₁ → ℝ}
    (hv : ∀ k : K₂ × K₁, v k = ∫ t in R_j, B_prod k t)
    (hint : ∀ k : K₂ × K₁, IntegrableOn (B_prod k) R_j volume)
    (hprod : ∀ t ∈ R_j,
      qiSpline A₁ B₁ D₁ A₂ B₂ D₂ B₁_hat B₂_hat f_vec t * B_trial t =
        ∑ k : K₂ × K₁,
          (((G₂ ⊗ₖ G₁)ᵀ.mulVec (qiCoeffVec A₁ B₁ D₁ A₂ B₂ D₂ f_vec)) k) * B_prod k t) :
    (∫ t in R_j, qiSpline A₁ B₁ D₁ A₂ B₂ D₂ B₁_hat B₂_hat f_vec t * B_trial t) =
      dotProduct v ((G₂ ⊗ₖ G₁)ᵀ.mulVec ((qiMatrix A₁ B₁ D₁ A₂ B₂ D₂)ᵀ.mulVec f_vec)) := by
  let c := (G₂ ⊗ₖ G₁)ᵀ.mulVec ((qiMatrix A₁ B₁ D₁ A₂ B₂ D₂)ᵀ.mulVec f_vec)
  have hqi : qiCoeffVec A₁ B₁ D₁ A₂ B₂ D₂ f_vec = (qiMatrix A₁ B₁ D₁ A₂ B₂ D₂)ᵀ.mulVec f_vec :=
    funext (qiCoeffVec_apply _ _ _ _ _ _ f_vec)
  have hprod' : ∀ t ∈ R_j,
      qiSpline A₁ B₁ D₁ A₂ B₂ D₂ B₁_hat B₂_hat f_vec t * B_trial t =
        ∑ k : K₂ × K₁, c k * B_prod k t := fun t ht ↦ by
    simpa only [c, hqi] using hprod t ht
  rw [setIntegral_congr_fun hR_j hprod',
    (integrableOn_finset_sum_and_eq Finset.univ _ R_j (fun k _ ↦ (hint k).const_mul (c k))).2]
  simp only [integral_const_mul, ← hv, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm (c k) (v k)

/-- Even-degree superconvergence parity bonus $r_i \in \{0, 1\}$: equals $1$ when the directional
quasi-interpolant degree $p$ is even and $0$ when $p$ is odd. -/
def evenParityBonus (p : ℕ) : ℕ := if Even p then 1 else 0

theorem evenParityBonus_def (p : ℕ) : evenParityBonus p = if Even p then 1 else 0 := by rfl

@[simp] theorem evenParityBonus_zero : evenParityBonus 0 = 1 := by simp [evenParityBonus_def]
@[simp] theorem evenParityBonus_one : evenParityBonus 1 = 0 := by simp [evenParityBonus_def]
@[simp] theorem evenParityBonus_two : evenParityBonus 2 = 1 := by simp [evenParityBonus_def]

/-- B-spline regular quadrature error bound formula on $R_{\mathbf{j}}$:
$\frac{H_{1, \mathbf{j}} H_{2, \mathbf{j}}}{(d_1 + 1)(d_2 + 1)} \cdot
\mathrm{qiErrorBoundFormula}(p_1 + r_1, p_2 + r_2, \nu_1, \nu_2, H_1, H_2, f, R_{\mathbf{j}})$. -/
def regQuadErrorBound (d₁ d₂ p₁ p₂ ν₁ ν₂ : ℕ) (H₁ H₂ : ℝ) (f : ℝ² → ℝ) (R_j : Set ℝ²) : ℝ :=
  ((H₁ * H₂) / (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) *
    qiErrorBoundFormula (p₁ + evenParityBonus p₁) (p₂ + evenParityBonus p₂) ν₁ ν₂ H₁ H₂ f R_j

theorem regQuadErrorBound_def (d₁ d₂ p₁ p₂ ν₁ ν₂ : ℕ) (H₁ H₂ : ℝ) (f : ℝ² → ℝ) :
    regQuadErrorBound d₁ d₂ p₁ p₂ ν₁ ν₂ H₁ H₂ f = fun R_j ↦
      ((H₁ * H₂) / (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) *
        qiErrorBoundFormula (p₁ + evenParityBonus p₁) (p₂ + evenParityBonus p₂) ν₁ ν₂ H₁ H₂ f
          R_j := by rfl

@[simp]
theorem regQuadErrorBound_apply (d₁ d₂ p₁ p₂ ν₁ ν₂ : ℕ) (H₁ H₂ : ℝ) (f : ℝ² → ℝ)
    (R_j : Set ℝ²) :
    regQuadErrorBound d₁ d₂ p₁ p₂ ν₁ ν₂ H₁ H₂ f R_j =
      ((H₁ * H₂) / (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) *
        qiErrorBoundFormula (p₁ + evenParityBonus p₁) (p₂ + evenParityBonus p₂) ν₁ ν₂ H₁ H₂ f
          R_j := by rfl

private lemma integrableOn_paramRect_of_bounded {F : ℝ² → ℝ} {a₁ a₂ H₁ H₂ M : ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∀ t ∈ paramRect a₁ a₂ H₁ H₂, |F t| ≤ M) :
    IntegrableOn F (paramRect a₁ a₂ H₁ H₂) volume :=
  volume.integrableOn_of_bounded (isCompact_paramRect a₁ a₂ H₁ H₂).measure_lt_top.ne
    hF_meas.aestronglyMeasurable (M := M) <|
    (ae_restrict_mem (measurableSet_paramRect a₁ a₂ H₁ H₂)).mono fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact hF_bdd t ht

private lemma measurable_coord (i : Fin 2) : Measurable (fun t : ℝ² ↦ t i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable

private lemma measurable_tensor_basis (k₁ k₂ : ℕ → ℝ) (d₁ d₂ j₁ j₂ : ℕ) :
    Measurable (fun t : ℝ² ↦ BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)) :=
  ((BSpline.measurable_basis k₁ d₁ j₁).comp (measurable_coord 0)).mul
    ((BSpline.measurable_basis k₂ d₂ j₂).comp (measurable_coord 1))

private lemma abs_tensor_basis_le_one {k₁ k₂ : ℕ → ℝ} (hk₁ : Monotone k₁) (hk₂ : Monotone k₂)
    (d₁ d₂ j₁ j₂ : ℕ) (t : ℝ²) :
    |BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)| ≤ 1 := by
  have h1 := BSpline.basis_nonneg hk₁ d₁ j₁ (t 0)
  have h2 := BSpline.basis_nonneg hk₂ d₂ j₂ (t 1)
  have u1 := BSpline.basis_le_one hk₁ d₁ j₁ (t 0)
  have u2 := BSpline.basis_le_one hk₂ d₂ j₂ (t 1)
  rw [abs_of_nonneg (mul_nonneg h1 h2)]; nlinarith

private lemma integrableOn_tensor_basis_paramRect {k₁ k₂ : ℕ → ℝ} (hk₁ : Monotone k₁)
    (hk₂ : Monotone k₂) (d₁ d₂ j₁ j₂ : ℕ) (a₁ a₂ H₁ H₂ : ℝ) :
    IntegrableOn (fun t : ℝ² ↦ BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1))
      (paramRect a₁ a₂ H₁ H₂) volume :=
  integrableOn_paramRect_of_bounded (measurable_tensor_basis k₁ k₂ d₁ d₂ j₁ j₂) (M := 1)
    fun t _ ↦ abs_tensor_basis_le_one hk₁ hk₂ d₁ d₂ j₁ j₂ t

/-- **Pointwise-to-quadrature error transfer on $R_{\mathbf{j}}$**: if $|f - \sigma_f| \le E$ on
the support rectangle $R_{\mathbf{j}}$ of $\hat{B}_{\mathbf{j}, \mathbf{d}}$, then the regular
B-spline quadrature error is bounded by
$\frac{H_{1, \mathbf{j}} H_{2, \mathbf{j}}}{(d_1 + 1)(d_2 + 1)} E$. -/
theorem abs_regular_quadrature_sub_le {k₁ k₂ : ℕ → ℝ} (hk₁ : Monotone k₁) (hk₂ : Monotone k₂)
    (d₁ d₂ j₁ j₂ : ℕ) {f σ_f : ℝ² → ℝ} {E : ℝ}
    (hf_int : IntegrableOn
      (fun t : ℝ² ↦ f t * (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)))
      (paramRect (k₁ j₁) (k₂ j₂) (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)) volume)
    (hσ_int : IntegrableOn
      (fun t : ℝ² ↦ σ_f t * (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)))
      (paramRect (k₁ j₁) (k₂ j₂) (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)) volume)
    (herr : ∀ t ∈ paramRect (k₁ j₁) (k₂ j₂)
      (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂), |f t - σ_f t| ≤ E) :
    |(∫ t in paramRect (k₁ j₁) (k₂ j₂) (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂),
        f t * (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1))) -
      ∫ t in paramRect (k₁ j₁) (k₂ j₂) (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂),
        σ_f t * (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1))| ≤
      ((k₁ (j₁ + d₁ + 1) - k₁ j₁) * (k₂ (j₂ + d₂ + 1) - k₂ j₂)) /
        (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ)) * E := by
  let H₁ := k₁ (j₁ + d₁ + 1) - k₁ j₁
  let H₂ := k₂ (j₂ + d₂ + 1) - k₂ j₂
  let R_j := paramRect (k₁ j₁) (k₂ j₂) H₁ H₂
  let B := fun t : ℝ² ↦ BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)
  have hB_nonneg : ∀ t : ℝ², 0 ≤ B t := fun t ↦
    mul_nonneg (BSpline.basis_nonneg hk₁ d₁ j₁ (t 0)) (BSpline.basis_nonneg hk₂ d₂ j₂ (t 1))
  have hsub_eq : (∫ t in R_j, f t * B t) - (∫ t in R_j, σ_f t * B t) =
      ∫ t in R_j, (f t - σ_f t) * B t := by
    rw [← integral_sub hf_int hσ_int]
    exact setIntegral_congr_fun (measurableSet_paramRect _ _ _ _) fun t _ ↦ (sub_mul _ _ _).symm
  have hdiff_int : IntegrableOn (fun t ↦ |(f t - σ_f t) * B t|) R_j volume := by
    have h2 : (fun t ↦ |(f t - σ_f t) * B t|) = fun t ↦ ‖f t * B t - σ_f t * B t‖ := by
      ext t; rw [Real.norm_eq_abs, sub_mul]
    rw [h2]; exact (hf_int.sub hσ_int).norm
  have hB_int := integrableOn_tensor_basis_paramRect hk₁ hk₂ d₁ d₂ j₁ j₂ (k₁ j₁) (k₂ j₂) H₁ H₂
  rw [hsub_eq]
  calc |∫ t in R_j, (f t - σ_f t) * B t|
      ≤ ∫ t in R_j, |(f t - σ_f t) * B t| := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun t : ℝ² ↦ (f t - σ_f t) * B t) (μ := volume.restrict R_j)
    _ ≤ ∫ t in R_j, E * B t := by
        refine integral_mono_ae hdiff_int (hB_int.const_mul E) ?_
        exact (ae_restrict_mem (measurableSet_paramRect _ _ _ _)).mono fun t ht ↦ by
          dsimp only
          rw [abs_mul, abs_of_nonneg (hB_nonneg t)]
          exact mul_le_mul_of_nonneg_right (herr t ht) (hB_nonneg t)
    _ = ((H₁ * H₂) / (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) * E := by
        rw [integral_const_mul, integral_tensor_bspline_paramRect hk₁ hk₂ d₁ d₂ j₁ j₂, mul_comm]

/-- **Unconditional regular B-spline quadrature error bound for `clampedLinearQISpline`
($p_1 = p_2 = 1$)**: on any nondegenerate support rectangle $R_{\mathbf{j}}$ (`0 < H₁`, `0 < H₂`)
with `2 ≤ ν₁, ν₂` and $C^4$ integrand `f`, the B-spline quadrature error is bounded by
`regQuadErrorBound d₁ d₂ 1 1 ν₁ ν₂ H₁ H₂ f R_j`. -/
theorem clampedLinear_regular_quadrature_errorbound {k₁ k₂ : ℕ → ℝ} (hk₁ : Monotone k₁)
    (hk₂ : Monotone k₂) (d₁ d₂ j₁ j₂ : ℕ) {ν₁ ν₂ : ℕ} (hν₁ : 2 ≤ ν₁) (hν₂ : 2 ≤ ν₂)
    (hH₁ : 0 < k₁ (j₁ + d₁ + 1) - k₁ j₁) (hH₂ : 0 < k₂ (j₂ + d₂ + 1) - k₂ j₂)
    {f : ℝ² → ℝ} (hf : ContDiff ℝ (4 : ℕ∞) f) :
    let a₁ := k₁ j₁
    let a₂ := k₂ j₂
    let H₁ := k₁ (j₁ + d₁ + 1) - k₁ j₁
    let H₂ := k₂ (j₂ + d₂ + 1) - k₂ j₂
    let R_j := paramRect a₁ a₂ H₁ H₂
    |(∫ t in R_j, f t * (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1))) -
      ∫ t in R_j, clampedLinearQISpline a₁ a₂ H₁ H₂ ν₁ ν₂ f t *
        (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1))| ≤
      regQuadErrorBound d₁ d₂ 1 1 ν₁ ν₂ H₁ H₂ f R_j := by
  intro a₁ a₂ H₁ H₂ R_j
  let B := fun t : ℝ² ↦ BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)
  have hB_meas : Measurable B := measurable_tensor_basis k₁ k₂ d₁ d₂ j₁ j₂
  have hB_abs : ∀ t : ℝ², |B t| ≤ 1 := abs_tensor_basis_le_one hk₁ hk₂ d₁ d₂ j₁ j₂
  have hf_int : IntegrableOn (fun t ↦ f t * B t) R_j volume := by
    refine integrableOn_paramRect_of_bounded (hf.continuous.measurable.mul hB_meas)
      (M := supNormOn f R_j) fun t ht ↦ ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hB_abs t)).trans
      (le_supNormOn (isCompact_paramRect _ _ _ _) hf.continuous.continuousOn ht)
  let ku₁ := BSpline.clampedUniformKnot (ν₁ - 1) 1 a₁ (a₁ + H₁)
  let ku₂ := BSpline.clampedUniformKnot (ν₂ - 1) 1 a₂ (a₂ + H₂)
  have hku₁ : Monotone ku₁ := BSpline.monotone_clampedUniformKnot (ν₁ - 1) 1 (by linarith)
  have hku₂ : Monotone ku₂ := BSpline.monotone_clampedUniformKnot (ν₂ - 1) 1 (by linarith)
  let c_fn : Fin ν₂ × Fin ν₁ → ℝ := fun idx ↦
    qiCoeffVec (1 : Matrix (Fin ν₁) (Fin ν₁) ℝ) 0 0 (1 : Matrix (Fin ν₂) (Fin ν₂) ℝ) 0 0
      (fun p : Fin ν₂ × Fin ν₁ ↦
        f (toLp 2 ![uniformBreakpoint a₁ H₁ ν₁ p.2, uniformBreakpoint a₂ H₂ ν₂ p.1])) idx
  have hσ_int : IntegrableOn (fun t ↦ clampedLinearQISpline a₁ a₂ H₁ H₂ ν₁ ν₂ f t * B t)
      R_j volume := by
    have hterm_int : ∀ idx ∈ (Finset.univ : Finset (Fin ν₂ × Fin ν₁)), IntegrableOn
        (fun t : ℝ² ↦ c_fn idx *
          (BSpline.clampedBasis ku₁ 1 (ν₁ - 1) idx.2.val (t 0) *
            BSpline.clampedBasis ku₂ 1 (ν₂ - 1) idx.1.val (t 1)) * B t) R_j volume := by
      intro idx _
      have hm1 := (BSpline.measurable_clampedBasis ku₁ 1 (ν₁ - 1) idx.2.val).comp
        (measurable_coord 0)
      have hm2 := (BSpline.measurable_clampedBasis ku₂ 1 (ν₂ - 1) idx.1.val).comp
        (measurable_coord 1)
      refine integrableOn_paramRect_of_bounded
        ((measurable_const.mul (hm1.mul hm2)).mul hB_meas) (M := |c_fn idx|) fun t _ ↦ ?_
      have hc1_nn := BSpline.clampedBasis_nonneg hku₁ 1 (ν₁ - 1) idx.2.val (t 0)
      have hc2_nn := BSpline.clampedBasis_nonneg hku₂ 1 (ν₂ - 1) idx.1.val (t 1)
      have hc1_le := BSpline.clampedBasis_le_one hku₁ 1 (ν₁ - 1) idx.2.val (t 0)
      have hc2_le := BSpline.clampedBasis_le_one hku₂ 1 (ν₂ - 1) idx.1.val (t 1)
      have hc_prod : |BSpline.clampedBasis ku₁ 1 (ν₁ - 1) idx.2.val (t 0) *
          BSpline.clampedBasis ku₂ 1 (ν₂ - 1) idx.1.val (t 1)| * |B t| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg hc1_nn hc2_nn)]
        have h12 : BSpline.clampedBasis ku₁ 1 (ν₁ - 1) idx.2.val (t 0) *
            BSpline.clampedBasis ku₂ 1 (ν₂ - 1) idx.1.val (t 1) ≤ 1 := by nlinarith
        nlinarith [hB_abs t, abs_nonneg (B t)]
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_of_le_one_right (abs_nonneg _) hc_prod
    have hsum := (integrableOn_finset_sum_and_eq Finset.univ _ R_j hterm_int).1
    simpa [clampedLinearQISpline_apply, qiSpline_apply, Finset.sum_mul, c_fn, ku₁, ku₂] using hsum
  have hbound := abs_regular_quadrature_sub_le hk₁ hk₂ d₁ d₂ j₁ j₂ hf_int hσ_int
    (fun t ht ↦ clampedLinearQI_errorboundQI hH₁ hH₂ hν₁ hν₂ hf ht)
  simpa [regQuadErrorBound_apply, evenParityBonus_one] using hbound

/-- Uniform subinterval midpoint $c_q = a + (q + 1/2) \cdot H / (\nu - 1)$ on $[a, a + H]$. -/
def midpointSubpoint (a H : ℝ) (ν : ℕ) (q : Fin (ν - 1)) : ℝ :=
  a + ((q.val : ℝ) + 1 / 2) * (H / ((ν : ℝ) - 1))

theorem midpointSubpoint_def (a H : ℝ) (ν : ℕ) :
    midpointSubpoint a H ν = fun q ↦ a + ((q.val : ℝ) + 1 / 2) * (H / ((ν : ℝ) - 1)) := by rfl

@[simp]
theorem midpointSubpoint_apply (a H : ℝ) (ν : ℕ) (q : Fin (ν - 1)) :
    midpointSubpoint a H ν q = a + ((q.val : ℝ) + 1 / 2) * (H / ((ν : ℝ) - 1)) := by rfl

/-- Piecewise-constant ($p_1 = p_2 = 0$) midpoint B-spline quasi-interpolant on
`paramRect a₁ a₂ H₁ H₂` over $(\nu_1 - 1) \times (\nu_2 - 1)$ uniform subrectangles. -/
def midpointDegZeroQISpline (a₁ a₂ H₁ H₂ : ℝ) (ν₁ ν₂ : ℕ) (f : ℝ² → ℝ) (t : ℝ²) : ℝ :=
  qiSpline (1 : Matrix (Fin (ν₁ - 1)) (Fin (ν₁ - 1)) ℝ) 0 0
    (1 : Matrix (Fin (ν₂ - 1)) (Fin (ν₂ - 1)) ℝ) 0 0
    (fun q₁ s₁ ↦ BSpline.basis (fun m ↦ a₁ + (m : ℝ) * (H₁ / ((ν₁ : ℝ) - 1))) 0 q₁.val s₁)
    (fun q₂ s₂ ↦ BSpline.basis (fun m ↦ a₂ + (m : ℝ) * (H₂ / ((ν₂ : ℝ) - 1))) 0 q₂.val s₂)
    (fun idx : Fin (ν₂ - 1) × Fin (ν₁ - 1) ↦
      f (toLp 2 ![midpointSubpoint a₁ H₁ ν₁ idx.2, midpointSubpoint a₂ H₂ ν₂ idx.1])) t

theorem midpointDegZeroQISpline_def (a₁ a₂ H₁ H₂ : ℝ) (ν₁ ν₂ : ℕ) (f : ℝ² → ℝ) :
    midpointDegZeroQISpline a₁ a₂ H₁ H₂ ν₁ ν₂ f = fun t ↦
      qiSpline (1 : Matrix (Fin (ν₁ - 1)) (Fin (ν₁ - 1)) ℝ) 0 0
        (1 : Matrix (Fin (ν₂ - 1)) (Fin (ν₂ - 1)) ℝ) 0 0
        (fun q₁ s₁ ↦ BSpline.basis (fun m ↦ a₁ + (m : ℝ) * (H₁ / ((ν₁ : ℝ) - 1))) 0 q₁.val s₁)
        (fun q₂ s₂ ↦ BSpline.basis (fun m ↦ a₂ + (m : ℝ) * (H₂ / ((ν₂ : ℝ) - 1))) 0 q₂.val s₂)
        (fun idx : Fin (ν₂ - 1) × Fin (ν₁ - 1) ↦
          f (toLp 2 ![midpointSubpoint a₁ H₁ ν₁ idx.2, midpointSubpoint a₂ H₂ ν₂ idx.1])) t := by
  rfl

@[simp]
theorem midpointDegZeroQISpline_apply (a₁ a₂ H₁ H₂ : ℝ) (ν₁ ν₂ : ℕ) (f : ℝ² → ℝ) (t : ℝ²) :
    midpointDegZeroQISpline a₁ a₂ H₁ H₂ ν₁ ν₂ f t =
      qiSpline (1 : Matrix (Fin (ν₁ - 1)) (Fin (ν₁ - 1)) ℝ) 0 0
        (1 : Matrix (Fin (ν₂ - 1)) (Fin (ν₂ - 1)) ℝ) 0 0
        (fun q₁ s₁ ↦ BSpline.basis (fun m ↦ a₁ + (m : ℝ) * (H₁ / ((ν₁ : ℝ) - 1))) 0 q₁.val s₁)
        (fun q₂ s₂ ↦ BSpline.basis (fun m ↦ a₂ + (m : ℝ) * (H₂ / ((ν₂ : ℝ) - 1))) 0 q₂.val s₂)
        (fun idx : Fin (ν₂ - 1) × Fin (ν₁ - 1) ↦
          f (toLp 2 ![midpointSubpoint a₁ H₁ ν₁ idx.2, midpointSubpoint a₂ H₂ ν₂ idx.1])) t := by
  rfl

private lemma abs_sub_linear_taylor_le_univ {g : ℝ → ℝ} {a b M₂ : ℝ}
    (hg : ContDiff ℝ (2 : ℕ∞) g) (hM₂_nonneg : 0 ≤ M₂)
    (hM₂ : ∀ s ∈ Icc a b, |deriv (deriv g) s| ≤ M₂)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |g y - g x - deriv g x * (y - x)| ≤ M₂ * (y - x) ^ 2 := by
  let S : Set ℝ := Icc (min x y) (max x y)
  have hS_conv : Convex ℝ S := convex_Icc _ _
  have hxS : x ∈ S := ⟨min_le_left x y, le_max_left x y⟩
  have hyS : y ∈ S := ⟨min_le_right x y, le_max_right x y⟩
  have hS_sub : S ⊆ Icc a b := fun z hz ↦
    ⟨le_trans (le_min hx.1 hy.1) hz.1, le_trans hz.2 (max_le hx.2 hy.2)⟩
  have hg1 : Differentiable ℝ g := hg.differentiable (by decide)
  have hg2 : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hg).2.2.differentiable (by decide)
  have hd_bound : ∀ z ∈ S, ‖deriv g z - deriv g x‖ ≤ M₂ * ‖y - x‖ := fun z hz ↦ by
    have hstep := hS_conv.norm_image_sub_le_of_norm_deriv_le (fun w _ ↦ hg2 w)
      (fun w hw ↦ by simpa [Real.norm_eq_abs] using hM₂ w (hS_sub hw)) hxS hz
    have hzx : ‖z - x‖ ≤ ‖y - x‖ := by
      change z ∈ Icc (min x y) (max x y) at hz
      simp only [Real.norm_eq_abs]
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy, max_eq_right hxy] at hz
        rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
        linarith [hz.2]
      · rw [min_eq_right hyx, max_eq_left hyx] at hz
        rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr hyx)]
        linarith [hz.1]
    exact hstep.trans (mul_le_mul_of_nonneg_left hzx hM₂_nonneg)
  let φ : ℝ → ℝ := fun z ↦ g z - g x - deriv g x * (z - x)
  have hφ_deriv : ∀ z : ℝ, HasDerivAt φ (deriv g z - deriv g x) z := fun z ↦ by
    have h1 : HasDerivAt (fun w ↦ g w - g x) (deriv g z) z := (hg1 z).hasDerivAt.sub_const (g x)
    have h2 : HasDerivAt (fun w ↦ deriv g x * (w - x)) (deriv g x) z := by
      simpa using ((hasDerivAt_id z).sub_const x).const_mul (deriv g x)
    exact (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hφ_step := hS_conv.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hφ_deriv z).differentiableAt)
    (fun z hz ↦ by rw [(hφ_deriv z).deriv]; exact hd_bound z hz) hxS hyS
  have hφx : φ x = 0 := by simp [φ]
  rw [hφx, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hφ_step
  calc |g y - g x - deriv g x * (y - x)| = |φ y| := rfl
    _ ≤ M₂ * |y - x| * |y - x| := hφ_step
    _ = M₂ * (y - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma toLp_pair_eq_smul_reg (x y : ℝ) :
    (toLp 2 ![x, y] : ℝ²) =
      x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

private lemma contDiff_slice_left_reg {m : ℕ} {f : ℝ² → ℝ} (hf : ContDiff ℝ ((m : ℕ) : ℕ∞) f)
    (y : ℝ) : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun s : ℝ ↦ f (toLp 2 ![s, y])) := by
  have hlin : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun s : ℝ ↦ (toLp 2 ![s, y] : ℝ²)) := by
    simp_rw [toLp_pair_eq_smul_reg]
    exact (contDiff_id.smul contDiff_const).add contDiff_const
  exact hf.comp hlin

private lemma contDiff_slice_right_reg {m : ℕ} {f : ℝ² → ℝ} (hf : ContDiff ℝ ((m : ℕ) : ℕ∞) f)
    (x : ℝ) : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun s : ℝ ↦ f (toLp 2 ![x, s])) := by
  have hlin : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun s : ℝ ↦ (toLp 2 ![x, s] : ℝ²)) := by
    simp_rw [toLp_pair_eq_smul_reg]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  exact hf.comp hlin

private lemma deriv_deriv_slice_left_reg {f : ℝ² → ℝ} (hf : ContDiff ℝ (2 : ℕ∞) f) (y x : ℝ) :
    deriv (deriv (fun s : ℝ ↦ f (toLp 2 ![s, y]))) x = mixedPartial 2 0 f (toLp 2 ![x, y]) := by
  have hd_l : ∀ z : ℝ, HasDerivAt (fun s : ℝ ↦ (toLp 2 ![s, y] : ℝ²))
      (EuclideanSpace.single 0 1) z := fun z ↦ by
    have h := ((hasDerivAt_id z).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
      (y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    simpa [← toLp_pair_eq_smul_reg] using h
  have hd1 : ∀ s : ℝ, deriv (fun w : ℝ ↦ f (toLp 2 ![w, y])) s =
      mixedPartial 1 0 f (toLp 2 ![s, y]) := fun s ↦ by
    have hfd := (hf.differentiable (by decide) (toLp 2 ![s, y])).hasFDerivAt
    rw [mixedPartial_succ_left, funext (mixedPartial_zero_zero f)]
    exact (hfd.comp_hasDerivAt s (hd_l s)).deriv
  rw [funext hd1]
  have hf1 : ContDiff ℝ (1 : ℕ∞) (mixedPartial 1 0 f) :=
    contDiff_mixedPartial (i₁ := 1) (i₂ := 0) (m := 2) hf (by omega)
  have hfd2 := (hf1.differentiable (by decide) (toLp 2 ![x, y])).hasFDerivAt
  rw [mixedPartial_succ_left]
  exact (hfd2.comp_hasDerivAt x (hd_l x)).deriv

private lemma deriv_deriv_slice_right_reg {f : ℝ² → ℝ} (hf : ContDiff ℝ (2 : ℕ∞) f) (x y : ℝ) :
    deriv (deriv (fun s : ℝ ↦ f (toLp 2 ![x, s]))) y = mixedPartial 0 2 f (toLp 2 ![x, y]) := by
  have hd_r : ∀ z : ℝ, HasDerivAt (fun s : ℝ ↦ (toLp 2 ![x, s] : ℝ²))
      (EuclideanSpace.single 1 1) z := fun z ↦ by
    have h := ((hasDerivAt_id z).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
      (x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    simpa [← toLp_pair_eq_smul_reg] using h
  have hd1 : ∀ s : ℝ, deriv (fun w : ℝ ↦ f (toLp 2 ![x, w])) s =
      mixedPartial 0 1 f (toLp 2 ![x, s]) := fun s ↦ by
    have hfd := (hf.differentiable (by decide) (toLp 2 ![x, s])).hasFDerivAt
    rw [mixedPartial_zero_succ, funext (mixedPartial_zero_zero f)]
    exact (hfd.comp_hasDerivAt s (hd_r s)).deriv
  rw [funext hd1]
  have hf1 : ContDiff ℝ (1 : ℕ∞) (mixedPartial 0 1 f) :=
    contDiff_mixedPartial (i₁ := 0) (i₂ := 1) (m := 2) hf (by omega)
  have hfd2 := (hf1.differentiable (by decide) (toLp 2 ![x, y])).hasFDerivAt
  rw [mixedPartial_zero_succ]
  exact (hfd2.comp_hasDerivAt y (hd_r y)).deriv

private lemma midpointSubpoint_mem_Icc {ν : ℕ} (hν : 2 ≤ ν) (a : ℝ) {H : ℝ} (hH : 0 ≤ H)
    (q : Fin (ν - 1)) : midpointSubpoint a H ν q ∈ Icc a (a + H) := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
    linarith
  have hh_nn : 0 ≤ H / ((ν : ℝ) - 1) := div_nonneg hH hν_pos.le
  have hcast : ((q.val + 1 : ℕ) : ℝ) ≤ ((ν - 1 : ℕ) : ℝ) := by exact_mod_cast q.isLt
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one] at hcast
  rw [midpointSubpoint_apply]
  refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) q.val], ?_⟩
  have hmul := mul_le_mul_of_nonneg_right (by linarith : (q.val : ℝ) + 1 / 2 ≤ (ν : ℝ) - 1) hh_nn
  linarith [mul_div_cancel₀ H hν_pos.ne']

private lemma univMidpoint_quad_error_le {ν : ℕ} (hν : 2 ≤ ν) (a : ℝ) {H M₂ : ℝ} (hH : 0 ≤ H)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (2 : ℕ∞) g) (hM₂_nonneg : 0 ≤ M₂)
    (hM₂ : ∀ s ∈ Icc a (a + H), |deriv (deriv g) s| ≤ M₂) :
    |(∫ s in a..(a + H), g s) -
        ∑ q : Fin (ν - 1), (H / ((ν : ℝ) - 1)) * g (midpointSubpoint a H ν q)| ≤
      H * M₂ * (H / ((ν : ℝ) - 1)) ^ 2 := by
  let N := ν - 1
  have hν_pos : (0 : ℝ) < (ν : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
    linarith
  have hN_real : (N : ℝ) = (ν : ℝ) - 1 := by
    simp only [N]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  let h := H / ((ν : ℝ) - 1)
  have hh_nn : 0 ≤ h := div_nonneg hH hν_pos.le
  have hNh : (N : ℝ) * h = H := by rw [hN_real]; exact mul_div_cancel₀ H hν_pos.ne'
  let u : ℕ → ℝ := fun m ↦ a + (m : ℝ) * h
  have hu0 : u 0 = a := by simp [u]
  have huN : u N = a + H := by simp [u, hNh]
  have hg_cont : Continuous g := hg.continuous
  have hsplit : (∫ s in a..(a + H), g s) =
      ∑ q : Fin N, ∫ s in u q.val..u (q.val + 1), g s := by
    conv_rhs => rw [Fin.sum_univ_eq_sum_range (fun q ↦ ∫ s in u q..u (q + 1), g s)]
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hg_cont.intervalIntegrable _ _), hu0, huN]
  have hsub_err : ∀ q : Fin N,
      |(∫ s in u q.val..u (q.val + 1), g s) - h * g (midpointSubpoint a H ν q)| ≤
        h * (M₂ * h ^ 2) := fun q ↦ by
    let c := midpointSubpoint a H ν q
    have hc_eq : c = u q.val + h / 2 := by simp only [c, midpointSubpoint_apply, u, h]; ring
    have hu_next : u (q.val + 1) = u q.val + h := by simp only [u, Nat.cast_add, Nat.cast_one]; ring
    have hu_le : u q.val ≤ u (q.val + 1) := by linarith
    have hu_sub : Icc (u q.val) (u (q.val + 1)) ⊆ Icc a (a + H) := fun s hs ↦ by
      have hq_nn : 0 ≤ (q.val : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_nn
      have hle : ((q.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast q.isLt
      have hq1_le : ((q.val + 1 : ℕ) : ℝ) * h ≤ H :=
        (mul_le_mul_of_nonneg_right hle hh_nn).trans_eq hNh
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hc_mem : c ∈ Icc a (a + H) := midpointSubpoint_mem_Icc hν a hH q
    let S : ℝ → ℝ := fun s ↦ g c * (s - c) + (1 / 2) * deriv g c * ((s - c) * (s - c))
    let L : ℝ → ℝ := fun s ↦ g c + deriv g c * (s - c)
    have hS_deriv : ∀ s ∈ uIcc (u q.val) (u (q.val + 1)), HasDerivAt S (L s) s := fun s _ ↦ by
      have d_sc : HasDerivAt (fun w ↦ w - c) 1 s := (hasDerivAt_id s).sub_const c
      have d1 : HasDerivAt (fun w ↦ g c * (w - c)) (g c) s := by simpa using d_sc.const_mul (g c)
      have d2 : HasDerivAt (fun w ↦ (1 / 2) * deriv g c * ((w - c) * (w - c)))
          (deriv g c * (s - c)) s :=
        ((d_sc.mul d_sc).const_mul ((1 / 2 : ℝ) * deriv g c)).congr_deriv (by ring)
      exact d1.add d2
    have hL_int : IntervalIntegrable L volume (u q.val) (u (q.val + 1)) :=
      (continuous_const.add
        (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _
    have hL_eval : (∫ s in u q.val..u (q.val + 1), L s) = h * g c := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hS_deriv hL_int]
      simp only [S, hc_eq, hu_next]; ring
    have hdiff_eq : (∫ s in u q.val..u (q.val + 1), g s) - h * g c =
        ∫ s in u q.val..u (q.val + 1), (g s - g c - deriv g c * (s - c)) := by
      rw [← hL_eval, ← intervalIntegral.integral_sub (hg_cont.intervalIntegrable _ _) hL_int]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp only [L]; ring
    rw [hdiff_eq, ← Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := M₂ * h ^ 2)
      (a := u q.val) (b := u (q.val + 1)) (f := fun s ↦ g s - g c - deriv g c * (s - c))
      (fun s hs ↦ by
        rw [uIoc_of_le hu_le] at hs
        have hs_mem : s ∈ Icc (u q.val) (u (q.val + 1)) := ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs]
        have htay := abs_sub_linear_taylor_le_univ hg hM₂_nonneg hM₂ hc_mem (hu_sub hs_mem)
        have hsc : (s - c) ^ 2 ≤ h ^ 2 := by
          rw [← sq_abs]
          have habs : |s - c| ≤ h := by
            rw [abs_le]; constructor <;> linarith [hs_mem.1, hs_mem.2, hc_eq, hu_next, hh_nn]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        exact htay.trans (mul_le_mul_of_nonneg_left hsc hM₂_nonneg))
    have hlen : |u (q.val + 1) - u q.val| = h := by
      rw [hu_next, add_sub_cancel_left, abs_of_nonneg hh_nn]
    rw [hlen] at hnorm; linarith
  rw [hsplit, ← Finset.sum_sub_distrib]
  calc |∑ q : Fin N, ((∫ s in u q.val..u (q.val + 1), g s) - h * g (midpointSubpoint a H ν q))|
      ≤ ∑ q : Fin N, |(∫ s in u q.val..u (q.val + 1), g s) - h * g (midpointSubpoint a H ν q)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q : Fin N, h * (M₂ * h ^ 2) := Finset.sum_le_sum fun q _ ↦ hsub_err q
    _ = H * M₂ * h ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hNh,
          mul_assoc]

private lemma uniformSubknot_basis_zero_props {k : ℕ → ℝ} {j ν : ℕ} (hν : 2 ≤ ν) (a : ℝ)
    {H : ℝ} (hH : 0 ≤ H) (hk_j : k j = a) (hk_next : k (j + 1) = a + H) (q : Fin (ν - 1)) :
    let u : ℕ → ℝ := fun m ↦ a + (m : ℝ) * (H / ((ν : ℝ) - 1))
    (∀ s : ℝ, BSpline.basis u 0 q.val s * BSpline.basis k 0 j s = BSpline.basis u 0 q.val s) ∧
      (∫ s in a..(a + H), BSpline.basis u 0 q.val s) = H / ((ν : ℝ) - 1) := by
  intro u
  have hν_pos : (0 : ℝ) < (ν : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
    linarith
  have hh_nn : 0 ≤ H / ((ν : ℝ) - 1) := div_nonneg hH hν_pos.le
  have hu_mono : Monotone u := fun m₁ m₂ hm ↦ by simp only [u]; gcongr
  have hq_lb : a ≤ u q.val := by
    simp only [u]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q.val) hh_nn]
  have hq_ub : u (q.val + 1) ≤ a + H := by
    have hle : ((q.val + 1 : ℕ) : ℝ) ≤ (ν : ℝ) - 1 := by
      have : ((q.val + 1 : ℕ) : ℝ) ≤ ((ν - 1 : ℕ) : ℝ) := by exact_mod_cast q.isLt
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    have hcanc : ((ν : ℝ) - 1) * (H / ((ν : ℝ) - 1)) = H := mul_div_cancel₀ H hν_pos.ne'
    simp only [u]; linarith [mul_le_mul_of_nonneg_right hle hh_nn]
  refine ⟨fun s ↦ ?_, ?_⟩
  · simp only [BSpline.basis_zero_apply, hk_j, hk_next]
    by_cases h_sub : u q.val ≤ s ∧ s < u (q.val + 1)
    · have h_big : a ≤ s ∧ s < a + H := ⟨hq_lb.trans h_sub.1, h_sub.2.trans_le hq_ub⟩
      simp [h_sub, h_big]
    · simp [h_sub]
  · rw [BSpline.integral_basis_of_subset hu_mono (p := 0) (m := q.val) hq_lb hq_ub]
    simp only [u, Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one]; ring

private lemma continuous_and_intervalIntegral_finset_sum {α : Type*} (s : Finset α)
    (g : α → ℝ → ℝ) (a b : ℝ) (hg : ∀ q ∈ s, Continuous (g q)) :
    Continuous (fun x ↦ ∑ q ∈ s, g q x) ∧
      (∫ x in a..b, ∑ q ∈ s, g q x) = ∑ q ∈ s, ∫ x in a..b, g q x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert q₀ s hq₀ ih =>
    have hq₀_cont := hg q₀ (Finset.mem_insert_self q₀ s)
    obtain ⟨hs_cont, hs_eq⟩ := ih (fun q hq ↦ hg q (Finset.mem_insert_of_mem hq))
    simp_rw [Finset.sum_insert hq₀]
    refine ⟨hq₀_cont.add hs_cont, ?_⟩
    rw [intervalIntegral.integral_add (hq₀_cont.intervalIntegrable a b)
      (hs_cont.intervalIntegrable a b), hs_eq]

/-- **Unconditional even-degree superconvergence ($p_1 = p_2 = 0, r_1 = r_2 = 1$) for
`midpointDegZeroQISpline`**: on $R_{\mathbf{j}} = [k_1(j_1), k_1(j_1 + 1)] \times
[k_2(j_2), k_2(j_2 + 1)]$ with $d_1 = d_2 = 0$ and `2 ≤ ν₁, ν₂`, every $C^4$ integrand `f`
achieves the extra quadrature order `evenParityBonus 0 = 1`, bounded by
`regQuadErrorBound 0 0 0 0 ν₁ ν₂ H₁ H₂ f R_j`. -/
theorem midpointDegZero_regular_quadrature_errorbound {k₁ k₂ : ℕ → ℝ} (hk₁ : Monotone k₁)
    (hk₂ : Monotone k₂) (j₁ j₂ : ℕ) {ν₁ ν₂ : ℕ} (hν₁ : 2 ≤ ν₁) (hν₂ : 2 ≤ ν₂)
    {f : ℝ² → ℝ} (hf : ContDiff ℝ (4 : ℕ∞) f) :
    let a₁ := k₁ j₁
    let a₂ := k₂ j₂
    let H₁ := k₁ (j₁ + 1) - k₁ j₁
    let H₂ := k₂ (j₂ + 1) - k₂ j₂
    let R_j := paramRect a₁ a₂ H₁ H₂
    |(∫ t in R_j, f t * (BSpline.basis k₁ 0 j₁ (t 0) * BSpline.basis k₂ 0 j₂ (t 1))) -
      ∫ t in R_j, midpointDegZeroQISpline a₁ a₂ H₁ H₂ ν₁ ν₂ f t *
        (BSpline.basis k₁ 0 j₁ (t 0) * BSpline.basis k₂ 0 j₂ (t 1))| ≤
      regQuadErrorBound 0 0 0 0 ν₁ ν₂ H₁ H₂ f R_j := by
  intro a₁ a₂ H₁ H₂ R_j
  have hH₁ : 0 ≤ H₁ := sub_nonneg.mpr (hk₁ (by omega))
  have hH₂ : 0 ≤ H₂ := sub_nonneg.mpr (hk₂ (by omega))
  have hk₁_next : k₁ (j₁ + 1) = a₁ + H₁ := by simp [a₁, H₁]
  have hk₂_next : k₂ (j₂ + 1) = a₂ + H₂ := by simp [a₂, H₂]
  let h₁ := H₁ / ((ν₁ : ℝ) - 1)
  let h₂ := H₂ / ((ν₂ : ℝ) - 1)
  have hν₂_pos : (0 : ℝ) < (ν₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν₂ : ℝ) := by exact_mod_cast hν₂
    linarith
  have hh₁_nn : 0 ≤ h₁ := div_nonneg hH₁ (by
    have : (2 : ℝ) ≤ (ν₁ : ℝ) := by exact_mod_cast hν₁
    linarith)
  have hh₂_nn : 0 ≤ h₂ := div_nonneg hH₂ hν₂_pos.le
  let u₁ : ℕ → ℝ := fun m ↦ a₁ + (m : ℝ) * h₁
  let u₂ : ℕ → ℝ := fun m ↦ a₂ + (m : ℝ) * h₂
  have hu₁_mono : Monotone u₁ := fun m₁ m₂ hm ↦ by simp only [u₁]; gcongr
  have hu₂_mono : Monotone u₂ := fun m₁ m₂ hm ↦ by simp only [u₂]; gcongr
  have hexact_eq : (∫ t in R_j,
        f t * (BSpline.basis k₁ 0 j₁ (t 0) * BSpline.basis k₂ 0 j₂ (t 1))) =
      ∫ x in a₁..(a₁ + H₁), ∫ y in a₂..(a₂ + H₂), f (toLp 2 ![x, y]) := by
    let B := fun t : ℝ² ↦ BSpline.basis k₁ 0 j₁ (t 0) * BSpline.basis k₂ 0 j₂ (t 1)
    have hfB_int : IntegrableOn (fun t ↦ f t * B t) R_j volume := by
      refine integrableOn_paramRect_of_bounded
        (hf.continuous.measurable.mul (measurable_tensor_basis k₁ k₂ 0 0 j₁ j₂))
        (M := supNormOn f R_j) fun t ht ↦ ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (abs_tensor_basis_le_one hk₁ hk₂ 0 0 j₁ j₂ t)).trans
        (le_supNormOn (isCompact_paramRect _ _ _ _) hf.continuous.continuousOn ht)
    have hpre : euclidTwoEquivProd.symm ⁻¹' R_j = Icc a₁ (a₁ + H₁) ×ˢ Icc a₂ (a₂ + H₂) := by
      ext ⟨x, y⟩; simp [euclidTwoEquivProd, R_j, mem_paramRect_iff]; tauto
    have hprod_int : IntegrableOn
        (fun z : ℝ × ℝ ↦ f (euclidTwoEquivProd.symm z) * B (euclidTwoEquivProd.symm z))
        (Icc a₁ (a₁ + H₁) ×ˢ Icc a₂ (a₂ + H₂)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod, ← hpre]
      exact (measurePreserving_euclidTwoEquivProd_symm.integrableOn_comp_preimage
        euclidTwoEquivProd.symm.measurableEmbedding).mpr hfB_int
    rw [setIntegral_paramRect_eq_prod, Measure.volume_eq_prod, setIntegral_prod _ hprod_int]
    have hpair : ∀ x y : ℝ, euclidTwoEquivProd.symm (x, y) = toLp 2 ![x, y] := fun x y ↦ by
      ext i; fin_cases i <;> simp [euclidTwoEquivProd]
    rw [integral_Icc_eq_integral_Ioo]
    have hcongr_x : ∫ x in Ioo a₁ (a₁ + H₁),
          (∫ y in Icc a₂ (a₂ + H₂), f (euclidTwoEquivProd.symm (x, y)) *
            B (euclidTwoEquivProd.symm (x, y))) =
        ∫ x in Ioo a₁ (a₁ + H₁), ∫ y in a₂..(a₂ + H₂), f (toLp 2 ![x, y]) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hB1 : BSpline.basis k₁ 0 j₁ x = 1 := by
        rw [BSpline.basis_zero_apply, hk₁_next]; simp [a₁, hx.1.le, hx.2]
      rw [integral_Icc_eq_integral_Ioo]
      have hcongr_y : ∫ y in Ioo a₂ (a₂ + H₂), f (euclidTwoEquivProd.symm (x, y)) *
            B (euclidTwoEquivProd.symm (x, y)) =
          ∫ y in Ioo a₂ (a₂ + H₂), f (toLp 2 ![x, y]) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        have hB2 : BSpline.basis k₂ 0 j₂ y = 1 := by
          rw [BSpline.basis_zero_apply, hk₂_next]; simp [a₂, hy.1.le, hy.2]
        dsimp only [B]
        rw [hpair x y]
        change f (toLp 2 ![x, y]) * (BSpline.basis k₁ 0 j₁ x * BSpline.basis k₂ 0 j₂ y) = _
        rw [hB1, hB2, mul_one, mul_one]
      rw [hcongr_y, ← integral_Icc_eq_integral_Ioo,
        setIntegral_Icc_eq_intervalIntegral (by linarith : a₂ ≤ a₂ + H₂)]
    rw [hcongr_x, ← integral_Icc_eq_integral_Ioo,
      setIntegral_Icc_eq_intervalIntegral (by linarith : a₁ ≤ a₁ + H₁)]
  have hquad_eq : (∫ t in R_j, midpointDegZeroQISpline a₁ a₂ H₁ H₂ ν₁ ν₂ f t *
        (BSpline.basis k₁ 0 j₁ (t 0) * BSpline.basis k₂ 0 j₂ (t 1))) =
      ∑ q₂ : Fin (ν₂ - 1), h₂ * ∑ q₁ : Fin (ν₁ - 1), h₁ *
        f (toLp 2 ![midpointSubpoint a₁ H₁ ν₁ q₁, midpointSubpoint a₂ H₂ ν₂ q₂]) := by
    let g_term : Fin (ν₂ - 1) × Fin (ν₁ - 1) → ℝ² → ℝ := fun idx t ↦
      f (toLp 2 ![midpointSubpoint a₁ H₁ ν₁ idx.2, midpointSubpoint a₂ H₂ ν₂ idx.1]) *
        (BSpline.basis u₁ 0 idx.2.val (t 0) * BSpline.basis u₂ 0 idx.1.val (t 1))
    have hpt : ∀ t : ℝ², midpointDegZeroQISpline a₁ a₂ H₁ H₂ ν₁ ν₂ f t *
          (BSpline.basis k₁ 0 j₁ (t 0) * BSpline.basis k₂ 0 j₂ (t 1)) =
        ∑ idx : Fin (ν₂ - 1) × Fin (ν₁ - 1), g_term idx t := fun t ↦ by
      simp only [midpointDegZeroQISpline_apply, qiSpline_apply, qiCoeffVec_apply,
        qiMatrix_transpose_eq_kronecker, Matrix.transpose_one, Matrix.transpose_zero, zero_mul,
        sub_zero, Matrix.one_kronecker_one, Matrix.one_mulVec, Finset.sum_mul, g_term]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have h1 := (uniformSubknot_basis_zero_props hν₁ a₁ hH₁ rfl hk₁_next idx.2).1 (t 0)
      have h2 := (uniformSubknot_basis_zero_props hν₂ a₂ hH₂ rfl hk₂_next idx.1).1 (t 1)
      change f _ * (BSpline.basis u₁ 0 idx.2.val (t 0) * BSpline.basis u₂ 0 idx.1.val (t 1)) *
        (BSpline.basis k₁ 0 j₁ (t 0) * BSpline.basis k₂ 0 j₂ (t 1)) = _
      calc f _ * (BSpline.basis u₁ 0 idx.2.val (t 0) * BSpline.basis u₂ 0 idx.1.val (t 1)) *
            (BSpline.basis k₁ 0 j₁ (t 0) * BSpline.basis k₂ 0 j₂ (t 1))
          = f _ * ((BSpline.basis u₁ 0 idx.2.val (t 0) * BSpline.basis k₁ 0 j₁ (t 0)) *
              (BSpline.basis u₂ 0 idx.1.val (t 1) * BSpline.basis k₂ 0 j₂ (t 1))) := by ring
        _ = g_term idx t := by rw [h1, h2]
    simp_rw [hpt]
    rw [(integrableOn_finset_sum_and_eq Finset.univ g_term R_j fun idx _ ↦
      (integrableOn_tensor_basis_paramRect hu₁_mono hu₂_mono 0 0 idx.2.val idx.1.val
        a₁ a₂ H₁ H₂).const_mul _).2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    simp only [g_term]
    rw [integral_const_mul, setIntegral_paramRect_mul,
      setIntegral_Icc_eq_intervalIntegral (by linarith : a₁ ≤ a₁ + H₁),
      setIntegral_Icc_eq_intervalIntegral (by linarith : a₂ ≤ a₂ + H₂),
      (uniformSubknot_basis_zero_props hν₁ a₁ hH₁ rfl hk₁_next q₁).2,
      (uniformSubknot_basis_zero_props hν₂ a₂ hH₂ rfl hk₂_next q₂).2]
    ring
  rw [hexact_eq, hquad_eq]
  have hf2 : ContDiff ℝ (2 : ℕ∞) f := hf.of_le (by decide)
  have hR_comp : IsCompact R_j := isCompact_paramRect a₁ a₂ H₁ H₂
  have hcont20 : ContinuousOn (mixedPartial 2 0 f) R_j :=
    (contDiff_mixedPartial (i₁ := 2) (i₂ := 0) (m := 4) hf (by omega)).continuous.continuousOn
  have hcont02 : ContinuousOn (mixedPartial 0 2 f) R_j :=
    (contDiff_mixedPartial (i₁ := 0) (i₂ := 2) (m := 4) hf (by omega)).continuous.continuousOn
  let φ : ℝ → ℝ := fun x ↦ ∫ y in a₂..(a₂ + H₂), f (toLp 2 ![x, y])
  let ψ : ℝ → ℝ := fun x ↦ ∑ q₂ : Fin (ν₂ - 1), h₂ * f (toLp 2 ![x, midpointSubpoint a₂ H₂ ν₂ q₂])
  have hφ_cont : Continuous φ := by
    have hunc : Continuous (Function.uncurry fun x y : ℝ ↦ f (toLp 2 ![x, y])) := by
      have hlin : Continuous (fun p : ℝ × ℝ ↦ (toLp 2 ![p.1, p.2] : ℝ²)) := by
        simp_rw [toLp_pair_eq_smul_reg]
        exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
      exact hf.continuous.comp hlin
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc a₂ (a₂ + H₂)
  have hψ_props := continuous_and_intervalIntegral_finset_sum Finset.univ
    (fun (q₂ : Fin (ν₂ - 1)) (x : ℝ) ↦ h₂ * f (toLp 2 ![x, midpointSubpoint a₂ H₂ ν₂ q₂]))
    a₁ (a₁ + H₁)
    (fun q₂ _ ↦ continuous_const.mul (contDiff_slice_left_reg (m := 2) hf2 _).continuous)
  have hψ_int_eq : (∫ x in a₁..(a₁ + H₁), ψ x) =
      ∑ q₂ : Fin (ν₂ - 1), h₂ * ∫ x in a₁..(a₁ + H₁),
        f (toLp 2 ![x, midpointSubpoint a₂ H₂ ν₂ q₂]) := by
    rw [hψ_props.2]
    exact Finset.sum_congr rfl fun q₂ _ ↦ intervalIntegral.integral_const_mul _ _
  have hsplit_2d : (∫ x in a₁..(a₁ + H₁), φ x) -
        ∑ q₂ : Fin (ν₂ - 1), h₂ * ∑ q₁ : Fin (ν₁ - 1), h₁ *
          f (toLp 2 ![midpointSubpoint a₁ H₁ ν₁ q₁, midpointSubpoint a₂ H₂ ν₂ q₂]) =
      (∫ x in a₁..(a₁ + H₁), (φ x - ψ x)) +
        ∑ q₂ : Fin (ν₂ - 1), h₂ *
          ((∫ x in a₁..(a₁ + H₁), f (toLp 2 ![x, midpointSubpoint a₂ H₂ ν₂ q₂])) -
            ∑ q₁ : Fin (ν₁ - 1), h₁ *
              f (toLp 2 ![midpointSubpoint a₁ H₁ ν₁ q₁, midpointSubpoint a₂ H₂ ν₂ q₂])) := by
    rw [intervalIntegral.integral_sub (hφ_cont.intervalIntegrable _ _)
      (hψ_props.1.intervalIntegrable _ _), hψ_int_eq]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have herr_dir2 : |(∫ x in a₁..(a₁ + H₁), (φ x - ψ x))| ≤
      H₁ * (H₂ * supNormOn (mixedPartial 0 2 f) R_j * h₂ ^ 2) := by
    rw [← Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := H₂ * supNormOn (mixedPartial 0 2 f) R_j * h₂ ^ 2)
      (a := a₁) (b := a₁ + H₁) (f := fun x ↦ φ x - ψ x) fun x hx ↦ by
        rw [uIoc_of_le (by linarith)] at hx
        have hx_mem : x ∈ Icc a₁ (a₁ + H₁) := ⟨hx.1.le, hx.2⟩
        rw [Real.norm_eq_abs]
        exact univMidpoint_quad_error_le hν₂ a₂ hH₂ (contDiff_slice_right_reg (m := 2) hf2 x)
          (supNormOn_nonneg _ R_j) fun y hy ↦ by
            rw [deriv_deriv_slice_right_reg hf2 x y]
            exact le_supNormOn hR_comp hcont02 ((mem_paramRect_iff _ _ _ _ _).mpr ⟨hx_mem, hy⟩)
    have hlen : |(a₁ + H₁) - a₁| = H₁ := by rw [add_sub_cancel_left, abs_of_nonneg hH₁]
    rw [hlen] at hnorm; linarith
  have herr_dir1 : |∑ q₂ : Fin (ν₂ - 1), h₂ *
        ((∫ x in a₁..(a₁ + H₁), f (toLp 2 ![x, midpointSubpoint a₂ H₂ ν₂ q₂])) -
          ∑ q₁ : Fin (ν₁ - 1), h₁ *
            f (toLp 2 ![midpointSubpoint a₁ H₁ ν₁ q₁, midpointSubpoint a₂ H₂ ν₂ q₂]))| ≤
      H₂ * (H₁ * supNormOn (mixedPartial 2 0 f) R_j * h₁ ^ 2) := by
    have hsum_h₂ : ∑ _q₂ : Fin (ν₂ - 1), h₂ = H₂ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_one]
      exact mul_div_cancel₀ H₂ hν₂_pos.ne'
    calc |∑ q₂ : Fin (ν₂ - 1), h₂ * _|
        ≤ ∑ q₂ : Fin (ν₂ - 1), |h₂ * _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q₂ : Fin (ν₂ - 1), h₂ * (H₁ * supNormOn (mixedPartial 2 0 f) R_j * h₁ ^ 2) := by
          refine Finset.sum_le_sum fun q₂ _ ↦ ?_
          rw [abs_mul, abs_of_nonneg hh₂_nn]
          refine mul_le_mul_of_nonneg_left ?_ hh₂_nn
          have hy_mem := midpointSubpoint_mem_Icc hν₂ a₂ hH₂ q₂
          exact univMidpoint_quad_error_le hν₁ a₁ hH₁
            (contDiff_slice_left_reg (m := 2) hf2 (midpointSubpoint a₂ H₂ ν₂ q₂))
            (supNormOn_nonneg _ R_j) fun x hx ↦ by
              rw [deriv_deriv_slice_left_reg hf2 _ x]
              exact le_supNormOn hR_comp hcont20 ((mem_paramRect_iff _ _ _ _ _).mpr ⟨hx, hy_mem⟩)
      _ = H₂ * (H₁ * supNormOn (mixedPartial 2 0 f) R_j * h₁ ^ 2) := by
          rw [← Finset.sum_mul, hsum_h₂]
  have h3_nn : 0 ≤ (H₁ * H₂) *
      (supNormOn (mixedPartial 2 2 f) R_j * h₁ ^ 2 * h₂ ^ 2) :=
    mul_nonneg (mul_nonneg hH₁ hH₂)
      (mul_nonneg (mul_nonneg (supNormOn_nonneg _ R_j) (sq_nonneg _)) (sq_nonneg _))
  change |(∫ x in a₁..(a₁ + H₁), φ x) - _| ≤ _
  rw [hsplit_2d, regQuadErrorBound_apply, evenParityBonus_zero, qiErrorBoundFormula_apply]
  have hden1 : ((0 + 1 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
  have h11 : 0 + 1 = 1 := rfl
  have h12 : 1 + 1 = 2 := rfl
  rw [hden1, div_one, h11, h12]
  calc |(∫ x in a₁..(a₁ + H₁), (φ x - ψ x)) + _|
      ≤ |(∫ x in a₁..(a₁ + H₁), (φ x - ψ x))| + |_| := abs_add_le _ _
    _ ≤ H₁ * (H₂ * supNormOn (mixedPartial 0 2 f) R_j * h₂ ^ 2) +
          H₂ * (H₁ * supNormOn (mixedPartial 2 0 f) R_j * h₁ ^ 2) :=
        add_le_add herr_dir2 herr_dir1
    _ ≤ (H₁ * H₂) * (supNormOn (mixedPartial 2 0 f) R_j * (H₁ / ((ν₁ : ℝ) - 1)) ^ 2 +
          supNormOn (mixedPartial 0 2 f) R_j * (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 +
          supNormOn (mixedPartial 2 2 f) R_j *
            (H₁ / ((ν₁ : ℝ) - 1)) ^ 2 * (H₂ / ((ν₂ : ℝ) - 1)) ^ 2) := by
        linarith [h3_nn]

end

end Papers.arxiv_2204_03940
