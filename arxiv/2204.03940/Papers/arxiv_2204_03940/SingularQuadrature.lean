module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Tadej Kanduc, Maria Lucia
   Sampoli, Alessandra Sestini, "IgA-BEM for 3D Helmholtz problems on multi-patch domains using
   B-spline tailored numerical integration", arXiv:2204.03940 (v1),
   https://arxiv.org/abs/2204.03940. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03940.QuadratureConvergence
public import Papers.arxiv_2204_03940.SingularitySubtraction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Singular B-Spline Quadrature Rules and Moment Recurrence

This module formalizes Section 4.4 of `arXiv:2204.03940v1` under
standard Lean axioms:

1. **Singular B-spline quadrature and Cox–de Boor moment recurrence**:
   matrix evaluation `singular_quadrature_matrix_eq`, shifted bivariate
   monomial moments `singularBSplineMoment` $I^{q_1, q_2}_{r_1, r_2}(k_1, k_2)$,
   exact degree-$0$ coordinate shift `singularBSplineMoment_zero_zero_eq_shift`, and exact
   tensor-product Cox–de Boor reduction `singularBSplineMoment_succ_succ_eq_sum` expressing
   $I^{q_1, q_2}_{r_1+1, r_2+1}(k_1, k_2)$ as a $16$-term sum over $(m_1, m_2, w_1, w_2) \in
   \{0, 1\}^4$ reducing all higher-degree singular moments to basic $r_1 = r_2 = 0$ moments.
2. **Singular quadrature error estimates**: general factorization
`abs_singular_quadrature_sub_le`, `est1` bound `singular_selfKernel_bspline_integral_le` via
   `prop2_singular_integral_bound`, `est2` remainder bound
   `singular_asym_tail_bspline_integral_le`, explicit $m = 1$ cancellation theorem
   `clampedLinear_m1_singular_quadrature_error_le` wired unconditionally to
   `exists_singleLayer_sub_asym1_bound`, `exists_doubleLayer_sub_asym1_bound`, and
   `clampedLinearQI_errorboundQI`, and asymptotic singular quadrature convergence bounds in
   $H_1, H_2$ (`singular_quadrature_error_le_max_H`) and $\nu_1, \nu_2$
   (`singular_quadrature_error_le_max_nu`).

## Main declarations

* `Papers.arxiv_2204_03940.singular_quadrature_matrix_eq`,
  `Papers.arxiv_2204_03940.singularBSplineMoment`,
  `Papers.arxiv_2204_03940.singularBSplineMoment_zero_zero_eq_shift`,
  `Papers.arxiv_2204_03940.singularMomentCoxCoeff`,
  `Papers.arxiv_2204_03940.singularBSplineMoment_succ_succ_eq_sum`,
  `Papers.arxiv_2204_03940.abs_singular_quadrature_sub_le`,
  `Papers.arxiv_2204_03940.singular_selfKernel_bspline_integral_le`,
  `Papers.arxiv_2204_03940.singular_asym_tail_bspline_integral_le`,
  `Papers.arxiv_2204_03940.clampedLinear_m1_singular_quadrature_error_le`,
  `Papers.arxiv_2204_03940.singular_quadrature_error_le_max_H_pow_min`,
  `Papers.arxiv_2204_03940.singular_quadrature_error_le_max_H`,
  `Papers.arxiv_2204_03940.singular_quadrature_error_le_max_nu`

## Source correspondence

`Main_rev_all.tex` (`arXiv:2204.03940v1`):
* Section 4.4 (, lines 586–635): ,
  , $I^{q_1, q_2}_{r_1, r_2}(k_1, k_2)$ recurrence and $r_1 = r_2 = 0$ shift
  (lines 598–605), , , , and asymptotic error bounds
  (lines 627–635).
-/

public section

namespace Papers.arxiv_2204_03940

open Filter InnerProductSpace MeasureTheory Metric Set WithLp
open scoped ContDiff Kronecker Matrix RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

noncomputable section

/-! ### 1. Singular B-Spline Quadrature Matrix Evaluation and Moment Recurrence -/

private lemma integrableOn_finset_sum_and_eq_sing {α : Type*} (s : Finset α) (g : α → ℝ² → ℝ)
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
    refine ⟨ha_int.add hs_int, ?_⟩
    rw [integral_add ha_int hs_int, hs_eq]

/-- **Matrix evaluation of the singular B-spline quadrature rule**: when the
product $\sigma_g(\mathbf{t}) \hat{B}_{\mathbf{j}, \mathbf{d}}(\mathbf{t})$ expands on
$R_{\mathbf{j}}$ in a local product spline basis `B_prod` via $G_{\mathbf{j}} = G_2 \otimes G_1$,
the weighted singular integral equals $\mathbf{v}^\top G_{\mathbf{j}}^\top (\hat{C}^{(p)})^\top
\mathbf{g}$, where $v_{\mathbf{k}} = \int_{R_{\mathbf{j}}} U_{\mathbf{s}}^m(\mathbf{s} -
\mathbf{t}) \hat{B}_{\mathbf{k}, \mathbf{p}+\mathbf{d}}(\mathbf{t})\, d\mathbf{t}$. -/
theorem singular_quadrature_matrix_eq {N₁ N₂ J₁ J₂ K₁ K₂ : Type*}
    [Fintype N₁] [Fintype N₂] [Fintype J₁] [Fintype J₂] [Fintype K₁] [Fintype K₂]
    (A₁ B₁ : Matrix N₁ J₁ ℝ) (D₁ : Matrix N₁ N₁ ℝ)
    (A₂ B₂ : Matrix N₂ J₂ ℝ) (D₂ : Matrix N₂ N₂ ℝ)
    (G₁ : Matrix J₁ K₁ ℝ) (G₂ : Matrix J₂ K₂ ℝ)
    (B₁_hat : J₁ → ℝ → ℝ) (B₂_hat : J₂ → ℝ → ℝ)
    (B_trial : ℝ² → ℝ) (B_prod : K₂ × K₁ → ℝ² → ℝ) (U_asym : ℝ² → ℝ) (s : ℝ²)
    {R_j : Set ℝ²} (hR_j : MeasurableSet R_j)
    (g_vec : N₂ × N₁ → ℝ) {v : K₂ × K₁ → ℝ}
    (hv : ∀ k : K₂ × K₁, v k = ∫ t in R_j, U_asym (s - t) * B_prod k t)
    (hint : ∀ k : K₂ × K₁, IntegrableOn (fun t ↦ U_asym (s - t) * B_prod k t) R_j volume)
    (hprod : ∀ t ∈ R_j,
      qiSpline A₁ B₁ D₁ A₂ B₂ D₂ B₁_hat B₂_hat g_vec t * B_trial t =
        ∑ k : K₂ × K₁,
          (((G₂ ⊗ₖ G₁)ᵀ.mulVec (qiCoeffVec A₁ B₁ D₁ A₂ B₂ D₂ g_vec)) k) * B_prod k t) :
    (∫ t in R_j,
        U_asym (s - t) * B_trial t * qiSpline A₁ B₁ D₁ A₂ B₂ D₂ B₁_hat B₂_hat g_vec t) =
      dotProduct v ((G₂ ⊗ₖ G₁)ᵀ.mulVec ((qiMatrix A₁ B₁ D₁ A₂ B₂ D₂)ᵀ.mulVec g_vec)) := by
  let c := (G₂ ⊗ₖ G₁)ᵀ.mulVec ((qiMatrix A₁ B₁ D₁ A₂ B₂ D₂)ᵀ.mulVec g_vec)
  have hqi : qiCoeffVec A₁ B₁ D₁ A₂ B₂ D₂ g_vec = (qiMatrix A₁ B₁ D₁ A₂ B₂ D₂)ᵀ.mulVec g_vec :=
    funext (qiCoeffVec_apply _ _ _ _ _ _ g_vec)
  have hprod' : ∀ t ∈ R_j,
      U_asym (s - t) * B_trial t * qiSpline A₁ B₁ D₁ A₂ B₂ D₂ B₁_hat B₂_hat g_vec t =
        ∑ k : K₂ × K₁, c k * (U_asym (s - t) * B_prod k t) := fun t ht ↦ by
    have hp := hprod t ht
    rw [mul_assoc, mul_comm (B_trial t), ← mul_assoc, mul_assoc (U_asym (s - t)), hp,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, hqi]; ring
  rw [setIntegral_congr_fun hR_j hprod',
    (integrableOn_finset_sum_and_eq_sing Finset.univ _ R_j
      (fun k _ ↦ (hint k).const_mul (c k))).2]
  simp only [integral_const_mul, ← hv, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm (c k) (v k)

/-- Shifted bivariate monomial-weighted singular moment:
$$I^{q_1, q_2}_{r_1, r_2}(k_1, k_2) =
\int_{\tau^{(1)}_{k_1}}^{\tau^{(1)}_{k_1 + r_1 + 1}}
\int_{\tau^{(2)}_{k_2}}^{\tau^{(2)}_{k_2 + r_2 + 1}}
U_{\mathbf{s}}^m(\mathbf{s} - \mathbf{t}) (t_1 - s_1)^{q_1} (t_2 - s_2)^{q_2}
\hat{B}_{k_1, r_1}(t_1) \hat{B}_{k_2, r_2}(t_2)\, dt_1 dt_2.$$ -/
def singularBSplineMoment (τ₁ τ₂ : ℕ → ℝ) (U_asym : ℝ² → ℝ) (s : ℝ²)
    (q₁ q₂ r₁ r₂ k₁ k₂ : ℕ) : ℝ :=
  ∫ t₁ in τ₁ k₁..τ₁ (k₁ + r₁ + 1), ∫ t₂ in τ₂ k₂..τ₂ (k₂ + r₂ + 1),
    U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ q₁ * (t₂ - s 1) ^ q₂ *
      (BSpline.basis τ₁ r₁ k₁ t₁ * BSpline.basis τ₂ r₂ k₂ t₂)

theorem singularBSplineMoment_def (τ₁ τ₂ : ℕ → ℝ) (U_asym : ℝ² → ℝ) (s : ℝ²) :
    singularBSplineMoment τ₁ τ₂ U_asym s = fun q₁ q₂ r₁ r₂ k₁ k₂ ↦
      ∫ t₁ in τ₁ k₁..τ₁ (k₁ + r₁ + 1), ∫ t₂ in τ₂ k₂..τ₂ (k₂ + r₂ + 1),
        U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ q₁ * (t₂ - s 1) ^ q₂ *
          (BSpline.basis τ₁ r₁ k₁ t₁ * BSpline.basis τ₂ r₂ k₂ t₂) := by rfl

@[simp]
theorem singularBSplineMoment_apply (τ₁ τ₂ : ℕ → ℝ) (U_asym : ℝ² → ℝ) (s : ℝ²)
    (q₁ q₂ r₁ r₂ k₁ k₂ : ℕ) :
    singularBSplineMoment τ₁ τ₂ U_asym s q₁ q₂ r₁ r₂ k₁ k₂ =
      ∫ t₁ in τ₁ k₁..τ₁ (k₁ + r₁ + 1), ∫ t₂ in τ₂ k₂..τ₂ (k₂ + r₂ + 1),
        U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ q₁ * (t₂ - s 1) ^ q₂ *
          (BSpline.basis τ₁ r₁ k₁ t₁ * BSpline.basis τ₂ r₂ k₂ t₂) := by rfl

private lemma intervalIntegral_congr_Ioo_sing {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← setIntegral_congr_set (MeasureTheory.Ioo_ae_eq_Ioc : Set.Ioo a b =ᵐ[volume] Set.Ioc a b),
    ← setIntegral_congr_set (MeasureTheory.Ioo_ae_eq_Ioc : Set.Ioo a b =ᵐ[volume] Set.Ioc a b)]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- **Base-moment change of variables ($\mathbf{z} = \mathbf{s} - \mathbf{t}$, $r_1 = r_2 = 0$)**:
on any monotone knot sequences $\tau_1, \tau_2$,
$$I^{q_1, q_2}_{0, 0}(i_1, i_2) =
\int_{s_1 - \tau^{(1)}_{i_1 + 1}}^{s_1 - \tau^{(1)}_{i_1}}
\int_{s_2 - \tau^{(2)}_{i_2 + 1}}^{s_2 - \tau^{(2)}_{i_2}}
U_{\mathbf{s}}^m(\mathbf{z}) (-z_1)^{q_1} (-z_2)^{q_2}\, dz_1 dz_2.$$ -/
theorem singularBSplineMoment_zero_zero_eq_shift {τ₁ τ₂ : ℕ → ℝ} (hτ₁ : Monotone τ₁)
    (hτ₂ : Monotone τ₂) (U_asym : ℝ² → ℝ) (s : ℝ²) (q₁ q₂ i₁ i₂ : ℕ) :
    singularBSplineMoment τ₁ τ₂ U_asym s q₁ q₂ 0 0 i₁ i₂ =
      ∫ z₁ in (s 0 - τ₁ (i₁ + 1))..(s 0 - τ₁ i₁),
        ∫ z₂ in (s 1 - τ₂ (i₂ + 1))..(s 1 - τ₂ i₂),
          U_asym (toLp 2 ![z₁, z₂]) * (-z₁) ^ q₁ * (-z₂) ^ q₂ := by
  have h01 : ∀ (a b : ℝ) (g : ℝ → ℝ),
      (∫ z in (s 1 - b)..(s 1 - a), g (s 1 - z)) = ∫ t in a..b, g t := fun a b g ↦ by
    have h := intervalIntegral.integral_comp_sub_left g (s 1) (a := s 1 - b) (b := s 1 - a)
    simp only [sub_sub_cancel] at h
    exact h
  have h00 : ∀ (a b : ℝ) (g : ℝ → ℝ),
      (∫ z in (s 0 - b)..(s 0 - a), g (s 0 - z)) = ∫ t in a..b, g t := fun a b g ↦ by
    have h := intervalIntegral.integral_comp_sub_left g (s 0) (a := s 0 - b) (b := s 0 - a)
    simp only [sub_sub_cancel] at h
    exact h
  have hI₂ : ∀ t₁ : ℝ,
      (∫ t₂ in τ₂ i₂..τ₂ (i₂ + 1),
          U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ q₁ * (t₂ - s 1) ^ q₂ *
            (BSpline.basis τ₁ 0 i₁ t₁ * BSpline.basis τ₂ 0 i₂ t₂)) =
        ∫ z₂ in (s 1 - τ₂ (i₂ + 1))..(s 1 - τ₂ i₂),
          U_asym (s - toLp 2 ![t₁, s 1 - z₂]) * (t₁ - s 0) ^ q₁ * (-z₂) ^ q₂ *
            BSpline.basis τ₁ 0 i₁ t₁ := fun t₁ ↦ by
    have hcongr : ∫ t₂ in τ₂ i₂..τ₂ (i₂ + 1),
          U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ q₁ * (t₂ - s 1) ^ q₂ *
            (BSpline.basis τ₁ 0 i₁ t₁ * BSpline.basis τ₂ 0 i₂ t₂) =
        ∫ t₂ in τ₂ i₂..τ₂ (i₂ + 1),
          U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ q₁ * (t₂ - s 1) ^ q₂ *
            BSpline.basis τ₁ 0 i₁ t₁ :=
      intervalIntegral_congr_Ioo_sing (hτ₂ (Nat.le_succ i₂)) fun t₂ ht₂ ↦ by
        have hb : BSpline.basis τ₂ 0 i₂ t₂ = 1 := by
          rw [BSpline.basis_zero_apply]; exact ite_eq_left ⟨ht₂.1.le, ht₂.2⟩
        rw [hb, mul_one]
    rw [hcongr, ← h01 (τ₂ i₂) (τ₂ (i₂ + 1))
      (fun t₂ ↦ U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ q₁ * (t₂ - s 1) ^ q₂ *
        BSpline.basis τ₁ 0 i₁ t₁)]
    refine intervalIntegral.integral_congr fun z₂ _ ↦ ?_
    ring_nf
  have hI₁ : (∫ t₁ in τ₁ i₁..τ₁ (i₁ + 1), ∫ z₂ in (s 1 - τ₂ (i₂ + 1))..(s 1 - τ₂ i₂),
          U_asym (s - toLp 2 ![t₁, s 1 - z₂]) * (t₁ - s 0) ^ q₁ * (-z₂) ^ q₂ *
            BSpline.basis τ₁ 0 i₁ t₁) =
        ∫ t₁ in τ₁ i₁..τ₁ (i₁ + 1), ∫ z₂ in (s 1 - τ₂ (i₂ + 1))..(s 1 - τ₂ i₂),
          U_asym (s - toLp 2 ![t₁, s 1 - z₂]) * (t₁ - s 0) ^ q₁ * (-z₂) ^ q₂ :=
    intervalIntegral_congr_Ioo_sing (hτ₁ (Nat.le_succ i₁)) fun t₁ ht₁ ↦ by
      have hb : BSpline.basis τ₁ 0 i₁ t₁ = 1 := by
        rw [BSpline.basis_zero_apply]; exact ite_eq_left ⟨ht₁.1.le, ht₁.2⟩
      have heq : (fun z₂ : ℝ ↦ U_asym (s - toLp 2 ![t₁, s 1 - z₂]) * (t₁ - s 0) ^ q₁ *
            (-z₂) ^ q₂ * BSpline.basis τ₁ 0 i₁ t₁) =
          fun z₂ : ℝ ↦ U_asym (s - toLp 2 ![t₁, s 1 - z₂]) * (t₁ - s 0) ^ q₁ * (-z₂) ^ q₂ := by
        ext z₂; rw [hb, mul_one]
      rw [heq]
  rw [singularBSplineMoment_apply, show i₁ + 0 + 1 = i₁ + 1 by omega,
    show i₂ + 0 + 1 = i₂ + 1 by omega]
  simp_rw [hI₂]
  rw [hI₁, ← h00 (τ₁ i₁) (τ₁ (i₁ + 1))
    (fun t₁ ↦ ∫ z₂ in (s 1 - τ₂ (i₂ + 1))..(s 1 - τ₂ i₂),
      U_asym (s - toLp 2 ![t₁, s 1 - z₂]) * (t₁ - s 0) ^ q₁ * (-z₂) ^ q₂)]
  refine intervalIntegral.integral_congr fun z₁ _ ↦ intervalIntegral.integral_congr fun z₂ _ ↦ ?_
  have hpt : s - toLp 2 ![s 0 - z₁, s 1 - z₂] = toLp 2 ![z₁, z₂] := by
    ext j; fin_cases j <;> simp
  rw [hpt]
  ring_nf

/-- Shifted univariate Cox–de Boor linear-weight coefficient for degree reduction `r + 1 → r`,
indexed by monomial increment `m ∈ {0, 1}` and knot-shift `w ∈ {0, 1}`. -/
def singularMomentCoxCoeff (τ : ℕ → ℝ) (s : ℝ) (r k m w : ℕ) : ℝ :=
  if w = 0 then
    if τ (k + r + 1) = τ k then 0
    else (if m = 0 then s - τ k else 1) / (τ (k + r + 1) - τ k)
  else
    if τ (k + r + 2) = τ (k + 1) then 0
    else (if m = 0 then τ (k + r + 2) - s else -1) / (τ (k + r + 2) - τ (k + 1))

theorem singularMomentCoxCoeff_def (τ : ℕ → ℝ) (s : ℝ) (r k m w : ℕ) :
    singularMomentCoxCoeff τ s r k m w =
      (if w = 0 then
        if τ (k + r + 1) = τ k then 0
        else (if m = 0 then s - τ k else 1) / (τ (k + r + 1) - τ k)
      else
        if τ (k + r + 2) = τ (k + 1) then 0
        else (if m = 0 then τ (k + r + 2) - s else -1) / (τ (k + r + 2) - τ (k + 1))) := by rfl

private lemma basis_succ_linear_shifted (τ : ℕ → ℝ) (s : ℝ) (r k : ℕ) (t : ℝ) :
    BSpline.basis τ (r + 1) k t =
      ∑ w : Fin 2, ∑ m : Fin 2,
        singularMomentCoxCoeff τ s r k m.val w.val *
          ((t - s) ^ m.val * BSpline.basis τ r (k + w.val) t) := by
  rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one,
    add_zero, singularMomentCoxCoeff_def, ↓reduceIte, Nat.one_ne_zero]
  rw [BSpline.basis_succ_apply]
  congr 1
  · by_cases h : τ (k + r + 1) = τ k
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hid : (t - τ k) / (τ (k + r + 1) - τ k) =
          (s - τ k) / (τ (k + r + 1) - τ k) + (1 : ℝ) / (τ (k + r + 1) - τ k) * (t - s) := by
        ring
      rw [hid, add_mul]
      ring
  · by_cases h : τ (k + r + 2) = τ (k + 1)
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hid : (τ (k + r + 2) - t) / (τ (k + r + 2) - τ (k + 1)) =
          (τ (k + r + 2) - s) / (τ (k + r + 2) - τ (k + 1)) +
            ((-1 : ℝ) / (τ (k + r + 2) - τ (k + 1))) * (t - s) := by
        ring
      rw [hid, add_mul]
      ring

private lemma intervalIntegrable_finset_sum_sing {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b ∧
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx_int : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x s)
    obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert hx]
    exact ⟨hx_int.add hs_int, by rw [intervalIntegral.integral_add hx_int hs_int, hs_eq]⟩

private lemma intervalIntegral_extend_basis_mul {τ : ℕ → ℝ} (hτ : Monotone τ) (r j : ℕ)
    {a b : ℝ} (ha : a ≤ τ j) (hb : τ (j + r + 1) ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable (fun t ↦ g t * BSpline.basis τ r j t) volume a b) :
    (∫ t in a..b, g t * BSpline.basis τ r j t) =
      ∫ t in τ j..τ (j + r + 1), g t * BSpline.basis τ r j t := by
  have hj : τ j ≤ τ (j + r + 1) := hτ (by omega)
  have h1 : IntervalIntegrable (fun t ↦ g t * BSpline.basis τ r j t) volume a (τ j) :=
    hg.mono_set (Set.uIcc_subset_uIcc (left_mem_uIcc)
      ((Set.uIcc_of_le (ha.trans (hj.trans hb))).symm ▸ ⟨ha, hj.trans hb⟩))
  have h2 : IntervalIntegrable (fun t ↦ g t * BSpline.basis τ r j t) volume
      (τ j) (τ (j + r + 1)) :=
    hg.mono_set (by
      rw [Set.uIcc_of_le hj, Set.uIcc_of_le (ha.trans (hj.trans hb))]
      exact Set.Icc_subset_Icc ha hb)
  have h3 : IntervalIntegrable (fun t ↦ g t * BSpline.basis τ r j t) volume
      (τ (j + r + 1)) b :=
    hg.mono_set (Set.uIcc_subset_uIcc
      ((Set.uIcc_of_le (ha.trans (hj.trans hb))).symm ▸ ⟨ha.trans hj, hb⟩) right_mem_uIcc)
  have hz_left : (∫ t in a..τ j, g t * BSpline.basis τ r j t) = 0 := by
    rw [intervalIntegral_congr_Ioo_sing ha fun t ht ↦ by
      rw [BSpline.basis_eq_zero_of_lt hτ ht.2, mul_zero], intervalIntegral.integral_zero]
  have hz_right : (∫ t in τ (j + r + 1)..b, g t * BSpline.basis τ r j t) = 0 := by
    rw [intervalIntegral_congr_Ioo_sing hb fun t ht ↦ by
      rw [BSpline.basis_eq_zero_of_le hτ ht.1.le, mul_zero], intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2, hz_left, hz_right, zero_add, add_zero]

private lemma intervalIntegrable_congr_of_eq {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (h : ∀ t, f t = g t) :
    IntervalIntegrable g volume a b :=
  (funext h) ▸ hf

/-- **Exact tensor-product Cox–de Boor singular moment recurrence (, lines
599–600)**: for $r_1, r_2 \ge 0$, $I^{q_1, q_2}_{r_1 + 1, r_2 + 1}(k_1, k_2)$ equals the exact
$16$-term linear combination of lower-degree moments
$I^{q_1 + m_1, q_2 + m_2}_{r_1, r_2}(k_1 + w_1, k_2 + w_2)$ over
$(m_1, m_2, w_1, w_2) \in \{0, 1\}^4$. -/
theorem singularBSplineMoment_succ_succ_eq_sum {τ₁ τ₂ : ℕ → ℝ} (hτ₁ : Monotone τ₁)
    (hτ₂ : Monotone τ₂) (U_asym : ℝ² → ℝ) (s : ℝ²) (q₁ q₂ r₁ r₂ k₁ k₂ : ℕ)
    (hint₂ : ∀ (w₁ w₂ : Fin 2) (m₁ m₂ : Fin 2), ∀ t₁ ∈ Icc (τ₁ k₁) (τ₁ (k₁ + r₁ + 2)),
      IntervalIntegrable (fun t₂ ↦ U_asym (s - toLp 2 ![t₁, t₂]) *
        (t₁ - s 0) ^ (q₁ + m₁.val) * (t₂ - s 1) ^ (q₂ + m₂.val) *
        (BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁ * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂))
        volume (τ₂ k₂) (τ₂ (k₂ + r₂ + 2)))
    (hint₁ : ∀ (w₁ w₂ : Fin 2) (m₁ m₂ : Fin 2),
      IntervalIntegrable (fun t₁ ↦ ∫ t₂ in τ₂ k₂..τ₂ (k₂ + r₂ + 2),
        U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ (q₁ + m₁.val) *
          (t₂ - s 1) ^ (q₂ + m₂.val) *
          (BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁ * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂))
        volume (τ₁ k₁) (τ₁ (k₁ + r₁ + 2))) :
    singularBSplineMoment τ₁ τ₂ U_asym s q₁ q₂ (r₁ + 1) (r₂ + 1) k₁ k₂ =
      ∑ w₁ : Fin 2, ∑ m₁ : Fin 2, ∑ w₂ : Fin 2, ∑ m₂ : Fin 2,
        singularMomentCoxCoeff τ₁ (s 0) r₁ k₁ m₁.val w₁.val *
          singularMomentCoxCoeff τ₂ (s 1) r₂ k₂ m₂.val w₂.val *
          singularBSplineMoment τ₁ τ₂ U_asym s (q₁ + m₁.val) (q₂ + m₂.val) r₁ r₂
            (k₁ + w₁.val) (k₂ + w₂.val) := by
  let K₁ := τ₁ (k₁ + r₁ + 2)
  let K₂ := τ₂ (k₂ + r₂ + 2)
  have hk₁_le : τ₁ k₁ ≤ K₁ := hτ₁ (by omega)
  have hk₂_le : τ₂ k₂ ≤ K₂ := hτ₂ (by omega)
  let term : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ → ℝ → ℝ :=
    fun w₁ m₁ w₂ m₂ t₁ t₂ ↦
      singularMomentCoxCoeff τ₁ (s 0) r₁ k₁ m₁.val w₁.val *
        singularMomentCoxCoeff τ₂ (s 1) r₂ k₂ m₂.val w₂.val *
        (U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ (q₁ + m₁.val) *
          (t₂ - s 1) ^ (q₂ + m₂.val) *
          (BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁ * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂))
  have hpt : ∀ t₁ t₂ : ℝ,
      U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ q₁ * (t₂ - s 1) ^ q₂ *
          (BSpline.basis τ₁ (r₁ + 1) k₁ t₁ * BSpline.basis τ₂ (r₂ + 1) k₂ t₂) =
        ∑ w₁ : Fin 2, ∑ m₁ : Fin 2, ∑ w₂ : Fin 2, ∑ m₂ : Fin 2, term w₁ m₁ w₂ m₂ t₁ t₂ := by
    intro t₁ t₂
    rw [basis_succ_linear_shifted τ₁ (s 0) r₁ k₁ t₁,
      basis_succ_linear_shifted τ₂ (s 1) r₂ k₂ t₂]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, term, pow_zero, pow_one, add_zero]
    ring
  have hinner_eq : ∀ t₁ ∈ Icc (τ₁ k₁) K₁,
      (∫ t₂ in τ₂ k₂..K₂,
          U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ q₁ * (t₂ - s 1) ^ q₂ *
            (BSpline.basis τ₁ (r₁ + 1) k₁ t₁ * BSpline.basis τ₂ (r₂ + 1) k₂ t₂)) =
        ∑ w₁ : Fin 2, ∑ m₁ : Fin 2, ∑ w₂ : Fin 2, ∑ m₂ : Fin 2,
          ∫ t₂ in τ₂ k₂..K₂, term w₁ m₁ w₂ m₂ t₁ t₂ := fun t₁ ht₁ ↦ by
    have hcon : (∫ t₂ in τ₂ k₂..K₂,
          U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ q₁ * (t₂ - s 1) ^ q₂ *
            (BSpline.basis τ₁ (r₁ + 1) k₁ t₁ * BSpline.basis τ₂ (r₂ + 1) k₂ t₂)) =
        ∫ t₂ in τ₂ k₂..K₂,
          ∑ w₁ : Fin 2, ∑ m₁ : Fin 2, ∑ w₂ : Fin 2, ∑ m₂ : Fin 2, term w₁ m₁ w₂ m₂ t₁ t₂ :=
      intervalIntegral.integral_congr fun t₂ _ ↦ hpt t₁ t₂
    rw [hcon]
    have hi_term : ∀ w₁ m₁ w₂ m₂ : Fin 2,
        IntervalIntegrable (fun t₂ ↦ term w₁ m₁ w₂ m₂ t₁ t₂) volume (τ₂ k₂) K₂ :=
      fun w₁ m₁ w₂ m₂ ↦
        (hint₂ w₁ w₂ m₁ m₂ t₁ ht₁).const_mul
          (singularMomentCoxCoeff τ₁ (s 0) r₁ k₁ m₁.val w₁.val *
            singularMomentCoxCoeff τ₂ (s 1) r₂ k₂ m₂.val w₂.val)
    have h4 (w₁ m₁ w₂ : Fin 2) := intervalIntegrable_finset_sum_sing (Finset.univ : Finset (Fin 2))
      (fun m₂ t₂ ↦ term w₁ m₁ w₂ m₂ t₁ t₂) (τ₂ k₂) K₂ fun m₂ _ ↦ hi_term w₁ m₁ w₂ m₂
    have h3 (w₁ m₁ : Fin 2) := intervalIntegrable_finset_sum_sing (Finset.univ : Finset (Fin 2))
      (fun w₂ t₂ ↦ ∑ m₂ : Fin 2, term w₁ m₁ w₂ m₂ t₁ t₂) (τ₂ k₂) K₂ fun w₂ _ ↦ (h4 w₁ m₁ w₂).1
    have h2 (w₁ : Fin 2) := intervalIntegrable_finset_sum_sing (Finset.univ : Finset (Fin 2))
      (fun m₁ t₂ ↦ ∑ w₂ : Fin 2, ∑ m₂ : Fin 2, term w₁ m₁ w₂ m₂ t₁ t₂) (τ₂ k₂) K₂
      fun m₁ _ ↦ (h3 w₁ m₁).1
    have h1 := intervalIntegrable_finset_sum_sing (Finset.univ : Finset (Fin 2))
      (fun w₁ t₂ ↦ ∑ m₁ : Fin 2, ∑ w₂ : Fin 2, ∑ m₂ : Fin 2, term w₁ m₁ w₂ m₂ t₁ t₂) (τ₂ k₂) K₂
      fun w₁ _ ↦ (h2 w₁).1
    rw [h1.2]
    refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
    rw [(h2 w₁).2]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [(h3 w₁ m₁).2]
    refine Finset.sum_congr rfl fun w₂ _ ↦ (h4 w₁ m₁ w₂).2
  have houter_congr : (∫ t₁ in τ₁ k₁..K₁, ∫ t₂ in τ₂ k₂..K₂,
        U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ q₁ * (t₂ - s 1) ^ q₂ *
          (BSpline.basis τ₁ (r₁ + 1) k₁ t₁ * BSpline.basis τ₂ (r₂ + 1) k₂ t₂)) =
      ∫ t₁ in τ₁ k₁..K₁,
        ∑ w₁ : Fin 2, ∑ m₁ : Fin 2, ∑ w₂ : Fin 2, ∑ m₂ : Fin 2,
          ∫ t₂ in τ₂ k₂..K₂, term w₁ m₁ w₂ m₂ t₁ t₂ := by
    refine intervalIntegral.integral_congr fun t₁ ht₁ ↦ ?_
    rw [uIcc_of_le hk₁_le] at ht₁
    exact hinner_eq t₁ ht₁
  have houter_int : ∀ w₁ m₁ w₂ m₂ : Fin 2,
      IntervalIntegrable (fun t₁ ↦ ∫ t₂ in τ₂ k₂..K₂, term w₁ m₁ w₂ m₂ t₁ t₂)
        volume (τ₁ k₁) K₁ := fun w₁ m₁ w₂ m₂ ↦ by
    have hfun : (fun t₁ ↦ ∫ t₂ in τ₂ k₂..K₂, term w₁ m₁ w₂ m₂ t₁ t₂) = fun t₁ ↦
        singularMomentCoxCoeff τ₁ (s 0) r₁ k₁ m₁.val w₁.val *
          singularMomentCoxCoeff τ₂ (s 1) r₂ k₂ m₂.val w₂.val *
          (∫ t₂ in τ₂ k₂..K₂, U_asym (s - toLp 2 ![t₁, t₂]) *
            (t₁ - s 0) ^ (q₁ + m₁.val) * (t₂ - s 1) ^ (q₂ + m₂.val) *
            (BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁ * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂)) := by
      ext t₁; dsimp only [term]; rw [intervalIntegral.integral_const_mul]
    rw [hfun]
    exact (hint₁ w₁ w₂ m₁ m₂).const_mul _
  have H4 (w₁ m₁ w₂ : Fin 2) := intervalIntegrable_finset_sum_sing (Finset.univ : Finset (Fin 2))
    (fun m₂ t₁ ↦ ∫ t₂ in τ₂ k₂..K₂, term w₁ m₁ w₂ m₂ t₁ t₂) (τ₁ k₁) K₁
    fun m₂ _ ↦ houter_int w₁ m₁ w₂ m₂
  have H3 (w₁ m₁ : Fin 2) := intervalIntegrable_finset_sum_sing (Finset.univ : Finset (Fin 2))
    (fun w₂ t₁ ↦ ∑ m₂ : Fin 2, ∫ t₂ in τ₂ k₂..K₂, term w₁ m₁ w₂ m₂ t₁ t₂) (τ₁ k₁) K₁
    fun w₂ _ ↦ (H4 w₁ m₁ w₂).1
  have H2 (w₁ : Fin 2) := intervalIntegrable_finset_sum_sing (Finset.univ : Finset (Fin 2))
    (fun m₁ t₁ ↦ ∑ w₂ : Fin 2, ∑ m₂ : Fin 2, ∫ t₂ in τ₂ k₂..K₂, term w₁ m₁ w₂ m₂ t₁ t₂)
    (τ₁ k₁) K₁ fun m₁ _ ↦ (H3 w₁ m₁).1
  have H1 := intervalIntegrable_finset_sum_sing (Finset.univ : Finset (Fin 2))
    (fun w₁ t₁ ↦ ∑ m₁ : Fin 2, ∑ w₂ : Fin 2, ∑ m₂ : Fin 2,
      ∫ t₂ in τ₂ k₂..K₂, term w₁ m₁ w₂ m₂ t₁ t₂) (τ₁ k₁) K₁ fun w₁ _ ↦ (H2 w₁).1
  rw [singularBSplineMoment_apply, show k₁ + (r₁ + 1) + 1 = k₁ + r₁ + 2 by omega,
    show k₂ + (r₂ + 1) + 1 = k₂ + r₂ + 2 by omega]
  change (∫ t₁ in τ₁ k₁..K₁, ∫ t₂ in τ₂ k₂..K₂, _) = _
  rw [houter_congr, H1.2]
  refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
  rw [(H2 w₁).2]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [(H3 w₁ m₁).2]
  refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
  rw [(H4 w₁ m₁ w₂).2]
  refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
  have hterm_eq : (∫ t₁ in τ₁ k₁..K₁, ∫ t₂ in τ₂ k₂..K₂, term w₁ m₁ w₂ m₂ t₁ t₂) =
      singularMomentCoxCoeff τ₁ (s 0) r₁ k₁ m₁.val w₁.val *
        singularMomentCoxCoeff τ₂ (s 1) r₂ k₂ m₂.val w₂.val *
        (∫ t₁ in τ₁ k₁..K₁, ∫ t₂ in τ₂ k₂..K₂,
          U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ (q₁ + m₁.val) *
            (t₂ - s 1) ^ (q₂ + m₂.val) *
            (BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁ * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂)) := by
    have hfun : (fun t₁ ↦ ∫ t₂ in τ₂ k₂..K₂, term w₁ m₁ w₂ m₂ t₁ t₂) = fun t₁ ↦
        singularMomentCoxCoeff τ₁ (s 0) r₁ k₁ m₁.val w₁.val *
          singularMomentCoxCoeff τ₂ (s 1) r₂ k₂ m₂.val w₂.val *
          (∫ t₂ in τ₂ k₂..K₂, U_asym (s - toLp 2 ![t₁, t₂]) *
            (t₁ - s 0) ^ (q₁ + m₁.val) * (t₂ - s 1) ^ (q₂ + m₂.val) *
            (BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁ * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂)) := by
      ext t₁; dsimp only [term]; rw [intervalIntegral.integral_const_mul]
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hterm_eq]
  congr 1
  have h2_restrict : ∀ t₁ ∈ Icc (τ₁ k₁) K₁,
      (∫ t₂ in τ₂ k₂..K₂, U_asym (s - toLp 2 ![t₁, t₂]) *
          (t₁ - s 0) ^ (q₁ + m₁.val) * (t₂ - s 1) ^ (q₂ + m₂.val) *
          (BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁ * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂)) =
        (∫ t₂ in τ₂ (k₂ + w₂.val)..τ₂ ((k₂ + w₂.val) + r₂ + 1),
          U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ (q₁ + m₁.val) *
            (t₂ - s 1) ^ (q₂ + m₂.val) *
            (BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁ * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂)) :=
    fun t₁ ht₁ ↦ by
      have ha₂ : τ₂ k₂ ≤ τ₂ (k₂ + w₂.val) := hτ₂ (by omega)
      have hb₂ : τ₂ ((k₂ + w₂.val) + r₂ + 1) ≤ K₂ := hτ₂ (by have := w₂.isLt; omega)
      let g₂ : ℝ → ℝ := fun t₂ ↦
        U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ (q₁ + m₁.val) *
          (t₂ - s 1) ^ (q₂ + m₂.val) * BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁
      have hre : ∀ t₂, U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ (q₁ + m₁.val) *
            (t₂ - s 1) ^ (q₂ + m₂.val) *
            (BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁ * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂) =
          g₂ t₂ * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂ := fun t₂ ↦ by
        dsimp only [g₂]; ring
      simp_rw [hre]
      exact intervalIntegral_extend_basis_mul hτ₂ r₂ (k₂ + w₂.val) ha₂ hb₂
        (intervalIntegrable_congr_of_eq (hint₂ w₁ w₂ m₁ m₂ t₁ ht₁) hre)
  have h1_congr : (∫ t₁ in τ₁ k₁..K₁, ∫ t₂ in τ₂ k₂..K₂,
        U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ (q₁ + m₁.val) *
          (t₂ - s 1) ^ (q₂ + m₂.val) *
          (BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁ * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂)) =
      ∫ t₁ in τ₁ k₁..K₁, ∫ t₂ in τ₂ (k₂ + w₂.val)..τ₂ ((k₂ + w₂.val) + r₂ + 1),
        U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ (q₁ + m₁.val) *
          (t₂ - s 1) ^ (q₂ + m₂.val) *
          (BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁ * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂) :=
    intervalIntegral.integral_congr fun t₁ ht₁ ↦ by
      rw [uIcc_of_le hk₁_le] at ht₁
      exact h2_restrict t₁ ht₁
  rw [h1_congr, singularBSplineMoment_apply]
  have h1_factor : ∀ t₁, (∫ t₂ in τ₂ (k₂ + w₂.val)..τ₂ ((k₂ + w₂.val) + r₂ + 1),
        U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ (q₁ + m₁.val) *
          (t₂ - s 1) ^ (q₂ + m₂.val) *
          (BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁ * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂)) =
      (∫ t₂ in τ₂ (k₂ + w₂.val)..τ₂ ((k₂ + w₂.val) + r₂ + 1),
          U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ (q₁ + m₁.val) *
            (t₂ - s 1) ^ (q₂ + m₂.val) * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂) *
          BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁ := fun t₁ ↦ by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t₂ _ ↦ by ring
  have h1_int_ext : IntervalIntegrable
      (fun t₁ ↦ (∫ t₂ in τ₂ (k₂ + w₂.val)..τ₂ ((k₂ + w₂.val) + r₂ + 1),
          U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ (q₁ + m₁.val) *
            (t₂ - s 1) ^ (q₂ + m₂.val) * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂) *
          BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁)
      volume (τ₁ k₁) K₁ := by
    have hfun : (fun t₁ ↦ (∫ t₂ in τ₂ (k₂ + w₂.val)..τ₂ ((k₂ + w₂.val) + r₂ + 1),
          U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ (q₁ + m₁.val) *
            (t₂ - s 1) ^ (q₂ + m₂.val) * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂) *
          BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁) =
        fun t₁ ↦ ∫ t₂ in τ₂ (k₂ + w₂.val)..τ₂ ((k₂ + w₂.val) + r₂ + 1),
          U_asym (s - toLp 2 ![t₁, t₂]) * (t₁ - s 0) ^ (q₁ + m₁.val) *
            (t₂ - s 1) ^ (q₂ + m₂.val) *
            (BSpline.basis τ₁ r₁ (k₁ + w₁.val) t₁ * BSpline.basis τ₂ r₂ (k₂ + w₂.val) t₂) := by
      ext t₁; exact (h1_factor t₁).symm
    rw [hfun]
    refine (hint₁ w₁ w₂ m₁ m₂).congr_ae ?_
    exact (ae_restrict_mem measurableSet_uIoc).mono fun t₁ ht₁ ↦ by
      rw [uIoc_of_le hk₁_le] at ht₁
      exact h2_restrict t₁ ⟨ht₁.1.le, ht₁.2⟩
  simp_rw [h1_factor]
  exact intervalIntegral_extend_basis_mul hτ₁ r₁ (k₁ + w₁.val) (hτ₁ (by omega))
    (hτ₁ (by have := w₁.isLt; omega)) h1_int_ext

/-! ### 2. Singular Quadrature Error Estimates (`err_sing`, `est1`, `est2`, and $m = 1$) -/

private lemma measurable_coord_sing (i : Fin 2) : Measurable (fun t : ℝ² ↦ t i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable

private lemma measurable_tensor_basis_sing (k₁ k₂ : ℕ → ℝ) (d₁ d₂ j₁ j₂ : ℕ) :
    Measurable (fun t : ℝ² ↦ BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)) :=
  ((BSpline.measurable_basis k₁ d₁ j₁).comp (measurable_coord_sing 0)).mul
    ((BSpline.measurable_basis k₂ d₂ j₂).comp (measurable_coord_sing 1))

private lemma abs_tensor_basis_le_one_sing {k₁ k₂ : ℕ → ℝ} (hk₁ : Monotone k₁)
    (hk₂ : Monotone k₂) (d₁ d₂ j₁ j₂ : ℕ) (t : ℝ²) :
    |BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)| ≤ 1 := by
  have h1 := BSpline.basis_nonneg hk₁ d₁ j₁ (t 0)
  have h2 := BSpline.basis_nonneg hk₂ d₂ j₂ (t 1)
  have u1 := BSpline.basis_le_one hk₁ d₁ j₁ (t 0)
  have u2 := BSpline.basis_le_one hk₂ d₂ j₂ (t 1)
  rw [abs_of_nonneg (mul_nonneg h1 h2)]; nlinarith

/-- **Singular quadrature error decomposition ( and triangle inequality)**:
on the support rectangle $R_{\mathbf{j}}$ of $\hat{B}_{\mathbf{j}, \mathbf{d}}$,
if $|g - \sigma_g| \le E_g$ on $R_{\mathbf{j}}$ and
$|U_{\mathbf{s}}^m(\mathbf{s} - \mathbf{t}) - U(\mathbf{s}, \mathbf{t})|$ and $|U|$
are integrable against $\hat{B}_{\mathbf{j}, \mathbf{d}}$ on $R_{\mathbf{j}}$, then
$$\left|\int_{R_{\mathbf{j}}} U_{\mathbf{s}}^m(\mathbf{s}-\mathbf{t}) \hat{B}_{\mathbf{j},
\mathbf{d}}(\mathbf{t}) (g(\mathbf{t}) - \sigma_g(\mathbf{t}))\, d\mathbf{t}\right| \le
E_g \left(\int_{R_{\mathbf{j}}} |U(\mathbf{s}, \mathbf{t})| \hat{B}_{\mathbf{j}, \mathbf{d}}
(\mathbf{t})\, d\mathbf{t} + \int_{R_{\mathbf{j}}} |U_{\mathbf{s}}^m(\mathbf{s}-\mathbf{t}) -
U(\mathbf{s}, \mathbf{t})| \hat{B}_{\mathbf{j}, \mathbf{d}}(\mathbf{t})\, d\mathbf{t}\right).$$ -/
theorem abs_singular_quadrature_sub_le {k₁ k₂ : ℕ → ℝ} (hk₁ : Monotone k₁) (hk₂ : Monotone k₂)
    (d₁ d₂ j₁ j₂ : ℕ) {U U_asym_diff_arg g σ_g : ℝ² → ℝ} {E_g : ℝ}
    (hg_int : IntegrableOn
      (fun t : ℝ² ↦ U_asym_diff_arg t *
        (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)) * g t)
      (paramRect (k₁ j₁) (k₂ j₂) (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)) volume)
    (hσ_int : IntegrableOn
      (fun t : ℝ² ↦ U_asym_diff_arg t *
        (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)) * σ_g t)
      (paramRect (k₁ j₁) (k₂ j₂) (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)) volume)
    (hU_int : IntegrableOn
      (fun t : ℝ² ↦ |U t| * (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)))
      (paramRect (k₁ j₁) (k₂ j₂) (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)) volume)
    (hdiff_int : IntegrableOn
      (fun t : ℝ² ↦ |U_asym_diff_arg t - U t| *
        (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)))
      (paramRect (k₁ j₁) (k₂ j₂) (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)) volume)
    (herr : ∀ t ∈ paramRect (k₁ j₁) (k₂ j₂)
      (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂), |g t - σ_g t| ≤ E_g) :
    let R_j := paramRect (k₁ j₁) (k₂ j₂)
      (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)
    let B := fun t : ℝ² ↦ BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)
    |(∫ t in R_j, U_asym_diff_arg t * B t * g t) -
        (∫ t in R_j, U_asym_diff_arg t * B t * σ_g t)| ≤
      E_g * ((∫ t in R_j, |U t| * B t) + ∫ t in R_j, |U_asym_diff_arg t - U t| * B t) := by
  intro R_j B
  have hB_nonneg : ∀ t : ℝ², 0 ≤ B t := fun t ↦
    mul_nonneg (BSpline.basis_nonneg hk₁ d₁ j₁ (t 0)) (BSpline.basis_nonneg hk₂ d₂ j₂ (t 1))
  have hsub_eq : (∫ t in R_j, U_asym_diff_arg t * B t * g t) -
        (∫ t in R_j, U_asym_diff_arg t * B t * σ_g t) =
      ∫ t in R_j, U_asym_diff_arg t * B t * (g t - σ_g t) := by
    rw [← integral_sub hg_int hσ_int]
    exact setIntegral_congr_fun (measurableSet_paramRect _ _ _ _) fun t _ ↦ by ring
  have hnorm_int : IntegrableOn (fun t ↦ |U_asym_diff_arg t * B t * (g t - σ_g t)|) R_j volume := by
    have heq : (fun t ↦ |U_asym_diff_arg t * B t * (g t - σ_g t)|) =
        fun t ↦ ‖U_asym_diff_arg t * B t * g t - U_asym_diff_arg t * B t * σ_g t‖ := by
      ext t; rw [Real.norm_eq_abs, ← mul_sub]
    rw [heq]; exact (hg_int.sub hσ_int).norm
  have hrhs_int : IntegrableOn
      (fun t ↦ E_g * (|U t| * B t + |U_asym_diff_arg t - U t| * B t)) R_j volume :=
    (hU_int.add hdiff_int).const_mul E_g
  rw [hsub_eq]
  calc |∫ t in R_j, U_asym_diff_arg t * B t * (g t - σ_g t)|
      ≤ ∫ t in R_j, |U_asym_diff_arg t * B t * (g t - σ_g t)| := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun t ↦ U_asym_diff_arg t * B t * (g t - σ_g t)) (μ := volume.restrict R_j)
    _ ≤ ∫ t in R_j, E_g * (|U t| * B t + |U_asym_diff_arg t - U t| * B t) := by
        refine integral_mono_ae hnorm_int hrhs_int ?_
        filter_upwards [ae_restrict_mem (measurableSet_paramRect _ _ _ _)] with t ht
        have htri : |U_asym_diff_arg t| ≤ |U t| + |U_asym_diff_arg t - U t| := by
          have h := abs_add_le (U t) (U_asym_diff_arg t - U t)
          simpa only [add_sub_cancel] using h
        rw [abs_mul, abs_mul, abs_of_nonneg (hB_nonneg t)]
        calc |U_asym_diff_arg t| * B t * |g t - σ_g t|
            ≤ (|U t| + |U_asym_diff_arg t - U t|) * B t * E_g :=
              mul_le_mul (mul_le_mul_of_nonneg_right htri (hB_nonneg t)) (herr t ht)
                (abs_nonneg _) (mul_nonneg (by positivity) (hB_nonneg t))
          _ = E_g * (|U t| * B t + |U_asym_diff_arg t - U t| * B t) := by ring
    _ = E_g * ((∫ t in R_j, |U t| * B t) + ∫ t in R_j, |U_asym_diff_arg t - U t| * B t) := by
        rw [integral_const_mul, integral_add hU_int hdiff_int]

/-- **First singular integral estimate (, lines 614–616)**: on any regular patch
`IsRegularPatch F`, both $\int_{R_{\mathbf{j}}} |U_{\mathrm{SL}}(\mathbf{s}, \mathbf{t})|
\hat{B}_{\mathbf{j}, \mathbf{d}}(\mathbf{t})\, d\mathbf{t}$ and
$\int_{R_{\mathbf{j}}} |U_{\mathrm{DL}}(\mathbf{s}, \mathbf{t})|
\hat{B}_{\mathbf{j}, \mathbf{d}}(\mathbf{t})\, d\mathbf{t}$ are bounded by $C_2 \max\{H_1, H_2\}$
uniformly over subrectangles $R_{\mathbf{j}} \subseteq D$ and $\mathbf{s} \in R_{\mathbf{j}}$. -/
theorem singular_selfKernel_bspline_integral_le {F : ℝ² → ℝ³} (hF : IsRegularPatch F) :
    ∃ C₂ > 0, ∀ {k₁ k₂ : ℕ → ℝ}, Monotone k₁ → Monotone k₂ →
      ∀ (d₁ d₂ j₁ j₂ : ℕ),
      paramRect (k₁ j₁) (k₂ j₂)
          (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂) ⊆ unitSquare →
      ∀ s ∈ paramRect (k₁ j₁) (k₂ j₂)
          (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂),
        let R_j := paramRect (k₁ j₁) (k₂ j₂)
          (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)
        let B := fun t : ℝ² ↦ BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)
        let H₁ := k₁ (j₁ + d₁ + 1) - k₁ j₁
        let H₂ := k₂ (j₂ + d₂ + 1) - k₂ j₂
        IntegrableOn (fun t ↦ |singleLayerSelfKernel F s t| * B t) R_j volume ∧
        IntegrableOn (fun t ↦ |doubleLayerSelfKernel F s t| * B t) R_j volume ∧
        (∫ t in R_j, |singleLayerSelfKernel F s t| * B t) ≤ C₂ * max H₁ H₂ ∧
        (∫ t in R_j, |doubleLayerSelfKernel F s t| * B t) ≤ C₂ * max H₁ H₂ := by
  obtain ⟨C₂, hC₂_pos, hprop2⟩ := prop2_singular_integral_bound hF
  refine ⟨C₂, hC₂_pos, fun {k₁ k₂} hk₁ hk₂ d₁ d₂ j₁ j₂ hR_sub s hsR ↦ ?_⟩
  let H₁ := k₁ (j₁ + d₁ + 1) - k₁ j₁
  let H₂ := k₂ (j₂ + d₂ + 1) - k₂ j₂
  let R_j := paramRect (k₁ j₁) (k₂ j₂) H₁ H₂
  let B := fun t : ℝ² ↦ BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)
  have hH₁ : 0 ≤ H₁ := sub_nonneg.mpr (hk₁ (by omega))
  have hH₂ : 0 ≤ H₂ := sub_nonneg.mpr (hk₂ (by omega))
  have hsD : s ∈ unitSquare := hR_sub hsR
  have hB_meas := measurable_tensor_basis_sing k₁ k₂ d₁ d₂ j₁ j₂
  have hB_nn : ∀ t : ℝ², 0 ≤ B t := fun t ↦
    mul_nonneg (BSpline.basis_nonneg hk₁ d₁ j₁ (t 0)) (BSpline.basis_nonneg hk₂ d₂ j₂ (t 1))
  have hB_le1 : ∀ t : ℝ², B t ≤ 1 := fun t ↦ by
    have h1 := BSpline.basis_le_one hk₁ d₁ j₁ (t 0)
    have h2 := BSpline.basis_le_one hk₂ d₂ j₂ (t 1)
    nlinarith [BSpline.basis_nonneg hk₁ d₁ j₁ (t 0), BSpline.basis_nonneg hk₂ d₂ j₂ (t 1)]
  have hSL_abs := integrableOn_abs_singleLayerSelfKernel hF hR_sub hsD
  have hDL_abs := integrableOn_abs_doubleLayerSelfKernel hF hR_sub hsD
  have hSL_B : IntegrableOn (fun t ↦ |singleLayerSelfKernel F s t| * B t) R_j volume :=
    hSL_abs.mono' (hSL_abs.aestronglyMeasurable.mul hB_meas.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hB_nn t)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hB_le1 t))
  have hDL_B : IntegrableOn (fun t ↦ |doubleLayerSelfKernel F s t| * B t) R_j volume :=
    hDL_abs.mono' (hDL_abs.aestronglyMeasurable.mul hB_meas.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hB_nn t)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hB_le1 t))
  obtain ⟨hbound_sl, hbound_dl⟩ := hprop2 (k₁ j₁) (k₂ j₂) H₁ H₂ hH₁ hH₂ hR_sub s hsR
  refine ⟨hSL_B, hDL_B, ?_, ?_⟩
  · exact (setIntegral_mono_on hSL_B hSL_abs (measurableSet_paramRect _ _ _ _) fun t _ ↦
      mul_le_of_le_one_right (abs_nonneg _) (hB_le1 t)).trans hbound_sl
  · exact (setIntegral_mono_on hDL_B hDL_abs (measurableSet_paramRect _ _ _ _) fun t _ ↦
      mul_le_of_le_one_right (abs_nonneg _) (hB_le1 t)).trans hbound_dl

/-- **Second singular integral estimate (, lines 620–625)**: whenever the $m$-term
asymptotic expansion satisfies $|U_{\mathbf{s}}^m(\mathbf{s} - \mathbf{t}) - U(\mathbf{s},
\mathbf{t})| \le C_3 (\max\{H_1, H_2\})^{m - 1} / m!$ a.e. on $R_{\mathbf{j}}$, multiplying by
$\hat{B}_{\mathbf{j}, \mathbf{d}}(\mathbf{t})$ and integrating over $R_{\mathbf{j}}$ gains a
factor $H_1 H_2 / ((d_1 + 1)(d_2 + 1)) \le (\max\{H_1, H_2\})^2 / ((d_1 + 1)(d_2 + 1))$, yielding
$\le C_3 H_1 H_2 (\max\{H_1, H_2\})^{m - 1} / (m! (d_1 + 1)(d_2 + 1))$ (a one-power improvement
over `\eqref{est2}`, which writes $(\max\{H_1, H_2\})^m$). -/
theorem singular_asym_tail_bspline_integral_le {k₁ k₂ : ℕ → ℝ} (hk₁ : Monotone k₁)
    (hk₂ : Monotone k₂) (d₁ d₂ j₁ j₂ m : ℕ) {U U_asym_diff_arg : ℝ² → ℝ} {C₃ : ℝ}
    (hdiff_int : IntegrableOn
      (fun t : ℝ² ↦ |U_asym_diff_arg t - U t| *
        (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)))
      (paramRect (k₁ j₁) (k₂ j₂) (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)) volume)
    (htail : ∀ t ∈ paramRect (k₁ j₁) (k₂ j₂)
        (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂),
      |U_asym_diff_arg t - U t| ≤
        C₃ * (max (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)) ^ (m - 1) /
          (Nat.factorial m : ℝ)) :
    let H₁ := k₁ (j₁ + d₁ + 1) - k₁ j₁
    let H₂ := k₂ (j₂ + d₂ + 1) - k₂ j₂
    let R_j := paramRect (k₁ j₁) (k₂ j₂) H₁ H₂
    let B := fun t : ℝ² ↦ BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)
    (∫ t in R_j, |U_asym_diff_arg t - U t| * B t) ≤
      C₃ * (H₁ * H₂ * (max H₁ H₂) ^ (m - 1)) /
        ((Nat.factorial m : ℝ) * (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) := by
  intro H₁ H₂ R_j B
  let M_tail := C₃ * (max H₁ H₂) ^ (m - 1) / (Nat.factorial m : ℝ)
  have hB_nn : ∀ t : ℝ², 0 ≤ B t := fun t ↦
    mul_nonneg (BSpline.basis_nonneg hk₁ d₁ j₁ (t 0)) (BSpline.basis_nonneg hk₂ d₂ j₂ (t 1))
  have hB_int : IntegrableOn B R_j volume := by
    refine volume.integrableOn_of_bounded (isCompact_paramRect _ _ _ _).measure_lt_top.ne
      (measurable_tensor_basis_sing k₁ k₂ d₁ d₂ j₁ j₂).aestronglyMeasurable (M := 1) ?_
    exact (ae_restrict_mem (measurableSet_paramRect _ _ _ _)).mono fun t _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_tensor_basis_le_one_sing hk₁ hk₂ d₁ d₂ j₁ j₂ t
  calc (∫ t in R_j, |U_asym_diff_arg t - U t| * B t)
      ≤ ∫ t in R_j, M_tail * B t := by
        refine setIntegral_mono_on hdiff_int (hB_int.const_mul M_tail)
          (measurableSet_paramRect _ _ _ _) fun t ht ↦ ?_
        exact mul_le_mul_of_nonneg_right (htail t ht) (hB_nn t)
    _ = M_tail * ((H₁ * H₂) / (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) := by
        rw [integral_const_mul, integral_tensor_bspline_paramRect hk₁ hk₂ d₁ d₂ j₁ j₂]
    _ = C₃ * (H₁ * H₂ * (max H₁ H₂) ^ (m - 1)) /
          ((Nat.factorial m : ℝ) * (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) := by
        dsimp only [M_tail]; ring

/-- **Standard `\eqref{est2}` power form**: when $m \ge 1$ and $\min\{H_1, H_2\} \le 1$ (e.g., for
$R_{\mathbf{j}} \subseteq [0, 1]^2$), `singular_asym_tail_bspline_integral_le` yields the exact
`(\max\{H_1, H_2\})^m` bound displayed in `\eqref{est2}` (line 624). -/
theorem singular_asym_tail_bspline_integral_le_pow {k₁ k₂ : ℕ → ℝ} (hk₁ : Monotone k₁)
    (hk₂ : Monotone k₂) (d₁ d₂ j₁ j₂ m : ℕ) (hm : 1 ≤ m) {U U_asym_diff_arg : ℝ² → ℝ}
    {C₃ : ℝ} (hC₃ : 0 ≤ C₃)
    (hH_min : min (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂) ≤ 1)
    (hdiff_int : IntegrableOn
      (fun t : ℝ² ↦ |U_asym_diff_arg t - U t| *
        (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)))
      (paramRect (k₁ j₁) (k₂ j₂) (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)) volume)
    (htail : ∀ t ∈ paramRect (k₁ j₁) (k₂ j₂)
        (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂),
      |U_asym_diff_arg t - U t| ≤
        C₃ * (max (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)) ^ (m - 1) /
          (Nat.factorial m : ℝ)) :
    let H₁ := k₁ (j₁ + d₁ + 1) - k₁ j₁
    let H₂ := k₂ (j₂ + d₂ + 1) - k₂ j₂
    let R_j := paramRect (k₁ j₁) (k₂ j₂) H₁ H₂
    let B := fun t : ℝ² ↦ BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)
    (∫ t in R_j, |U_asym_diff_arg t - U t| * B t) ≤
      C₃ * (max H₁ H₂) ^ m /
        ((Nat.factorial m : ℝ) * (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) := by
  intro H₁ H₂ R_j B
  refine (singular_asym_tail_bspline_integral_le hk₁ hk₂ d₁ d₂ j₁ j₂ m hdiff_int htail).trans ?_
  have hH₁ : 0 ≤ H₁ := sub_nonneg.mpr (hk₁ (by omega))
  have h12 : H₁ * H₂ * (max H₁ H₂) ^ (m - 1) ≤ (max H₁ H₂) ^ m := by
    have hm1 : H₁ * H₂ ≤ max H₁ H₂ := by
      have hprod : min H₁ H₂ * max H₁ H₂ = H₁ * H₂ := min_mul_max H₁ H₂
      rw [← hprod]
      exact mul_le_of_le_one_left (le_trans hH₁ (le_max_left H₁ H₂)) hH_min
    have hmul := mul_le_mul_of_nonneg_right hm1
      (pow_nonneg (le_trans hH₁ (le_max_left H₁ H₂)) (m - 1))
    rwa [← pow_succ', show m - 1 + 1 = m by omega] at hmul
  have hdenom : 0 < (Nat.factorial m : ℝ) * (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ)) := by
    have hfac : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
    positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h12 hC₃) hdenom.le

private lemma integrableOn_mul_bounded_of_integrableOn {U h B : ℝ² → ℝ}
    {a₁ a₂ H₁ H₂ M : ℝ}
    (hU : IntegrableOn U (paramRect a₁ a₂ H₁ H₂) volume)
    (hh_meas : Measurable h) (hB_meas : Measurable B)
    (hh_bdd : ∀ t ∈ paramRect a₁ a₂ H₁ H₂, |h t| ≤ M) (hB_bdd : ∀ t : ℝ², |B t| ≤ 1) :
    IntegrableOn (fun t ↦ U t * B t * h t) (paramRect a₁ a₂ H₁ H₂) volume := by
  let R := paramRect a₁ a₂ H₁ H₂
  refine (hU.norm.mul_const M).mono'
    ((hU.aestronglyMeasurable.mul hB_meas.aestronglyMeasurable).mul hh_meas.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_paramRect a₁ a₂ H₁ H₂)] with t ht
  simp only [Real.norm_eq_abs, abs_mul]
  calc |U t| * |B t| * |h t|
      ≤ (|U t| * 1) * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hB_bdd t) (abs_nonneg _)) (hh_bdd t ht)
          (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
    _ = |U t| * M := by ring

private lemma exists_singular_m1_kernel_bounds {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    (hC3 : ∀ p ∈ unitSquare, ContDiffAt ℝ 3 F p) :
    ∃ C₂ > 0, ∃ C₃ > 0,
      (∀ {k₁ k₂ : ℕ → ℝ}, Monotone k₁ → Monotone k₂ → ∀ (d₁ d₂ j₁ j₂ : ℕ),
        paramRect (k₁ j₁) (k₂ j₂)
          (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂) ⊆ unitSquare →
        ∀ s ∈ paramRect (k₁ j₁) (k₂ j₂)
          (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂),
          IntegrableOn
            (fun t ↦ |singleLayerSelfKernel F s t| *
              (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)))
            (paramRect (k₁ j₁) (k₂ j₂)
              (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)) volume ∧
          IntegrableOn
            (fun t ↦ |doubleLayerSelfKernel F s t| *
              (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)))
            (paramRect (k₁ j₁) (k₂ j₂)
              (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)) volume ∧
          (∫ t in paramRect (k₁ j₁) (k₂ j₂)
              (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂),
              |singleLayerSelfKernel F s t| *
                (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1))) ≤
            C₂ * max (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂) ∧
          (∫ t in paramRect (k₁ j₁) (k₂ j₂)
              (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂),
              |doubleLayerSelfKernel F s t| *
                (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1))) ≤
            C₂ * max (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)) ∧
      (∀ s ∈ unitSquare, ∀ t ∈ unitSquare, t ≠ s →
        |singleLayerSelfKernel F s t - singleLayerAsym1 F s (s - t)| ≤ C₃) ∧
      (∀ s ∈ unitSquare, ∀ t ∈ unitSquare, t ≠ s →
        |doubleLayerSelfKernel F s t - doubleLayerAsym1 F s (s - t)| ≤ C₃) := by
  obtain ⟨C₂, hC₂_pos, hEst1⟩ := singular_selfKernel_bspline_integral_le hF
  obtain ⟨C₃_sl, hC₃_sl_pos, hSL_tail⟩ := exists_singleLayer_sub_asym1_bound hF
  obtain ⟨C₃_dl, hC₃_dl_pos, hDL_tail⟩ := exists_doubleLayer_sub_asym1_bound hF hC3
  refine ⟨C₂, hC₂_pos, max C₃_sl C₃_dl, lt_max_of_lt_left hC₃_sl_pos, hEst1,
    fun s hs t ht hts ↦ (hSL_tail s hs t ht hts).trans (le_max_left _ _),
    fun s hs t ht hts ↦ (hDL_tail s hs t ht hts).trans (le_max_right _ _)⟩

private lemma clampedLinear_m1_singular_quadrature_error_of_bounds {F : ℝ² → ℝ³}
    (hF : IsRegularPatch F) {k₁ k₂ : ℕ → ℝ} (hk₁ : Monotone k₁) (hk₂ : Monotone k₂)
    (d₁ d₂ j₁ j₂ : ℕ) {ν₁ ν₂ : ℕ} (hν₁ : 2 ≤ ν₁) (hν₂ : 2 ≤ ν₂)
    (hH₁ : 0 < k₁ (j₁ + d₁ + 1) - k₁ j₁) (hH₂ : 0 < k₂ (j₂ + d₂ + 1) - k₂ j₂)
    (hR_sub : paramRect (k₁ j₁) (k₂ j₂)
      (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂) ⊆ unitSquare)
    {g : ℝ² → ℝ} (hg : ContDiff ℝ (4 : ℕ∞) g) {C₂ C₃ : ℝ} (hC₃_pos : 0 < C₃)
    (hEst1 : ∀ (d₁ d₂ j₁ j₂ : ℕ),
      paramRect (k₁ j₁) (k₂ j₂) (k₁ (j₁ + d₁ + 1) - k₁ j₁)
        (k₂ (j₂ + d₂ + 1) - k₂ j₂) ⊆ unitSquare →
      ∀ s ∈ paramRect (k₁ j₁) (k₂ j₂)
        (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂),
        IntegrableOn
          (fun t ↦ |singleLayerSelfKernel F s t| *
            (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)))
          (paramRect (k₁ j₁) (k₂ j₂)
            (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)) volume ∧
        IntegrableOn
          (fun t ↦ |doubleLayerSelfKernel F s t| *
            (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)))
          (paramRect (k₁ j₁) (k₂ j₂)
            (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂)) volume ∧
        (∫ t in paramRect (k₁ j₁) (k₂ j₂)
            (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂),
            |singleLayerSelfKernel F s t| *
              (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1))) ≤
          C₂ * max (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂) ∧
        (∫ t in paramRect (k₁ j₁) (k₂ j₂)
            (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂),
            |doubleLayerSelfKernel F s t| *
              (BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1))) ≤
          C₂ * max (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂))
    (hSL_tail : ∀ s ∈ unitSquare, ∀ t ∈ unitSquare, t ≠ s →
      |singleLayerSelfKernel F s t - singleLayerAsym1 F s (s - t)| ≤ C₃)
    (hDL_tail : ∀ s ∈ unitSquare, ∀ t ∈ unitSquare, t ≠ s →
      |doubleLayerSelfKernel F s t - doubleLayerAsym1 F s (s - t)| ≤ C₃) :
    ∀ s ∈ paramRect (k₁ j₁) (k₂ j₂) (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂),
      let H₁ := k₁ (j₁ + d₁ + 1) - k₁ j₁
      let H₂ := k₂ (j₂ + d₂ + 1) - k₂ j₂
      let R_j := paramRect (k₁ j₁) (k₂ j₂) H₁ H₂
      let B (t : ℝ²) := BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)
      let σ_g := clampedLinearQISpline (k₁ j₁) (k₂ j₂) H₁ H₂ ν₁ ν₂ g
      |(∫ t in R_j, singleLayerAsym1 F s (s - t) * B t * g t) -
          (∫ t in R_j, singleLayerAsym1 F s (s - t) * B t * σ_g t)| ≤
        qiErrorBoundFormula 1 1 ν₁ ν₂ H₁ H₂ g R_j *
          (C₂ * max H₁ H₂ + C₃ * (H₁ * H₂) / (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) ∧
      |(∫ t in R_j, doubleLayerAsym1 F s (s - t) * B t * g t) -
          (∫ t in R_j, doubleLayerAsym1 F s (s - t) * B t * σ_g t)| ≤
        qiErrorBoundFormula 1 1 ν₁ ν₂ H₁ H₂ g R_j *
          (C₂ * max H₁ H₂ + C₃ * (H₁ * H₂) / (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) := by
  intro s hsR H₁ H₂ R_j B σ_g
  let a₁ := k₁ j₁
  let a₂ := k₂ j₂
  let E_q := qiErrorBoundFormula 1 1 ν₁ ν₂ H₁ H₂ g R_j
  let denom := ((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ)
  have hsD : s ∈ unitSquare := hR_sub hsR
  have hSL_asym_int := integrableOn_singleLayerAsym1 hF hR_sub hsD
  have hDL_asym_int := integrableOn_doubleLayerAsym1 hF hR_sub hsD
  have hB_meas := measurable_tensor_basis_sing k₁ k₂ d₁ d₂ j₁ j₂
  have hB_abs : ∀ t : ℝ², |B t| ≤ 1 := abs_tensor_basis_le_one_sing hk₁ hk₂ d₁ d₂ j₁ j₂
  have hg_bdd : ∀ t ∈ R_j, |g t| ≤ supNormOn g R_j := fun t ht ↦
    le_supNormOn (isCompact_paramRect a₁ a₂ H₁ H₂) hg.continuous.continuousOn ht
  let c_vec : Fin ν₂ × Fin ν₁ → ℝ := qiCoeffVec (1 : Matrix (Fin ν₁) (Fin ν₁) ℝ) 0 0
    (1 : Matrix (Fin ν₂) (Fin ν₂) ℝ) 0 0
    (fun p : Fin ν₂ × Fin ν₁ ↦
      g (toLp 2 ![uniformBreakpoint a₁ H₁ ν₁ p.2, uniformBreakpoint a₂ H₂ ν₂ p.1]))
  have hσ_eq : σ_g = fun t : ℝ² ↦ ∑ idx : Fin ν₂ × Fin ν₁, c_vec idx *
      (BSpline.clampedBasis (BSpline.clampedUniformKnot (ν₁ - 1) 1 a₁ (a₁ + H₁)) 1 (ν₁ - 1)
        idx.2.val (t 0) *
      BSpline.clampedBasis (BSpline.clampedUniformKnot (ν₂ - 1) 1 a₂ (a₂ + H₂)) 1 (ν₂ - 1)
        idx.1.val (t 1)) := by
    ext t; simp only [σ_g, clampedLinearQISpline_apply, qiSpline_apply]; rfl
  have hσ_meas : Measurable σ_g := by
    rw [hσ_eq]
    have h1 := fun idx : Fin ν₂ × Fin ν₁ ↦
      ((BSpline.measurable_clampedBasis (BSpline.clampedUniformKnot (ν₁ - 1) 1 a₁ (a₁ + H₁)) 1
          (ν₁ - 1) idx.2.val).comp (measurable_coord_sing 0)).mul
        ((BSpline.measurable_clampedBasis (BSpline.clampedUniformKnot (ν₂ - 1) 1 a₂ (a₂ + H₂)) 1
          (ν₂ - 1) idx.1.val).comp (measurable_coord_sing 1))
    exact Finset.measurable_sum Finset.univ fun idx _ ↦ measurable_const.mul (h1 idx)
  let Mσ : ℝ := ∑ idx : Fin ν₂ × Fin ν₁, |c_vec idx|
  have hMσ : ∀ t ∈ R_j, |σ_g t| ≤ Mσ := fun t _ ↦ by
    rw [hσ_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun idx _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    have hk₁u := BSpline.monotone_clampedUniformKnot (ν₁ - 1) 1 (by linarith : a₁ ≤ a₁ + H₁)
    have hk₂u := BSpline.monotone_clampedUniformKnot (ν₂ - 1) 1 (by linarith : a₂ ≤ a₂ + H₂)
    have h1nn := BSpline.clampedBasis_nonneg hk₁u 1 (ν₁ - 1) idx.2.val (t 0)
    have h2nn := BSpline.clampedBasis_nonneg hk₂u 1 (ν₂ - 1) idx.1.val (t 1)
    have h1le := BSpline.clampedBasis_le_one hk₁u 1 (ν₁ - 1) idx.2.val (t 0)
    have h2le := BSpline.clampedBasis_le_one hk₂u 1 (ν₂ - 1) idx.1.val (t 1)
    rw [abs_of_nonneg (mul_nonneg h1nn h2nn)]; nlinarith
  have hEst := hEst1 d₁ d₂ j₁ j₂ hR_sub s hsR
  have hSL_diff_int : IntegrableOn (fun t : ℝ² ↦ |singleLayerAsym1 F s (s - t) -
      singleLayerSelfKernel F s t| * B t) R_j volume := by
    have hsub := hSL_asym_int.sub (integrableOn_singleLayerSelfKernel hF hR_sub hsD)
    refine hsub.norm.mono'
      ((hsub.aestronglyMeasurable.norm).mul hB_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_paramRect _ _ _ _)] with t _
    simp only [Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hB_abs t)
  have hDL_diff_int : IntegrableOn (fun t : ℝ² ↦ |doubleLayerAsym1 F s (s - t) -
      doubleLayerSelfKernel F s t| * B t) R_j volume := by
    have hsub := hDL_asym_int.sub (integrableOn_doubleLayerSelfKernel hF hR_sub hsD)
    refine hsub.norm.mono'
      ((hsub.aestronglyMeasurable.norm).mul hB_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_paramRect _ _ _ _)] with t _
    simp only [Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hB_abs t)
  have hSL_tail_int : (∫ t in R_j,
        |singleLayerAsym1 F s (s - t) - singleLayerSelfKernel F s t| * B t) ≤
      C₃ * (H₁ * H₂) / denom := by
    have hle := singular_asym_tail_bspline_integral_le (C₃ := C₃) hk₁ hk₂ d₁ d₂ j₁ j₂ 1
      hSL_diff_int fun t ht ↦ by
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one, div_one]
        by_cases hts : t = s
        · subst hts
          have h0 : metricRadius F t (t - t) = 0 := by
            rw [sub_self, metricRadius_eq_norm_fderiv, map_zero, norm_zero]
          have hker : singleLayerSelfKernel F t t = 0 := by simp [singleLayerSelfKernel_apply]
          have has : singleLayerAsym1 F t (t - t) = 0 := by
            rw [singleLayerAsym1_apply, h0, inv_zero]
          rw [has, hker, sub_zero, abs_zero]; exact hC₃_pos.le
        · rw [abs_sub_comm]; exact hSL_tail s hsD t (hR_sub ht) hts
    simpa only [Nat.sub_self, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one, one_mul,
      denom] using hle
  have hDL_tail_int : (∫ t in R_j,
        |doubleLayerAsym1 F s (s - t) - doubleLayerSelfKernel F s t| * B t) ≤
      C₃ * (H₁ * H₂) / denom := by
    have hle := singular_asym_tail_bspline_integral_le (C₃ := C₃) hk₁ hk₂ d₁ d₂ j₁ j₂ 1
      hDL_diff_int fun t ht ↦ by
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one, div_one]
        by_cases hts : t = s
        · subst hts
          have h0 : metricRadius F t (t - t) = 0 := by
            rw [sub_self, metricRadius_eq_norm_fderiv, map_zero, norm_zero]
          have hker : doubleLayerSelfKernel F t t = 0 := by simp [doubleLayerSelfKernel_apply]
          have has : doubleLayerAsym1 F t (t - t) = 0 := by
            rw [doubleLayerAsym1_apply, h0]; simp
          rw [has, hker, sub_zero, abs_zero]; exact hC₃_pos.le
        · rw [abs_sub_comm]; exact hDL_tail s hsD t (hR_sub ht) hts
    simpa only [Nat.sub_self, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one, one_mul,
      denom] using hle
  have hEq_nn : 0 ≤ E_q := by
    have h0 : toLp 2 ![a₁, a₂] ∈ R_j := by
      rw [mem_paramRect_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
    exact (abs_nonneg _).trans (clampedLinearQI_errorboundQI hH₁ hH₂ hν₁ hν₂ hg h0)
  have herr_g : ∀ t ∈ R_j, |g t - σ_g t| ≤ E_q := fun t ht ↦
    clampedLinearQI_errorboundQI hH₁ hH₂ hν₁ hν₂ hg ht
  have hmeas_g : Measurable g := hg.continuous.measurable
  have hgB_sl := integrableOn_mul_bounded_of_integrableOn
    hSL_asym_int hmeas_g hB_meas hg_bdd hB_abs
  have hσB_sl := integrableOn_mul_bounded_of_integrableOn
    hSL_asym_int hσ_meas hB_meas hMσ hB_abs
  have hgB_dl := integrableOn_mul_bounded_of_integrableOn
    hDL_asym_int hmeas_g hB_meas hg_bdd hB_abs
  have hσB_dl := integrableOn_mul_bounded_of_integrableOn
    hDL_asym_int hσ_meas hB_meas hMσ hB_abs
  refine ⟨?_, ?_⟩
  · have hstep := abs_singular_quadrature_sub_le hk₁ hk₂ d₁ d₂ j₁ j₂ hgB_sl hσB_sl hEst.1
      hSL_diff_int herr_g
    exact hstep.trans (mul_le_mul_of_nonneg_left (add_le_add hEst.2.2.1 hSL_tail_int) hEq_nn)
  · have hstep := abs_singular_quadrature_sub_le hk₁ hk₂ d₁ d₂ j₁ j₂ hgB_dl hσB_dl hEst.2.1
      hDL_diff_int herr_g
    exact hstep.trans (mul_le_mul_of_nonneg_left (add_le_add hEst.2.2.2 hDL_tail_int) hEq_nn)

/-- **Unconditional $m = 1$ singular quadrature error bound for both $U_{\mathrm{SL}}$ and
$U_{\mathrm{DL}}$ with clamped bi-linear QI**: combining `prop2_singular_integral_bound`, the
uniform $m = 1$ off-diagonal cancellation bounds (`exists_singleLayer_sub_asym1_bound`,
`exists_doubleLayer_sub_asym1_bound`), and `clampedLinearQI_errorboundQI` yields patch-dependent
constants $C_2, C_3 > 0$ (independent of the knot vectors, degrees, node counts, and integrand $g$)
such that the quadrature error is bounded by
$(C_2 \max\{H_1, H_2\} + C_3 H_1 H_2 / ((d_1 + 1)(d_2 + 1))) \cdot
\mathrm{qiErrorBoundFormula}(1, 1, \nu_1, \nu_2, H_1, H_2, g, R_{\mathbf{j}})$. -/
theorem clampedLinear_m1_singular_quadrature_error_le {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    (hC3 : ∀ p ∈ unitSquare, ContDiffAt ℝ 3 F p) :
    ∃ C₂ > 0, ∃ C₃ > 0,
      ∀ {k₁ k₂ : ℕ → ℝ}, Monotone k₁ → Monotone k₂ → ∀ (d₁ d₂ j₁ j₂ : ℕ) {ν₁ ν₂ : ℕ},
        2 ≤ ν₁ → 2 ≤ ν₂ →
        0 < k₁ (j₁ + d₁ + 1) - k₁ j₁ → 0 < k₂ (j₂ + d₂ + 1) - k₂ j₂ →
        paramRect (k₁ j₁) (k₂ j₂)
          (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂) ⊆ unitSquare →
        ∀ {g : ℝ² → ℝ}, ContDiff ℝ (4 : ℕ∞) g →
        let H₁ := k₁ (j₁ + d₁ + 1) - k₁ j₁
        let H₂ := k₂ (j₂ + d₂ + 1) - k₂ j₂
        let R_j := paramRect (k₁ j₁) (k₂ j₂) H₁ H₂
        let B := fun t : ℝ² ↦ BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)
        let σ_g := clampedLinearQISpline (k₁ j₁) (k₂ j₂) H₁ H₂ ν₁ ν₂ g
        let E_q := qiErrorBoundFormula 1 1 ν₁ ν₂ H₁ H₂ g R_j
        let denom := ((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ)
        ∀ s ∈ R_j,
          |(∫ t in R_j, singleLayerAsym1 F s (s - t) * B t * g t) -
              (∫ t in R_j, singleLayerAsym1 F s (s - t) * B t * σ_g t)| ≤
            E_q * (C₂ * max H₁ H₂ + C₃ * (H₁ * H₂) / denom) ∧
          |(∫ t in R_j, doubleLayerAsym1 F s (s - t) * B t * g t) -
              (∫ t in R_j, doubleLayerAsym1 F s (s - t) * B t * σ_g t)| ≤
            E_q * (C₂ * max H₁ H₂ + C₃ * (H₁ * H₂) / denom) := by
  obtain ⟨C₂, hC₂_pos, C₃, hC₃_pos, hEst1, hSL, hDL⟩ := exists_singular_m1_kernel_bounds hF hC3
  exact ⟨C₂, hC₂_pos, C₃, hC₃_pos, fun {k₁ k₂} hk₁ hk₂ d₁ d₂ j₁ j₂ {ν₁ ν₂} hν₁ hν₂ hH₁ hH₂ hR_sub
    {g} hg ↦ clampedLinear_m1_singular_quadrature_error_of_bounds hF hk₁ hk₂ d₁ d₂ j₁ j₂ hν₁ hν₂
      hH₁ hH₂ hR_sub hg hC₃_pos (fun _d₁ _d₂ _j₁ _j₂ ↦ hEst1 hk₁ hk₂ _ _ _ _) hSL hDL⟩

/-- **Asymptotic singular quadrature formula bound in $\max\{H_1, H_2\}$ (no aspect-ratio bound)**:
combining `qiErrorBoundFormula_le_max_H` with the kernel factor $(C_2 + C_3) \max\{H_1, H_2\}$
gives product bound $\le (C_1 \max\{C_2, C_3\} \cdot 2) (\max\{H_1, H_2\})^{\min\{p_1, p_2\}+2}$
for $0 \le H_1, H_2 \le 1$. -/
theorem singular_quadrature_error_le_max_H_pow_min (p₁ p₂ : ℕ)
    {ν₁ ν₂ : ℕ} (hν₁ : 2 ≤ ν₁) (hν₂ : 2 ≤ ν₂) {C₂ C₃ : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    {a₁ a₂ H₁ H₂ : ℝ} (hH₁ : 0 ≤ H₁) (hH₁_le : H₁ ≤ 1) (hH₂ : 0 ≤ H₂) (hH₂_le : H₂ ≤ 1)
    {g : ℝ² → ℝ} {R₀ : Set ℝ²} (hR₀ : IsCompact R₀)
    (hsub : paramRect a₁ a₂ H₁ H₂ ⊆ R₀)
    (hg : ContDiff ℝ ((p₁ + p₂ + 2 : ℕ) : ℕ∞) g) :
    let R_j := paramRect a₁ a₂ H₁ H₂
    let C₁ := supNormOn (mixedPartial (p₁ + 1) 0 g) R₀ +
      supNormOn (mixedPartial 0 (p₂ + 1) g) R₀ +
      supNormOn (mixedPartial (p₁ + 1) (p₂ + 1) g) R₀
    qiErrorBoundFormula p₁ p₂ ν₁ ν₂ H₁ H₂ g R_j * (C₂ * max H₁ H₂ + C₃ * max H₁ H₂) ≤
      (C₁ * max C₂ C₃ * 2) * (max H₁ H₂) ^ (min p₁ p₂ + 2) := by
  intro R_j C₁
  let H := max H₁ H₂
  have hH_nn : 0 ≤ H := le_trans hH₁ (le_max_left H₁ H₂)
  have hc1 : ContinuousOn (mixedPartial (p₁ + 1) 0 g) R₀ :=
    (contDiff_mixedPartial (m := p₁ + p₂ + 2) hg (by omega)).continuous.continuousOn
  have hc2 : ContinuousOn (mixedPartial 0 (p₂ + 1) g) R₀ :=
    (contDiff_mixedPartial (m := p₁ + p₂ + 2) hg (by omega)).continuous.continuousOn
  have hc12 : ContinuousOn (mixedPartial (p₁ + 1) (p₂ + 1) g) R₀ :=
    (contDiff_mixedPartial (m := p₁ + p₂ + 2) hg (by omega)).continuous.continuousOn
  have hC₁_mono : supNormOn (mixedPartial (p₁ + 1) 0 g) R_j +
      supNormOn (mixedPartial 0 (p₂ + 1) g) R_j +
      supNormOn (mixedPartial (p₁ + 1) (p₂ + 1) g) R_j ≤ C₁ :=
    add_le_add (add_le_add (supNormOn_mono hR₀ hc1 hsub) (supNormOn_mono hR₀ hc2 hsub))
      (supNormOn_mono hR₀ hc12 hsub)
  have hqi : qiErrorBoundFormula p₁ p₂ ν₁ ν₂ H₁ H₂ g R_j ≤ C₁ * H ^ (min p₁ p₂ + 1) :=
    (qiErrorBoundFormula_le_max_H p₁ p₂ hν₁ hν₂ hH₁ hH₁_le hH₂ hH₂_le g R_j).trans
      (mul_le_mul_of_nonneg_right hC₁_mono (pow_nonneg hH_nn _))
  have hker : C₂ * H + C₃ * H ≤ (max C₂ C₃ * 2) * H := by
    nlinarith [le_max_left C₂ C₃, le_max_right C₂ C₃]
  have hC₁_nn : 0 ≤ C₁ :=
    add_nonneg (add_nonneg (supNormOn_nonneg _ R₀) (supNormOn_nonneg _ R₀))
      (supNormOn_nonneg _ R₀)
  calc qiErrorBoundFormula p₁ p₂ ν₁ ν₂ H₁ H₂ g R_j * (C₂ * H + C₃ * H)
      ≤ (C₁ * H ^ (min p₁ p₂ + 1)) * ((max C₂ C₃ * 2) * H) :=
        mul_le_mul hqi hker (add_nonneg (mul_nonneg hC₂ hH_nn) (mul_nonneg hC₃ hH_nn))
          (mul_nonneg hC₁_nn (pow_nonneg hH_nn _))
    _ = (C₁ * max C₂ C₃ * 2) * H ^ (min p₁ p₂ + 2) := by
        rw [show min p₁ p₂ + 2 = (min p₁ p₂ + 1) + 1 by omega, pow_succ]; ring

/-- **Asymptotic singular quadrature error bound in domain sizes $H_1, H_2$ (lines 629–630)**:
combining `clampedLinear_m1_singular_quadrature_error_le` ($p_1 = p_2 = 1$, $m = 1$) with
$R_{\mathbf{j}} \subseteq [0, 1]^2 \cap R_0$ yields patch-dependent constants $C_2, C_3 > 0$
(independent of $H_1, H_2$, knot vectors, degrees, node counts, and $g$) such that the singular
quadrature error is $\le (C_1 \max\{C_2, C_3\} \cdot 2) \max\{H_1^3, H_2^3\}$. -/
theorem singular_quadrature_error_le_max_H {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    (hC3 : ∀ p ∈ unitSquare, ContDiffAt ℝ 3 F p) :
    ∃ C₂ > 0, ∃ C₃ > 0,
      ∀ {k₁ k₂ : ℕ → ℝ}, Monotone k₁ → Monotone k₂ → ∀ (d₁ d₂ j₁ j₂ : ℕ) {ν₁ ν₂ : ℕ},
        2 ≤ ν₁ → 2 ≤ ν₂ →
        0 < k₁ (j₁ + d₁ + 1) - k₁ j₁ → 0 < k₂ (j₂ + d₂ + 1) - k₂ j₂ →
        ∀ {R₀ : Set ℝ²}, IsCompact R₀ →
        paramRect (k₁ j₁) (k₂ j₂)
          (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂) ⊆ unitSquare →
        paramRect (k₁ j₁) (k₂ j₂)
          (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂) ⊆ R₀ →
        ∀ {g : ℝ² → ℝ}, ContDiff ℝ (4 : ℕ∞) g →
        let H₁ := k₁ (j₁ + d₁ + 1) - k₁ j₁
        let H₂ := k₂ (j₂ + d₂ + 1) - k₂ j₂
        let R_j := paramRect (k₁ j₁) (k₂ j₂) H₁ H₂
        let B := fun t : ℝ² ↦ BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)
        let σ_g := clampedLinearQISpline (k₁ j₁) (k₂ j₂) H₁ H₂ ν₁ ν₂ g
        let C₁ := supNormOn (mixedPartial 2 0 g) R₀ +
          supNormOn (mixedPartial 0 2 g) R₀ + supNormOn (mixedPartial 2 2 g) R₀
        ∀ s ∈ R_j,
          |(∫ t in R_j, singleLayerAsym1 F s (s - t) * B t * g t) -
              (∫ t in R_j, singleLayerAsym1 F s (s - t) * B t * σ_g t)| ≤
            (C₁ * max C₂ C₃ * 2) * max (H₁ ^ 3) (H₂ ^ 3) ∧
          |(∫ t in R_j, doubleLayerAsym1 F s (s - t) * B t * g t) -
              (∫ t in R_j, doubleLayerAsym1 F s (s - t) * B t * σ_g t)| ≤
            (C₁ * max C₂ C₃ * 2) * max (H₁ ^ 3) (H₂ ^ 3) := by
  obtain ⟨C₂, hC₂_pos, C₃, hC₃_pos, hm1_all⟩ := clampedLinear_m1_singular_quadrature_error_le hF hC3
  refine ⟨C₂, hC₂_pos, C₃, hC₃_pos, fun {k₁ k₂} hk₁ hk₂ d₁ d₂ j₁ j₂ {ν₁ ν₂} hν₁ hν₂ hH₁ hH₂
    {R₀} hR₀ hR_sub_D hR_sub_R₀ {g} hg s hsR ↦ ?_⟩
  let H₁ := k₁ (j₁ + d₁ + 1) - k₁ j₁
  let H₂ := k₂ (j₂ + d₂ + 1) - k₂ j₂
  let R_j := paramRect (k₁ j₁) (k₂ j₂) H₁ H₂
  let C₁ := supNormOn (mixedPartial 2 0 g) R₀ +
    supNormOn (mixedPartial 0 2 g) R₀ + supNormOn (mixedPartial 2 2 g) R₀
  have hm1 := hm1_all hk₁ hk₂ d₁ d₂ j₁ j₂ hν₁ hν₂ hH₁ hH₂ hR_sub_D hg s hsR
  have hH_le_one : H₁ ≤ 1 ∧ H₂ ≤ 1 := by
    have h0 : toLp 2 ![k₁ j₁, k₂ j₂] ∈ unitSquare := hR_sub_D <| by
      rw [mem_paramRect_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
    have h1 : toLp 2 ![k₁ j₁ + H₁, k₂ j₂ + H₂] ∈ unitSquare := hR_sub_D <| by
      rw [mem_paramRect_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩
    rw [mem_unitSquare_iff] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc] at h0 h1
    exact ⟨by linarith, by linarith⟩
  have hH₂_le : H₂ ≤ 1 := hH_le_one.2
  let H := max H₁ H₂
  let M := max (H₁ ^ 3) (H₂ ^ 3)
  have hH_nn : 0 ≤ H := le_trans hH₁.le (le_max_left _ _)
  have hH_cube : H ^ 3 ≤ M := by
    rcases le_total H₁ H₂ with hle | hle
    · rw [show H = H₂ from max_eq_right hle]; exact le_max_right _ _
    · rw [show H = H₁ from max_eq_left hle]; exact le_max_left _ _
  have hν₁_ge1 : (1 : ℝ) ≤ (ν₁ : ℝ) - 1 := by
    linarith [(show (2 : ℝ) ≤ (ν₁ : ℝ) by exact_mod_cast hν₁)]
  have hν₂_ge1 : (1 : ℝ) ≤ (ν₂ : ℝ) - 1 := by
    linarith [(show (2 : ℝ) ≤ (ν₂ : ℝ) by exact_mod_cast hν₂)]
  have hν₁_pos : 0 < (ν₁ : ℝ) - 1 := by linarith
  have hν₂_pos : 0 < (ν₂ : ℝ) - 1 := by linarith
  have hpow₁ : (H₁ / ((ν₁ : ℝ) - 1)) ^ 2 ≤ H ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hH₁.le hν₁_pos.le)
      ((div_le_self hH₁.le hν₁_ge1).trans (le_max_left _ _)) _
  have hpow₂ : (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 ≤ H ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hH₂.le hν₂_pos.le)
      ((div_le_self hH₂.le hν₂_ge1).trans (le_max_right _ _)) _
  have hpow₂_le1 : (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 ≤ 1 :=
    pow_le_one₀ (div_nonneg hH₂.le hν₂_pos.le) ((div_le_self hH₂.le hν₂_ge1).trans hH₂_le)
  have hc1 : ContinuousOn (mixedPartial 2 0 g) R₀ :=
    (contDiff_mixedPartial (i₁ := 2) (i₂ := 0) (m := 4) hg (by omega)).continuous.continuousOn
  have hc2 : ContinuousOn (mixedPartial 0 2 g) R₀ :=
    (contDiff_mixedPartial (i₁ := 0) (i₂ := 2) (m := 4) hg (by omega)).continuous.continuousOn
  have hc12 : ContinuousOn (mixedPartial 2 2 g) R₀ :=
    (contDiff_mixedPartial (i₁ := 2) (i₂ := 2) (m := 4) hg (by omega)).continuous.continuousOn
  have hs1 := supNormOn_mono hR₀ hc1 hR_sub_R₀
  have hs2 := supNormOn_mono hR₀ hc2 hR_sub_R₀
  have hs12 := supNormOn_mono hR₀ hc12 hR_sub_R₀
  have hqiH : qiErrorBoundFormula 1 1 ν₁ ν₂ H₁ H₂ g R_j * H ≤ C₁ * M := by
    have hpowH₁ : (H₁ / ((ν₁ : ℝ) - 1)) ^ 2 * H ≤ M := by
      calc (H₁ / ((ν₁ : ℝ) - 1)) ^ 2 * H
          ≤ H ^ 2 * H := mul_le_mul_of_nonneg_right hpow₁ hH_nn
        _ = H ^ 3 := by ring
        _ ≤ M := hH_cube
    have hpowH₂ : (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 * H ≤ M := by
      calc (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 * H
          ≤ H ^ 2 * H := mul_le_mul_of_nonneg_right hpow₂ hH_nn
        _ = H ^ 3 := by ring
        _ ≤ M := hH_cube
    have hpowH₁₂ : (H₁ / ((ν₁ : ℝ) - 1)) ^ 2 * (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 * H ≤ M := by
      calc (H₁ / ((ν₁ : ℝ) - 1)) ^ 2 * (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 * H
          ≤ (H₁ / ((ν₁ : ℝ) - 1)) ^ 2 * H :=
            mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hpow₂_le1) hH_nn
        _ ≤ M := hpowH₁
    have ht1 : supNormOn (mixedPartial 2 0 g) R_j * (H₁ / ((ν₁ : ℝ) - 1)) ^ 2 * H ≤
        supNormOn (mixedPartial 2 0 g) R₀ * M := by
      rw [mul_assoc]
      exact mul_le_mul hs1 hpowH₁ (by positivity) (supNormOn_nonneg _ R₀)
    have ht2 : supNormOn (mixedPartial 0 2 g) R_j * (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 * H ≤
        supNormOn (mixedPartial 0 2 g) R₀ * M := by
      rw [mul_assoc]
      exact mul_le_mul hs2 hpowH₂ (by positivity) (supNormOn_nonneg _ R₀)
    have ht12 : supNormOn (mixedPartial 2 2 g) R_j *
          (H₁ / ((ν₁ : ℝ) - 1)) ^ 2 * (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 * H ≤
        supNormOn (mixedPartial 2 2 g) R₀ * M := by
      calc supNormOn (mixedPartial 2 2 g) R_j *
              (H₁ / ((ν₁ : ℝ) - 1)) ^ 2 * (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 * H
          = supNormOn (mixedPartial 2 2 g) R_j *
              ((H₁ / ((ν₁ : ℝ) - 1)) ^ 2 * (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 * H) := by ring
        _ ≤ supNormOn (mixedPartial 2 2 g) R₀ * M :=
            mul_le_mul hs12 hpowH₁₂ (by positivity) (supNormOn_nonneg _ R₀)
    rw [qiErrorBoundFormula_apply, add_mul, add_mul]
    exact (add_le_add (add_le_add ht1 ht2) ht12).trans_eq (by dsimp only [C₁]; ring)
  have hkern_le : C₂ * H + C₃ * (H₁ * H₂) / (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ)) ≤
      (max C₂ C₃ * 2) * H := by
    have hdenom_ge1 : (1 : ℝ) ≤ ((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ) := by
      have hd₁ : (1 : ℝ) ≤ (d₁ + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d₁
      have hd₂ : (1 : ℝ) ≤ (d₂ + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d₂
      nlinarith
    have h12 : H₁ * H₂ ≤ H := by
      calc H₁ * H₂ ≤ H₁ * 1 := mul_le_mul_of_nonneg_left hH₂_le hH₁.le
        _ = H₁ := mul_one H₁
        _ ≤ H := le_max_left _ _
    have hdiv_le : C₃ * (H₁ * H₂) / (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ)) ≤ C₃ * H := by
      rw [div_le_iff₀ (by linarith)]
      calc C₃ * (H₁ * H₂) ≤ C₃ * H := mul_le_mul_of_nonneg_left h12 hC₃_pos.le
        _ ≤ (C₃ * H) * (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ)) :=
            le_mul_of_one_le_right (mul_nonneg hC₃_pos.le hH_nn) hdenom_ge1
    nlinarith [le_max_left C₂ C₃, le_max_right C₂ C₃]
  have hqi_nn : 0 ≤ qiErrorBoundFormula 1 1 ν₁ ν₂ H₁ H₂ g R_j := by
    rw [qiErrorBoundFormula_apply]
    have h1 := mul_nonneg (supNormOn_nonneg (mixedPartial 2 0 g) R_j)
      (sq_nonneg (H₁ / ((ν₁ : ℝ) - 1)))
    have h2 := mul_nonneg (supNormOn_nonneg (mixedPartial 0 2 g) R_j)
      (sq_nonneg (H₂ / ((ν₂ : ℝ) - 1)))
    have h3 := mul_nonneg
      (mul_nonneg (supNormOn_nonneg (mixedPartial 2 2 g) R_j) (sq_nonneg (H₁ / ((ν₁ : ℝ) - 1))))
      (sq_nonneg (H₂ / ((ν₂ : ℝ) - 1)))
    linarith
  have hstep_rhs : qiErrorBoundFormula 1 1 ν₁ ν₂ H₁ H₂ g R_j *
        (C₂ * H + C₃ * (H₁ * H₂) / (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ))) ≤
      (C₁ * max C₂ C₃ * 2) * M := by
    calc qiErrorBoundFormula 1 1 ν₁ ν₂ H₁ H₂ g R_j *
          (C₂ * H + C₃ * (H₁ * H₂) / (((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ)))
        ≤ qiErrorBoundFormula 1 1 ν₁ ν₂ H₁ H₂ g R_j * ((max C₂ C₃ * 2) * H) :=
          mul_le_mul_of_nonneg_left hkern_le hqi_nn
      _ = (max C₂ C₃ * 2) * (qiErrorBoundFormula 1 1 ν₁ ν₂ H₁ H₂ g R_j * H) := by ring
      _ ≤ (max C₂ C₃ * 2) * (C₁ * M) :=
          mul_le_mul_of_nonneg_left hqiH (by positivity)
      _ = (C₁ * max C₂ C₃ * 2) * M := by ring
  exact ⟨hm1.1.trans hstep_rhs, hm1.2.trans hstep_rhs⟩

/-- **Asymptotic singular quadrature error bound in node counts $\nu_1, \nu_2$ (lines 633–635)**:
for fixed $R_{\mathbf{j}}$ and $\nu_1, \nu_2 \ge 2$, combining
`clampedLinear_m1_singular_quadrature_error_le` with direct per-term directional bounds gives error
$\le \tilde{C} \max\{(\nu_1 - 1)^{-2}, (\nu_2 - 1)^{-2}\}$ without free scalar binders. -/
theorem singular_quadrature_error_le_max_nu {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    (hC3 : ∀ p ∈ unitSquare, ContDiffAt ℝ 3 F p)
    {k₁ k₂ : ℕ → ℝ} (hk₁ : Monotone k₁) (hk₂ : Monotone k₂) (d₁ d₂ j₁ j₂ : ℕ)
    (hH₁ : 0 < k₁ (j₁ + d₁ + 1) - k₁ j₁) (hH₂ : 0 < k₂ (j₂ + d₂ + 1) - k₂ j₂)
    (hR_sub : paramRect (k₁ j₁) (k₂ j₂)
      (k₁ (j₁ + d₁ + 1) - k₁ j₁) (k₂ (j₂ + d₂ + 1) - k₂ j₂) ⊆ unitSquare)
    {g : ℝ² → ℝ} (hg : ContDiff ℝ (4 : ℕ∞) g) :
    let H₁ := k₁ (j₁ + d₁ + 1) - k₁ j₁
    let H₂ := k₂ (j₂ + d₂ + 1) - k₂ j₂
    let R_j := paramRect (k₁ j₁) (k₂ j₂) H₁ H₂
    let B := fun t : ℝ² ↦ BSpline.basis k₁ d₁ j₁ (t 0) * BSpline.basis k₂ d₂ j₂ (t 1)
    let denom := ((d₁ + 1 : ℕ) : ℝ) * ((d₂ + 1 : ℕ) : ℝ)
    ∃ C₂ > 0, ∃ C₃ > 0, ∀ {ν₁ ν₂ : ℕ}, 2 ≤ ν₁ → 2 ≤ ν₂ → ∀ s ∈ R_j,
      let σ_g := clampedLinearQISpline (k₁ j₁) (k₂ j₂) H₁ H₂ ν₁ ν₂ g
      let Ctilde := (supNormOn (mixedPartial 2 0 g) R_j * H₁ ^ 2 +
        supNormOn (mixedPartial 0 2 g) R_j * H₂ ^ 2 +
        supNormOn (mixedPartial 2 2 g) R_j * H₁ ^ 2 * H₂ ^ 2) *
        (C₂ * max H₁ H₂ + C₃ * (H₁ * H₂) / denom)
      |(∫ t in R_j, singleLayerAsym1 F s (s - t) * B t * g t) -
          (∫ t in R_j, singleLayerAsym1 F s (s - t) * B t * σ_g t)| ≤
        Ctilde * max ((((ν₁ : ℝ) - 1)⁻¹) ^ 2) ((((ν₂ : ℝ) - 1)⁻¹) ^ 2) ∧
      |(∫ t in R_j, doubleLayerAsym1 F s (s - t) * B t * g t) -
          (∫ t in R_j, doubleLayerAsym1 F s (s - t) * B t * σ_g t)| ≤
        Ctilde * max ((((ν₁ : ℝ) - 1)⁻¹) ^ 2) ((((ν₂ : ℝ) - 1)⁻¹) ^ 2) := by
  intro H₁ H₂ R_j B denom
  obtain ⟨C₂, hC₂_pos, C₃, hC₃_pos, hEst1, hSL, hDL⟩ := exists_singular_m1_kernel_bounds hF hC3
  refine ⟨C₂, hC₂_pos, C₃, hC₃_pos, fun {ν₁ ν₂} hν₁ hν₂ s hsR ↦ ?_⟩
  let d₁inv := ((ν₁ : ℝ) - 1)⁻¹
  let d₂inv := ((ν₂ : ℝ) - 1)⁻¹
  let M := max (d₁inv ^ 2) (d₂inv ^ 2)
  have hν₁_ge1 : (1 : ℝ) ≤ (ν₁ : ℝ) - 1 := by
    linarith [(show (2 : ℝ) ≤ (ν₁ : ℝ) by exact_mod_cast hν₁)]
  have hν₂_ge1 : (1 : ℝ) ≤ (ν₂ : ℝ) - 1 := by
    linarith [(show (2 : ℝ) ≤ (ν₂ : ℝ) by exact_mod_cast hν₂)]
  have h2_le1 : d₂inv ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hν₂_ge1)
  have h12 : d₁inv ^ 2 * d₂inv ^ 2 ≤ M :=
    (mul_le_of_le_one_right (by positivity) h2_le1).trans (le_max_left _ _)
  have hqi : qiErrorBoundFormula 1 1 ν₁ ν₂ H₁ H₂ g R_j ≤
      (supNormOn (mixedPartial 2 0 g) R_j * H₁ ^ 2 +
        supNormOn (mixedPartial 0 2 g) R_j * H₂ ^ 2 +
        supNormOn (mixedPartial 2 2 g) R_j * H₁ ^ 2 * H₂ ^ 2) * M := by
    rw [qiErrorBoundFormula_apply]
    simp_rw [div_eq_mul_inv, mul_pow]
    have hA : supNormOn (mixedPartial 2 0 g) R_j * (H₁ ^ 2 * d₁inv ^ 2) ≤
        (supNormOn (mixedPartial 2 0 g) R_j * H₁ ^ 2) * M := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _)
        (mul_nonneg (supNormOn_nonneg _ R_j) (sq_nonneg H₁))
    have hB : supNormOn (mixedPartial 0 2 g) R_j * (H₂ ^ 2 * d₂inv ^ 2) ≤
        (supNormOn (mixedPartial 0 2 g) R_j * H₂ ^ 2) * M := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _)
        (mul_nonneg (supNormOn_nonneg _ R_j) (sq_nonneg H₂))
    have hC : supNormOn (mixedPartial 2 2 g) R_j * (H₁ ^ 2 * d₁inv ^ 2) * (H₂ ^ 2 * d₂inv ^ 2) ≤
        (supNormOn (mixedPartial 2 2 g) R_j * H₁ ^ 2 * H₂ ^ 2) * M := by
      have heq : supNormOn (mixedPartial 2 2 g) R_j * (H₁ ^ 2 * d₁inv ^ 2) * (H₂ ^ 2 * d₂inv ^ 2) =
          (supNormOn (mixedPartial 2 2 g) R_j * H₁ ^ 2 * H₂ ^ 2) * (d₁inv ^ 2 * d₂inv ^ 2) := by
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left h12
        (mul_nonneg (mul_nonneg (supNormOn_nonneg _ R_j) (sq_nonneg H₁)) (sq_nonneg H₂))
    linarith [hA, hB, hC]
  have hM_sing : 0 ≤ C₂ * max H₁ H₂ + C₃ * (H₁ * H₂) / denom := by
    have hdenom_pos : 0 < denom := by positivity
    exact add_nonneg (mul_nonneg hC₂_pos.le (le_trans hH₁.le (le_max_left _ _)))
      (div_nonneg (mul_nonneg hC₃_pos.le (mul_nonneg hH₁.le hH₂.le)) hdenom_pos.le)
  have hm1 := clampedLinear_m1_singular_quadrature_error_of_bounds hF hk₁ hk₂ d₁ d₂ j₁ j₂ hν₁ hν₂
    hH₁ hH₂ hR_sub hg hC₃_pos (fun _d₁ _d₂ _j₁ _j₂ ↦ hEst1 hk₁ hk₂ _ _ _ _) hSL hDL s hsR
  exact ⟨hm1.1.trans ((mul_le_mul_of_nonneg_right hqi hM_sing).trans_eq (by ring)),
    hm1.2.trans ((mul_le_mul_of_nonneg_right hqi hM_sing).trans_eq (by ring))⟩

end

end Papers.arxiv_2204_03940
