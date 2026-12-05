module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Larkin, "Global Regular Solutions for
   the Multi-dimensional Kuramoto-Sivashinsky Equation posed on Smooth Domains",
   arXiv:2203.14739v1, https://arxiv.org/abs/2203.14739. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14739.SolutionDefs
public import Papers.arxiv_2203_14739.AuxLemmas

import PaperLib.Analysis.PDE.NeumannEvolution.Parabolic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Global Uniqueness and Small-Ball Admissible Data for the Kuramoto–Sivashinsky System

This module proves global uniqueness of strong-regular solutions to the multi-dimensional
Kuramoto–Sivashinsky initial-boundary value problem under standard Lean axioms, together with a
smooth curl-free small-ball initial-data witness in spatial dimensions $2 \le n \le 7$:

1. **Global uniqueness** (`kuramotoSivashinsky_unique`): on a smooth bounded domain
   $\Omega \subseteq \prod_i (l_{0,i}, l_{1,i})$ ($2 \le n \le 7$) with
   $\theta = 1 - 1 / \mathrm{PDE.boxSteklovConst}\ l_0\ l_1 > 0$, any two global regular solutions
   $(u, u_t)$ and $(v, v_t)$ sharing $u_0$ satisfy
   `u =ᵐ[volume.restrict (Ioi (0 : ℝ))] v` and `u_t =ᵐ[volume.restrict (Ioi (0 : ℝ))] v_t`.
2. **Small-ball curl-free witness** (`exists_smallBall_admissible_initialData`): for
   $2 \le n \le 7$, $\Omega = B(0, 1/2) \subset (-1/2, 1/2)^n$ is a nonempty smooth bounded domain
   with $\theta = 1 - 1 / (n\pi^2) > 0$, admitting a nonzero, curl-free datum
   $u_0 \in (W^{2,2}(\Omega) \cap H^1_0(\Omega))^n$ satisfying the strict small-data positivity
   condition with canonical constant `navierSupConst`.

## Main declarations

* `Papers.arxiv_2203_14739.kuramotoSivashinsky_unique`
* `Papers.arxiv_2203_14739.exists_smallBall_admissible_initialData`

## Source correspondence

* Source: `main.tex` (Section 3, `arXiv:2203.14739v1`);
  uniqueness (`(3.18)`–`(3.24)`) and curl-free small-ball witness for .
-/

public section

noncomputable section

namespace Papers.arxiv_2203_14739

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Real Topology ZeroAtInfty

/-! ### 1. Bilaplacian Energy Pairing and Difference Estimates -/

section UniquenessHelpers

private lemma isFiniteMeasure_restrict_Ioo (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma sq_mul_add_le_two_mul_sq_add (C_s A B : ℝ) :
    (C_s * (A + B)) ^ 2 ≤ 2 * C_s ^ 2 * (A ^ 2 + B ^ 2) := by
  nlinarith [mul_nonneg (sq_nonneg C_s) (sq_nonneg (A - B))]

private lemma diff_step_scalar_le {a C_s : ℝ} (ha : 0 < a) (hθ : 0 < 1 - 1 / a)
    {lhs D_j G_j S B_sum W_sum : ℝ} (hid : lhs + 2 * D_j ^ 2 - 2 * G_j ^ 2 ≤ S * G_j)
    (hstek : a * G_j ^ 2 ≤ D_j ^ 2) (hS_sq : S ^ 2 ≤ (2 * C_s ^ 2 * B_sum) * W_sum) :
    lhs ≤ (2 * C_s ^ 2 / (1 - 1 / a)) * B_sum * W_sum := by
  let θ : ℝ := 1 - 1 / a
  have hθ_pos : 0 < θ := hθ
  have hG_le_inv : G_j ^ 2 ≤ (1 / a) * D_j ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hstek (one_div_nonneg.mpr ha.le)
    rwa [← mul_assoc, one_div_mul_cancel ha.ne', one_mul] at hmul
  have hG_le_D : G_j ^ 2 ≤ D_j ^ 2 :=
    hG_le_inv.trans ((mul_le_mul_of_nonneg_right (by linarith : 1 / a ≤ 1)
      (sq_nonneg D_j)).trans (by rw [one_mul]))
  have hdiss : 2 * θ * D_j ^ 2 ≤ 2 * D_j ^ 2 - 2 * G_j ^ 2 := by dsimp only [θ]; linarith
  have hyoung : S * G_j ≤ (θ / 4) * D_j ^ 2 + S ^ 2 / θ := by
    have h1 : S * G_j * θ ≤ (θ ^ 2 / 4) * G_j ^ 2 + S ^ 2 := by
      nlinarith [sq_nonneg ((θ / 2) * G_j - S)]
    have h2 : S * G_j ≤ ((θ ^ 2 / 4) * G_j ^ 2 + S ^ 2) / θ := (le_div_iff₀ hθ_pos).mpr h1
    rw [show ((θ ^ 2 / 4) * G_j ^ 2 + S ^ 2) / θ = (θ / 4) * G_j ^ 2 + S ^ 2 / θ by
      field_simp [hθ_pos.ne']] at h2
    exact h2.trans (add_le_add_left (mul_le_mul_of_nonneg_left hG_le_D (by positivity)) _)
  refine (by linarith [sq_nonneg D_j] : lhs ≤ S ^ 2 / θ).trans ?_
  change S ^ 2 / θ ≤ (2 * C_s ^ 2 / θ) * B_sum * W_sum; rw [div_le_iff₀ hθ_pos]
  linarith [show (2 * C_s ^ 2 / θ) * B_sum * W_sum * θ = (2 * C_s ^ 2 * B_sum) * W_sum by
    field_simp [hθ_pos.ne']]

private lemma lowerOrder_lowerOrderIter_eq_firstOrder {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (f : TauCeti.Wkp volume Ω 2 4) :
    TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) f) =
      TauCeti.Wkp.firstOrder 3 f := by
  apply TauCeti.W1p.ext_value; rw [TauCeti.Wkp.value_lowerOrder_one,
    TauCeti.Wkp.value_lowerOrderIter, TauCeti.Wkp.value_firstOrder]

private lemma inner_laplacian_value_eq_neg_norm_gradient_sq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (f : TauCeti.Wkp volume Ω 2 4)
    (hf1 : TauCeti.Wkp.firstOrder 3 f ∈ TauCeti.w1p0Submodule volume Ω 2) :
    ⟪TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f), TauCeti.Wkp.value 4 f⟫_ℝ =
      -‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 f)‖ ^ 2 := by
  let f₂ : TauCeti.Wkp volume Ω 2 2 := TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) f
  have hf₂_eq := lowerOrder_lowerOrderIter_eq_firstOrder f
  have hibp := PDE.norm_gradient_lowerOrder_sq_eq_neg_inner_weakLaplacianL f₂
    (hf₂_eq ▸ hf1)
  rw [hf₂_eq, ← PDE.value_weakLaplacianWkpL 2 f,
    TauCeti.Wkp.value_lowerOrderIter] at hibp; linarith

private lemma inner_bilaplacian_value_eq_norm_laplacian_sq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (f : TauCeti.Wkp volume Ω 2 4)
    (hf1 : TauCeti.Wkp.firstOrder 3 f ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hf2 : TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 f) ∈
      TauCeti.w1p0Submodule volume Ω 2) :
    ⟪TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 f), TauCeti.Wkp.value 4 f⟫_ℝ =
      ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 f)‖ ^ 2 := by
  let Δf : TauCeti.Wkp volume Ω 2 2 := PDE.weakLaplacianWkpL 2 f
  let f₂ : TauCeti.Wkp volume Ω 2 2 := TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) f
  have h1 := PDE.inner_weakLaplacianL_value_eq_neg_inner_gradient Δf
    ⟨TauCeti.Wkp.firstOrder 3 f, hf1⟩
  change ⟪TauCeti.Wkp.weakLaplacianL Δf, TauCeti.W1p.value (TauCeti.Wkp.firstOrder 3 f)⟫_ℝ =
    -⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Δf),
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 f)⟫_ℝ at h1
  rw [TauCeti.Wkp.value_firstOrder] at h1
  have h2 := PDE.inner_weakLaplacianL_value_eq_neg_inner_gradient f₂
    ⟨TauCeti.Wkp.lowerOrder 1 Δf, hf2⟩
  change ⟪TauCeti.Wkp.weakLaplacianL f₂, TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 Δf)⟫_ℝ =
    -⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 f₂),
      TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Δf)⟫_ℝ at h2
  rw [← PDE.value_weakLaplacianWkpL 2 f, TauCeti.Wkp.value_lowerOrder_one,
    real_inner_self_eq_norm_sq, lowerOrder_lowerOrderIter_eq_firstOrder f] at h2
  have hcomm := real_inner_comm (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Δf))
    (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 f))
  change ⟪TauCeti.Wkp.weakLaplacianL Δf, TauCeti.Wkp.value 4 f⟫_ℝ = _ at h1
  linarith

private lemma wkp_sub_navier_bc {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f g : TauCeti.Wkp volume Ω 2 4}
    (hf1 : TauCeti.Wkp.firstOrder 3 f ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hf2 : TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 f) ∈
      TauCeti.w1p0Submodule volume Ω 2)
    (hg1 : TauCeti.Wkp.firstOrder 3 g ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hg2 : TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 g) ∈
      TauCeti.w1p0Submodule volume Ω 2) :
    TauCeti.Wkp.firstOrder 3 (f - g) ∈ TauCeti.w1p0Submodule volume Ω 2 ∧
    TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 (f - g)) ∈
      TauCeti.w1p0Submodule volume Ω 2 := by
  refine ⟨?_, ?_⟩
  · rw [← TauCeti.Wkp.firstOrderL_apply, map_sub, TauCeti.Wkp.firstOrderL_apply,
      TauCeti.Wkp.firstOrderL_apply]; exact Submodule.sub_mem _ hf1 hg1
  · rw [map_sub, ← TauCeti.Wkp.lowerOrderL_apply, map_sub, TauCeti.Wkp.lowerOrderL_apply,
      TauCeti.Wkp.lowerOrderL_apply]; exact Submodule.sub_mem _ hf2 hg2

private lemma intervalIntegrable_dt_of_sol {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2} {u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4}
    {u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hsol : IsRegularKSSolution hn hn7 hΩ u₀ u u_t) (j : Fin n) {r : ℝ} (hr : 0 ≤ r) :
    IntervalIntegrable (fun s ↦ u_t s j) volume 0 r := by
  have _ := isFiniteMeasure_restrict_Ioo 0 r
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hr).mpr
    ((hsol.memLp_two_dt_Ioo j r).integrable one_le_two)

section FixedTimeDiff

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private lemma ks_diff_nonlinear_pairing_le (hn : 2 ≤ n) (hn7 : n ≤ 7) {l₀ l₁ : Fin n → ℝ}
    (hl : ∀ i, l₀ i < l₁ i) (hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hθ : 0 < 1 - 1 / PDE.boxSteklovConst l₀ l₁)
    {C_s : ℝ} (hCs : C_s = navierSupConst hn hn7 hΩ)
    (u_s v_s : Fin n → TauCeti.Wkp volume Ω 2 4)
    (ut_s vt_s : Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hu_bc1 : ∀ i, TauCeti.Wkp.firstOrder 3 (u_s i) ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hu_bc2 : ∀ i, TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 (u_s i)) ∈
      TauCeti.w1p0Submodule volume Ω 2)
    (hv_bc1 : ∀ i, TauCeti.Wkp.firstOrder 3 (v_s i) ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hv_bc2 : ∀ i, TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 (v_s i)) ∈
      TauCeti.w1p0Submodule volume Ω 2)
    (hu_pde : ∀ j, ut_s j +
      TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_s j)) +
      TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u_s j)) +
      ksNonlinearityLp hn hn7 hΩ u_s j = 0)
    (hv_pde : ∀ j, vt_s j +
      TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (v_s j)) +
      TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (v_s j)) +
      ksNonlinearityLp hn hn7 hΩ v_s j = 0)
    (j : Fin n) :
    2 * ⟪ut_s j - vt_s j, TauCeti.Wkp.value 4 (u_s j - v_s j)⟫_ℝ ≤
      (2 * C_s ^ 2 / (1 - 1 / PDE.boxSteklovConst l₀ l₁)) *
        (∑ i : Fin n,
          (‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_s i))‖ ^ 2 +
            ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (v_s i))‖ ^ 2)) *
        (∑ i : Fin n, ‖TauCeti.Wkp.value 4 (u_s i - v_s i)‖ ^ 2) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega : 0 < n)
  have hCs_nn : 0 ≤ C_s := hCs ▸ navierSupConst_nonneg hn hn7 hΩ
  obtain ⟨T, hTu⟩ := exists_continuous_navier_sup_bound hn hn7 hΩ
  have ha_pos : 0 < PDE.boxSteklovConst l₀ l₁ := PDE.boxSteklovConst_pos hl
  let wj := u_s j - v_s j
  obtain ⟨hwj_bc1, hwj_bc2⟩ := wkp_sub_navier_bc (hu_bc1 j) (hu_bc2 j) (hv_bc1 j) (hv_bc2 j)
  have hpde_diff : (ut_s j - vt_s j) +
      TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 wj) +
      TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 wj) +
      (ksNonlinearityLp hn hn7 hΩ u_s j - ksNonlinearityLp hn hn7 hΩ v_s j) = 0 := by
    have hbilap : TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 wj) =
        TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_s j)) -
          TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (v_s j)) := by
      dsimp only [wj]; rw [map_sub, map_sub]
    have hlap : TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 wj) =
        TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u_s j)) -
          TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (v_s j)) := by
      dsimp only [wj]; rw [map_sub, ← TauCeti.Wkp.valueL_apply, map_sub,
        TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]
    have hsub := congrArg₂ (· - ·) (hu_pde j) (hv_pde j)
    rw [sub_zero] at hsub; rw [hbilap, hlap]; abel_nf at hsub ⊢; exact hsub
  have hid : 2 * ⟪ut_s j - vt_s j, TauCeti.Wkp.value 4 wj⟫_ℝ +
      2 * ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 wj)‖ ^ 2 -
      2 * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 wj)‖ ^ 2 =
      ∑ i : Fin n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ((T (u_s i) x + T (v_s i) x) * (T (u_s i) x - T (v_s i) x)) *
          weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 wj) x := by
    have h0 : ⟪(ut_s j - vt_s j) +
        TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 wj) +
        TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 wj) +
        (ksNonlinearityLp hn hn7 hΩ u_s j - ksNonlinearityLp hn hn7 hΩ v_s j),
        TauCeti.Wkp.value 4 wj⟫_ℝ = 0 := by rw [hpde_diff, inner_zero_left]
    rw [inner_add_left, inner_add_left, inner_add_left,
      inner_bilaplacian_value_eq_norm_laplacian_sq wj hwj_bc1 hwj_bc2,
      inner_laplacian_value_eq_neg_norm_gradient_sq wj hwj_bc1] at h0
    have hnonlin := inner_sub_ksNonlinearityLp_eq hn hn7 hΩ u_s v_s j
      (TauCeti.Wkp.firstOrder 3 wj) hwj_bc1
    rw [TauCeti.Wkp.value_firstOrder] at hnonlin
    have hcongr_sum : (∑ i : Fin n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ((TauCeti.Wkp.value 4 (u_s i) x + TauCeti.Wkp.value 4 (v_s i) x) *
            (TauCeti.Wkp.value 4 (u_s i) x - TauCeti.Wkp.value 4 (v_s i) x)) *
            weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 wj) x) =
        ∑ i : Fin n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ((T (u_s i) x + T (v_s i) x) * (T (u_s i) x - T (v_s i) x)) *
            weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 wj) x := by
      refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
      filter_upwards [(hTu (u_s i)).1, (hTu (v_s i)).1] with x hxu hxv
      rw [hxu, hxv]
    rw [hcongr_sum] at hnonlin
    linarith
  let B_op : TauCeti.Wkp volume Ω 2 4 →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    TauCeti.Wkp.weakLaplacianL.comp (PDE.weakLaplacianWkpL 2)
  let M : Fin n → ℝ := fun i ↦ C_s * (‖B_op (u_s i)‖ + ‖B_op (v_s i)‖)
  have hterm_bd : ∀ i : Fin n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ((T (u_s i) x + T (v_s i) x) * (T (u_s i) x - T (v_s i) x)) *
          weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 wj) x ≤
      (M i * ‖TauCeti.Wkp.value 4 (u_s i - v_s i)‖) *
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 wj)‖ := fun i ↦ by
    let F_i : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ T (u_s i) x + T (v_s i) x
    have hFi_cont : Continuous F_i := (T (u_s i)).continuous.add (T (v_s i)).continuous
    have hMi_nn : 0 ≤ M i := mul_nonneg hCs_nn (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hFi_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), |F_i x| ≤ M i := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have h1 := (hTu (u_s i)).2 (hu_bc1 i) (hu_bc2 i) x hx
      have h2 := (hTu (v_s i)).2 (hv_bc1 i) (hv_bc2 i) x hx
      rw [← hCs] at h1 h2
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (mul_add _ _ _).symm)
    obtain ⟨hmem_i, hnorm_i⟩ := memLp_two_mul_of_ae_bdd hFi_cont.aestronglyMeasurable hMi_nn
      hFi_bdd (TauCeti.Wkp.value 4 (u_s i - v_s i))
    let p_i := hmem_i.toLp (fun x ↦ F_i x * TauCeti.Wkp.value 4 (u_s i - v_s i) x)
    have hint_eq : ∫ x in (Ω : Set _),
        ((T (u_s i) x + T (v_s i) x) * (T (u_s i) x - T (v_s i) x)) *
          weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 wj) x =
        ⟪p_i, weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 wj)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmem_i.coeFn_toLp, (hTu (u_s i - v_s i)).1] with x hx1 hx2
      have hTsub : T (u_s i - v_s i) x = T (u_s i) x - T (v_s i) x := by
        rw [map_sub, FunLike.coe_sub, Pi.sub_apply]
      have h1 : ⟪p_i x, weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 wj) x⟫_ℝ =
          (F_i x * TauCeti.Wkp.value 4 (u_s i - v_s i) x) *
            weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 wj) x := by
        rw [RCLike.inner_apply, conj_trivial, hx1, mul_comm]
      have h2 : F_i x * TauCeti.Wkp.value 4 (u_s i - v_s i) x =
          (T (u_s i) x + T (v_s i) x) * (T (u_s i) x - T (v_s i) x) := by
        rw [hx2, hTsub]
      exact (congrArg (· * weakPartialL Ω j (TauCeti.Wkp.firstOrder 3 wj) x) h2.symm).trans
        h1.symm
    rw [hint_eq]
    exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans (mul_le_mul hnorm_i
      (norm_weakPartialL_le j (TauCeti.Wkp.firstOrder 3 wj))
      (norm_nonneg _) (mul_nonneg hMi_nn (norm_nonneg _)))
  let S : ℝ := ∑ i : Fin n, M i * ‖TauCeti.Wkp.value 4 (u_s i - v_s i)‖
  let G_j : ℝ := ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 wj)‖
  have hrhs_le : 2 * ⟪ut_s j - vt_s j, TauCeti.Wkp.value 4 wj⟫_ℝ +
      2 * ‖TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 wj)‖ ^ 2 -
      2 * G_j ^ 2 ≤ S * G_j := by
    rw [hid]; exact (Finset.sum_le_sum fun i _ ↦ hterm_bd i).trans_eq (Finset.sum_mul _ _ _).symm
  have hstek := (steklov_navier_chain (by omega : 0 < n) hl hsub wj hwj_bc1 hwj_bc2).2.2.1
  have hS_sq : S ^ 2 ≤ (2 * C_s ^ 2 * ∑ i : Fin n, (‖B_op (u_s i)‖ ^ 2 + ‖B_op (v_s i)‖ ^ 2)) *
      (∑ i : Fin n, ‖TauCeti.Wkp.value 4 (u_s i - v_s i)‖ ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ M
      (fun i ↦ ‖TauCeti.Wkp.value 4 (u_s i - v_s i)‖)
    have hM_sum : ∑ i : Fin n, M i ^ 2 ≤
        2 * C_s ^ 2 * ∑ i : Fin n, (‖B_op (u_s i)‖ ^ 2 + ‖B_op (v_s i)‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ sq_mul_add_le_two_mul_sq_add C_s ‖B_op (u_s i)‖
        ‖B_op (v_s i)‖
    exact hcs.trans (mul_le_mul_of_nonneg_right hM_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact diff_step_scalar_le ha_pos hθ hrhs_le hstek hS_sq

end FixedTimeDiff

private lemma kuramotoSivashinsky_primitive_zero_on_Icc {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hθ : 0 < 1 - 1 / PDE.boxSteklovConst l₀ l₁)
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2} {u v : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4}
    {u_t v_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsRegularKSSolution hn hn7 hΩ u₀ u u_t)
    (hv : IsRegularKSSolution hn hn7 hΩ u₀ v v_t)
    {T₁ : ℝ} (hT₁ : 0 < T₁) :
    ∀ t ∈ Icc 0 T₁, ∀ j : Fin n, ∫ s in (0 : ℝ)..t, (u_t s j - v_t s j) = 0 := by
  have := isFiniteMeasure_restrict_Ioo 0 T₁
  let H := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
  let w' : ℝ → Fin n → H := fun s j ↦ u_t s j - v_t s j
  let W_lp : ℝ → Fin n → H := fun t j ↦ ∫ s in (0 : ℝ)..t, w' s j
  have hW_eq_val_ae : ∀ j : Fin n, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      W_lp s j = TauCeti.Wkp.value 4 (u s j - v s j) := fun j ↦ by
    filter_upwards [hu.bochner_ftc j, hv.bochner_ftc j, ae_restrict_mem measurableSet_Ioi]
      with s hsu hsv hs_pos
    have hvsub : TauCeti.Wkp.value 4 (u s j - v s j) =
        TauCeti.Wkp.value 4 (u s j) - TauCeti.Wkp.value 4 (v s j) := by
      rw [← TauCeti.Wkp.valueL_apply, map_sub,
        TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]
    rw [hvsub, hsu, hsv, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (intervalIntegrable_dt_of_sol hu j hs_pos.le)
        (intervalIntegrable_dt_of_sol hv j hs_pos.le)]
  have hw'_mem : ∀ j : Fin n, MemLp (fun s ↦ w' s j) 2 (volume.restrict (Ioo 0 T₁)) :=
    fun j ↦ (hu.memLp_two_dt_Ioo j T₁).sub (hv.memLp_two_dt_Ioo j T₁)
  have hw'_int : ∀ j : Fin n, IntervalIntegrable (fun s ↦ w' s j) volume 0 T₁ := fun j ↦
    (intervalIntegrable_dt_of_sol hu j hT₁.le).sub (intervalIntegrable_dt_of_sol hv j hT₁.le)
  have hW_cont : ∀ j : Fin n, ContinuousOn (fun s ↦ W_lp s j) (Icc 0 T₁) := fun j ↦ by
    simpa only [W_lp, uIcc_of_le hT₁.le] using
      intervalIntegral.continuousOn_primitive_interval' (hw'_int j) left_mem_uIcc
  have hW_mem : ∀ j : Fin n, MemLp (fun s ↦ W_lp s j) 2 (volume.restrict (Ioo 0 T₁)) :=
    fun j ↦ (hW_cont j).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  let g_j : Fin n → ℝ → ℝ := fun j s ↦ 2 * ⟪w' s j, W_lp s j⟫_ℝ
  have hgj_int : ∀ j : Fin n, IntervalIntegrable (g_j j) volume 0 T₁ := fun j ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT₁.le).mpr
      (((hw'_mem j).integrable_inner (hW_mem j)).const_mul 2)
  let g : ℝ → ℝ := fun s ↦ ∑ j : Fin n, g_j j s
  have hg_int : IntervalIntegrable g volume 0 T₁ :=
    (funext fun s ↦ (Finset.sum_apply s Finset.univ g_j).symm : g = ∑ j ∈ Finset.univ, g_j j) ▸
      IntervalIntegrable.sum Finset.univ fun j _ ↦ hgj_int j
  let Y : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hY_eq_sum : ∀ t ∈ Icc 0 T₁, Y t = ∑ j : Fin n, ‖W_lp t j‖ ^ 2 := fun t ht ↦ by
    have ht_sub : uIcc 0 t ⊆ uIcc 0 T₁ :=
      uIcc_subset_uIcc_left (by rw [uIcc_of_le hT₁.le]; exact ht)
    dsimp only [Y, g]
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hgj_int j).mono_set ht_sub]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hftc := TauCeti.PDE.half_norm_sq_bochner_primitive_eq hT₁.le (0 : H) (hw'_mem j) ht
    simp only [zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero] at hftc
    change ∫ s in (0 : ℝ)..t, 2 * ⟪w' s j, W_lp s j⟫_ℝ = ‖W_lp t j‖ ^ 2
    rw [intervalIntegral.integral_const_mul]
    change 2 * ∫ s in (0 : ℝ)..t, ⟪w' s j, ∫ r in (0 : ℝ)..s, w' r j⟫_ℝ = ‖W_lp t j‖ ^ 2
    linarith
  have hY_ac : AbsolutelyContinuousOnInterval Y 0 T₁ :=
    hg_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  let B_op : TauCeti.Wkp volume Ω 2 4 →L[ℝ] H :=
    TauCeti.Wkp.weakLaplacianL.comp (PDE.weakLaplacianWkpL 2)
  let θ : ℝ := 1 - 1 / PDE.boxSteklovConst l₀ l₁
  obtain ⟨C_s, hCs⟩ : ∃ C_s : ℝ, C_s = navierSupConst hn hn7 hΩ := ⟨_, rfl⟩
  let q_i : Fin n → ℝ → ℝ := fun i s ↦ ‖B_op (u s i)‖ ^ 2 + ‖B_op (v s i)‖ ^ 2
  let K : ℝ → ℝ := fun s ↦ ((n : ℝ) * (2 * C_s ^ 2 / θ)) * ∑ i : Fin n, q_i i s
  have hK_int : IntervalIntegrable K volume 0 T₁ := by
    have hterm_int : ∀ i : Fin n, IntervalIntegrable (q_i i) volume 0 T₁ := fun i ↦ by
      have hmu := B_op.comp_memLp' (hu.memLp_two_h4_Ioo i T₁)
      have hmv := B_op.comp_memLp' (hv.memLp_two_h4_Ioo i T₁)
      have hiu := (hmu.integrable_inner hmu).congr
        (Eventually.of_forall fun s ↦ real_inner_self_eq_norm_sq (B_op (u s i)))
      have hiv := (hmv.integrable_inner hmv).congr
        (Eventually.of_forall fun s ↦ real_inner_self_eq_norm_sq (B_op (v s i)))
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT₁.le).mpr (hiu.add hiv)
    have hq_eq : (fun s ↦ ∑ i : Fin n, q_i i s) = ∑ i ∈ Finset.univ, q_i i :=
      funext fun s ↦ (Finset.sum_apply s Finset.univ q_i).symm
    exact (hq_eq ▸ IntervalIntegrable.sum Finset.univ fun i _ ↦ hterm_int i).const_mul _
  have hae_pos := (ae_restrict_iff' measurableSet_Ioi).mp <|
    (ae_all_iff.mpr hW_eq_val_ae).and <|
      (ae_all_iff.mpr hu.dirichlet_u).and <| (ae_all_iff.mpr hu.dirichlet_laplacian).and <|
        (ae_all_iff.mpr hv.dirichlet_u).and <| (ae_all_iff.mpr hv.dirichlet_laplacian).and <|
        (ae_all_iff.mpr hu.pde_ae).and (ae_all_iff.mpr hv.pde_ae)
  have hineq : ∀ᵐ s, s ∈ Ioo 0 T₁ → deriv Y s ≤ K s * Y s := by
    filter_upwards [hg_int.ae_hasDerivAt_integral, hae_pos] with s hs_deriv hs_pde hs_mem
    have hs_cc : s ∈ Icc 0 T₁ := Ioo_subset_Icc_self hs_mem
    have hdY : deriv Y s = g s :=
      (hs_deriv (by rw [uIcc_of_le hT₁.le]; exact hs_cc) 0 left_mem_uIcc).deriv
    rcases hs_pde hs_mem.1 with ⟨hW_eq, hubc1, hubc2, hvbc1, hvbc2, hupde, hvpde⟩
    rw [hdY, hY_eq_sum s hs_cc]
    have hcomp : ∀ j : Fin n, g_j j s ≤
        (2 * C_s ^ 2 / θ) * (∑ i : Fin n, q_i i s) * (∑ i : Fin n, ‖W_lp s i‖ ^ 2) := fun j ↦ by
      have hj := ks_diff_nonlinear_pairing_le hn hn7 hl hsub hΩ hθ hCs
        (u s) (v s) (u_t s) (v_t s) hubc1 hubc2 hvbc1 hvbc2 hupde hvpde j
      have hval_sum : (∑ i : Fin n, ‖TauCeti.Wkp.value 4 (u s i - v s i)‖ ^ 2) =
          ∑ i : Fin n, ‖W_lp s i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← hW_eq i]
      dsimp only [g_j, w']
      rw [hW_eq j]
      simpa only [q_i, B_op, ContinuousLinearMap.comp_apply, θ, hval_sum] using hj
    calc g s = ∑ j : Fin n, g_j j s := rfl
      _ ≤ ∑ _j : Fin n, (2 * C_s ^ 2 / θ) * (∑ i : Fin n, q_i i s) *
            (∑ i : Fin n, ‖W_lp s i‖ ^ 2) := Finset.sum_le_sum fun j _ ↦ hcomp j
      _ = K s * ∑ j : Fin n, ‖W_lp s j‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [K]; ring
  have hY_zero := ODE.eq_zero_on_Icc_of_ae_deriv_le_mul hY_ac hK_int (by simp [Y])
    (fun t ht ↦ by rw [hY_eq_sum t ht]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hineq
  intro t ht j
  have hsum0 : ∑ i : Fin n, ‖W_lp t i‖ ^ 2 = 0 := (hY_eq_sum t ht).symm.trans (hY_zero t ht)
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖W_lp t i‖)).mp hsum0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hall0 j (Finset.mem_univ j)))

end UniquenessHelpers

/-! ### 2. Global Uniqueness Theorem -/

/-- Any two global regular solutions `(u, u_t)` and `(v, v_t)` of the multi-dimensional
Kuramoto–Sivashinsky initial-boundary value problem on a smooth bounded open set
`Ω ⊆ ∏ i, (l₀ i, l₁ i)` (`2 ≤ n ≤ 7`, `1 - 1 / PDE.boxSteklovConst l₀ l₁ > 0`) sharing the same
initial datum `u₀` coincide almost everywhere on `(0, ∞)` in `(W^{4,2}(Ω))ⁿ`, and their time
derivatives coincide almost everywhere on `(0, ∞)` in `(L²(Ω))ⁿ`. -/
theorem kuramotoSivashinsky_unique {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hθ : 0 < 1 - 1 / PDE.boxSteklovConst l₀ l₁)
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2} {u v : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4}
    {u_t v_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsRegularKSSolution hn hn7 hΩ u₀ u u_t)
    (hv : IsRegularKSSolution hn hn7 hΩ u₀ v v_t) :
    u =ᵐ[volume.restrict (Ioi (0 : ℝ))] v ∧ u_t =ᵐ[volume.restrict (Ioi (0 : ℝ))] v_t := by
  let H := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
  have hprim0 : ∀ (j : Fin n) {r : ℝ}, 0 ≤ r → ∫ s in (0 : ℝ)..r, (u_t s j - v_t s j) = 0 :=
    fun j {r} hr ↦
      kuramotoSivashinsky_primitive_zero_on_Icc hn hn7 hl hsub hΩ hθ hu hv (T₁ := r + 1)
        (by linarith) r ⟨hr, by linarith⟩ j
  have hu_ae : u =ᵐ[volume.restrict (Ioi (0 : ℝ))] v := by
    have hj_ae : ∀ j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), u t j = v t j := fun j ↦ by
      filter_upwards [hu.bochner_ftc j, hv.bochner_ftc j, ae_restrict_mem measurableSet_Ioi]
        with t htu htv ht_pos
      refine sub_eq_zero.mp (TauCeti.Wkp.ext 4 ?_)
      have hvsub : TauCeti.Wkp.value 4 (u t j - v t j) =
          TauCeti.Wkp.value 4 (u t j) - TauCeti.Wkp.value 4 (v t j) := by
        rw [← TauCeti.Wkp.valueL_apply, map_sub,
          TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]
      rw [hvsub, htu, htv, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (intervalIntegrable_dt_of_sol hu j ht_pos.le)
          (intervalIntegrable_dt_of_sol hv j ht_pos.le),
        hprim0 j ht_pos.le, ← TauCeti.Wkp.valueL_apply, map_zero]
    filter_upwards [ae_all_iff.mpr hj_ae] with t ht
    exact funext ht
  refine ⟨hu_ae, ?_⟩
  have hae_M : ∀ M : ℕ, ∀ᵐ t, t ∈ Ioo 0 ((M : ℝ) + 1) → u_t t = v_t t := fun M ↦ by
    let T₁ : ℝ := (M : ℝ) + 1
    have hT₁ : 0 < T₁ := by positivity
    have hj_ae : ∀ j : Fin n, ∀ᵐ t, t ∈ Ioo 0 T₁ → u_t t j = v_t t j := fun j ↦ by
      let w'_j : ℝ → H := fun s ↦ u_t s j - v_t s j
      have hint : IntervalIntegrable w'_j volume 0 T₁ :=
        (intervalIntegrable_dt_of_sol hu j hT₁.le).sub (intervalIntegrable_dt_of_sol hv j hT₁.le)
      filter_upwards [hint.ae_hasDerivAt_integral] with t ht ht_mem
      have hd1 := ht (by rw [uIcc_of_le hT₁.le]; exact Ioo_subset_Icc_self ht_mem) 0 left_mem_uIcc
      have hd0 : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, w'_j s) 0 t :=
        (hasDerivAt_const t (0 : H)).congr_of_eventuallyEq <|
          Filter.Eventually.mono (Ioo_mem_nhds ht_mem.1 ht_mem.2) fun r hr ↦ hprim0 j hr.1.le
      exact sub_eq_zero.mp (hd1.unique hd0)
    filter_upwards [ae_all_iff.mpr hj_ae] with t ht ht_mem; exact funext fun j ↦ ht j ht_mem
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr hae_M] with t ht ht_pos
  obtain ⟨M, hM⟩ := exists_nat_gt t; exact ht M ⟨ht_pos, hM.trans (by linarith)⟩

/-! ### 3. Small-Ball Smooth Domain and Curl-Free Admissible Initial Data Witness -/

section SmallBallWitness

private lemma small_delta_bound {θ K S : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (hS : 0 ≤ S) :
    (0 : ℝ) < θ - K * (Real.sqrt (θ / (2 * (K * S + 1))) ^ 2 * S) := by
  let D : ℝ := K * S + 1
  have hD_pos : 0 < D := by positivity
  rw [Real.sq_sqrt (by positivity : 0 ≤ θ / (2 * D))]
  have hprod_le : K * (θ / (2 * D) * S) ≤ θ / 2 := by
    calc K * (θ / (2 * D) * S) = (θ / (2 * D)) * (K * S) := by ring
      _ ≤ (θ / (2 * D)) * D := mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith)
            (by positivity)
      _ = θ / 2 := by field_simp [hD_pos.ne']
  linarith

private lemma exists_curlFree_nonzero_wkp2_ball {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ₀ : Ω₀ = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), Metric.isOpen_ball⟩) :
    ∃ w_base : Fin n → TauCeti.Wkp volume Ω₀ 2 2,
      TauCeti.Wkp.value 2 (w_base ⟨0, by omega⟩) ≠ 0 ∧
      (∀ j, TauCeti.Wkp.firstOrder 1 (w_base j) ∈ TauCeti.w1p0Submodule volume Ω₀ 2) ∧
      IsCurlFree Ω₀ (fun j ↦ TauCeti.Wkp.firstOrder 1 (w_base j)) := by
  subst hΩ₀
  let E := EuclideanSpace ℝ (Fin n)
  let Ω : Opens E := ⟨Metric.ball (0 : E) (1 / 2), Metric.isOpen_ball⟩
  let bump : ContDiffBump (0 : E) :=
    { rIn := 1 / 8, rOut := 1 / 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  have hbump_cd : ContDiff ℝ ∞ (bump : E → ℝ) := bump.contDiff
  let e : Fin n → E := fun j ↦ EuclideanSpace.single j 1
  let g : Fin n → E → ℝ := fun j x ↦ fderiv ℝ (bump : E → ℝ) x (e j)
  have hfd_cd : ContDiff ℝ ∞ (fderiv ℝ (bump : E → ℝ)) := hbump_cd.fderiv_right (by simp)
  have hg_cd : ∀ j, ContDiff ℝ ∞ (g j) := fun j ↦
    (ContinuousLinearMap.apply ℝ ℝ (e j)).contDiff.comp hfd_cd
  have hg_supp : ∀ j, Function.support (g j) ⊆ Metric.closedBall (0 : E) (1 / 4) := by
    intro j x hx
    have hfd_ne : fderiv ℝ (bump : E → ℝ) x ≠ 0 :=
      fun h0 ↦ Function.mem_support.mp hx (by simp [g, h0])
    have hmem := (tsupport_fderiv_subset ℝ) (subset_tsupport _ hfd_ne)
    rwa [bump.tsupport_eq] at hmem
  have hg_cs : ∀ j, HasCompactSupport (g j) := fun j ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (1 / 4))
      (hg_supp j)
  have htsupp : ∀ j, tsupport (g j) ⊆ (Ω : Set E) := fun j ↦
    (closure_minimal (hg_supp j) (Metric.isClosed_closedBall (x := (0 : E)) (ε := 1 / 4))).trans
      fun x hx ↦ Metric.mem_ball.mpr (by rw [Metric.mem_closedBall] at hx; linarith)
  let ψ : Fin n → 𝓓(Ω, ℝ) := fun j ↦ TestFunction.mk (g j) (hg_cd j) (hg_cs j) (htsupp j)
  let w_base : Fin n → TauCeti.Wkp volume Ω 2 2 := fun j ↦ TauCeti.Wkp.ofTestFunctionₗ 2 (ψ j)
  have hfo : ∀ j, TauCeti.Wkp.firstOrder 1 (w_base j) =
      TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (ψ j) := fun j ↦ by
    apply TauCeti.W1p.ext_value
    rw [TauCeti.Wkp.value_firstOrder, TauCeti.Wkp.value_ofTestFunctionₗ,
      TauCeti.W1p.value_ofTestFunctionₗ]
  have hw_bc : ∀ j, TauCeti.Wkp.firstOrder 1 (w_base j) ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    fun j ↦ hfo j ▸ TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (ψ j)
  let i₀ : Fin n := ⟨0, by omega⟩
  have hval_ne : TauCeti.Wkp.value 2 (w_base i₀) ≠ 0 := fun h0 ↦ by
    have hae_val : (TauCeti.Wkp.value 2 (w_base i₀) : E → ℝ) =ᵐ[
        volume.restrict (Ω : Set E)] g i₀ := by
      rw [TauCeti.Wkp.value_ofTestFunctionₗ]
      exact TauCeti.testFunctionLp_apply_ae (mu := volume) 2 (ψ i₀)
    have hae0 : (TauCeti.Wkp.value 2 (w_base i₀) : E → ℝ) =ᵐ[
        volume.restrict (Ω : Set E)] 0 := by rw [h0]; exact Lp.coeFn_zero ℝ 2 _
    have heq_zero : EqOn (g i₀) 0 (Ω : Set E) :=
      Measure.eqOn_open_of_ae_eq (hae_val.symm.trans hae0) Ω.isOpen
        (hg_cd i₀).continuous.continuousOn continuous_zero.continuousOn
    let γ : ℝ → E := fun s ↦ s • e i₀
    let hcurve : ℝ → ℝ := (bump : E → ℝ) ∘ γ
    have hnorm_e₀ : ‖e i₀‖ = 1 := by dsimp only [e]; rw [PiLp.norm_single, norm_one]
    have hderiv0 : ∀ t ∈ uIcc (0 : ℝ) (3 / 8), HasDerivAt hcurve 0 t := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 8)] at ht
      have hmem_ball : γ t ∈ (Ω : Set E) := by
        change t • e i₀ ∈ Metric.ball (0 : E) (1 / 2)
        rw [Metric.mem_ball, dist_zero_right, norm_smul, hnorm_e₀, mul_one,
          Real.norm_of_nonneg ht.1]; linarith [ht.2]
      have hd_smul : HasDerivAt γ (e i₀) t :=
        ((hasDerivAt_id t).smul_const (e i₀)).congr_deriv (one_smul ℝ (e i₀))
      have hd_comp : HasDerivAt hcurve (g i₀ (γ t)) t :=
        (hbump_cd.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t hd_smul
      rwa [heq_zero hmem_ball] at hd_comp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv0 intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    have hcurve0 : hcurve 0 = 1 := by
      change bump ((0 : ℝ) • e i₀) = 1; rw [zero_smul]
      exact bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    have hcurve_end : hcurve (3 / 8) = 0 := by
      change bump ((3 / 8 : ℝ) • e i₀) = 0; refine bump.zero_of_le_dist ?_
      rw [dist_zero_right, norm_smul, hnorm_e₀, mul_one, Real.norm_of_nonneg (by norm_num)]
      dsimp only [bump]; norm_num
    linarith
  have hcf : IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 1 (w_base j)) := by
    rw [isCurlFree_iff]; intro i j
    have hpart_ae : ∀ a b : Fin n,
        (weakPartialL Ω b (TauCeti.Wkp.firstOrder 1 (w_base a)) : E → ℝ) =ᵐ[
          volume.restrict (Ω : Set E)]
        fun x ↦ fderiv ℝ (fderiv ℝ (bump : E → ℝ)) x (e b) (e a) := fun a b ↦ by
      rw [hfo a]
      have hgrad_ψ : (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (ψ a)) :
          E → E) =ᵐ[volume.restrict (Ω : Set E)] fun x ↦ ∇ (ψ a : E → ℝ) x := by
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
        exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 (ψ a)
      filter_upwards [weakPartialL_apply_ae b (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (ψ a)),
        hgrad_ψ] with x hx1 hx2
      let L_a : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e a)
      have hcomp_fd : fderiv ℝ (g a) x (e b) =
          fderiv ℝ (fderiv ℝ (bump : E → ℝ)) x (e b) (e a) :=
        congrArg (fun φ : E →L[ℝ] ℝ ↦ φ (e b))
          (L_a.hasFDerivAt.comp x (hfd_cd.differentiable (by simp) x).hasFDerivAt).fderiv
      have hgrad_coord : (∇ (g a) x) b = fderiv ℝ (g a) x (e b) := by
        have hinn : ⟪∇ (g a) x, e b⟫_ℝ = fderiv ℝ (g a) x (e b) := inner_gradient_left
        rwa [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at hinn
      have hx1' : weakPartialL Ω b (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (ψ a)) x =
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (ψ a)) x b := hx1
      have hx2' : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (ψ a)) x b =
          (∇ (g a) x) b := congrArg (fun v : E ↦ v b) hx2
      exact hx1'.trans (hx2'.trans (hgrad_coord.trans hcomp_fd))
    refine Lp.ext ?_
    filter_upwards [hpart_ae i j, hpart_ae j i] with x hx1 hx2
    rw [hx1, hx2]
    exact (hbump_cd.contDiffAt.isSymmSndFDerivAt (by simp)).eq (e j) (e i)
  exact ⟨w_base, hval_ne, hw_bc, hcf⟩

private lemma smallBall_domain_props {n : ℕ} (hn : 2 ≤ n)
    {l₀ l₁ : Fin n → ℝ} (hl₀ : l₀ = fun _ ↦ -1 / 2) (hl₁ : l₁ = fun _ ↦ 1 / 2)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), Metric.isOpen_ball⟩) :
    (∀ i, l₀ i < l₁ i) ∧ Ω ≤ TauCeti.PDE.openBox l₀ l₁ ∧
    TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
    (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
    (0 : ℝ) < PDE.boxSteklovConst l₀ l₁ ∧
    (0 : ℝ) < 1 - 1 / PDE.boxSteklovConst l₀ l₁ := by
  subst hl₀; subst hl₁; subst hΩ
  have hl : ∀ _i : Fin n, (-1 / 2 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  have hsub : (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), Metric.isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin n))) ≤
      TauCeti.PDE.openBox (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) := fun x hx ↦ by
    change x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) at hx
    rw [Metric.mem_ball, dist_zero_right] at hx; rw [TauCeti.PDE.mem_openBox_iff]; intro i
    have hle : |x i| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x i
    rcases abs_lt.mp (hle.trans_lt hx) with ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  have hΩ_sm := TauCeti.PDE.isSmoothBoundedDomain_ball (0 : EuclideanSpace ℝ (Fin n))
    (R := 1 / 2) (by norm_num)
  have hΩ_ne : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)).Nonempty :=
    ⟨0, Metric.mem_ball_self (by norm_num)⟩
  let a : ℝ := PDE.boxSteklovConst (fun _ : Fin n ↦ (-1 / 2 : ℝ)) (fun _ ↦ 1 / 2)
  have ha_eq : a = (n : ℝ) * π ^ 2 := by
    dsimp only [a]; rw [PDE.boxSteklovConst_def]
    have h1 : ((1 : ℝ) / 2 - -1 / 2) = 1 := by norm_num
    simp only [h1, div_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ha_gt1 : 1 < a := by
    rw [ha_eq]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.two_le_pi]
  have ha_pos : 0 < a := by linarith
  exact ⟨hl, hsub, hΩ_sm, hΩ_ne, ha_pos, sub_pos.mpr ((div_lt_one ha_pos).mpr ha_gt1)⟩

private lemma exists_scaled_curlFree_initialData {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {θ K : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K)
    {w_base : Fin n → TauCeti.Wkp volume Ω 2 2}
    (hw_ne : TauCeti.Wkp.value 2 (w_base ⟨0, by omega⟩) ≠ 0)
    (hw_bc : ∀ j, TauCeti.Wkp.firstOrder 1 (w_base j) ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hw_cf : IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 1 (w_base j))) :
    ∃ u₀ : Fin n → TauCeti.Wkp volume Ω 2 2,
      TauCeti.Wkp.value 2 (u₀ ⟨0, by omega⟩) ≠ 0 ∧
      (∀ j, TauCeti.Wkp.firstOrder 1 (u₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
      IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 1 (u₀ j)) ∧
      (0 : ℝ) < θ - K * ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 := by
  let S_base : ℝ := ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (w_base j)‖ ^ 2
  have hS_nn : 0 ≤ S_base := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let δ : ℝ := Real.sqrt (θ / (2 * (K * S_base + 1)))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  let u₀ : Fin n → TauCeti.Wkp volume Ω 2 2 := fun j ↦ δ • w_base j
  let hfoL := TauCeti.Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1
  refine ⟨u₀, ?_, ?_, ?_, ?_⟩
  · dsimp only [u₀]; rw [← TauCeti.Wkp.valueL_apply, map_smul, TauCeti.Wkp.valueL_apply]
    exact smul_ne_zero hδ_pos.ne' hw_ne
  · intro j; dsimp only [u₀]
    rw [← TauCeti.Wkp.firstOrderL_apply, hfoL.map_smul, TauCeti.Wkp.firstOrderL_apply]
    exact Submodule.smul_mem _ δ (hw_bc j)
  · rw [isCurlFree_iff] at hw_cf ⊢; intro i j; dsimp only [u₀]
    have hsm : ∀ a b : Fin n, weakPartialL Ω b (TauCeti.Wkp.firstOrder 1 (δ • w_base a)) =
        δ • weakPartialL Ω b (TauCeti.Wkp.firstOrder 1 (w_base a)) := fun a b ↦ by
      rw [← TauCeti.Wkp.firstOrderL_apply, ← TauCeti.Wkp.firstOrderL_apply]
      exact ((weakPartialL Ω b).comp hfoL).map_smul δ (w_base a)
    rw [hsm i j, hsm j i, hw_cf i j]
  · have hsum_u₀ : ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 = δ ^ 2 * S_base := by
      dsimp only [u₀, S_base]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, norm_smul, Real.norm_of_nonneg hδ_pos.le, mul_pow]
    rw [hsum_u₀]; exact small_delta_bound hθ hK hS_nn

private lemma exists_smallBall_admissible_of_eq {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {l₀ l₁ : Fin n → ℝ} (hl₀ : l₀ = fun _ ↦ -1 / 2) (hl₁ : l₁ = fun _ ↦ 1 / 2)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), Metric.isOpen_ball⟩) :
    ∃ hΩ_sm : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (∀ i, l₀ i < l₁ i) ∧ Ω ≤ TauCeti.PDE.openBox l₀ l₁ ∧
      (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      (0 : ℝ) < 1 - 1 / PDE.boxSteklovConst l₀ l₁ ∧
      ∃ u₀ : Fin n → TauCeti.Wkp volume Ω 2 2,
        TauCeti.Wkp.value 2 (u₀ ⟨0, by omega⟩) ≠ 0 ∧
        (∀ j, TauCeti.Wkp.firstOrder 1 (u₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
        IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 1 (u₀ j)) ∧
        (0 : ℝ) < (1 - 1 / PDE.boxSteklovConst l₀ l₁) -
          (2 * navierSupConst hn hn7 hΩ_sm ^ 2 * (7 : ℝ) ^ 3 /
            (PDE.boxSteklovConst l₀ l₁ *
              (1 - 1 / PDE.boxSteklovConst l₀ l₁))) *
            ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 := by
  obtain ⟨hl, hsub, hΩ_sm, hΩ_ne, ha_pos, hθ_pos⟩ := smallBall_domain_props hn hl₀ hl₁ hΩ
  obtain ⟨w_base, hw_ne, hw_bc, hw_cf⟩ := exists_curlFree_nonzero_wkp2_ball hn hΩ
  refine ⟨hΩ_sm, hl, hsub, hΩ_ne, hθ_pos, ?_⟩
  exact exists_scaled_curlFree_initialData hn hθ_pos
    (div_nonneg (by positivity) (mul_nonneg ha_pos.le hθ_pos.le)) hw_ne hw_bc hw_cf

/-- For every spatial dimension `2 ≤ n ≤ 7`, the open ball `Ω = B(0, 1 / 2)` inside
`(-1 / 2, 1 / 2)ⁿ` is a nonempty smooth bounded domain satisfying
`1 - 1 / PDE.boxSteklovConst l₀ l₁ > 0` and admits a nonzero, curl-free datum
`u₀ ∈ (W^{2,2}(Ω))ⁿ` with `u₀ j ∈ H¹₀(Ω)` satisfying the strict small-data inequality with
canonical constant `navierSupConst`. -/
theorem exists_smallBall_admissible_initialData {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7) :
    ∃ (l₀ l₁ : Fin n → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
      (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      l₀ = (fun _ ↦ -1 / 2) ∧ l₁ = (fun _ ↦ 1 / 2) ∧
      Ω = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), Metric.isOpen_ball⟩ ∧
      (∀ i, l₀ i < l₁ i) ∧ Ω ≤ TauCeti.PDE.openBox l₀ l₁ ∧
      (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      (0 : ℝ) < 1 - 1 / PDE.boxSteklovConst l₀ l₁ ∧
      ∃ u₀ : Fin n → TauCeti.Wkp volume Ω 2 2,
        TauCeti.Wkp.value 2 (u₀ ⟨0, by omega⟩) ≠ 0 ∧
        (∀ j, TauCeti.Wkp.firstOrder 1 (u₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
        IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 1 (u₀ j)) ∧
        (0 : ℝ) < (1 - 1 / PDE.boxSteklovConst l₀ l₁) -
          (2 * navierSupConst hn hn7 hΩ ^ 2 * (7 : ℝ) ^ 3 /
            (PDE.boxSteklovConst l₀ l₁ *
              (1 - 1 / PDE.boxSteklovConst l₀ l₁))) *
            ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 := by
  obtain ⟨hΩ, hl, hsub, hΩ_ne, hθ, hu₀⟩ :=
    exists_smallBall_admissible_of_eq hn hn7 rfl rfl rfl
  exact ⟨_, _, _, hΩ, rfl, rfl, rfl, hl, hsub, hΩ_ne, hθ, hu₀⟩

end SmallBallWitness

end Papers.arxiv_2203_14739

end
