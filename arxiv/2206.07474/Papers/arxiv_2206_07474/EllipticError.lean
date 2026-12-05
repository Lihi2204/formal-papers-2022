module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingfeng Li, Xue-cheng Tai, Jiang Yang,
   Quanhui Zhu, "Priori Error Estimate of Deep Mixed Residual Method for Elliptic PDEs",
   arXiv:2206.07474, https://arxiv.org/abs/2206.07474. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07474.EllipticLosses
public import Papers.arxiv_2206_07474.ReQUNetwork

import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# A Posteriori and A Priori Elliptic Error Estimates for the Deep Mixed Residual Method

Formalizes Section 3 of `arXiv:2206.07474v1`:

1. Canonical boundary trace constant `traceConst` (`1 ≤ traceConst`), weak-Sobolev trace bounds,
   and the $H^1(\Omega)$ Poincaré–Friedrichs inequality `exists_poincare_trace_sq_const` /
   `poincareTraceConst` (`1 < poincareTraceConst`) proved under standard Lean axioms via
   Rellich–Kondrachov compactness.
2. Inner-product Sobolev Green identity `inner_sobolevDivL_add_inner_grad_eq_boundary`.
3. Section 3.1 (Neumann BVP): `neumann_posterror` (`lemma:posterror_1`),
   `neumann_loss_le_approx` (`lemma:losserror_1`), `neumann_error_of_empirical`,
   `neumann_error_of_empirical_sSup`, and `neumann_error_of_contDiff1` (`theorem:neumman`).
4. Section 3.2 (Dirichlet BVP): `dirichlet_posterror`,
   `norm_normalFrontierTraceL_le_of_bddOn_frontier` (`lemma:posterror_2`),
   `dirichlet_loss_le_approx` (`lemma:losserror_2`), `dirichlet_error_of_empirical`,
   `dirichlet_error_of_empirical_le_sqrt`, and `dirichlet_error_of_contDiff1`
   (`theorem:dirchlet`).
5. Section 3.3 abstract convergence rates `neumann_rate_of_approx` (`O(m^{-\gamma})`) and
   `dirichlet_rate_of_approx` (`O(m^{-\gamma/2})`), plus `witness_unitDisk_posterror`.

## Formalization Notes

1. In the proof of `\label{lemma:losserror_1}` (Section 3.1, line 377 of `Error_MRM_SINUMv0.tex`),
   `c₁` is written `max{1, 2λ₁, λ₂ C_Ω}` despite the `2 ‖ψ̃ - ∇u*‖_{L^2}^2` term on line 373; we
   use the valid constant `max 2 (max (2 * lam₁) (lam₂ * traceConst hd hΩ))`.
2. In the proof of `\label{lemma:losserror_2}` (Section 3.2, line 497 of `Error_MRM_SINUMv0.tex`),
   `C₄` is written `max{2, λ₂ C_Ω}` despite both `λ₂ C_Ω ‖φ̃ - u*‖_{H^1}^2` and
   `2 ‖∇(φ̃ - u*)‖_{L^2}^2` appearing on lines 493--494; we use the valid constant
   `2 + lam₂ * traceConst hd hΩ`.
-/

public section
noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Laplacian NNReal Topology

namespace Papers.arxiv_2206_07474

/-! ### 1. Canonical Trace & Poincaré–Friedrichs Constants -/

section TraceAndPoincareConstants
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Canonical squared $H^1(\Omega) \to L^2(\partial\Omega)$ trace constant
$C_\Omega := \max\{\|\gamma\|^2, 1\}$. -/
def traceConst (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  max (‖frontierTraceEuclidL hd hΩ‖ ^ 2) 1

/-- Definitional expansion of `traceConst`. -/
theorem traceConst_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    traceConst hd hΩ = max (‖frontierTraceEuclidL hd hΩ‖ ^ 2) 1 := by rfl

/-- Universal lower bound `1 ≤ traceConst hd hΩ`. -/
theorem one_le_traceConst (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    1 ≤ traceConst hd hΩ := by rw [traceConst_def]; exact le_max_right _ _

/-- Strict positivity `0 < traceConst hd hΩ`. -/
theorem pos_traceConst (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    0 < traceConst hd hΩ := zero_lt_one.trans_le (one_le_traceConst hd hΩ)

/-- Since `1 ≤ traceConst hd hΩ`, `√(traceConst hd hΩ) ≤ traceConst hd hΩ`. -/
theorem sqrt_traceConst_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Real.sqrt (traceConst hd hΩ) ≤ traceConst hd hΩ := by
  have h1 := one_le_traceConst hd hΩ; exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- Scalar boundary trace bound `‖γ v‖² ≤ traceConst hd hΩ * ‖v‖²`. -/
theorem norm_frontierTraceEuclidL_sq_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (v : W1p volume Ω 2) :
    ‖frontierTraceEuclidL hd hΩ v‖ ^ 2 ≤ traceConst hd hΩ * ‖v‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) ((frontierTraceEuclidL hd hΩ).le_opNorm v) 2
  rw [mul_pow] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by rw [traceConst_def]; exact le_max_left _ _)
    (sq_nonneg _))

/-- Vector boundary trace bound `‖γ_vec w‖² ≤ traceConst hd hΩ * ‖w‖²`. -/
theorem norm_vecFrontierTraceEuclidL_sq_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (w : SobolevH1Vec Ω) :
    ‖vecFrontierTraceEuclidL hd hΩ w‖ ^ 2 ≤ traceConst hd hΩ * ‖w‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [vecFrontierTraceEuclidL_apply]; exact norm_frontierTraceEuclidL_sq_le hd hΩ (w j)

/-- Normal boundary trace bound `‖γ_ν w‖² ≤ traceConst hd hΩ * ‖w‖²`. -/
theorem norm_normalFrontierTraceL_sq_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (w : SobolevH1Vec Ω) :
    ‖HDiv.normalFrontierTraceL hd hΩ w‖ ^ 2 ≤ traceConst hd hΩ * ‖w‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (HDiv.norm_normalFrontierTraceL_le hd hΩ w) 2).trans
    (norm_vecFrontierTraceEuclidL_sq_le hd hΩ w)

/-- **Poincaré–Friedrichs inequality with boundary trace**: on any bounded Lipschitz domain
$\Omega \subseteq \mathbb{R}^d$ ($0 < d$), there exists $C_{\mathrm{PF}} > 1$ such that
$\|u\|_{H^1(\Omega)}^2 \le C_{\mathrm{PF}} (\|\gamma u\|_{L^2(\partial\Omega)}^2 +
\|\nabla u\|_{L^2(\Omega)}^2)$ for all $u \in W^{1,2}(\Omega)$. -/
theorem exists_poincare_trace_sq_const (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C_PF : ℝ, 1 < C_PF ∧ ∀ u : W1p volume Ω 2,
      ‖u‖ ^ 2 ≤ C_PF * (‖frontierTraceEuclidL hd hΩ u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2) := by
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  · let T := (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).prod
      (frontierTraceEuclidL hd hΩ)
    have hK := isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ
    have hbound : ∀ u : W1p volume Ω 2,
        ‖u‖ ≤ 1 * ‖T u‖ + ‖W1p.valueL (mu := volume) (Omega := Ω) (p := 2) u‖ := fun u ↦ by
      have hle : ‖W1p.gradient u‖ ≤ ‖T u‖ := by
        simpa only [T, ContinuousLinearMap.prod_apply, W1p.gradientL_apply, Prod.norm_def] using
          le_max_left ‖W1p.gradient u‖ ‖frontierTraceEuclidL hd hΩ u‖
      rw [one_mul, add_comm, W1p.valueL_apply]
      exact (W1p.norm_le_norm_value_add_norm_gradient u).trans (by gcongr)
    have hdisj : Disjoint T.ker (⊤ : Submodule ℝ (W1p volume Ω 2)) := by
      rw [Submodule.disjoint_def]; intro u hu _
      have hker := LinearMap.mem_ker.mp hu
      have hgrad : W1p.gradient u = 0 := by
        simpa only [T, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
          W1p.gradientL_apply, Prod.fst_zero] using congrArg Prod.fst hker
      have htr : frontierTraceEuclidL hd hΩ u = 0 := by
        simpa only [T, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
          Prod.snd_zero] using congrArg Prod.snd hker
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'; subst hn
      obtain ⟨R, hR⟩ := (isBoundedLipschitzDomain_iff.mp hΩ).1.subset_ball
        (0 : EuclideanSpace ℝ (Fin (n + 1)))
      have hv := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR
        ((mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ u).mpr htr)
      rw [hgrad, norm_zero, mul_zero] at hv
      exact W1p.ext_value ((norm_le_zero_iff.mp hv).trans (by rw [← W1p.valueL_apply, map_zero]))
    obtain ⟨c, hc, hlin⟩ :=
      T.exists_pos_mul_norm_le_of_compact_estimate hK hbound isClosed_univ hdisj
    have hle_sq : ∀ u : W1p volume Ω 2,
        ‖u‖ ^ 2 ≤ c⁻¹ ^ 2 * (‖frontierTraceEuclidL hd hΩ u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2) := by
      intro u
      have h2 : c ^ 2 * ‖u‖ ^ 2 ≤ ‖T u‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hlin u Submodule.mem_top) 2
      have hmax : ‖T u‖ ^ 2 ≤ ‖frontierTraceEuclidL hd hΩ u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2 := by
        simp only [T, Prod.norm_def, ContinuousLinearMap.prod_apply, W1p.gradientL_apply]
        rcases le_total ‖W1p.gradient u‖ ‖frontierTraceEuclidL hd hΩ u‖ with hle | hle
        · rw [max_eq_right hle]; exact le_add_of_nonneg_right (sq_nonneg _)
        · rw [max_eq_left hle]; exact le_add_of_nonneg_left (sq_nonneg _)
      have h4 := mul_le_mul_of_nonneg_left (h2.trans hmax) (sq_nonneg c⁻¹)
      rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul] at h4
    exact ⟨c⁻¹ ^ 2, HDiv.one_lt_poincare_trace_sq_const hd hΩ hne hle_sq, hle_sq⟩
  · have hmu0 : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) univ = 0 := by
      rw [Measure.restrict_apply_univ, Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    refine ⟨2, by norm_num, fun u ↦ ?_⟩
    have hv0 : W1p.value u = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr (ae_iff.mpr <|
      le_antisymm ((measure_mono (subset_univ _)).trans_eq hmu0) zero_le)
    rw [W1p.ext_value (hv0.trans (by rw [← W1p.valueL_apply, map_zero])), norm_zero,
      zero_pow two_ne_zero]; positivity

/-- Canonical Poincaré–Friedrichs trace constant $\tilde{C}_\Omega > 1$. -/
def poincareTraceConst (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  Classical.choose (exists_poincare_trace_sq_const hd hΩ)

/-- Definitional expansion of `poincareTraceConst`. -/
theorem poincareTraceConst_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    poincareTraceConst hd hΩ = Classical.choose (exists_poincare_trace_sq_const hd hΩ) := by rfl

/-- Universal strict lower bound `1 < poincareTraceConst hd hΩ`. -/
theorem one_lt_poincareTraceConst (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    1 < poincareTraceConst hd hΩ := by
  rw [poincareTraceConst_def]
  exact (Classical.choose_spec (exists_poincare_trace_sq_const hd hΩ)).1

/-- Strict positivity `0 < poincareTraceConst hd hΩ`. -/
theorem pos_poincareTraceConst (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    0 < poincareTraceConst hd hΩ := zero_lt_one.trans (one_lt_poincareTraceConst hd hΩ)

/-- **Poincaré–Friedrichs trace inequality**:
$\|u\|_{H^1(\Omega)}^2 \le \tilde{C}_\Omega (\|\gamma u\|_{L^2(\partial\Omega)}^2 +
\|\nabla u\|_{L^2(\Omega)}^2)$. -/
theorem poincare_trace_sq_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (u : W1p volume Ω 2) :
    ‖u‖ ^ 2 ≤ poincareTraceConst hd hΩ *
      (‖frontierTraceEuclidL hd hΩ u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2) := by
  rw [poincareTraceConst_def]
  exact (Classical.choose_spec (exists_poincare_trace_sq_const hd hΩ)).2 u

end TraceAndPoincareConstants

/-! ### 2. Weak Sobolev Green Inner-Product Identity & Shared Helpers -/

section GreenIdentityAndHelpers

private lemma inner_lp2_eq_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p q : Lp ℝ 2 μ) : ⟪p, q⟫_ℝ = ∫ x, p x * q x ∂μ :=
  (L2.inner_def p q).trans <| integral_congr_ae (.of_forall fun _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial, mul_comm])

/-- Hilbert inner-product form of Sobolev Green's divergence identity:
$\langle \mathrm{div}(\boldsymbol{w}), v \rangle_{L^2(\Omega)} +
\langle \boldsymbol{w}, \nabla v \rangle_{L^2(\Omega)^d} =
\langle \gamma_{\boldsymbol{n}} \boldsymbol{w}, \gamma v \rangle_{L^2(\partial\Omega)}$. -/
theorem inner_sobolevDivL_add_inner_grad_eq_boundary {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w : SobolevH1Vec Ω) (v : W1p volume Ω 2) :
    ⟪sobolevDivL w, W1p.value v⟫_ℝ + ⟪sobolevH1VecValueL w, w1pGradPiLp v⟫_ℝ =
      ⟪HDiv.normalFrontierTraceL hd hΩ w, frontierTraceEuclidL hd hΩ v⟫_ℝ := by
  have hint (j : Fin d) : Integrable (fun x ↦ sobolevH1VecValueL w j x * w1pPartialDerivL j v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (L2.integrable_inner (w1pPartialDerivL j v) (sobolevH1VecValueL w j)).congr
      (.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial])
  have h2 : ⟪sobolevH1VecValueL w, w1pGradPiLp v⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ j : Fin d, sobolevH1VecValueL w j x * w1pPartialDerivL j v x := by
    rw [PiLp.inner_apply]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (integral_finsetSum Finset.univ fun j _ ↦ hint j).symm
    rw [w1pGradPiLp_apply v j, inner_lp2_eq_integral_mul]
  rw [inner_lp2_eq_integral_mul, h2, inner_lp2_eq_integral_mul]
  exact HDiv.integral_sobolevDivL_mul_add_inner_eq_boundary hd hΩ w v

private lemma inner_le_const_mul_sq_add_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : ℝ} (hC : 0 < C) (a b : H) :
    ⟪a, b⟫_ℝ ≤ C * ‖a‖ ^ 2 + (4 * C)⁻¹ * ‖b‖ ^ 2 := by
  have h1 := real_inner_le_norm a b; have h2 := sq_nonneg (2 * C * ‖a‖ - ‖b‖)
  have h4 : 4 * C * (C * ‖a‖ ^ 2 + (4 * C)⁻¹ * ‖b‖ ^ 2 - ‖a‖ * ‖b‖) =
      (2 * C * ‖a‖ - ‖b‖) ^ 2 := by field_simp [hC.ne']; ring
  linarith [nonneg_of_mul_nonneg_right (h4 ▸ h2) (by positivity)]

private lemma inner_le_half_mul_sq_add_inv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : ℝ} (hC : 0 < C) (a b : H) :
    ⟪a, b⟫_ℝ ≤ (C / 2) * ‖a‖ ^ 2 + (2 * C)⁻¹ * ‖b‖ ^ 2 := by
  have h := inner_le_const_mul_sq_add_div (half_pos hC) a b
  rwa [show 4 * (C / 2) = 2 * C by ring] at h

private lemma inv_four_mul_le {C x y : ℝ} (hC : 0 < C) (h : x ≤ C * y) :
    (4 * C)⁻¹ * x ≤ (1 / 4 : ℝ) * y :=
  (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (by linarith))).trans_eq (by field_simp [hC.ne'])

private lemma norm_sub_sq_le_two_mul_add {H : Type*} [NormedAddCommGroup H] (a b : H) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2; nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_add_sq_le_two_mul_add {H : Type*} [NormedAddCommGroup H] (a b : H) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by simpa using norm_sub_sq_le_two_mul_add a (-b)

private lemma neumann_hid_hilbert {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] {u₁ φ₁ e₁ f₁ ψd : H₁} {u₂ φ₂ ψ₂ e₂ : H₂}
    {g₁ ψb e₃ : H₃} (he₁ : e₁ = φ₁ - u₁) (he₂ : e₂ = φ₂ - u₂)
    (hvar : ⟪u₂, e₂⟫_ℝ + ⟪u₁, e₁⟫_ℝ = ⟪f₁, e₁⟫_ℝ + ⟪g₁, e₃⟫_ℝ)
    (hgreen : ⟪ψd, e₁⟫_ℝ + ⟪ψ₂, e₂⟫_ℝ = ⟪ψb, e₃⟫_ℝ) :
    ‖e₁‖ ^ 2 + ‖e₂‖ ^ 2 = ⟪ψb - g₁, e₃⟫_ℝ + ⟪φ₂ - ψ₂, e₂⟫_ℝ + ⟪-ψd + φ₁ - f₁, e₁⟫_ℝ := by
  subst he₁ he₂; rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_add_left, inner_neg_left]; linarith

private lemma dirichlet_hid_hilbert {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] {ψd f₁ e₁ : H₁} {u₂ φ₂ ψ₂ e₂ : H₂}
    {ugb ψb e₃ : H₃} (he₂ : e₂ = φ₂ - u₂) (hgu : -⟪ugb, e₃⟫_ℝ + ⟪u₂, e₂⟫_ℝ = ⟪f₁, e₁⟫_ℝ)
    (hgw : ⟪ψd, e₁⟫_ℝ + ⟪ψ₂, e₂⟫_ℝ = ⟪ψb, e₃⟫_ℝ) :
    ‖e₂‖ ^ 2 = ⟪ψb - ugb, e₃⟫_ℝ + ⟪φ₂ - ψ₂, e₂⟫_ℝ + ⟪-ψd - f₁, e₁⟫_ℝ := by
  subst he₂; rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_neg_left]; linarith

private lemma neumann_div_split {G : Type*} [AddCommGroup G] {dψ du φ u f e : G}
    (hdu : -du + u - f = 0) (he : e = φ - u) : dψ - du = -(-dψ + φ - f) + e := by
  rw [show du = u - f by rw [← add_zero du, ← hdu]; abel, he]; abel

private lemma neumann_res_split {G : Type*} [AddCommGroup G] {dψ du φ u f : G}
    (hdu : -du + u - f = 0) : -dψ + φ - f = -(dψ - du) + (φ - u) := by
  rw [show du = u - f by rw [← add_zero du, ← hdu]; abel]; abel

private lemma dirichlet_div_split {G : Type*} [AddCommGroup G] {dψ du f : G}
    (hdu : -du - f = 0) : dψ - du = -(-dψ - f) := by
  rw [show du = -f by rw [← add_zero du, ← hdu]; abel]; abel

private lemma grad_diff_split {G : Type*} [AddCommGroup G] (a b c : G) :
    b - c = (b - a) + (a - c) := by abel

private lemma grad_pair_split {G : Type*} [AddCommGroup G] (a b : G) {c d : G} (h : c = d) :
    a - b = (a - c) - (b - d) := by subst h; abel

private lemma sobolevDivL_sub {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w₁ w₂ : SobolevH1Vec Ω) : sobolevDivL (w₁ - w₂) = sobolevDivL w₁ - sobolevDivL w₂ :=
  map_sub _ w₁ w₂

private lemma sobolevH1VecValueL_sub {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w₁ w₂ : SobolevH1Vec Ω) :
    sobolevH1VecValueL (w₁ - w₂) = sobolevH1VecValueL w₁ - sobolevH1VecValueL w₂ :=
  map_sub _ w₁ w₂

private lemma frontierTraceEuclidL_sub {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (u v : W1p volume Ω 2) :
    frontierTraceEuclidL hd hΩ (u - v) =
      frontierTraceEuclidL hd hΩ u - frontierTraceEuclidL hd hΩ v := map_sub _ u v

private lemma norm_w1p_sq_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : W1p volume Ω 2) :
    ‖u‖ ^ 2 = ‖W1p.value u‖ ^ 2 + ‖w1pGradPiLp u‖ ^ 2 := by
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, norm_w1pGradPiLp_sq]

private lemma w1p_value_sub {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u v : W1p volume Ω 2) : W1p.value (u - v) = W1p.value u - W1p.value v := by
  rw [← W1p.valueL_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, map_sub]

private lemma sobolevH1VecValueL_sub_grad_sq_le {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsClassicalC2OnClosure Ω u) (φ : W1p volume Ω 2)
    (ψ : SobolevH1Vec Ω) :
    ‖sobolevH1VecValueL (ψ - hu.gradToSobolevH1Vec hΩb)‖ ^ 2 ≤
      2 * gradResidual φ ψ ^ 2 + 2 * ‖w1pGradPiLp (φ - hu.toW1p hΩb)‖ ^ 2 := by
  rw [sobolevH1VecValueL_sub, ← hu.w1pGradPiLp_toW1p_eq hΩb, grad_diff_split (w1pGradPiLp φ),
    ← w1pGradPiLp_sub, gradResidual_def, norm_sub_rev (w1pGradPiLp φ) (sobolevH1VecValueL ψ)]
  exact norm_add_sq_le_two_mul_add _ _

private lemma gradResidual_sq_le_c2 {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsClassicalC2OnClosure Ω u) (φ : W1p volume Ω 2)
    (ψ : SobolevH1Vec Ω) :
    gradResidual φ ψ ^ 2 ≤ 2 * ‖w1pGradPiLp (φ - hu.toW1p hΩb)‖ ^ 2 +
      2 * ‖sobolevH1VecValueL (ψ - hu.gradToSobolevH1Vec hΩb)‖ ^ 2 := by
  rw [gradResidual_def, w1pGradPiLp_sub, sobolevH1VecValueL_sub,
    grad_pair_split (w1pGradPiLp φ) (sobolevH1VecValueL ψ) (hu.w1pGradPiLp_toW1p_eq hΩb)]
  exact norm_sub_sq_le_two_mul_add _ _

private lemma le_csInf_linear_sum {A B : Set ℝ} (hAne : A.Nonempty) (hBne : B.Nonempty)
    {c₁ c₂ L : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : ∀ x ∈ A, ∀ y ∈ B, L ≤ c₁ * x + c₂ * y) : L ≤ c₁ * sInf A + c₂ * sInf B := by
  have hB : ∀ x ∈ A, (L - c₁ * x) / c₂ ≤ sInf B := fun x hx ↦
    le_csInf hBne fun y hy ↦ (div_le_iff₀ hc₂).mpr (by linarith [h x hx y hy])
  have hA : (L - c₂ * sInf B) / c₁ ≤ sInf A := le_csInf hAne fun x hx ↦
    (div_le_iff₀ hc₁).mpr (by have := (div_le_iff₀ hc₂).mp (hB x hx); linarith)
  linarith [(div_le_iff₀ hc₁).mp hA]

private lemma iInf_subtype_eq_sInf_image {α : Type*} (S : Set α) (f : α → ℝ) :
    (⨅ x : S, f x.1) = sInf (f '' S) := by rw [iInf]; congr 1; ext y; simp

private lemma loss_min_le_of_uniform_err {a b a' b' E : ℝ} (hmin : b ≤ b')
    (ha : |a - b| ≤ E / 2) (ha' : |a' - b'| ≤ E / 2) : 0 ≤ E ∧ a ≤ E + a' :=
  ⟨by linarith [(abs_nonneg (a - b)).trans ha], by linarith [(abs_le.mp ha).2, (abs_le.mp ha').1]⟩

private lemma sub_le_mul_add_of_two_le {L₁ E₁ s₁ s₂ c : ℝ} (hc : 2 ≤ c) (hE₁ : 0 ≤ E₁)
    (hS : L₁ - E₁ ≤ c * s₁ + c * s₂) : L₁ ≤ c * (E₁ + (s₁ + s₂)) := by nlinarith

end GreenIdentityAndHelpers

/-! ### 3. Section 3.1: Neumann A Posteriori, Loss Approximation, and Empirical Error -/

section NeumannErrorAnalysis
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma neumann_posterror_alg {e_sq v_sq g_sq tr_sq rb rg re CΩ hdiv_sq val_sq div_sq : ℝ}
    (he : e_sq = v_sq + g_sq)
    (hid : e_sq ≤ (CΩ * rb ^ 2 + (4 * CΩ)⁻¹ * tr_sq) +
      ((1 / 2) * rg ^ 2 + (1 / 2) * g_sq) + ((1 / 2) * re ^ 2 + (1 / 2) * v_sq))
    (htr : (4 * CΩ)⁻¹ * tr_sq ≤ (1 / 4) * e_sq) (hh : hdiv_sq = val_sq + div_sq)
    (hv : val_sq ≤ 2 * rg ^ 2 + 2 * g_sq) (hdv : div_sq ≤ 2 * re ^ 2 + 2 * v_sq) :
    e_sq ≤ 4 * CΩ * rb ^ 2 + 2 * rg ^ 2 + 2 * re ^ 2 ∧
      hdiv_sq ≤ 6 * rg ^ 2 + 6 * re ^ 2 + 8 * CΩ * rb ^ 2 :=
  ⟨by linarith, by linarith⟩

private lemma neumann_loss_pointwise_alg {rg_sq re_sq rb_sq v_sq g_sq u_sq psi_v psi_d psi_h1
    lam₁ lam₂ CΩ c₁ c₂ : ℝ}
    (hrg : rg_sq ≤ 2 * g_sq + 2 * psi_v) (hre : re_sq ≤ 2 * psi_d + 2 * v_sq)
    (hrb : rb_sq ≤ CΩ * psi_h1) (hu : u_sq = v_sq + g_sq) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hc1_2 : 2 ≤ c₁) (hc1_l : 2 * lam₁ ≤ c₁) (hc1_b : lam₂ * CΩ ≤ c₁) (hc2_2 : 2 ≤ c₂)
    (hc2_l : 2 * lam₁ ≤ c₂) (hpv : 0 ≤ psi_v) (hpd : 0 ≤ psi_d) (hph : 0 ≤ psi_h1)
    (hv : 0 ≤ v_sq) (hg : 0 ≤ g_sq) :
    rg_sq + lam₁ * re_sq + lam₂ * rb_sq ≤ c₁ * ((psi_v + psi_d) + psi_h1) + c₂ * u_sq := by
  nlinarith [mul_le_mul_of_nonneg_left hre hlam₁, mul_le_mul_of_nonneg_left hrb hlam₂]

/-- **Neumann a posteriori error estimate**:
for any classical Neumann solution $u^*_N$ and $(\phi, \boldsymbol{\psi}) \in W^{1,2}(\Omega)
\times H^1(\Omega; \mathbb{R}^d)$, both $\|\phi - u^*_N\|_{H^1(\Omega)}^2$ and
$\|\boldsymbol{\psi} - \nabla u^*_N\|_{H(\mathrm{div}; \Omega)}^2$ are explicitly controlled by
$R_g^2$, $(R^N_e)^2$, and $(R^N_b)^2$. -/
theorem neumann_posterror (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsNeumannClassicalSol Ω f g₁ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₁_ae : (g₁Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₁)
    (φ : W1p volume Ω 2) (ψ : SobolevH1Vec Ω) :
    let CΩ := traceConst hd hΩ
    ‖φ - hu.c2.toW1p hΩb‖ ^ 2 ≤ 4 * CΩ * neumannBdryResidual hd hΩ g₁Lp ψ ^ 2 +
        2 * gradResidual φ ψ ^ 2 + 2 * neumannEqResidual fLp φ ψ ^ 2 ∧
      ‖HDiv.ofSobolevH1VecL ψ - HDiv.ofSobolevH1VecL (hu.c2.gradToSobolevH1Vec hΩb)‖ ^ 2 ≤
        6 * gradResidual φ ψ ^ 2 + 6 * neumannEqResidual fLp φ ψ ^ 2 +
          8 * CΩ * neumannBdryResidual hd hΩ g₁Lp ψ ^ 2 := by
  intro CΩ
  let uStar := hu.c2.toW1p hΩb; let ug := hu.c2.gradToSobolevH1Vec hΩb; let e := φ - uStar
  have he_val := w1p_value_sub φ uStar
  have hid := (norm_w1p_sq_eq e).trans (neumann_hid_hilbert he_val (w1pGradPiLp_sub φ uStar)
    (hu.variational_identity_inner hd hΩ hΩb hf_ae hg₁_ae e)
    (inner_sobolevDivL_add_inner_grad_eq_boundary hd hΩ ψ e))
  have hCΩ_pos : 0 < CΩ := pos_traceConst hd hΩ
  have hb1 : ⟪HDiv.normalFrontierTraceL hd hΩ ψ - g₁Lp, frontierTraceEuclidL hd hΩ e⟫_ℝ ≤
      CΩ * neumannBdryResidual hd hΩ g₁Lp ψ ^ 2 +
        (4 * CΩ)⁻¹ * ‖frontierTraceEuclidL hd hΩ e‖ ^ 2 := by
    rw [neumannBdryResidual_def]; exact inner_le_const_mul_sq_add_div hCΩ_pos _ _
  have hb2 : ⟪w1pGradPiLp φ - sobolevH1VecValueL ψ, w1pGradPiLp e⟫_ℝ ≤
      (1 / 2 : ℝ) * gradResidual φ ψ ^ 2 + (1 / 2 : ℝ) * ‖w1pGradPiLp e‖ ^ 2 :=
    (inner_le_half_mul_sq_add_inv one_pos _ _).trans_eq
      (by rw [gradResidual_def, mul_one, ← one_div])
  have hb3 : ⟪-sobolevDivL ψ + W1p.value φ - fLp, W1p.value e⟫_ℝ ≤
      (1 / 2 : ℝ) * neumannEqResidual fLp φ ψ ^ 2 + (1 / 2 : ℝ) * ‖W1p.value e‖ ^ 2 :=
    (inner_le_half_mul_sq_add_inv one_pos _ _).trans_eq
      (by rw [neumannEqResidual_def, mul_one, ← one_div])
  have hdiv_ug : -sobolevDivL ug + W1p.value uStar - fLp = 0 := norm_eq_zero.mp <| by
    rw [← neumannEqResidual_def]
    exact (hu.expectedLossNeumann_eq_zero hd hΩ hΩb hf_ae hg₁_ae 1 1).1
  have hdiv_bd : ‖sobolevDivL (ψ - ug)‖ ^ 2 ≤
      2 * neumannEqResidual fLp φ ψ ^ 2 + 2 * ‖W1p.value e‖ ^ 2 := by
    rw [sobolevDivL_sub, neumann_div_split hdiv_ug he_val, neumannEqResidual_def]
    simpa only [norm_neg] using
      norm_add_sq_le_two_mul_add (-(-sobolevDivL ψ + W1p.value φ - fLp)) (W1p.value e)
  rw [← map_sub HDiv.ofSobolevH1VecL ψ ug, HDiv.norm_ofSobolevH1VecL_sq]
  exact neumann_posterror_alg (norm_w1p_sq_eq e)
    (hid.le.trans (add_le_add (add_le_add hb1 hb2) hb3))
    (inv_four_mul_le hCΩ_pos (norm_frontierTraceEuclidL_sq_le hd hΩ e)) rfl
    (sobolevH1VecValueL_sub_grad_sq_le hΩb hu.c2 φ ψ) hdiv_bd

/-- Constant converting `expectedLossNeumann` into squared $H^1$ and $H(\mathrm{div})$ errors. -/
def neumannPostConst (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (lam₁ lam₂ : ℝ) : ℝ := max 6 (max (6 / lam₁) (8 * traceConst hd hΩ / lam₂))

/-- Definitional expansion of `neumannPostConst`. -/
theorem neumannPostConst_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (lam₁ lam₂ : ℝ) :
    neumannPostConst hd hΩ lam₁ lam₂ =
      max 6 (max (6 / lam₁) (8 * traceConst hd hΩ / lam₂)) := by rfl

/-- Universal lower bound `6 ≤ neumannPostConst hd hΩ lam₁ lam₂`. -/
theorem six_le_neumannPostConst (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (lam₁ lam₂ : ℝ) :
    6 ≤ neumannPostConst hd hΩ lam₁ lam₂ := by rw [neumannPostConst_def]; exact le_max_left _ _

/-- **Expected-loss form of `neumann_posterror`**: for $\lambda_1, \lambda_2 > 0$, both
$\|\phi - u^*_N\|_{H^1}^2$ and $\|\boldsymbol{\psi} - \nabla u^*_N\|_{H(\mathrm{div})}^2$ are
bounded by `neumannPostConst hd hΩ lam₁ lam₂ * expectedLossNeumann ... φ ψ`. -/
theorem neumann_error_le_expectedLoss (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsNeumannClassicalSol Ω f g₁ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₁_ae : (g₁Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₁)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (φ : W1p volume Ω 2) (ψ : SobolevH1Vec Ω) :
    let K := neumannPostConst hd hΩ lam₁ lam₂
    let L := expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ φ ψ
    ‖φ - hu.c2.toW1p hΩb‖ ^ 2 ≤ K * L ∧
      ‖HDiv.ofSobolevH1VecL ψ - HDiv.ofSobolevH1VecL (hu.c2.gradToSobolevH1Vec hΩb)‖ ^ 2 ≤
        K * L := by
  intro K L; have ⟨h1, h2⟩ := neumann_posterror hd hΩ hΩb hu hf_ae hg₁_ae φ ψ
  have hk1 : (6 : ℝ) ≤ K := six_le_neumannPostConst hd hΩ lam₁ lam₂
  have hk2 : 6 ≤ K * lam₁ := (div_le_iff₀ hlam₁).mp <|
    ((le_max_left _ _).trans (le_max_right _ _)).trans_eq
      (neumannPostConst_def hd hΩ lam₁ lam₂).symm
  have hk3 : 8 * traceConst hd hΩ ≤ K * lam₂ := (div_le_iff₀ hlam₂).mp <|
    ((le_max_right _ _).trans (le_max_right _ _)).trans_eq
      (neumannPostConst_def hd hΩ lam₁ lam₂).symm
  have hKL : 6 * gradResidual φ ψ ^ 2 + 6 * neumannEqResidual fLp φ ψ ^ 2 +
      8 * traceConst hd hΩ * neumannBdryResidual hd hΩ g₁Lp ψ ^ 2 ≤ K * L := by
    dsimp only [L]; rw [expectedLossNeumann_def]
    nlinarith [sq_nonneg (gradResidual φ ψ), sq_nonneg (neumannEqResidual fLp φ ψ),
      sq_nonneg (neumannBdryResidual hd hΩ g₁Lp ψ)]
  have h12 : 4 * traceConst hd hΩ * neumannBdryResidual hd hΩ g₁Lp ψ ^ 2 +
      2 * gradResidual φ ψ ^ 2 + 2 * neumannEqResidual fLp φ ψ ^ 2 ≤ K * L := hKL.trans' <| by
    nlinarith [sq_nonneg (neumannBdryResidual hd hΩ g₁Lp ψ), sq_nonneg (gradResidual φ ψ),
      sq_nonneg (neumannEqResidual fLp φ ψ), pos_traceConst hd hΩ]
  exact ⟨h1.trans h12, h2.trans hKL⟩

/-- Constant $c_1(\lambda_1, \lambda_2) := \max\{2, 2\lambda_1, \lambda_2 C_\Omega\}$ in
`neumann_loss_le_approx`. -/
def neumannLossConst (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (lam₁ lam₂ : ℝ) : ℝ := max 2 (max (2 * lam₁) (lam₂ * traceConst hd hΩ))

/-- Definitional expansion of `neumannLossConst`. -/
theorem neumannLossConst_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (lam₁ lam₂ : ℝ) :
    neumannLossConst hd hΩ lam₁ lam₂ =
      max 2 (max (2 * lam₁) (lam₂ * traceConst hd hΩ)) := by rfl

/-- Universal lower bound `2 ≤ neumannLossConst hd hΩ lam₁ lam₂`. -/
theorem two_le_neumannLossConst (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (lam₁ lam₂ : ℝ) :
    2 ≤ neumannLossConst hd hΩ lam₁ lam₂ := by rw [neumannLossConst_def]; exact le_max_left _ _

/-- **Neumann expected-loss approximation bound (`\label{lemma:losserror_1}`, pointwise form)**:
for $\lambda_1, \lambda_2 \ge 0$ and any $\tilde{\phi} \in W^{1,2}(\Omega)$,
$\tilde{\boldsymbol{\psi}} \in H^1(\Omega; \mathbb{R}^d)$,
$L^N(\tilde{\phi}, \tilde{\boldsymbol{\psi}}) \le c_1 (\|\tilde{\boldsymbol{\psi}} -
\nabla u^*_N\|_{H(\mathrm{div})}^2 + \|\tilde{\boldsymbol{\psi}} - \nabla u^*_N\|_{H^1}^2)
+ c_2 \|\tilde{\phi} - u^*_N\|_{H^1}^2$. -/
theorem neumann_loss_le_approx_pointwise (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsNeumannClassicalSol Ω f g₁ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₁_ae : (g₁Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₁)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (φTilde : W1p volume Ω 2) (ψTilde : SobolevH1Vec Ω) :
    let uStar := hu.c2.toW1p hΩb
    let ug := hu.c2.gradToSobolevH1Vec hΩb
    let c₁ := neumannLossConst hd hΩ lam₁ lam₂
    let c₂ := max 2 (2 * lam₁)
    expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ φTilde ψTilde ≤
      c₁ * (‖HDiv.ofSobolevH1VecL (ψTilde - ug)‖ ^ 2 + ‖ψTilde - ug‖ ^ 2) +
        c₂ * ‖φTilde - uStar‖ ^ 2 := by
  intro uStar ug c₁ c₂
  have heq0 := hu.expectedLossNeumann_eq_zero hd hΩ hΩb hf_ae hg₁_ae 1 1
  have hdiv_ug : -sobolevDivL ug + W1p.value uStar - fLp = 0 :=
    norm_eq_zero.mp (by rw [← neumannEqResidual_def]; exact heq0.1)
  have hbd_ug : HDiv.normalFrontierTraceL hd hΩ ug = g₁Lp :=
    sub_eq_zero.mp (norm_eq_zero.mp (by rw [← neumannBdryResidual_def]; exact heq0.2.1))
  have hre : neumannEqResidual fLp φTilde ψTilde ^ 2 ≤
      2 * ‖sobolevDivL (ψTilde - ug)‖ ^ 2 + 2 * ‖W1p.value (φTilde - uStar)‖ ^ 2 := by
    rw [neumannEqResidual_def, sobolevDivL_sub, w1p_value_sub, neumann_res_split hdiv_ug]
    simpa only [norm_neg] using
      norm_add_sq_le_two_mul_add (-(sobolevDivL ψTilde - sobolevDivL ug))
        (W1p.value φTilde - W1p.value uStar)
  have hrb : neumannBdryResidual hd hΩ g₁Lp ψTilde ^ 2 ≤
      traceConst hd hΩ * ‖ψTilde - ug‖ ^ 2 := by
    rw [neumannBdryResidual_def, ← hbd_ug, ← map_sub (HDiv.normalFrontierTraceL hd hΩ) ψTilde ug]
    exact norm_normalFrontierTraceL_sq_le hd hΩ (ψTilde - ug)
  rw [expectedLossNeumann_def, HDiv.norm_ofSobolevH1VecL_sq]
  exact neumann_loss_pointwise_alg (gradResidual_sq_le_c2 hΩb hu.c2 φTilde ψTilde) hre hrb
    (norm_w1p_sq_eq (φTilde - uStar)) hlam₁ hlam₂ (two_le_neumannLossConst hd hΩ lam₁ lam₂)
    (by dsimp only [c₁]; rw [neumannLossConst_def]
        exact (le_max_left _ _).trans (le_max_right _ _))
    (by dsimp only [c₁]; rw [neumannLossConst_def]
        exact (le_max_right _ _).trans (le_max_right _ _))
    (le_max_left _ _) (le_max_right _ _)
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)

/-- **Neumann expected-loss approximation bound (`\label{lemma:losserror_1}`, infimum & minimizer
form)**: on sets $V \subseteq W^{1,2}(\Omega)$ and $W \subseteq H^1(\Omega; \mathbb{R}^d)$, any
population minimizer $(\phi^*, \boldsymbol{\psi}^*) \in V \times W$ satisfies the `sInf`
approximation bound. -/
theorem neumann_loss_le_approx (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsNeumannClassicalSol Ω f g₁ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₁_ae : (g₁Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₁)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    {V : Set (W1p volume Ω 2)} {W : Set (SobolevH1Vec Ω)}
    {φStar : W1p volume Ω 2} (hφStar : φStar ∈ V) {ψStar : SobolevH1Vec Ω} (hψStar : ψStar ∈ W)
    (hmin : ∀ φ ∈ V, ∀ ψ ∈ W,
      expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ φStar ψStar ≤
        expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ φ ψ) :
    let uStar := hu.c2.toW1p hΩb
    let ug := hu.c2.gradToSobolevH1Vec hΩb
    let c₁ := neumannLossConst hd hΩ lam₁ lam₂
    let c₂ := max 2 (2 * lam₁)
    let SW := (fun ψ : SobolevH1Vec Ω ↦
      ‖HDiv.ofSobolevH1VecL (ψ - ug)‖ ^ 2 + ‖ψ - ug‖ ^ 2) '' W
    let SV := (fun φ : W1p volume Ω 2 ↦ ‖φ - uStar‖ ^ 2) '' V
    BddBelow SW ∧ BddBelow SV ∧
      expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ φStar ψStar ≤ c₁ * sInf SW + c₂ * sInf SV := by
  intro uStar ug c₁ c₂ SW SV
  refine ⟨⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩, ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩, ?_⟩
  refine le_csInf_linear_sum (Set.Nonempty.image _ ⟨ψStar, hψStar⟩)
    (Set.Nonempty.image _ ⟨φStar, hφStar⟩)
    (zero_lt_two.trans_le (two_le_neumannLossConst hd hΩ lam₁ lam₂))
    (zero_lt_two.trans_le (le_max_left 2 (2 * lam₁))) ?_
  rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨φ, hφ, rfl⟩
  exact (hmin φ hφ ψ hψ).trans
    (neumann_loss_le_approx_pointwise hd hΩ hΩb hu hf_ae hg₁_ae hlam₁ hlam₂ φ ψ)

private lemma neumann_error_of_indexed {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ}
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hu : IsNeumannClassicalSol Ω f g₁ u)
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    (hg₁_ae : (g₁Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₁)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) {ιV ιW : Type*} [Nonempty ιV]
    [Nonempty ιW] (φMap : ιV → W1p volume Ω 2) (ψMap : ιW → SobolevH1Vec Ω) (Lemp : ιV → ιW → ℝ)
    (iHat : ιV) (jHat : ιW) (hmin : ∀ i j, Lemp iHat jHat ≤ Lemp i j) {E₁ : ℝ}
    (hE₁ : ∀ i j,
      |expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ (φMap i) (ψMap j) - Lemp i j| ≤ E₁ / 2) :
    let uStar := hu.c2.toW1p hΩb; let ug := hu.c2.gradToSobolevH1Vec hΩb
    let C_N := neumannPostConst hd hΩ lam₁ lam₂ * neumannLossConst hd hΩ lam₁ lam₂
    let E₂ := (⨅ j : ιW, ‖HDiv.ofSobolevH1VecL (ψMap j - ug)‖ ^ 2 + ‖ψMap j - ug‖ ^ 2) +
      (⨅ i : ιV, ‖φMap i - uStar‖ ^ 2)
    ‖φMap iHat - uStar‖ ^ 2 ≤ C_N * (E₁ + E₂) ∧
      ‖HDiv.ofSobolevH1VecL (ψMap jHat) - HDiv.ofSobolevH1VecL ug‖ ^ 2 ≤ C_N * (E₁ + E₂) := by
  intro uStar ug C_N E₂
  let c₁ := neumannLossConst hd hΩ lam₁ lam₂; let K := neumannPostConst hd hΩ lam₁ lam₂
  have hc₁_ge : 2 ≤ c₁ := two_le_neumannLossConst hd hΩ lam₁ lam₂
  have hS : expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ (φMap iHat) (ψMap jHat) - E₁ ≤
      c₁ * sInf (range fun j : ιW ↦ ‖HDiv.ofSobolevH1VecL (ψMap j - ug)‖ ^ 2 + ‖ψMap j - ug‖ ^ 2)
        + c₁ * sInf (range fun i : ιV ↦ ‖φMap i - uStar‖ ^ 2) := by
    refine le_csInf_linear_sum (range_nonempty _) (range_nonempty _)
      (zero_lt_two.trans_le hc₁_ge) (zero_lt_two.trans_le hc₁_ge) ?_
    rintro _ ⟨j, rfl⟩ _ ⟨i, rfl⟩
    have ⟨_, hL⟩ := loss_min_le_of_uniform_err (hmin i j) (hE₁ iHat jHat) (hE₁ i j)
    have hap := neumann_loss_le_approx_pointwise hd hΩ hΩb hu hf_ae hg₁_ae hlam₁.le hlam₂.le
      (φMap i) (ψMap j)
    have hc₂ : max 2 (2 * lam₁) ≤ c₁ := max_le (two_le_neumannLossConst hd hΩ lam₁ lam₂)
      (((le_max_left _ _).trans (le_max_right _ _)).trans_eq
        (neumannLossConst_def hd hΩ lam₁ lam₂).symm)
    have h2 := mul_le_mul_of_nonneg_right hc₂ (sq_nonneg ‖φMap i - uStar‖); linarith
  have hloss := sub_le_mul_add_of_two_le hc₁_ge
    (loss_min_le_of_uniform_err (hmin iHat jHat) (hE₁ iHat jHat) (hE₁ iHat jHat)).1 hS
  have ⟨hp1, hp2⟩ :=
    neumann_error_le_expectedLoss hd hΩ hΩb hu hf_ae hg₁_ae hlam₁ hlam₂ (φMap iHat) (ψMap jHat)
  have hK_mul := (mul_le_mul_of_nonneg_left hloss
    ((by positivity : (0 : ℝ) ≤ 6).trans (six_le_neumannPostConst hd hΩ lam₁ lam₂))).trans_eq
    (mul_assoc K c₁ _).symm
  exact ⟨hp1.trans hK_mul, hp2.trans hK_mul⟩

/-- **Neumann empirical error estimate (`\label{theorem:neumman}`, explicit quadrature-bound
form)**: if $(\hat{\phi}, \hat{\boldsymbol{\psi}}) \in V \times W$ minimizes an empirical loss
`Lemp` within uniform quadrature gap $|L^N - \mathrm{Lemp}| \le E_1 / 2$ on $V \times W$, then
$\|\hat{\phi} - u^*_N\|_{H^1}^2 \le C_N (E_1 + E_2)$ and
$\|\hat{\boldsymbol{\psi}} - \nabla u^*_N\|_{H(\mathrm{div})}^2 \le C_N (E_1 + E_2)$. -/
theorem neumann_error_of_empirical (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsNeumannClassicalSol Ω f g₁ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₁_ae : (g₁Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₁)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {V : Set (W1p volume Ω 2)} (hVne : V.Nonempty) {W : Set (SobolevH1Vec Ω)} (hWne : W.Nonempty)
    (Lemp : W1p volume Ω 2 → SobolevH1Vec Ω → ℝ)
    {φHat : W1p volume Ω 2} (hφHat : φHat ∈ V) {ψHat : SobolevH1Vec Ω} (hψHat : ψHat ∈ W)
    (hmin : ∀ φ ∈ V, ∀ ψ ∈ W, Lemp φHat ψHat ≤ Lemp φ ψ) {E₁ : ℝ}
    (hE₁ : ∀ φ ∈ V, ∀ ψ ∈ W,
      |expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ φ ψ - Lemp φ ψ| ≤ E₁ / 2) :
    let uStar := hu.c2.toW1p hΩb
    let ug := hu.c2.gradToSobolevH1Vec hΩb
    let C_N := neumannPostConst hd hΩ lam₁ lam₂ * neumannLossConst hd hΩ lam₁ lam₂
    let E₂ :=
      sInf ((fun ψ : SobolevH1Vec Ω ↦
        ‖HDiv.ofSobolevH1VecL (ψ - ug)‖ ^ 2 + ‖ψ - ug‖ ^ 2) '' W) +
        sInf ((fun φ : W1p volume Ω 2 ↦ ‖φ - uStar‖ ^ 2) '' V)
    ‖φHat - uStar‖ ^ 2 ≤ C_N * (E₁ + E₂) ∧
      ‖HDiv.ofSobolevH1VecL ψHat - HDiv.ofSobolevH1VecL ug‖ ^ 2 ≤ C_N * (E₁ + E₂) := by
  intro uStar ug C_N E₂
  have : Nonempty V := hVne.to_subtype; have : Nonempty W := hWne.to_subtype
  dsimp only [uStar, ug, C_N, E₂]
  rw [← iInf_subtype_eq_sInf_image W fun ψ ↦
      ‖HDiv.ofSobolevH1VecL (ψ - hu.c2.gradToSobolevH1Vec hΩb)‖ ^ 2 +
        ‖ψ - hu.c2.gradToSobolevH1Vec hΩb‖ ^ 2,
    ← iInf_subtype_eq_sInf_image V fun φ ↦ ‖φ - hu.c2.toW1p hΩb‖ ^ 2]
  exact neumann_error_of_indexed hd hΩ hΩb hu hf_ae hg₁_ae hlam₁ hlam₂
    (Subtype.val : V → _) (Subtype.val : W → _) (fun i j ↦ Lemp i.1 j.1)
    ⟨φHat, hφHat⟩ ⟨ψHat, hψHat⟩ (fun i j ↦ hmin i.1 i.2 j.1 j.2) (fun i j ↦ hE₁ i.1 i.2 j.1 j.2)

/-- **Neumann empirical error estimate (`\label{theorem:neumman}`, supremum form)**. -/
theorem neumann_error_of_empirical_sSup (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsNeumannClassicalSol Ω f g₁ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₁_ae : (g₁Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₁)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {V : Set (W1p volume Ω 2)} (hVne : V.Nonempty) {W : Set (SobolevH1Vec Ω)} (hWne : W.Nonempty)
    (Lemp : W1p volume Ω 2 → SobolevH1Vec Ω → ℝ)
    {φHat : W1p volume Ω 2} (hφHat : φHat ∈ V) {ψHat : SobolevH1Vec Ω} (hψHat : ψHat ∈ W)
    (hmin : ∀ φ ∈ V, ∀ ψ ∈ W, Lemp φHat ψHat ≤ Lemp φ ψ)
    (hBdd : BddAbove ((fun p : W1p volume Ω 2 × SobolevH1Vec Ω ↦
      |expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ p.1 p.2 - Lemp p.1 p.2|) '' (V ×ˢ W))) :
    let uStar := hu.c2.toW1p hΩb
    let ug := hu.c2.gradToSobolevH1Vec hΩb
    let C_N := neumannPostConst hd hΩ lam₁ lam₂ * neumannLossConst hd hΩ lam₁ lam₂
    let E₁ := 2 * sSup ((fun p : W1p volume Ω 2 × SobolevH1Vec Ω ↦
      |expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ p.1 p.2 - Lemp p.1 p.2|) '' (V ×ˢ W))
    let E₂ :=
      sInf ((fun ψ : SobolevH1Vec Ω ↦
        ‖HDiv.ofSobolevH1VecL (ψ - ug)‖ ^ 2 + ‖ψ - ug‖ ^ 2) '' W) +
        sInf ((fun φ : W1p volume Ω 2 ↦ ‖φ - uStar‖ ^ 2) '' V)
    ‖φHat - uStar‖ ^ 2 ≤ C_N * (E₁ + E₂) ∧
      ‖HDiv.ofSobolevH1VecL ψHat - HDiv.ofSobolevH1VecL ug‖ ^ 2 ≤ C_N * (E₁ + E₂) :=
  neumann_error_of_empirical hd hΩ hΩb hu hf_ae hg₁_ae hlam₁ hlam₂ hVne hWne Lemp hφHat hψHat
    hmin fun φ hφ ψ hψ ↦
      (le_csSup hBdd ⟨(φ, ψ), ⟨hφ, hψ⟩, rfl⟩).trans_eq (mul_div_cancel_left₀ _ two_ne_zero).symm

/-- **$C^1$ network-class empirical Neumann error estimate**: lifts
nonempty classes `V_fn`, `W_fn` of globally $C^1$ functions via `w1pOfContDiff1` and
`sobolevH1VecOfContDiff1` under `empiricalLossNeumann`. -/
theorem neumann_error_of_contDiff1 (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsNeumannClassicalSol Ω f g₁ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₁_ae : (g₁Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₁)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {n nBar : ℕ} (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xInt : Fin n → EuclideanSpace ℝ (Fin d)) (xBdry : Fin nBar → EuclideanSpace ℝ (Fin d))
    {V_fn : Set (EuclideanSpace ℝ (Fin d) → ℝ)} (hVne : V_fn.Nonempty)
    (hVcd : ∀ φ ∈ V_fn, ContDiff ℝ (1 : ℕ∞) φ)
    {W_fn : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))} (hWne : W_fn.Nonempty)
    (hWcd : ∀ ψ ∈ W_fn, ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j))
    {φHat : EuclideanSpace ℝ (Fin d) → ℝ} (hφHat : φHat ∈ V_fn)
    {ψHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hψHat : ψHat ∈ W_fn)
    (hmin : ∀ φ ∈ V_fn, ∀ ψ ∈ W_fn,
      empiricalLossNeumann f ν g₁ lam₁ lam₂ xInt xBdry φHat ψHat ≤
        empiricalLossNeumann f ν g₁ lam₁ lam₂ xInt xBdry φ ψ)
    {E₁ : ℝ}
    (hE₁ : ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : φ ∈ V_fn)
      (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hψ : ψ ∈ W_fn),
      |expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂
          (w1pOfContDiff1 hΩb (hVcd φ hφ)) (sobolevH1VecOfContDiff1 hΩb (hWcd ψ hψ)) -
        empiricalLossNeumann f ν g₁ lam₁ lam₂ xInt xBdry φ ψ| ≤ E₁ / 2) :
    let uStar := hu.c2.toW1p hΩb
    let ug := hu.c2.gradToSobolevH1Vec hΩb
    let C_N := neumannPostConst hd hΩ lam₁ lam₂ * neumannLossConst hd hΩ lam₁ lam₂
    let E₂ :=
      (⨅ ψ : {ψ // ψ ∈ W_fn},
        ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb (hWcd ψ.1 ψ.2) - ug)‖ ^ 2 +
          ‖sobolevH1VecOfContDiff1 hΩb (hWcd ψ.1 ψ.2) - ug‖ ^ 2) +
      (⨅ φ : {φ // φ ∈ V_fn}, ‖w1pOfContDiff1 hΩb (hVcd φ.1 φ.2) - uStar‖ ^ 2)
    ‖w1pOfContDiff1 hΩb (hVcd φHat hφHat) - uStar‖ ^ 2 ≤ C_N * (E₁ + E₂) ∧
      ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb (hWcd ψHat hψHat)) -
        HDiv.ofSobolevH1VecL ug‖ ^ 2 ≤ C_N * (E₁ + E₂) := by
  have : Nonempty {ψ // ψ ∈ W_fn} := hWne.to_subtype
  have : Nonempty {φ // φ ∈ V_fn} := hVne.to_subtype
  exact neumann_error_of_indexed hd hΩ hΩb hu hf_ae hg₁_ae hlam₁ hlam₂
    (fun φ : {φ // φ ∈ V_fn} ↦ w1pOfContDiff1 hΩb (hVcd φ.1 φ.2))
    (fun ψ : {ψ // ψ ∈ W_fn} ↦ sobolevH1VecOfContDiff1 hΩb (hWcd ψ.1 ψ.2))
    (fun φ ψ ↦ empiricalLossNeumann f ν g₁ lam₁ lam₂ xInt xBdry φ.1 ψ.1)
    ⟨φHat, hφHat⟩ ⟨ψHat, hψHat⟩ (fun φ ψ ↦ hmin φ.1 φ.2 ψ.1 ψ.2)
    (fun φ ψ ↦ hE₁ φ.1 φ.2 ψ.1 ψ.2)

end NeumannErrorAnalysis

/-! ### 4. Section 3.2: Dirichlet A Posteriori, Loss Approximation, and Empirical Error -/

section DirichletErrorAnalysis
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma dirichlet_posterror_alg
    {e_sq v_sq g_sq rb rg re CB CPF hdiv_sq val_sq div_sq : ℝ}
    (he : e_sq = v_sq + g_sq) (hCPF_pos : 0 < CPF) (hv0 : 0 ≤ v_sq)
    (hg : g_sq ≤ CB * rb + (CPF / 2) * rg ^ 2 + (CPF / 2) * re ^ 2 +
      ((2 * CPF)⁻¹ * g_sq + (2 * CPF)⁻¹ * v_sq))
    (hPF : e_sq ≤ CPF * (rb ^ 2 + g_sq)) (hh : hdiv_sq = val_sq + div_sq)
    (hval : val_sq ≤ 2 * rg ^ 2 + 2 * g_sq) (hdiv : div_sq = re ^ 2) :
    e_sq ≤ 2 * CPF * (CB * rb + rb ^ 2 + (CPF / 2) * rg ^ 2 + (CPF / 2) * re ^ 2) ∧
      hdiv_sq ≤ 4 * CB * CPF * rb + 4 * CPF * rb ^ 2 +
        (2 + 2 * CPF ^ 2) * rg ^ 2 + (2 * CPF ^ 2 + 1) * re ^ 2 := by
  have hmul : CPF * ((2 * CPF)⁻¹ * g_sq + (2 * CPF)⁻¹ * v_sq) = (1 / 2 : ℝ) * e_sq := by
    rw [he]; field_simp [hCPF_pos.ne']; ring
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add_left hg (rb ^ 2)) hCPF_pos.le
  have he_bd : e_sq ≤ 2 * CPF * (CB * rb + rb ^ 2 + (CPF / 2) * rg ^ 2 + (CPF / 2) * re ^ 2) :=
    by linarith [hPF, hcomb, hmul]
  exact ⟨he_bd, by nlinarith⟩

private lemma dirichlet_loss_pointwise_alg {rg_sq re_sq rb_sq v_sq g_sq u_sq psi_v psi_d
    lam₁ lam₂ CΩ c₃ c₄ : ℝ}
    (hrg : rg_sq ≤ 2 * g_sq + 2 * psi_v) (hre : re_sq = psi_d) (hrb : rb_sq ≤ CΩ * u_sq)
    (hu : u_sq = v_sq + g_sq) (hlam₂ : 0 ≤ lam₂) (hc3_2 : 2 ≤ c₃) (hc3_l : lam₁ ≤ c₃)
    (hc4 : 2 + lam₂ * CΩ ≤ c₄) (hpv : 0 ≤ psi_v) (hpd : 0 ≤ psi_d) (hv : 0 ≤ v_sq)
    (hg : 0 ≤ g_sq) : rg_sq + lam₁ * re_sq + lam₂ * rb_sq ≤ c₃ * (psi_v + psi_d) + c₄ * u_sq :=
  by subst hre; nlinarith

private lemma sq_le_sq_of_one_le {x : ℝ} (hx : 1 ≤ x) : x ≤ x ^ 2 := by nlinarith

/-- **Dirichlet a posteriori error estimate**:
for any classical Dirichlet solution $u^*_D$ and $(\phi, \boldsymbol{\psi}) \in W^{1,2}(\Omega)
\times H^1(\Omega; \mathbb{R}^d)$ with $\|\gamma_{\boldsymbol{n}}\boldsymbol{\psi}\|_{L^2}
\le M_W$, with $C_B := M_W + C_\Omega \|\nabla u^*_D\|_{H^1(\Omega)}$ and
$\tilde{C}_\Omega := \mathrm{poincareTraceConst}\,hd\,h\Omega$, both $\|\phi - u^*_D\|_{H^1}^2$
and $\|\boldsymbol{\psi} - \nabla u^*_D\|_{H(\mathrm{div})}^2$ are explicitly bounded in terms of
$R^D_b$, $R_g$, and $R^D_e$. -/
theorem dirichlet_posterror (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsDirichletClassicalSol Ω f g₂ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₂_ae : (g₂Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₂)
    (φ : W1p volume Ω 2) (ψ : SobolevH1Vec Ω)
    {M_W : ℝ} (hMW : ‖HDiv.normalFrontierTraceL hd hΩ ψ‖ ≤ M_W) :
    let CΩ := traceConst hd hΩ
    let C_PF := poincareTraceConst hd hΩ
    let C_B := M_W + CΩ * ‖hu.c2.gradToSobolevH1Vec hΩb‖
    ‖φ - hu.c2.toW1p hΩb‖ ^ 2 ≤
        2 * C_PF * (C_B * dirichletBdryResidual hd hΩ g₂Lp φ +
          dirichletBdryResidual hd hΩ g₂Lp φ ^ 2 +
          (C_PF / 2) * gradResidual φ ψ ^ 2 + (C_PF / 2) * dirichletEqResidual fLp ψ ^ 2) ∧
      ‖HDiv.ofSobolevH1VecL ψ - HDiv.ofSobolevH1VecL (hu.c2.gradToSobolevH1Vec hΩb)‖ ^ 2 ≤
        4 * C_B * C_PF * dirichletBdryResidual hd hΩ g₂Lp φ +
          4 * C_PF * dirichletBdryResidual hd hΩ g₂Lp φ ^ 2 +
          (2 + 2 * C_PF ^ 2) * gradResidual φ ψ ^ 2 +
          (2 * C_PF ^ 2 + 1) * dirichletEqResidual fLp ψ ^ 2 := by
  intro CΩ C_PF C_B
  let uStar := hu.c2.toW1p hΩb; let ug := hu.c2.gradToSobolevH1Vec hΩb; let e := φ - uStar
  have hCPF_pos : 0 < C_PF := pos_poincareTraceConst hd hΩ
  have heq0 := hu.expectedLossDirichlet_eq_zero hd hΩ hΩb hf_ae hg₂_ae 1 1
  have htr_u : frontierTraceEuclidL hd hΩ uStar = g₂Lp :=
    sub_eq_zero.mp (norm_eq_zero.mp (by rw [← dirichletBdryResidual_def]; exact heq0.2.1))
  have hdiv_u : -sobolevDivL ug - fLp = 0 :=
    norm_eq_zero.mp (by rw [← dirichletEqResidual_def]; exact heq0.1)
  have htr_e : frontierTraceEuclidL hd hΩ e = frontierTraceEuclidL hd hΩ φ - g₂Lp := by
    rw [frontierTraceEuclidL_sub hd hΩ φ uStar, htr_u]
  have hid := dirichlet_hid_hilbert (w1pGradPiLp_sub φ uStar)
    (hu.green_identity_inner hd hΩ hΩb hf_ae e)
    (inner_sobolevDivL_add_inner_grad_eq_boundary hd hΩ ψ e)
  have h_ug_norm : ‖HDiv.normalFrontierTraceL hd hΩ ug‖ ≤ CΩ * ‖ug‖ := le_of_sq_le_sq
    (((norm_normalFrontierTraceL_sq_le hd hΩ ug).trans (mul_le_mul_of_nonneg_right
      (sq_le_sq_of_one_le (one_le_traceConst hd hΩ)) (sq_nonneg ‖ug‖))).trans_eq
      (mul_pow _ _ _).symm) (mul_nonneg (pos_traceConst hd hΩ).le (norm_nonneg ug))
  have hb_bdry : ⟪HDiv.normalFrontierTraceL hd hΩ ψ - HDiv.normalFrontierTraceL hd hΩ ug,
      frontierTraceEuclidL hd hΩ e⟫_ℝ ≤ C_B * dirichletBdryResidual hd hΩ g₂Lp φ :=
    ((real_inner_le_norm _ _).trans_eq (by rw [htr_e, ← dirichletBdryResidual_def])).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hMW h_ug_norm))
        (dirichletBdryResidual_nonneg hd hΩ g₂Lp φ))
  have hb_grad : ⟪w1pGradPiLp φ - sobolevH1VecValueL ψ, w1pGradPiLp e⟫_ℝ ≤
      (C_PF / 2) * gradResidual φ ψ ^ 2 + (2 * C_PF)⁻¹ * ‖w1pGradPiLp e‖ ^ 2 :=
    (inner_le_half_mul_sq_add_inv hCPF_pos _ _).trans_eq (by rw [gradResidual_def])
  have hb_eq : ⟪-sobolevDivL ψ - fLp, W1p.value e⟫_ℝ ≤
      (C_PF / 2) * dirichletEqResidual fLp ψ ^ 2 + (2 * C_PF)⁻¹ * ‖W1p.value e‖ ^ 2 :=
    (inner_le_half_mul_sq_add_inv hCPF_pos _ _).trans_eq (by rw [dirichletEqResidual_def])
  have hgrad_bd : ‖w1pGradPiLp e‖ ^ 2 ≤
      C_B * dirichletBdryResidual hd hΩ g₂Lp φ + (C_PF / 2) * gradResidual φ ψ ^ 2 +
        (C_PF / 2) * dirichletEqResidual fLp ψ ^ 2 +
        ((2 * C_PF)⁻¹ * ‖w1pGradPiLp e‖ ^ 2 + (2 * C_PF)⁻¹ * ‖W1p.value e‖ ^ 2) :=
    (hid.le.trans (add_le_add (add_le_add hb_bdry hb_grad) hb_eq)).trans_eq (by ring)
  have hPF : ‖e‖ ^ 2 ≤ C_PF * (dirichletBdryResidual hd hΩ g₂Lp φ ^ 2 + ‖w1pGradPiLp e‖ ^ 2) := by
    have h := poincare_trace_sq_le hd hΩ e
    rwa [htr_e, ← dirichletBdryResidual_def, ← norm_w1pGradPiLp_sq] at h
  have hdiv_bd : ‖sobolevDivL (ψ - ug)‖ ^ 2 = dirichletEqResidual fLp ψ ^ 2 := by
    rw [sobolevDivL_sub, dirichlet_div_split hdiv_u, dirichletEqResidual_def, norm_neg]
  rw [← map_sub HDiv.ofSobolevH1VecL ψ ug, HDiv.norm_ofSobolevH1VecL_sq]
  exact dirichlet_posterror_alg (norm_w1p_sq_eq e) hCPF_pos (sq_nonneg _) hgrad_bd hPF rfl
    (sobolevH1VecValueL_sub_grad_sq_le hΩb hu.c2 φ ψ) hdiv_bd

/-- Pointwise boundary-supremum norm bound for `HDiv.normalFrontierTraceL`: if a $C^1$ vector
field $\boldsymbol{\psi}$ satisfies $\|\boldsymbol{\psi}(y)\| \le M_{\mathrm{pt}}$ on
$\partial\Omega$, then $\|\gamma_{\boldsymbol{n}} \boldsymbol{\psi}\|_{L^2(\partial\Omega)} \le
\sqrt{|\partial\Omega|} M_{\mathrm{pt}}$. -/
theorem norm_normalFrontierTraceL_le_of_bddOn_frontier (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hψ : ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j))
    {M_pt : ℝ} (hM_pt : 0 ≤ M_pt)
    (hbdd : ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ψ y‖ ≤ M_pt) :
    ‖HDiv.normalFrontierTraceL hd hΩ (sobolevH1VecOfContDiff1 hΩb hψ)‖ ≤
      Real.sqrt (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) univ).toReal *
        M_pt := by
  let X := EuclideanSpace ℝ (Fin d); let σ := euclideanSurfaceMeasure (Ω : Set X)
  let ψL := sobolevH1VecOfContDiff1 hΩb hψ
  have : IsFiniteMeasure σ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have hψ_cont : Continuous ψ := by
    rw [show ψ = fun x ↦ WithLp.toLp 2 (fun j : Fin d ↦ ψ x j) from funext fun x ↦ by ext; rfl]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (hψ j).continuous)
  have hval_ae : (HDiv.value (HDiv.ofSobolevH1VecL ψL) : X → X) =ᵐ[volume.restrict (Ω : Set X)]
      ψ := by
    filter_upwards [HDiv.value_ofSobolevH1VecL_ae ψL,
      ae_all_iff.2 (sobolevH1VecOfContDiff1_value_ae hΩb hψ)] with x hx1 hx2
    ext j; rw [hx1 j, sobolevH1VecValueL_apply, hx2 j]
  have hfr : ∀ᵐ y ∂σ, y ∈ frontier (Ω : Set X) := by
    dsimp only [σ]; rw [euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hnorm_ae : ∀ᵐ y ∂σ, ‖HDiv.normalFrontierTraceL hd hΩ ψL y‖ ≤ M_pt := by
    filter_upwards [HDiv.normalFrontierTraceL_ae_eq_of_continuousOn hd hΩ hψ_cont.continuousOn
      hval_ae, hfr] with y hy1 hy2
    rw [hy1, Real.norm_eq_abs]
    have hnu : ‖outerNormalBorel volume (⊤ : Opens X) (Ω : Set X) y‖ ≤ 1 := by
      by_cases hyr : y ∈ reducedBoundary volume (⊤ : Opens X) (Ω : Set X)
      · rw [outerNormalBorel_of_mem hyr, norm_outerNormal hyr]
      · rw [outerNormalBorel_of_notMem hyr, norm_zero]; exact zero_le_one
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hbdd y hy2) hnu (norm_nonneg _) hM_pt).trans_eq (mul_one M_pt))
  have hsq : ‖HDiv.normalFrontierTraceL hd hΩ ψL‖ ^ 2 ≤ (σ univ).toReal * M_pt ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact (integral_mono_ae (Lp.memLp _).norm.integrable_sq (integrable_const (M_pt ^ 2))
      (hnorm_ae.mono fun y hy ↦ pow_le_pow_left₀ (norm_nonneg _) hy 2)).trans_eq
      (by simp [Measure.real_def])
  exact le_of_sq_le_sq (hsq.trans_eq (by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]))
    (by positivity)

/-- Constant $c_D(\lambda_1, \lambda_2) := \max\{\max\{2, \lambda_1\}, 2 + \lambda_2 C_\Omega\}$
in `dirichlet_loss_le_approx`. -/
def dirichletLossConst (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (lam₁ lam₂ : ℝ) : ℝ := max (max 2 lam₁) (2 + lam₂ * traceConst hd hΩ)

/-- Definitional expansion of `dirichletLossConst`. -/
theorem dirichletLossConst_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (lam₁ lam₂ : ℝ) :
    dirichletLossConst hd hΩ lam₁ lam₂ =
      max (max 2 lam₁) (2 + lam₂ * traceConst hd hΩ) := by rfl

/-- Universal lower bound `2 ≤ dirichletLossConst hd hΩ lam₁ lam₂`. -/
theorem two_le_dirichletLossConst (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (lam₁ lam₂ : ℝ) :
    2 ≤ dirichletLossConst hd hΩ lam₁ lam₂ := by
  rw [dirichletLossConst_def]; exact (le_max_left _ _).trans (le_max_left _ _)

/-- **Dirichlet expected-loss approximation bound (`\label{lemma:losserror_2}`, pointwise form)**:
for $\lambda_1, \lambda_2 \ge 0$, $L^D(\tilde{\phi}, \tilde{\boldsymbol{\psi}}) \le
\max\{2, \lambda_1\} \|\tilde{\boldsymbol{\psi}} - \nabla u^*_D\|_{H(\mathrm{div})}^2 +
(2 + \lambda_2 C_\Omega) \|\tilde{\phi} - u^*_D\|_{H^1}^2$. -/
theorem dirichlet_loss_le_approx_pointwise (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsDirichletClassicalSol Ω f g₂ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₂_ae : (g₂Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₂)
    {lam₁ lam₂ : ℝ} (_ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (φTilde : W1p volume Ω 2) (ψTilde : SobolevH1Vec Ω) :
    let uStar := hu.c2.toW1p hΩb
    let ug := hu.c2.gradToSobolevH1Vec hΩb
    let c₃ := max 2 lam₁
    let c₄ := 2 + lam₂ * traceConst hd hΩ
    expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ φTilde ψTilde ≤
      c₃ * ‖HDiv.ofSobolevH1VecL (ψTilde - ug)‖ ^ 2 + c₄ * ‖φTilde - uStar‖ ^ 2 := by
  intro uStar ug c₃ c₄
  have heq0 := hu.expectedLossDirichlet_eq_zero hd hΩ hΩb hf_ae hg₂_ae 1 1
  have hdiv_ug : -sobolevDivL ug - fLp = 0 :=
    norm_eq_zero.mp (by rw [← dirichletEqResidual_def]; exact heq0.1)
  have htr_ug : frontierTraceEuclidL hd hΩ uStar = g₂Lp :=
    sub_eq_zero.mp (norm_eq_zero.mp (by rw [← dirichletBdryResidual_def]; exact heq0.2.1))
  have hre : dirichletEqResidual fLp ψTilde ^ 2 = ‖sobolevDivL (ψTilde - ug)‖ ^ 2 := by
    rw [dirichletEqResidual_def, sobolevDivL_sub, dirichlet_div_split hdiv_ug, norm_neg]
  have hrb : dirichletBdryResidual hd hΩ g₂Lp φTilde ^ 2 ≤
      traceConst hd hΩ * ‖φTilde - uStar‖ ^ 2 := by
    rw [dirichletBdryResidual_def, ← htr_ug, ← frontierTraceEuclidL_sub hd hΩ φTilde uStar]
    exact norm_frontierTraceEuclidL_sq_le hd hΩ (φTilde - uStar)
  rw [expectedLossDirichlet_def, HDiv.norm_ofSobolevH1VecL_sq]
  exact dirichlet_loss_pointwise_alg (gradResidual_sq_le_c2 hΩb hu.c2 φTilde ψTilde) hre hrb
    (norm_w1p_sq_eq (φTilde - uStar)) hlam₂ (le_max_left _ _) (le_max_right _ _) le_rfl
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)

/-- **Dirichlet expected-loss approximation bound (`\label{lemma:losserror_2}`, infimum &
minimizer form)**. -/
theorem dirichlet_loss_le_approx (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsDirichletClassicalSol Ω f g₂ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₂_ae : (g₂Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₂)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    {V : Set (W1p volume Ω 2)} {W : Set (SobolevH1Vec Ω)}
    {φStar : W1p volume Ω 2} (hφStar : φStar ∈ V) {ψStar : SobolevH1Vec Ω} (hψStar : ψStar ∈ W)
    (hmin : ∀ φ ∈ V, ∀ ψ ∈ W,
      expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ φStar ψStar ≤
        expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ φ ψ) :
    let uStar := hu.c2.toW1p hΩb
    let ug := hu.c2.gradToSobolevH1Vec hΩb
    let c₃ := max 2 lam₁
    let c₄ := 2 + lam₂ * traceConst hd hΩ
    let SW := (fun ψ : SobolevH1Vec Ω ↦ ‖HDiv.ofSobolevH1VecL (ψ - ug)‖ ^ 2) '' W
    let SV := (fun φ : W1p volume Ω 2 ↦ ‖φ - uStar‖ ^ 2) '' V
    BddBelow SW ∧ BddBelow SV ∧
      expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ φStar ψStar ≤
        c₃ * sInf SW + c₄ * sInf SV := by
  intro uStar ug c₃ c₄ SW SV
  refine ⟨⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩, ⟨0, by rintro _ ⟨_, _, rfl⟩; positivity⟩, ?_⟩
  have hc₄_pos : 0 < c₄ := by
    have := mul_nonneg hlam₂ (pos_traceConst hd hΩ).le; dsimp only [c₄]; linarith
  refine le_csInf_linear_sum (Set.Nonempty.image _ ⟨ψStar, hψStar⟩)
    (Set.Nonempty.image _ ⟨φStar, hφStar⟩)
    (zero_lt_two.trans_le (le_max_left 2 lam₁)) hc₄_pos ?_
  rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨φ, hφ, rfl⟩
  exact (hmin φ hφ ψ hψ).trans
    (dirichlet_loss_le_approx_pointwise hd hΩ hΩb hu hf_ae hg₂_ae hlam₁ hlam₂ φ ψ)

/-- Linear-in-`√(E₃ + E₄)` coefficient in the unconditional Dirichlet empirical error bound. -/
def dirichletEmpSqrtConst (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (lam₁ lam₂ M_W ugNorm : ℝ) : ℝ :=
  4 * (M_W + traceConst hd hΩ * ugNorm) * poincareTraceConst hd hΩ *
    Real.sqrt (lam₂⁻¹ * dirichletLossConst hd hΩ lam₁ lam₂)

/-- Definitional expansion of `dirichletEmpSqrtConst`. -/
theorem dirichletEmpSqrtConst_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (lam₁ lam₂ M_W ugNorm : ℝ) :
    dirichletEmpSqrtConst hd hΩ lam₁ lam₂ M_W ugNorm =
      4 * (M_W + traceConst hd hΩ * ugNorm) * poincareTraceConst hd hΩ *
        Real.sqrt (lam₂⁻¹ * dirichletLossConst hd hΩ lam₁ lam₂) := by rfl

/-- Linear-in-`(E₃ + E₄)` coefficient in the unconditional Dirichlet empirical error bound. -/
def dirichletEmpLinConst (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (lam₁ lam₂ : ℝ) : ℝ :=
  (4 * poincareTraceConst hd hΩ * lam₂⁻¹ + (2 + 2 * poincareTraceConst hd hΩ ^ 2) +
    (2 * poincareTraceConst hd hΩ ^ 2 + 1) * lam₁⁻¹) * dirichletLossConst hd hΩ lam₁ lam₂

/-- Definitional expansion of `dirichletEmpLinConst`. -/
theorem dirichletEmpLinConst_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (lam₁ lam₂ : ℝ) :
    dirichletEmpLinConst hd hΩ lam₁ lam₂ =
      (4 * poincareTraceConst hd hΩ * lam₂⁻¹ + (2 + 2 * poincareTraceConst hd hΩ ^ 2) +
        (2 * poincareTraceConst hd hΩ ^ 2 + 1) * lam₁⁻¹) *
        dirichletLossConst hd hΩ lam₁ lam₂ := by rfl

private lemma dirichlet_emp_loss_alg {e_bd hdiv_bd rg re rb lam₁ lam₂ L cD A sqA CB CPF : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hCPF : 0 < CPF) (hCB : 0 ≤ CB)
    (hL_def : L = rg ^ 2 + lam₁ * re ^ 2 + lam₂ * rb ^ 2) (hL_bd : L ≤ cD * A)
    (hrb0 : 0 ≤ rb) (hrb_sq : rb ≤ sqA * Real.sqrt A)
    (he : e_bd ≤ 2 * CPF * (CB * rb + rb ^ 2 + (CPF / 2) * rg ^ 2 + (CPF / 2) * re ^ 2))
    (hh : hdiv_bd ≤ 4 * CB * CPF * rb + 4 * CPF * rb ^ 2 +
      (2 + 2 * CPF ^ 2) * rg ^ 2 + (2 * CPF ^ 2 + 1) * re ^ 2) :
    e_bd ≤ 4 * CB * CPF * sqA * Real.sqrt A +
        (4 * CPF * lam₂⁻¹ + (2 + 2 * CPF ^ 2) + (2 * CPF ^ 2 + 1) * lam₁⁻¹) * cD * A ∧
      hdiv_bd ≤ 4 * CB * CPF * sqA * Real.sqrt A +
        (4 * CPF * lam₂⁻¹ + (2 + 2 * CPF ^ 2) + (2 * CPF ^ 2 + 1) * lam₁⁻¹) * cD * A := by
  let K := 4 * CPF * lam₂⁻¹ + (2 + 2 * CPF ^ 2) + (2 * CPF ^ 2 + 1) * lam₁⁻¹
  have hrg : rg ^ 2 ≤ L := by nlinarith [sq_nonneg re, sq_nonneg rb]
  have hre : re ^ 2 ≤ lam₁⁻¹ * L :=
    (le_inv_mul_iff₀ hlam₁).mpr (by nlinarith [sq_nonneg rg, sq_nonneg rb])
  have hrb : rb ^ 2 ≤ lam₂⁻¹ * L :=
    (le_inv_mul_iff₀ hlam₂).mpr (by nlinarith [sq_nonneg rg, sq_nonneg re])
  have hK : 0 ≤ K := by positivity
  have hKL : 4 * CPF * rb ^ 2 + (2 + 2 * CPF ^ 2) * rg ^ 2 + (2 * CPF ^ 2 + 1) * re ^ 2 ≤
      K * cD * A := by
    nlinarith [hCPF.le, sq_nonneg CPF,
      mul_le_mul_of_nonneg_left hrb (by positivity : 0 ≤ 4 * CPF),
      mul_le_mul_of_nonneg_left hre (by positivity : 0 ≤ 2 * CPF ^ 2 + 1),
      mul_le_mul_of_nonneg_left hL_bd hK]
  have hlin1 : 2 * CPF * (CB * rb + rb ^ 2 + (CPF / 2) * rg ^ 2 + (CPF / 2) * re ^ 2) ≤
      4 * CB * CPF * rb + 4 * CPF * rb ^ 2 + (2 + 2 * CPF ^ 2) * rg ^ 2 +
        (2 * CPF ^ 2 + 1) * re ^ 2 := by
    nlinarith [mul_nonneg hCB hCPF.le, hrb0, hCPF.le, sq_nonneg rb, sq_nonneg rg, sq_nonneg re,
      sq_nonneg CPF, show 2 * CPF * ((CPF / 2) * rg ^ 2) = CPF ^ 2 * rg ^ 2 by ring,
      show 2 * CPF * ((CPF / 2) * re ^ 2) = CPF ^ 2 * re ^ 2 by ring]
  exact ⟨by nlinarith [mul_nonneg hCB hCPF.le, hrb_sq],
    by nlinarith [mul_nonneg hCB hCPF.le, hrb_sq]⟩

private lemma dirichlet_error_le_of_loss_bound {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ}
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hu : IsDirichletClassicalSol Ω f g₂ u)
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    (hg₂_ae : (g₂Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₂)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (φ : W1p volume Ω 2)
    (ψ : SobolevH1Vec Ω) {M_W : ℝ} (hMW : ‖HDiv.normalFrontierTraceL hd hΩ ψ‖ ≤ M_W) {A : ℝ}
    (hloss : expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ φ ψ ≤
      dirichletLossConst hd hΩ lam₁ lam₂ * A) :
    let uStar := hu.c2.toW1p hΩb; let ug := hu.c2.gradToSobolevH1Vec hΩb
    let K₁ := dirichletEmpSqrtConst hd hΩ lam₁ lam₂ M_W ‖ug‖
    let K₂ := dirichletEmpLinConst hd hΩ lam₁ lam₂
    ‖φ - uStar‖ ^ 2 ≤ K₁ * Real.sqrt A + K₂ * A ∧
      ‖HDiv.ofSobolevH1VecL ψ - HDiv.ofSobolevH1VecL ug‖ ^ 2 ≤ K₁ * Real.sqrt A + K₂ * A := by
  intro uStar ug K₁ K₂; let cD := dirichletLossConst hd hΩ lam₁ lam₂
  have hcD_pos : 0 < cD := zero_lt_two.trans_le (two_le_dirichletLossConst hd hΩ lam₁ lam₂)
  have hRb_sq : dirichletBdryResidual hd hΩ g₂Lp φ ^ 2 ≤
      lam₂⁻¹ * expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ φ ψ :=
    (le_inv_mul_iff₀ hlam₂).mpr <| by
      rw [expectedLossDirichlet_def]
      nlinarith [sq_nonneg (gradResidual φ ψ), sq_nonneg (dirichletEqResidual fLp ψ)]
  have hRb_sqrt : dirichletBdryResidual hd hΩ g₂Lp φ ≤ Real.sqrt (lam₂⁻¹ * cD) * Real.sqrt A := by
    rw [← Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr hlam₂.le) hcD_pos.le)]
    exact Real.le_sqrt_of_sq_le (hRb_sq.trans ((mul_le_mul_of_nonneg_left hloss
      (inv_nonneg.mpr hlam₂.le)).trans_eq (mul_assoc lam₂⁻¹ cD A).symm))
  have hCB_nn : 0 ≤ M_W + traceConst hd hΩ * ‖ug‖ :=
    add_nonneg ((norm_nonneg _).trans hMW) (mul_nonneg (pos_traceConst hd hΩ).le (norm_nonneg _))
  have ⟨hp1, hp2⟩ := dirichlet_posterror hd hΩ hΩb hu hf_ae hg₂_ae φ ψ hMW
  have hmain := dirichlet_emp_loss_alg hlam₁ hlam₂ (pos_poincareTraceConst hd hΩ) hCB_nn
    (expectedLossDirichlet_def hd hΩ fLp g₂Lp lam₁ lam₂ φ ψ) hloss
    (dirichletBdryResidual_nonneg hd hΩ g₂Lp φ) hRb_sqrt hp1 hp2
  dsimp only [K₁, K₂]; rw [dirichletEmpSqrtConst_def, dirichletEmpLinConst_def]
  exact ⟨hmain.1.trans_eq (by ring), hmain.2.trans_eq (by ring)⟩

private lemma dirichlet_error_of_indexed {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ}
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hu : IsDirichletClassicalSol Ω f g₂ u)
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    (hg₂_ae : (g₂Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₂)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) {ιV ιW : Type*} [Nonempty ιV]
    [Nonempty ιW] (φMap : ιV → W1p volume Ω 2) (ψMap : ιW → SobolevH1Vec Ω) (Lemp : ιV → ιW → ℝ)
    (iHat : ιV) (jHat : ιW) (hmin : ∀ i j, Lemp iHat jHat ≤ Lemp i j) {M_W : ℝ}
    (hMW : ‖HDiv.normalFrontierTraceL hd hΩ (ψMap jHat)‖ ≤ M_W) {E₃ : ℝ}
    (hE₃ : ∀ i j,
      |expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ (φMap i) (ψMap j) - Lemp i j| ≤ E₃ / 2) :
    let uStar := hu.c2.toW1p hΩb; let ug := hu.c2.gradToSobolevH1Vec hΩb
    let K₁ := dirichletEmpSqrtConst hd hΩ lam₁ lam₂ M_W ‖ug‖
    let K₂ := dirichletEmpLinConst hd hΩ lam₁ lam₂
    let E₄ := (⨅ j : ιW, ‖HDiv.ofSobolevH1VecL (ψMap j - ug)‖ ^ 2) +
      (⨅ i : ιV, ‖φMap i - uStar‖ ^ 2)
    ‖φMap iHat - uStar‖ ^ 2 ≤ K₁ * Real.sqrt (E₃ + E₄) + K₂ * (E₃ + E₄) ∧
      ‖HDiv.ofSobolevH1VecL (ψMap jHat) - HDiv.ofSobolevH1VecL ug‖ ^ 2 ≤
        K₁ * Real.sqrt (E₃ + E₄) + K₂ * (E₃ + E₄) := by
  intro uStar ug K₁ K₂ E₄; let cD := dirichletLossConst hd hΩ lam₁ lam₂
  have hcD_ge : 2 ≤ cD := two_le_dirichletLossConst hd hΩ lam₁ lam₂
  have hcD_pos : 0 < cD := zero_lt_two.trans_le hcD_ge
  have hS : expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ (φMap iHat) (ψMap jHat) - E₃ ≤
      cD * sInf (range fun j : ιW ↦ ‖HDiv.ofSobolevH1VecL (ψMap j - ug)‖ ^ 2) +
        cD * sInf (range fun i : ιV ↦ ‖φMap i - uStar‖ ^ 2) := by
    refine le_csInf_linear_sum (range_nonempty _) (range_nonempty _) hcD_pos hcD_pos ?_
    rintro _ ⟨j, rfl⟩ _ ⟨i, rfl⟩
    have ⟨_, hL⟩ := loss_min_le_of_uniform_err (hmin i j) (hE₃ iHat jHat) (hE₃ i j)
    have hap := dirichlet_loss_le_approx_pointwise hd hΩ hΩb hu hf_ae hg₂_ae
      hlam₁.le hlam₂.le (φMap i) (ψMap j)
    have hc3 : max 2 lam₁ ≤ cD :=
      (le_max_left _ _).trans_eq (dirichletLossConst_def hd hΩ lam₁ lam₂).symm
    have hc4 : 2 + lam₂ * traceConst hd hΩ ≤ cD :=
      (le_max_right _ _).trans_eq (dirichletLossConst_def hd hΩ lam₁ lam₂).symm
    have t1 := mul_le_mul_of_nonneg_right hc3 (sq_nonneg ‖HDiv.ofSobolevH1VecL (ψMap j - ug)‖)
    have t2 := mul_le_mul_of_nonneg_right hc4 (sq_nonneg ‖φMap i - uStar‖); linarith
  have hE₃_nn := (loss_min_le_of_uniform_err (hmin iHat jHat) (hE₃ iHat jHat) (hE₃ iHat jHat)).1
  exact dirichlet_error_le_of_loss_bound hd hΩ hΩb hu hf_ae hg₂_ae hlam₁ hlam₂
    (φMap iHat) (ψMap jHat) hMW (sub_le_mul_add_of_two_le hcD_ge hE₃_nn hS)

/-- **Dirichlet empirical error estimate (`\label{theorem:dirchlet}`, unconditional sharp
`√(E₃ + E₄) + (E₃ + E₄)` form)**. -/
theorem dirichlet_error_of_empirical (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsDirichletClassicalSol Ω f g₂ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₂_ae : (g₂Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₂)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {V : Set (W1p volume Ω 2)} (hVne : V.Nonempty) {W : Set (SobolevH1Vec Ω)} (hWne : W.Nonempty)
    (Lemp : W1p volume Ω 2 → SobolevH1Vec Ω → ℝ)
    {φHat : W1p volume Ω 2} (hφHat : φHat ∈ V) {ψHat : SobolevH1Vec Ω} (hψHat : ψHat ∈ W)
    (hmin : ∀ φ ∈ V, ∀ ψ ∈ W, Lemp φHat ψHat ≤ Lemp φ ψ)
    {M_W : ℝ} (hMW : ‖HDiv.normalFrontierTraceL hd hΩ ψHat‖ ≤ M_W) {E₃ : ℝ}
    (hE₃ : ∀ φ ∈ V, ∀ ψ ∈ W,
      |expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ φ ψ - Lemp φ ψ| ≤ E₃ / 2) :
    let uStar := hu.c2.toW1p hΩb
    let ug := hu.c2.gradToSobolevH1Vec hΩb
    let K₁ := dirichletEmpSqrtConst hd hΩ lam₁ lam₂ M_W ‖ug‖
    let K₂ := dirichletEmpLinConst hd hΩ lam₁ lam₂
    let E₄ :=
      sInf ((fun ψ : SobolevH1Vec Ω ↦ ‖HDiv.ofSobolevH1VecL (ψ - ug)‖ ^ 2) '' W) +
        sInf ((fun φ : W1p volume Ω 2 ↦ ‖φ - uStar‖ ^ 2) '' V)
    ‖φHat - uStar‖ ^ 2 ≤ K₁ * Real.sqrt (E₃ + E₄) + K₂ * (E₃ + E₄) ∧
      ‖HDiv.ofSobolevH1VecL ψHat - HDiv.ofSobolevH1VecL ug‖ ^ 2 ≤
        K₁ * Real.sqrt (E₃ + E₄) + K₂ * (E₃ + E₄) := by
  intro uStar ug K₁ K₂ E₄
  have : Nonempty V := hVne.to_subtype; have : Nonempty W := hWne.to_subtype
  dsimp only [uStar, ug, K₁, K₂, E₄]
  rw [← iInf_subtype_eq_sInf_image W fun ψ ↦
      ‖HDiv.ofSobolevH1VecL (ψ - hu.c2.gradToSobolevH1Vec hΩb)‖ ^ 2,
    ← iInf_subtype_eq_sInf_image V fun φ ↦ ‖φ - hu.c2.toW1p hΩb‖ ^ 2]
  exact dirichlet_error_of_indexed hd hΩ hΩb hu hf_ae hg₂_ae hlam₁ hlam₂
    (Subtype.val : V → _) (Subtype.val : W → _) (fun i j ↦ Lemp i.1 j.1)
    ⟨φHat, hφHat⟩ ⟨ψHat, hψHat⟩ (fun i j ↦ hmin i.1 i.2 j.1 j.2) hMW
    (fun i j ↦ hE₃ i.1 i.2 j.1 j.2)

private lemma sqrt_bound_combine {e₁ e₂ K₁ K₂ A M : ℝ}
    (h1 : e₁ ≤ K₁ * Real.sqrt A + K₂ * A) (h2 : e₂ ≤ K₁ * Real.sqrt A + K₂ * A)
    (hA : 0 ≤ A) (hK₂ : 0 ≤ K₂) (hAM : A ≤ M) :
    e₁ ≤ (K₁ + K₂ * Real.sqrt M) * Real.sqrt A ∧
      e₂ ≤ (K₁ + K₂ * Real.sqrt M) * Real.sqrt A := by
  have hlin := (mul_le_mul_of_nonneg_left ((Real.mul_self_sqrt hA).symm.trans_le
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hAM) (Real.sqrt_nonneg _))) hK₂).trans_eq
    (mul_assoc K₂ (Real.sqrt M) (Real.sqrt A)).symm
  have hcomb : K₁ * Real.sqrt A + K₂ * A ≤ (K₁ + K₂ * Real.sqrt M) * Real.sqrt A :=
    (add_le_add_right hlin (K₁ * Real.sqrt A)).trans_eq (by ring)
  exact ⟨h1.trans hcomb, h2.trans hcomb⟩

/-- **Bounded-error `√(E₃ + E₄)` corollary of `dirichlet_error_of_empirical`**. -/
theorem dirichlet_error_of_empirical_le_sqrt (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsDirichletClassicalSol Ω f g₂ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₂_ae : (g₂Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₂)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {V : Set (W1p volume Ω 2)} (hVne : V.Nonempty) {W : Set (SobolevH1Vec Ω)} (hWne : W.Nonempty)
    (Lemp : W1p volume Ω 2 → SobolevH1Vec Ω → ℝ)
    {φHat : W1p volume Ω 2} (hφHat : φHat ∈ V) {ψHat : SobolevH1Vec Ω} (hψHat : ψHat ∈ W)
    (hmin : ∀ φ ∈ V, ∀ ψ ∈ W, Lemp φHat ψHat ≤ Lemp φ ψ)
    {M_W : ℝ} (hMW : ‖HDiv.normalFrontierTraceL hd hΩ ψHat‖ ≤ M_W) {E₃ M : ℝ}
    (hE₃ : ∀ φ ∈ V, ∀ ψ ∈ W,
      |expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ φ ψ - Lemp φ ψ| ≤ E₃ / 2)
    (hEM : E₃ + (sInf ((fun ψ : SobolevH1Vec Ω ↦ ‖HDiv.ofSobolevH1VecL (ψ -
        hu.c2.gradToSobolevH1Vec hΩb)‖ ^ 2) '' W) +
      sInf ((fun φ : W1p volume Ω 2 ↦ ‖φ - hu.c2.toW1p hΩb‖ ^ 2) '' V)) ≤ M) :
    let uStar := hu.c2.toW1p hΩb
    let ug := hu.c2.gradToSobolevH1Vec hΩb
    let K₁ := dirichletEmpSqrtConst hd hΩ lam₁ lam₂ M_W ‖ug‖
    let K₂ := dirichletEmpLinConst hd hΩ lam₁ lam₂
    let E₄ := sInf ((fun ψ : SobolevH1Vec Ω ↦ ‖HDiv.ofSobolevH1VecL (ψ - ug)‖ ^ 2) '' W) +
      sInf ((fun φ : W1p volume Ω 2 ↦ ‖φ - uStar‖ ^ 2) '' V)
    ‖φHat - uStar‖ ^ 2 ≤ (K₁ + K₂ * Real.sqrt M) * Real.sqrt (E₃ + E₄) ∧
      ‖HDiv.ofSobolevH1VecL ψHat - HDiv.ofSobolevH1VecL ug‖ ^ 2 ≤
        (K₁ + K₂ * Real.sqrt M) * Real.sqrt (E₃ + E₄) := by
  intro uStar ug K₁ K₂ E₄; dsimp only [uStar, ug, K₁, K₂, E₄]
  have hpair := dirichlet_error_of_empirical hd hΩ hΩb hu hf_ae hg₂_ae hlam₁ hlam₂
    hVne hWne Lemp hφHat hψHat hmin hMW hE₃
  dsimp only at hpair
  have hE₃_nn := (loss_min_le_of_uniform_err (hmin φHat hφHat ψHat hψHat)
    (hE₃ φHat hφHat ψHat hψHat) (hE₃ φHat hφHat ψHat hψHat)).1
  have hK₂_nn : 0 ≤ dirichletEmpLinConst hd hΩ lam₁ lam₂ := by
    rw [dirichletEmpLinConst_def]; have h1 := (pos_poincareTraceConst hd hΩ).le
    have h2 := (zero_lt_two.trans_le (two_le_dirichletLossConst hd hΩ lam₁ lam₂)).le; positivity
  exact sqrt_bound_combine hpair.1 hpair.2 (add_nonneg hE₃_nn (add_nonneg
    (Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _)
    (Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _))) hK₂_nn hEM

/-- **$C^1$ network-class empirical Dirichlet error estimate**: lifts
nonempty classes `V_fn`, `W_fn` of globally $C^1$ functions under `empiricalLossDirichlet`, using
pointwise boundary bound `∀ y ∈ frontier Ω, ‖ψHat y‖ ≤ M_pt`. -/
theorem dirichlet_error_of_contDiff1 (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsDirichletClassicalSol Ω f g₂ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₂_ae : (g₂Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₂)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {n nBar : ℕ} (xInt : Fin n → EuclideanSpace ℝ (Fin d))
    (xBdry : Fin nBar → EuclideanSpace ℝ (Fin d))
    {V_fn : Set (EuclideanSpace ℝ (Fin d) → ℝ)} (hVne : V_fn.Nonempty)
    (hVcd : ∀ φ ∈ V_fn, ContDiff ℝ (1 : ℕ∞) φ)
    {W_fn : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))} (hWne : W_fn.Nonempty)
    (hWcd : ∀ ψ ∈ W_fn, ∀ j : Fin d, ContDiff ℝ (1 : ℕ∞) (fun x ↦ ψ x j))
    {φHat : EuclideanSpace ℝ (Fin d) → ℝ} (hφHat : φHat ∈ V_fn)
    {ψHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hψHat : ψHat ∈ W_fn)
    (hmin : ∀ φ ∈ V_fn, ∀ ψ ∈ W_fn,
      empiricalLossDirichlet f g₂ lam₁ lam₂ xInt xBdry φHat ψHat ≤
        empiricalLossDirichlet f g₂ lam₁ lam₂ xInt xBdry φ ψ)
    {M_pt : ℝ} (hM_pt : 0 ≤ M_pt)
    (hbdd_pt : ∀ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖ψHat y‖ ≤ M_pt)
    {E₃ : ℝ}
    (hE₃ : ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : φ ∈ V_fn)
      (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hψ : ψ ∈ W_fn),
      |expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂
          (w1pOfContDiff1 hΩb (hVcd φ hφ)) (sobolevH1VecOfContDiff1 hΩb (hWcd ψ hψ)) -
        empiricalLossDirichlet f g₂ lam₁ lam₂ xInt xBdry φ ψ| ≤ E₃ / 2) :
    let uStar := hu.c2.toW1p hΩb
    let ug := hu.c2.gradToSobolevH1Vec hΩb
    let M_W :=
      Real.sqrt (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) univ).toReal * M_pt
    let K₁ := dirichletEmpSqrtConst hd hΩ lam₁ lam₂ M_W ‖ug‖
    let K₂ := dirichletEmpLinConst hd hΩ lam₁ lam₂
    let E₄ :=
      (⨅ ψ : {ψ // ψ ∈ W_fn},
        ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb (hWcd ψ.1 ψ.2) - ug)‖ ^ 2) +
      (⨅ φ : {φ // φ ∈ V_fn}, ‖w1pOfContDiff1 hΩb (hVcd φ.1 φ.2) - uStar‖ ^ 2)
    ‖w1pOfContDiff1 hΩb (hVcd φHat hφHat) - uStar‖ ^ 2 ≤
        K₁ * Real.sqrt (E₃ + E₄) + K₂ * (E₃ + E₄) ∧
      ‖HDiv.ofSobolevH1VecL (sobolevH1VecOfContDiff1 hΩb (hWcd ψHat hψHat)) -
        HDiv.ofSobolevH1VecL ug‖ ^ 2 ≤ K₁ * Real.sqrt (E₃ + E₄) + K₂ * (E₃ + E₄) := by
  have := hWne.to_subtype; have := hVne.to_subtype
  exact dirichlet_error_of_indexed hd hΩ hΩb hu hf_ae hg₂_ae hlam₁ hlam₂
    (fun φ : {φ // φ ∈ V_fn} ↦ w1pOfContDiff1 hΩb (hVcd φ.1 φ.2))
    (fun ψ : {ψ // ψ ∈ W_fn} ↦ sobolevH1VecOfContDiff1 hΩb (hWcd ψ.1 ψ.2))
    (fun φ ψ ↦ empiricalLossDirichlet f g₂ lam₁ lam₂ xInt xBdry φ.1 ψ.1)
    ⟨φHat, hφHat⟩ ⟨ψHat, hψHat⟩ (fun φ ψ ↦ hmin φ.1 φ.2 ψ.1 ψ.2)
    (norm_normalFrontierTraceL_le_of_bddOn_frontier hd hΩ hΩb (hWcd ψHat hψHat) hM_pt hbdd_pt)
    (fun φ ψ ↦ hE₃ φ.1 φ.2 ψ.1 ψ.2)

end DirichletErrorAnalysis

/-! ### 5. Section 3.3: Abstract Convergence Rate Corollaries & Non-Vacuity Witness -/

section ConvergenceRatesAndWitness
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma sInf_image_le_of_nonneg {α : Type*} {S : Set α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) {a : α} (ha : a ∈ S) {b : ℝ} (hab : f a ≤ b) : sInf (f '' S) ≤ b :=
  (csInf_le (s := f '' S) ⟨0, by rintro _ ⟨_, _, rfl⟩; exact hf _⟩ ⟨a, ha, rfl⟩).trans hab

private lemma neumann_rate_alg {e₁ e₂ cn sw sv d cw cv m γ : ℝ}
    (h1 : e₁ ≤ cn * (0 + (sw + sv))) (h2 : e₂ ≤ cn * (0 + (sw + sv)))
    (hsw : sw ≤ (d + 1) * (cw * m ^ (-γ))) (hsv : sv ≤ cv * m ^ (-γ)) (hcn : 0 ≤ cn) :
    e₁ ≤ cn * ((d + 1) * cw + cv) * m ^ (-γ) ∧ e₂ ≤ cn * ((d + 1) * cw + cv) * m ^ (-γ) := by
  have h : cn * (0 + (sw + sv)) ≤ cn * ((d + 1) * cw + cv) * m ^ (-γ) := by
    rw [zero_add, mul_assoc cn]; exact mul_le_mul_of_nonneg_left (by nlinarith) hcn
  exact ⟨h1.trans h, h2.trans h⟩

private lemma dirichlet_rate_alg {e₁ e₂ s l sw sv d cw cv m γ : ℝ}
    (h1 : e₁ ≤ s * Real.sqrt (0 + (sw + sv)) + l * (0 + (sw + sv)))
    (h2 : e₂ ≤ s * Real.sqrt (0 + (sw + sv)) + l * (0 + (sw + sv)))
    (hsw : sw ≤ d * (cw * m ^ (-γ))) (hsv : sv ≤ cv * m ^ (-γ))
    (hs : 0 ≤ s) (hl : 0 ≤ l) (hm1 : 1 ≤ m) (hγ : 0 ≤ γ) (her : 0 ≤ d * cw + cv) :
    e₁ ≤ (s * Real.sqrt (d * cw + cv) + l * (d * cw + cv)) * m ^ (-γ / 2) ∧
      e₂ ≤ (s * Real.sqrt (d * cw + cv) + l * (d * cw + cv)) * m ^ (-γ / 2) := by
  have hE : 0 + (sw + sv) ≤ (d * cw + cv) * m ^ (-γ) := by nlinarith
  have hsqrt :
      Real.sqrt ((d * cw + cv) * m ^ (-γ)) = Real.sqrt (d * cw + cv) * m ^ (-γ / 2) := by
    rw [Real.sqrt_mul her]; congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (zero_lt_one.trans_le hm1).le,
      show -γ * (1 / 2 : ℝ) = -γ / 2 by ring]
  have hlin : l * ((d * cw + cv) * m ^ (-γ)) ≤ l * (d * cw + cv) * m ^ (-γ / 2) :=
    (mul_assoc l (d * cw + cv) _).symm.trans_le (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith : -γ ≤ -γ / 2)) (mul_nonneg hl her))
  have hbd : s * Real.sqrt (0 + (sw + sv)) + l * (0 + (sw + sv)) ≤
      (s * Real.sqrt (d * cw + cv) + l * (d * cw + cv)) * m ^ (-γ / 2) := by
    refine (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) hs)
      (mul_le_mul_of_nonneg_left hE hl)).trans ?_
    refine (add_le_add (le_of_eq (congrArg (s * ·) hsqrt)) hlin).trans_eq ?_
    rw [← mul_assoc s (Real.sqrt (d * cw + cv)), ← add_mul]
  exact ⟨h1.trans hbd, h2.trans hbd⟩

/-- **Abstract Neumann population convergence rate (Section 3.3)**: if $V, W$ approximate $u^*_N$
and $\nabla u^*_N$ in $H^1(\Omega)$ at rate $O(m^{-\gamma})$, then the population minimizer
$(\phi^*, \boldsymbol{\psi}^*)$ achieves $O(m^{-\gamma})$ error in $H^1$ and $H(\mathrm{div})$. -/
theorem neumann_rate_of_approx (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₁ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsNeumannClassicalSol Ω f g₁ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₁Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₁_ae : (g₁Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₁)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {V : Set (W1p volume Ω 2)} {W : Set (SobolevH1Vec Ω)}
    {φStar : W1p volume Ω 2} (hφStar : φStar ∈ V) {ψStar : SobolevH1Vec Ω} (hψStar : ψStar ∈ W)
    (hmin : ∀ φ ∈ V, ∀ ψ ∈ W,
      expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ φStar ψStar ≤
        expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂ φ ψ)
    {m : ℕ} {γ C_V C_W : ℝ}
    (hV_approx : ∃ φ ∈ V, ‖φ - hu.c2.toW1p hΩb‖ ^ 2 ≤ C_V * (m : ℝ) ^ (-γ))
    (hW_approx : ∃ ψ ∈ W, ‖ψ - hu.c2.gradToSobolevH1Vec hΩb‖ ^ 2 ≤ C_W * (m : ℝ) ^ (-γ)) :
    let uStar := hu.c2.toW1p hΩb
    let ug := hu.c2.gradToSobolevH1Vec hΩb
    let C_N := neumannPostConst hd hΩ lam₁ lam₂ * neumannLossConst hd hΩ lam₁ lam₂
    ‖φStar - uStar‖ ^ 2 ≤ C_N * (((d : ℝ) + 1) * C_W + C_V) * (m : ℝ) ^ (-γ) ∧
      ‖HDiv.ofSobolevH1VecL ψStar - HDiv.ofSobolevH1VecL ug‖ ^ 2 ≤
        C_N * (((d : ℝ) + 1) * C_W + C_V) * (m : ℝ) ^ (-γ) := by
  intro uStar ug C_N; dsimp only [uStar, ug, C_N]
  obtain ⟨φ₀, hφ₀, hφ_bd⟩ := hV_approx; obtain ⟨ψ₀, hψ₀, hψ_bd⟩ := hW_approx
  have ⟨hp1, hp2⟩ := neumann_error_of_empirical hd hΩ hΩb hu hf_ae hg₁_ae hlam₁ hlam₂
    ⟨φStar, hφStar⟩ ⟨ψStar, hψStar⟩ (expectedLossNeumann hd hΩ fLp g₁Lp lam₁ lam₂)
    hφStar hψStar hmin (E₁ := 0) (fun _ _ _ _ ↦ by rw [sub_self, abs_zero]; norm_num)
  have hSW : sInf ((fun ψ : SobolevH1Vec Ω ↦ ‖HDiv.ofSobolevH1VecL
      (ψ - hu.c2.gradToSobolevH1Vec hΩb)‖ ^ 2 + ‖ψ - hu.c2.gradToSobolevH1Vec hΩb‖ ^ 2) '' W) ≤
      ((d : ℝ) + 1) * (C_W * (m : ℝ) ^ (-γ)) :=
    sInf_image_le_of_nonneg (fun _ ↦ by positivity) hψ₀
      (((add_le_add_left (HDiv.norm_ofSobolevH1VecL_sq_le_of_pos hd _) _).trans_eq
        (add_one_mul (d : ℝ) _).symm).trans (mul_le_mul_of_nonneg_left hψ_bd (by positivity)))
  have hSV : sInf ((fun φ : W1p volume Ω 2 ↦ ‖φ - hu.c2.toW1p hΩb‖ ^ 2) '' V) ≤
      C_V * (m : ℝ) ^ (-γ) := sInf_image_le_of_nonneg (fun _ ↦ sq_nonneg _) hφ₀ hφ_bd
  exact neumann_rate_alg hp1 hp2 hSW hSV (mul_nonneg
    ((by positivity : (0 : ℝ) ≤ 6).trans (six_le_neumannPostConst hd hΩ lam₁ lam₂))
    (zero_le_two.trans (two_le_neumannLossConst hd hΩ lam₁ lam₂)))

/-- **Abstract Dirichlet population convergence rate (Section 3.3)**: if $V, W$ approximate
$u^*_D$ and $\nabla u^*_D$ in $H^1(\Omega)$ at rate $O(m^{-\gamma})$ ($\gamma \ge 0$, $m \ge 1$),
then the population minimizer $(\phi^*, \boldsymbol{\psi}^*)$ achieves $O(m^{-\gamma/2})$ error in
both $H^1(\Omega)$ and $H(\mathrm{div}; \Omega)$. -/
theorem dirichlet_rate_of_approx (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f g₂ u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsDirichletClassicalSol Ω f g₂ u)
    {fLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_ae : (fLp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] f)
    {g₂Lp : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hg₂_ae : (g₂Lp : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[euclideanSurfaceMeasure (Ω : Set _)] g₂)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    {V : Set (W1p volume Ω 2)} {W : Set (SobolevH1Vec Ω)}
    {φStar : W1p volume Ω 2} (hφStar : φStar ∈ V) {ψStar : SobolevH1Vec Ω} (hψStar : ψStar ∈ W)
    (hmin : ∀ φ ∈ V, ∀ ψ ∈ W,
      expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ φStar ψStar ≤
        expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂ φ ψ)
    {M_W : ℝ} (hMW : ‖HDiv.normalFrontierTraceL hd hΩ ψStar‖ ≤ M_W)
    {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ : 0 ≤ γ) {C_V C_W : ℝ} (hCV : 0 ≤ C_V) (hCW : 0 ≤ C_W)
    (hV_approx : ∃ φ ∈ V, ‖φ - hu.c2.toW1p hΩb‖ ^ 2 ≤ C_V * (m : ℝ) ^ (-γ))
    (hW_approx : ∃ ψ ∈ W, ‖ψ - hu.c2.gradToSobolevH1Vec hΩb‖ ^ 2 ≤ C_W * (m : ℝ) ^ (-γ)) :
    let uStar := hu.c2.toW1p hΩb
    let ug := hu.c2.gradToSobolevH1Vec hΩb
    let E_rate := (d : ℝ) * C_W + C_V
    let K₁ := dirichletEmpSqrtConst hd hΩ lam₁ lam₂ M_W ‖ug‖ * Real.sqrt E_rate
    let K₂ := dirichletEmpLinConst hd hΩ lam₁ lam₂ * E_rate
    ‖φStar - uStar‖ ^ 2 ≤ (K₁ + K₂) * (m : ℝ) ^ (-γ / 2) ∧
      ‖HDiv.ofSobolevH1VecL ψStar - HDiv.ofSobolevH1VecL ug‖ ^ 2 ≤
        (K₁ + K₂) * (m : ℝ) ^ (-γ / 2) := by
  intro uStar ug E_rate K₁ K₂; dsimp only [uStar, ug, E_rate, K₁, K₂]
  obtain ⟨φ₀, hφ₀, hφ_bd⟩ := hV_approx; obtain ⟨ψ₀, hψ₀, hψ_bd⟩ := hW_approx
  have ⟨h1, h2⟩ := dirichlet_error_of_empirical hd hΩ hΩb hu hf_ae hg₂_ae hlam₁ hlam₂
    ⟨φStar, hφStar⟩ ⟨ψStar, hψStar⟩ (expectedLossDirichlet hd hΩ fLp g₂Lp lam₁ lam₂)
    hφStar hψStar hmin hMW (E₃ := 0) (fun _ _ _ _ ↦ by rw [sub_self, abs_zero]; norm_num)
  have hSW : sInf ((fun ψ : SobolevH1Vec Ω ↦
      ‖HDiv.ofSobolevH1VecL (ψ - hu.c2.gradToSobolevH1Vec hΩb)‖ ^ 2) '' W) ≤
      (d : ℝ) * (C_W * (m : ℝ) ^ (-γ)) :=
    sInf_image_le_of_nonneg (fun _ ↦ sq_nonneg _) hψ₀
      ((HDiv.norm_ofSobolevH1VecL_sq_le_of_pos hd _).trans
        (mul_le_mul_of_nonneg_left hψ_bd (Nat.cast_nonneg d)))
  have hSV : sInf ((fun φ : W1p volume Ω 2 ↦ ‖φ - hu.c2.toW1p hΩb‖ ^ 2) '' V) ≤
      C_V * (m : ℝ) ^ (-γ) := sInf_image_le_of_nonneg (fun _ ↦ sq_nonneg _) hφ₀ hφ_bd
  have hs_nn : 0 ≤ dirichletEmpSqrtConst hd hΩ lam₁ lam₂ M_W ‖hu.c2.gradToSobolevH1Vec hΩb‖ := by
    rw [dirichletEmpSqrtConst_def]
    have := (pos_traceConst hd hΩ).le; have := (pos_poincareTraceConst hd hΩ).le
    have := (norm_nonneg (HDiv.normalFrontierTraceL hd hΩ ψStar)).trans hMW; positivity
  have hl_nn : 0 ≤ dirichletEmpLinConst hd hΩ lam₁ lam₂ := by
    rw [dirichletEmpLinConst_def]; have := (pos_poincareTraceConst hd hΩ).le
    have := (zero_lt_two.trans_le (two_le_dirichletLossConst hd hΩ lam₁ lam₂)).le; positivity
  exact dirichlet_rate_alg h1 h2 hSW hSV hs_nn hl_nn (by exact_mod_cast hm) hγ (by positivity)

/-- **Non-vacuity witness on the planar unit disk $B(0, 1) \subset \mathbb{R}^2$**: instantiates
both `neumann_posterror` and `dirichlet_posterror` at $(\phi, \boldsymbol{\psi}) = (0, 0)$ for
the classical solutions from `witness_unitDisk_neumann_and_dirichlet`. -/
theorem witness_unitDisk_posterror :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one
        zero_lt_one 0).isBoundedLipschitzDomain
    let uN : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (‖x‖ ^ 2 - 1) ^ 2
    let uD : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    ∃ (hN : IsNeumannClassicalSol Ω (fun x ↦ -Δ uN x + uN x) 0 uN)
      (hD : IsDirichletClassicalSol Ω (fun _ ↦ -2) (fun _ ↦ 1 / 2) uD),
      0 < ‖(0 : W1p volume Ω 2) - hN.c2.toW1p isBounded_ball‖ ^ 2 ∧
        0 < ‖(0 : W1p volume Ω 2) - hD.c2.toW1p isBounded_ball‖ ^ 2 ∧
        ‖(0 : W1p volume Ω 2) - hN.c2.toW1p isBounded_ball‖ ^ 2 ≤
          4 * traceConst (by omega) hΩ *
              neumannBdryResidual (by omega) hΩ (hN.memLp_bdry.toLp _) 0 ^ 2 +
            2 * gradResidual (0 : W1p volume Ω 2) (0 : SobolevH1Vec Ω) ^ 2 +
            2 * neumannEqResidual (hN.memLp_rhs.toLp _) 0 0 ^ 2 ∧
        ‖(0 : W1p volume Ω 2) - hD.c2.toW1p isBounded_ball‖ ^ 2 ≤
          2 * poincareTraceConst (by omega) hΩ *
            ((0 + traceConst (by omega) hΩ *
                ‖hD.c2.gradToSobolevH1Vec isBounded_ball‖) *
                dirichletBdryResidual (by omega) hΩ (hD.memLp_bdry.toLp _) 0 +
              dirichletBdryResidual (by omega) hΩ (hD.memLp_bdry.toLp _) 0 ^ 2 +
              (poincareTraceConst (by omega) hΩ / 2) *
                gradResidual (0 : W1p volume Ω 2) (0 : SobolevH1Vec Ω) ^ 2 +
              (poincareTraceConst (by omega) hΩ / 2) *
                dirichletEqResidual (hD.memLp_rhs.toLp _) 0 ^ 2) := by
  intro Ω hΩ uN uD
  obtain ⟨hN, hD, hN_pos, hD_pos, _, _⟩ := witness_unitDisk_neumann_and_dirichlet
  exact ⟨hN, hD, by rw [zero_sub, norm_neg]; exact sq_pos_of_pos hN_pos,
    by rw [zero_sub, norm_neg]; exact sq_pos_of_pos hD_pos,
    (neumann_posterror (by omega) hΩ isBounded_ball hN hN.memLp_rhs.coeFn_toLp
      hN.memLp_bdry.coeFn_toLp 0 0).1,
    (dirichlet_posterror (by omega) hΩ isBounded_ball hD hD.memLp_rhs.coeFn_toLp
      hD.memLp_bdry.coeFn_toLp 0 0 (by rw [map_zero, norm_zero])).1⟩

end ConvergenceRatesAndWitness
end Papers.arxiv_2206_07474
