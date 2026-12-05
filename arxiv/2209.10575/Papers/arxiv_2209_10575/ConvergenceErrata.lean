module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Aravkin, James Burke, Aleksei
   Sholokhov, Peng Zheng, "Analysis of Relaxation Methods for Feature Selection in Mixed Effects
   Models", arXiv:2209.10575 (v1), https://arxiv.org/abs/2209.10575. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10575.ConvergenceAnalysis
public import Papers.arxiv_2209_10575.LevelSetSmoothness
public import Papers.arxiv_2209_10575.LogBarrier
public import Papers.arxiv_2209_10575.Model
public import Papers.arxiv_2209_10575.ProximalGradientAlgorithms
public import Papers.arxiv_2209_10575.WeakConvexity

import PaperLib.Analysis.Convex.PolyhedralProximal
import PaperLib.Analysis.Variational.MoreauDecomposition
import PaperLib.Optimization.FirstOrder.ProximalGradient
import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Papers.arxiv_2209_10575.LikelihoodDerivatives
import Papers.arxiv_2209_10575.RelaxationExistence
import Papers.arxiv_2209_10575.ValueFunction
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Section 6 Errata Disproofs and Convergence Non-Vacuity Witness

Counterexamples refuting five literal statements in Section 6 (`\label{sec:convergence pgd}`,
`FS-Theory.tex:2005–2149`) and Section 4 (`alg:pgd with bt`, `FS-Theory.tex:510`) of
`arXiv:2209.10575v1`, together with a nontrivial $(m=2, p=2, q=2)$ convergence non-vacuity witness
(`0 < weakConvexityBarEta`).

## Discrepancies disproved

1. `not_Phi_monotone_nondecreasing` (`FS-Theory.tex:2123`): `thm:convergence` item (1) states that
   $\Phi_{\eta,\mu}(\tilde w^k)$ is *nondecreasing* rather than *nonincreasing* (`Antitone`).
2. `not_backtrack_rate_theta_sq` (`FS-Theory.tex:2105, 2127–2131`): `thm:convergence` writes
   $\theta^2$ instead of $\tau\theta$ in the numerator of $M$ for Algorithm `alg:pgd with bt`.
3. `not_unscaled_prox_diff_le_gradMapping_rate` (`FS-Theory.tex:2127–2131`): `thm:convergence`
   item (2) omits the $r^{-1}$ factor on
   $\|\tilde w^i - \mathrm{prox}_{r\widetilde R}(\tilde w^i - r\nabla u_{\eta,\mu}(\tilde w^i))\|$.
4. `not_backtrack_w0_le_wBar0_of_t0L_gt_two` (`FS-Theory.tex:510, 2050–2052`): without
   $t_0 L \le 2$, the unbacktracked initialization $w^0 = \mathrm{prox}_{t_0\widetilde R}(\bar w^0 -
   t_0\nabla u_{\eta,\mu}(\bar w^0))$ can strictly increase $\Phi_{\eta,\mu}$ and escape
   $\mathcal{V}(\eta,\mu,\gamma_{\max},\zeta)$.
5. `not_backtrack_trial_mem_Dfr` (`FS-Theory.tex:2048, 2053–2060`): backtracking trial points
   $\mathrm{prox}_{t\widetilde R}(w^k - t\nabla u_{\eta,\mu}(w^k))$ can leave
   $\mathfrak{D}(\bar\omega, 0) = \widetilde{\mathcal{V}}(\eta,\mu,\gamma_{\max},\zeta,\bar\omega)$
   because $\mathrm{prox}_{t\widetilde R}(w^k)$ need not equal $w^k$.

## Non-vacuity witness

- `exists_convergence_witness`: nontrivial $(m=2, p=2, q=2)$ LME instance with
  $0 < \bar\eta < \eta$, verifying non-terminating convergence of both `convergence_pgdFixedRun` and
  `convergence_pgdBacktrackIter`.
-/

public section

namespace Papers.arxiv_2209_10575

open Filter Matrix Set
open scoped ComplexOrder Matrix.Norms.L2Operator Pointwise RealInnerProductSpace Topology

local notation:1024 "Euc " n:1024 => EuclideanSpace ℝ (Fin n)

/-! ### Private 1D Parametric Model and Exact Prox/Value Formulas -/

private abbrev s6N : Fin 1 → ℕ := fun _ ↦ 1
private abbrev s6X (a : ℝ) : ∀ i, Matrix (Fin (s6N i)) (Fin 1) ℝ := fun _ _ _ ↦ a
private abbrev s6Z : ∀ i, Matrix (Fin (s6N i)) (Fin 1) ℝ := fun _ ↦ 0
private abbrev s6Y : ∀ i, Euc (s6N i) := fun _ ↦ 0
private abbrev s6L : ∀ i, Matrix (Fin (s6N i)) (Fin (s6N i)) ℝ := fun _ ↦ 1

private lemma s6_hΛ : ∀ i, (s6L i).PosDef := fun _ ↦ Matrix.PosDef.one

private lemma s6_barEta :
    weakConvexityBarEta s6N s6Z s6L (fun i ↦ (s6_hΛ i).isHermitian) = 0 := by
  have hnu : ∀ i : Fin 1, nuGroup s6N s6Z s6L (fun i ↦ (s6_hΛ i).isHermitian) i = 0 := fun i ↦ by
    rw [nuGroup_def]; split_ifs <;> simp [s6Z]
  rw [weakConvexityBarEta_def, show weakConvexityNu s6N s6Z s6L _ = 0 from by
    rw [weakConvexityNu_def]; split_ifs with hm
    · exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hnu i).le)
        ((hnu ⟨0, hm⟩) ▸ Finset.le_sup' _ (Finset.mem_univ _))
    · rfl, mul_zero]

private lemma s6_hη {η : ℝ} (hη : 0 < η) :
    weakConvexityBarEta s6N s6Z s6L (fun i ↦ (s6_hΛ i).isHermitian) < η := by
  rw [s6_barEta]; exact hη

private lemma lmeDiagNegLogLik_s6 (a : ℝ) (β γ : Euc 1) :
    lmeDiagNegLogLik s6N (s6X a) s6Z s6Y s6L β γ = (a ^ 2 / 2) * (β 0) ^ 2 := by
  rw [lmeDiagNegLogLik_def, lmeNegLogLik_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, omegaMat_def,
    s6Z, s6L, Matrix.zero_mul, zero_add, Matrix.det_one, Real.log_one, add_zero, inv_one,
    s6Y, WithLp.ofLp_zero, zero_sub, dotProduct, Pi.neg_apply, Matrix.mulVec,
    Matrix.one_apply_eq, s6X]
  ring

private noncomputable def s6QuadR (c₁ c₂ s₁ s₂ : ℝ) (w : Euc 1 × Euc 1) : EReal :=
  ((c₁ * (w.1 0 - s₁) ^ 2 + c₂ * (w.2 0 - s₂) ^ 2 : ℝ) : EReal)

private lemma s6QuadR_ne_bot (c₁ c₂ s₁ s₂ : ℝ) (w : Euc 1 × Euc 1) :
    s6QuadR c₁ c₂ s₁ s₂ w ≠ ⊥ := EReal.coe_ne_bot _

private lemma s6QuadR_nonneg {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (s₁ s₂ : ℝ)
    (w : Euc 1 × Euc 1) : 0 ≤ s6QuadR c₁ c₂ s₁ s₂ w :=
  EReal.coe_zero ▸ EReal.coe_le_coe_iff.mpr (by positivity)

private lemma s6QuadR_continuous (c₁ c₂ s₁ s₂ : ℝ) : Continuous (s6QuadR c₁ c₂ s₁ s₂) := by
  refine continuous_coe_real_ereal.comp ?_
  have h1 : Continuous fun w : Euc 1 × Euc 1 ↦ w.1 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_fst
  have h2 : Continuous fun w : Euc 1 × Euc 1 ↦ w.2 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd
  exact (continuous_const.mul ((h1.sub continuous_const).pow 2)).add
    (continuous_const.mul ((h2.sub continuous_const).pow 2))

private lemma s6QuadR_convex_epigraph {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (s₁ s₂ : ℝ) :
    Convex ℝ {z : (Euc 1 × Euc 1) × ℝ | s6QuadR c₁ c₂ s₁ s₂ z.1 ≤ (z.2 : EReal)} := by
  have hconv : ConvexOn ℝ Set.univ
      (fun w : Euc 1 × Euc 1 ↦ c₁ * (w.1 0 - s₁) ^ 2 + c₂ * (w.2 0 - s₂) ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hsq : ∀ u v s : ℝ, ((a * u + b * v) - s) ^ 2 ≤ a * (u - s) ^ 2 + b * (v - s) ^ 2 :=
      fun u v s ↦ by
        have heq : (a * u + b * v) - s = a * (u - s) + b * (v - s) := by
          linear_combination s * hab
        have hid : (a + b) * (a * (u - s) ^ 2 + b * (v - s) ^ 2) -
            (a * (u - s) + b * (v - s)) ^ 2 = a * b * (u - v) ^ 2 := by ring
        rw [hab, one_mul] at hid
        rw [heq]
        nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)]
    nlinarith [hsq (x.1 0) (y.1 0) s₁, hsq (x.2 0) (y.2 0) s₂]
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, s6QuadR, EReal.coe_le_coe_iff] at hz₁ hz₂ ⊢
  calc c₁ * ((a • z₁ + b • z₂).1.1 0 - s₁) ^ 2 + c₂ * ((a • z₁ + b • z₂).1.2 0 - s₂) ^ 2
      ≤ a * (c₁ * (z₁.1.1 0 - s₁) ^ 2 + c₂ * (z₁.1.2 0 - s₂) ^ 2) +
          b * (c₁ * (z₂.1.1 0 - s₁) ^ 2 + c₂ * (z₂.1.2 0 - s₂) ^ 2) :=
        hconv.2 (mem_univ _) (mem_univ _) ha hb hab
    _ ≤ a * z₁.2 + b * z₂.2 := add_le_add (mul_le_mul_of_nonneg_left hz₁ ha)
        (mul_le_mul_of_nonneg_left hz₂ hb)

private lemma s6QuadR_isOneCoercive {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (s₁ s₂ : ℝ) :
    IsOneCoercive (s6QuadR c₁ c₂ s₁ s₂) := by
  let c : ℝ := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  let K : ℝ := c₁ * s₁ ^ 2 + c₂ * s₂ ^ 2
  refine ⟨1, one_pos, max 1 (max (4 / c) K), lt_of_lt_of_le one_pos (le_max_left _ _),
    fun w hw ↦ ?_⟩
  rw [s6QuadR, EReal.coe_le_coe_iff, one_mul]
  have hnorm_sq : ‖w‖ ^ 2 ≤ (w.1 0) ^ 2 + (w.2 0) ^ 2 := by
    have h1 : ‖w.1‖ ^ 2 = (w.1 0) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
    have h2 : ‖w.2‖ ^ 2 = (w.2 0) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
    rw [Prod.norm_def]; rcases le_total ‖w.1‖ ‖w.2‖ with h | h
    · rw [max_eq_right h, h2]; linarith [sq_nonneg (w.1 0)]
    · rw [max_eq_left h, h1]; linarith [sq_nonneg (w.2 0)]
  have hquad1 : (c / 2) * (w.1 0) ^ 2 - c₁ * s₁ ^ 2 ≤ c₁ * (w.1 0 - s₁) ^ 2 := by
    have h1 : (w.1 0) ^ 2 - 2 * s₁ ^ 2 ≤ 2 * (w.1 0 - s₁) ^ 2 := by
      nlinarith [sq_nonneg (w.1 0 - 2 * s₁)]
    nlinarith [min_le_left c₁ c₂]
  have hquad2 : (c / 2) * (w.2 0) ^ 2 - c₂ * s₂ ^ 2 ≤ c₂ * (w.2 0 - s₂) ^ 2 := by
    have h2 : (w.2 0) ^ 2 - 2 * s₂ ^ 2 ≤ 2 * (w.2 0 - s₂) ^ 2 := by
      nlinarith [sq_nonneg (w.2 0 - 2 * s₂)]
    nlinarith [min_le_right c₁ c₂]
  have h4c : 4 / c ≤ ‖w‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hw)
  have hK : K ≤ ‖w‖ := (le_max_right _ _).trans ((le_max_right _ _).trans hw)
  have h2w : 2 * ‖w‖ ≤ (c / 2) * ‖w‖ ^ 2 := by
    have hcw : 2 ≤ (c / 2) * ‖w‖ := by nlinarith [(div_le_iff₀ hc).mp h4c]
    nlinarith [norm_nonneg w]
  calc ‖w‖ = 2 * ‖w‖ - ‖w‖ := by ring
    _ ≤ (c / 2) * ‖w‖ ^ 2 - K := sub_le_sub h2w hK
    _ ≤ (c / 2) * ((w.1 0) ^ 2 + (w.2 0) ^ 2) - (c₁ * s₁ ^ 2 + c₂ * s₂ ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left hnorm_sq (div_nonneg hc.le zero_le_two)]
    _ ≤ c₁ * (w.1 0 - s₁) ^ 2 + c₂ * (w.2 0 - s₂) ^ 2 := by linarith

private lemma s6_relaxedSolMap_eq {a η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (w : Euc 1 × Euc 1) {x₂ : ℝ} (hx₂_pos : 0 < x₂) (hx₂_eq : η * (x₂ - w.2 0) = μ / x₂) :
    relaxedSolMap s6N (s6X a) s6Z s6Y s6L η μ w =
      (WithLp.toLp 2 fun _ ↦ (η / (a ^ 2 + η)) * w.1 0, WithLp.toLp 2 fun _ ↦ x₂) := by
  let x₁ : ℝ := (η / (a ^ 2 + η)) * w.1 0
  let xStar : Euc 1 × Euc 1 := (WithLp.toLp 2 fun _ ↦ x₁, WithLp.toLp 2 fun _ ↦ x₂)
  refine (relaxedSolMap_eq_iff_isMinOn s6N (s6X a) s6Z s6Y s6L s6_hΛ (s6_hη hη) hμ.le w
    xStar).mpr fun u _ ↦ ?_
  change relaxedInnerObj s6N (s6X a) s6Z s6Y s6L η μ xStar w ≤
    relaxedInnerObj s6N (s6X a) s6Z s6Y s6L η μ u w
  by_cases hu_pos : ∀ j : Fin 1, 0 < u.2 j
  · have hx_pos : ∀ j : Fin 1, 0 < xStar.2 j := fun _ ↦ hx₂_pos
    rw [relaxedInnerObj_eq_coe_of_pos s6N (s6X a) s6Z s6Y s6L η hμ w hx_pos,
      relaxedInnerObj_eq_coe_of_pos s6N (s6X a) s6Z s6Y s6L η hμ w hu_pos,
      EReal.coe_le_coe_iff]
    simp only [lmeDiagNegLogLik_s6, couplingQuad_def, EuclideanSpace.norm_sq_eq,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs]
    have haη : 0 < a ^ 2 + η := by positivity
    have hx₁_eq : a ^ 2 * x₁ + η * (x₁ - w.1 0) = 0 := by
      dsimp [x₁]; field_simp [haη.ne']; ring
    have hdiff₁ : (a ^ 2 / 2) * (u.1 0) ^ 2 + (η / 2) * (u.1 0 - w.1 0) ^ 2 -
        ((a ^ 2 / 2) * x₁ ^ 2 + (η / 2) * (x₁ - w.1 0) ^ 2) =
        ((a ^ 2 + η) / 2) * (u.1 0 - x₁) ^ 2 := by
      linear_combination (u.1 0 - x₁) * hx₁_eq
    have hu₂_pos : 0 < u.2 0 := hu_pos 0
    have hlog_le := Real.log_le_sub_one_of_pos (div_pos hu₂_pos hx₂_pos)
    have hlog_diff : -μ * Real.log (u.2 0 / μ) - (-μ * Real.log (x₂ / μ)) =
        -μ * Real.log (u.2 0 / x₂) := by
      rw [Real.log_div hu₂_pos.ne' hμ.ne', Real.log_div hx₂_pos.ne' hμ.ne',
        Real.log_div hu₂_pos.ne' hx₂_pos.ne']
      ring
    have hquad₂ : (η / 2) * (u.2 0 - w.2 0) ^ 2 - (η / 2) * (x₂ - w.2 0) ^ 2 =
        μ * (u.2 0 / x₂ - 1) + (η / 2) * (u.2 0 - x₂) ^ 2 := by
      have hid : (η / 2) * (u.2 0 - w.2 0) ^ 2 - (η / 2) * (x₂ - w.2 0) ^ 2 =
          (η * (x₂ - w.2 0)) * (u.2 0 - x₂) + (η / 2) * (u.2 0 - x₂) ^ 2 := by ring
      rw [hid, hx₂_eq, show (μ / x₂) * (u.2 0 - x₂) = μ * (u.2 0 / x₂ - 1) by
        field_simp [hx₂_pos.ne']]
    change (a ^ 2 / 2) * (x₁) ^ 2 + -μ * Real.log (x₂ / μ) +
        (η / 2 * ((x₁ - w.1 0) ^ 2 + (x₂ - w.2 0) ^ 2)) ≤
      (a ^ 2 / 2) * (u.1 0) ^ 2 + -μ * Real.log (u.2 0 / μ) +
        (η / 2 * ((u.1 0 - w.1 0) ^ 2 + (u.2 0 - w.2 0) ^ 2))
    have hpos₁ : 0 ≤ ((a ^ 2 + η) / 2) * (u.1 0 - x₁) ^ 2 := by positivity
    have hpos₂ : 0 ≤ μ * ((u.2 0 / x₂ - 1) - Real.log (u.2 0 / x₂)) :=
      mul_nonneg hμ.le (sub_nonneg.mpr hlog_le)
    have hpos₃ : 0 ≤ (η / 2) * (u.2 0 - x₂) ^ 2 := by positivity
    linarith [hdiff₁, hlog_diff, hquad₂]
  · rw [relaxedInnerObj_eq_top_of_pos s6N (s6X a) s6Z s6Y s6L η hμ w hu_pos]; exact le_top

private lemma s6_relaxedValueFun_eq {a η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (w : Euc 1 × Euc 1) {x₂ : ℝ} (hx₂_pos : 0 < x₂) (hx₂_eq : η * (x₂ - w.2 0) = μ / x₂) :
    relaxedValueFun s6N (s6X a) s6Z s6Y s6L η μ w =
      (a ^ 2 * η / (2 * (a ^ 2 + η))) * (w.1 0) ^ 2 - μ * Real.log (x₂ / μ) +
        (η / 2) * (x₂ - w.2 0) ^ 2 := by
  have hsol := s6_relaxedSolMap_eq (a := a) hη hμ w hx₂_pos hx₂_eq
  have hval := coe_relaxedValueFun_eq s6N (s6X a) s6Z s6Y s6L s6_hΛ (s6_hη hη) hμ.le w
  rw [hsol, relaxedInnerObj_eq_coe_of_pos s6N (s6X a) s6Z s6Y s6L η hμ w (fun _ ↦ hx₂_pos),
    EReal.coe_eq_coe_iff] at hval
  rw [hval, lmeDiagNegLogLik_s6, couplingQuad_def, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
    Real.norm_eq_abs, sq_abs]
  have haη : a ^ 2 + η ≠ 0 := by positivity
  change (a ^ 2 / 2) * ((η / (a ^ 2 + η)) * w.1 0) ^ 2 + -μ * Real.log (x₂ / μ) +
      (η / 2 * (((η / (a ^ 2 + η)) * w.1 0 - w.1 0) ^ 2 + (x₂ - w.2 0) ^ 2)) = _
  field_simp [haη]
  ring

private lemma s6_relaxedValueFun_at_one {a η : ℝ} (hη : 0 < η) (β : ℝ) :
    relaxedValueFun s6N (s6X a) s6Z s6Y s6L η (2 * η)
        (WithLp.toLp 2 fun _ ↦ β, WithLp.toLp 2 fun _ ↦ 1) =
      (a ^ 2 * η / (2 * (a ^ 2 + η))) * β ^ 2 + 2 * η * Real.log η + η / 2 := by
  have heq : relaxedValueFun s6N (s6X a) s6Z s6Y s6L η (2 * η)
      (WithLp.toLp 2 fun _ ↦ β, WithLp.toLp 2 fun _ ↦ 1) =
      (a ^ 2 * η / (2 * (a ^ 2 + η))) * β ^ 2 - (2 * η) * Real.log (2 / (2 * η)) +
        (η / 2) * (2 - 1) ^ 2 :=
    s6_relaxedValueFun_eq (a := a) hη (by linarith) _ zero_lt_two
      (by field_simp [hη.ne']; ring)
  rw [heq, show (2 : ℝ) / (2 * η) = η⁻¹ by field_simp [hη.ne'], Real.log_inv]
  ring

private lemma s6_relaxedGradL2_eq {a η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (w : Euc 1 × Euc 1) {x₂ : ℝ} (hx₂_pos : 0 < x₂) (hx₂_eq : η * (x₂ - w.2 0) = μ / x₂) :
    relaxedGradL2 s6N (s6X a) s6Z s6Y s6L η μ (WithLp.toLp 2 w) = WithLp.toLp 2
      (WithLp.toLp 2 fun _ ↦ (a ^ 2 * η / (a ^ 2 + η)) * w.1 0,
       WithLp.toLp 2 fun _ ↦ η * (w.2 0 - x₂)) := by
  rw [relaxedGradL2_def, show (WithLp.toLp 2 w).ofLp = w from rfl,
    s6_relaxedSolMap_eq hη hμ w hx₂_pos hx₂_eq]
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_smul, WithLp.ofLp_sub]
  refine Prod.ext ?_ ?_
  · ext j; rw [Fin.eq_zero j]
    simp only [Prod.smul_fst, Prod.fst_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have haη : a ^ 2 + η ≠ 0 := by positivity
    change η * (w.1 0 - (η / (a ^ 2 + η)) * w.1 0) = (a ^ 2 * η / (a ^ 2 + η)) * w.1 0
    field_simp [haη]; ring
  · ext j; rw [Fin.eq_zero j]
    simp only [Prod.smul_snd, Prod.snd_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

private lemma s6_pgdFixedStep_eq {a η μ c₁ c₂ s₁ s₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hη : 0 < η) (hμ : 0 < μ) {t : NNReal} (ht : 0 < t)
    (w : Euc 1 × Euc 1) {x₂ : ℝ} (hx₂_pos : 0 < x₂) (hx₂_eq : η * (x₂ - w.2 0) = μ / x₂)
    (hp₂ : 0 ≤ ((w.2 0 - (t : ℝ) * (η * (w.2 0 - x₂))) + 2 * (t : ℝ) * c₂ * s₂) /
      (1 + 2 * (t : ℝ) * c₂)) :
    pgdFixedStep s6N (s6X a) s6Z s6Y s6L (s6QuadR c₁ c₂ s₁ s₂) η μ t (WithLp.toLp 2 w) =
      WithLp.toLp 2
        (WithLp.toLp 2 fun _ ↦
          ((w.1 0 - (t : ℝ) * ((a ^ 2 * η / (a ^ 2 + η)) * w.1 0)) + 2 * (t : ℝ) * c₁ * s₁) /
            (1 + 2 * (t : ℝ) * c₁),
         WithLp.toLp 2 fun _ ↦
          ((w.2 0 - (t : ℝ) * (η * (w.2 0 - x₂))) + 2 * (t : ℝ) * c₂ * s₂) /
            (1 + 2 * (t : ℝ) * c₂)) := by
  let R := s6QuadR c₁ c₂ s₁ s₂
  have hr : TauCeti.InGamma0 (tildeRL2 R) := inGamma0_tildeRL2 (s6QuadR_ne_bot c₁ c₂ s₁ s₂)
    (s6QuadR_continuous c₁ c₂ s₁ s₂).lowerSemicontinuous (s6QuadR_convex_epigraph hc₁ hc₂ s₁ s₂)
    ⟨(0, 0), fun _ ↦ le_rfl, EReal.coe_ne_top _⟩
  let g := relaxedGradL2 s6N (s6X a) s6Z s6Y s6L η μ (WithLp.toLp 2 w)
  let y := WithLp.toLp 2 w - (t : ℝ) • g
  let p₁ : ℝ :=
    ((w.1 0 - (t : ℝ) * ((a ^ 2 * η / (a ^ 2 + η)) * w.1 0)) + 2 * (t : ℝ) * c₁ * s₁) /
      (1 + 2 * (t : ℝ) * c₁)
  let p₂ : ℝ :=
    ((w.2 0 - (t : ℝ) * (η * (w.2 0 - x₂))) + 2 * (t : ℝ) * c₂ * s₂) /
      (1 + 2 * (t : ℝ) * c₂)
  let p : WithLp 2 (Euc 1 × Euc 1) :=
    WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ p₁, WithLp.toLp 2 fun _ ↦ p₂)
  have hg : g = WithLp.toLp 2
      (WithLp.toLp 2 fun _ ↦ (a ^ 2 * η / (a ^ 2 + η)) * w.1 0,
       WithLp.toLp 2 fun _ ↦ η * (w.2 0 - x₂)) :=
    s6_relaxedGradL2_eq hη hμ w hx₂_pos hx₂_eq
  have hy₁ : y.ofLp.1 0 = w.1 0 - (t : ℝ) * ((a ^ 2 * η / (a ^ 2 + η)) * w.1 0) := by
    simp [y, hg]
  have hy₂ : y.ofLp.2 0 = w.2 0 - (t : ℝ) * (η * (w.2 0 - x₂)) := by
    simp [y, hg]
  have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  have hd₁ : 0 < 1 + 2 * (t : ℝ) * c₁ := by positivity
  have hd₂ : 0 < 1 + 2 * (t : ℝ) * c₂ := by positivity
  have hp_mem : p ∈ TauCeti.moreauYosidaResolvent (tildeRL2 R) t y := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div ht, dist_eq_norm]
    by_cases hz_cone : z.ofLp ∈ nonnegCone 1 1
    · have hp_cone : p.ofLp ∈ nonnegCone 1 1 := fun _ ↦ hp₂
      have htp : tildeRL2 R p = ((R p.ofLp).toReal : EReal) := by
        rw [tildeRL2_def, tildeR_def, VariationalAnalysis.charIndicator_of_mem hp_cone, add_zero]
        rfl
      have htz : tildeRL2 R z = ((R z.ofLp).toReal : EReal) := by
        rw [tildeRL2_def, tildeR_def, VariationalAnalysis.charIndicator_of_mem hz_cone, add_zero]
        rfl
      have hnp : ‖y - p‖ ^ 2 = (p₁ - y.ofLp.1 0) ^ 2 + (p₂ - y.ofLp.2 0) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [p, Real.norm_eq_abs]; ring
      have hnz : ‖y - z‖ ^ 2 = (z.ofLp.1 0 - y.ofLp.1 0) ^ 2 + (z.ofLp.2 0 - y.ofLp.2 0) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs]; ring
      rw [htp, htz, hnp, hnz, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [R, s6QuadR, EReal.toReal_coe]
      have hf₁ : c₁ * (p₁ - s₁) + (p₁ - y.ofLp.1 0) / (2 * (t : ℝ)) = 0 := by
        rw [hy₁]; dsimp [p₁]; field_simp [ht_pos.ne', hd₁.ne']; ring
      have hf₂ : c₂ * (p₂ - s₂) + (p₂ - y.ofLp.2 0) / (2 * (t : ℝ)) = 0 := by
        rw [hy₂]; dsimp [p₂]; field_simp [ht_pos.ne', hd₂.ne']; ring
      have hpos₁ : 0 ≤ (c₁ + 1 / (2 * (t : ℝ))) * (z.ofLp.1 0 - p₁) ^ 2 := by positivity
      have hpos₂ : 0 ≤ (c₂ + 1 / (2 * (t : ℝ))) * (z.ofLp.2 0 - p₂) ^ 2 := by positivity
      have hid₁ : (c₁ * (z.ofLp.1 0 - s₁) ^ 2 + (z.ofLp.1 0 - y.ofLp.1 0) ^ 2 / (2 * (t : ℝ))) -
          (c₁ * (p₁ - s₁) ^ 2 + (p₁ - y.ofLp.1 0) ^ 2 / (2 * (t : ℝ))) =
          (c₁ + 1 / (2 * (t : ℝ))) * (z.ofLp.1 0 - p₁) ^ 2 := by
        have hid1' : (c₁ * (z.ofLp.1 0 - s₁) ^ 2 + (z.ofLp.1 0 - y.ofLp.1 0) ^ 2 / (2 * (t : ℝ))) -
            (c₁ * (p₁ - s₁) ^ 2 + (p₁ - y.ofLp.1 0) ^ 2 / (2 * (t : ℝ))) -
            (c₁ + 1 / (2 * (t : ℝ))) * (z.ofLp.1 0 - p₁) ^ 2 =
            2 * (z.ofLp.1 0 - p₁) * (c₁ * (p₁ - s₁) + (p₁ - y.ofLp.1 0) / (2 * (t : ℝ))) := by
          field_simp [ht_pos.ne']; ring
        rw [hf₁, mul_zero] at hid1'; exact sub_eq_zero.mp hid1'
      have hid₂ : (c₂ * (z.ofLp.2 0 - s₂) ^ 2 + (z.ofLp.2 0 - y.ofLp.2 0) ^ 2 / (2 * (t : ℝ))) -
          (c₂ * (p₂ - s₂) ^ 2 + (p₂ - y.ofLp.2 0) ^ 2 / (2 * (t : ℝ))) =
          (c₂ + 1 / (2 * (t : ℝ))) * (z.ofLp.2 0 - p₂) ^ 2 := by
        have hid2' : (c₂ * (z.ofLp.2 0 - s₂) ^ 2 + (z.ofLp.2 0 - y.ofLp.2 0) ^ 2 / (2 * (t : ℝ))) -
            (c₂ * (p₂ - s₂) ^ 2 + (p₂ - y.ofLp.2 0) ^ 2 / (2 * (t : ℝ))) -
            (c₂ + 1 / (2 * (t : ℝ))) * (z.ofLp.2 0 - p₂) ^ 2 =
            2 * (z.ofLp.2 0 - p₂) * (c₂ * (p₂ - s₂) + (p₂ - y.ofLp.2 0) / (2 * (t : ℝ))) := by
          field_simp [ht_pos.ne']; ring
        rw [hf₂, mul_zero] at hid2'; exact sub_eq_zero.mp hid2'
      change c₁ * (p₁ - s₁) ^ 2 + c₂ * (p₂ - s₂) ^ 2 +
          ((p₁ - y.ofLp.1 0) ^ 2 + (p₂ - y.ofLp.2 0) ^ 2) / (2 * (t : ℝ)) ≤
        c₁ * (z.ofLp.1 0 - s₁) ^ 2 + c₂ * (z.ofLp.2 0 - s₂) ^ 2 +
          ((z.ofLp.1 0 - y.ofLp.1 0) ^ 2 + (z.ofLp.2 0 - y.ofLp.2 0) ^ 2) / (2 * (t : ℝ))
      rw [add_div, add_div]
      linarith [hid₁, hid₂, hpos₁, hpos₂]
    · rw [tildeRL2_def (w := z), tildeR_eq_top_of_not_nonneg (s6QuadR_ne_bot c₁ c₂ s₁ s₂) hz_cone,
        EReal.top_add_coe]
      exact le_top
  rw [pgdFixedStep_def, TauCeti.proxGradStep_def]
  exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hr.isProper hr.convex_epigraph
    hr.lowerSemicontinuous ht).mpr hp_mem).symm

private lemma s6_phiOpt_of_centered {a η c₁ : ℝ} (hc₁ : 0 < c₁) (hη : 0 < η) :
    let R := s6QuadR c₁ (η / 2) 0 0
    phiOpt s6N (s6X a) s6Z s6Y s6L R η (2 * η) =
      ((2 * η * Real.log η + η : ℝ) : EReal) := by
  intro R
  let wStar : WithLp 2 (Euc 1 × Euc 1) :=
    WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ 0, WithLp.toLp 2 fun _ ↦ 1)
  have hwStar_cone : wStar.ofLp ∈ nonnegCone 1 1 := fun _ ↦ zero_le_one
  have hval : PhiL2 s6N (s6X a) s6Z s6Y s6L R η (2 * η) wStar =
      ((2 * η * Real.log η + η : ℝ) : EReal) := by
    rw [← Phi_eq_PhiL2, Phi_def, tildeR_def, VariationalAnalysis.charIndicator_of_mem hwStar_cone,
      add_zero]
    change (relaxedValueFun s6N (s6X a) s6Z s6Y s6L η (2 * η)
        (WithLp.toLp 2 fun _ ↦ 0, WithLp.toLp 2 fun _ ↦ 1) : EReal) +
        s6QuadR c₁ (η / 2) 0 0 (WithLp.toLp 2 fun _ ↦ 0, WithLp.toLp 2 fun _ ↦ 1) = _
    rw [s6_relaxedValueFun_at_one hη 0, s6QuadR, ← EReal.coe_add]
    congr 1; ring
  refine le_antisymm ((phiOpt_le s6N (s6X a) s6Z s6Y s6L R η (2 * η) wStar).trans_eq hval) ?_
  rw [phiOpt_def]
  refine le_sInf ?_
  rintro _ ⟨w, rfl⟩
  by_cases hw_cone : w.ofLp ∈ nonnegCone 1 1
  · let x := relaxedSolMap s6N (s6X a) s6Z s6Y s6L η (2 * η) w.ofLp
    have hx_pos := relaxedSolMap_pos_of_pos s6N (s6X a) s6Z s6Y s6L s6_hΛ (s6_hη hη) (μ := 2 * η)
      (by linarith) w.ofLp
    have hu := coe_relaxedValueFun_eq s6N (s6X a) s6Z s6Y s6L s6_hΛ (s6_hη hη) (μ := 2 * η)
      (by linarith) w.ofLp
    rw [relaxedInnerObj_eq_coe_of_pos s6N (s6X a) s6Z s6Y s6L η (by linarith) w.ofLp hx_pos,
      EReal.coe_eq_coe_iff] at hu
    rw [← Phi_eq_PhiL2, Phi_def, tildeR_def, VariationalAnalysis.charIndicator_of_mem hw_cone,
      add_zero]
    change ((2 * η * Real.log η + η : ℝ) : EReal) ≤
      (relaxedValueFun s6N (s6X a) s6Z s6Y s6L η (2 * η) w.ofLp : EReal) + R w.ofLp
    have hR : R w.ofLp = ((c₁ * (w.ofLp.1 0) ^ 2 + (η / 2) * (w.ofLp.2 0) ^ 2 : ℝ) : EReal) := by
      simp [R, s6QuadR]
    rw [hR, ← EReal.coe_add, EReal.coe_le_coe_iff, hu, lmeDiagNegLogLik_s6, couplingQuad_def,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs]
    have hx₂_pos : 0 < x.2 0 := hx_pos 0
    have hlog := Real.log_le_sub_one_of_pos (show 0 < (x.2 0 / 2) ^ 2 by positivity)
    have hlog2 : Real.log ((x.2 0 / 2) ^ 2) = 2 * Real.log (x.2 0 / (2 * η)) + 2 * Real.log η := by
      rw [Real.log_pow, show (x.2 0 / 2 : ℝ) = (x.2 0 / (2 * η)) * η by field_simp [hη.ne'],
        Real.log_mul (div_pos hx₂_pos (by linarith)).ne' hη.ne']
      ring
    have hsq_sum : (η / 2) * (x.2 0 - w.ofLp.2 0) ^ 2 + (η / 2) * (w.ofLp.2 0) ^ 2 =
        (η / 4) * (x.2 0) ^ 2 + η * (w.ofLp.2 0 - x.2 0 / 2) ^ 2 := by ring
    have hnn1 : 0 ≤ (a ^ 2 / 2) * (x.1 0) ^ 2 := by positivity
    have hnn2 : 0 ≤ (η / 2) * (x.1 0 - w.ofLp.1 0) ^ 2 := by positivity
    have hnn3 : 0 ≤ c₁ * (w.ofLp.1 0) ^ 2 := by positivity
    have hnn4 : 0 ≤ η * (w.ofLp.2 0 - x.2 0 / 2) ^ 2 := by positivity
    have hnn5 : 0 ≤ η * ((x.2 0 / 2) ^ 2 - 1 - Real.log ((x.2 0 / 2) ^ 2)) :=
      mul_nonneg hη.le (by linarith)
    nlinarith [hlog2, hsq_sum]
  · rw [← Phi_eq_PhiL2, Phi_def, tildeR_eq_top_of_not_nonneg (s6QuadR_ne_bot c₁ (η / 2) 0 0)
      hw_cone, EReal.coe_add_top]
    exact le_top

/-! ### Disproofs of the Five Section 6 Errata -/

section Section6Errata

/-- Erratum 1 disproof (`FS-Theory.tex:2123`): under all hypotheses of `thm:convergence` (and with
non-terminating iterates `∀ k j, (w k).ofLp.2 j ≤ γmax j`), $\Phi_{\eta,\mu}(\tilde w^k)$ can
strictly decrease rather than be nondecreasing (`Antitone`, not `Monotone`). -/
theorem not_Phi_monotone_nondecreasing :
    ∃ (n : Fin 1 → ℕ) (X Z : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ) (Y : ∀ i, Euc (n i))
      (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hΛ : ∀ i, (Λ i).PosDef)
      (R : Euc 1 × Euc 1 → EReal) (η μ : ℝ) (γmax : Euc 1) (w₀ : WithLp 2 (Euc 1 × Euc 1))
      (α : NNReal),
      (∀ i, 0 < n i) ∧ weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η ∧ 0 < μ ∧
      (∀ w, R w ≠ ⊥) ∧ (∀ w, 0 ≤ R w) ∧ LowerSemicontinuous R ∧ Continuous R ∧ IsOneCoercive R ∧
      Convex ℝ {z : (Euc 1 × Euc 1) × ℝ | R z.1 ≤ (z.2 : EReal)} ∧
      (∃ w ∈ nonnegCone 1 1, R w ≠ ⊤) ∧ tildeRL2 R w₀ ≠ ⊤ ∧
      (∀ j, w₀.ofLp.2 j < γmax j) ∧ 0 < α ∧
      (α : ℝ) * (η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))) < 2 ∧
      (∀ k j, (pgdFixedRun n X Z Y Λ R η μ α w₀ k).ofLp.2 j ≤ γmax j) ∧
      ¬ Monotone (fun k ↦ PhiL2 n X Z Y Λ R η μ (pgdFixedRun n X Z Y Λ R η μ α w₀ k)) := by
  let R := s6QuadR 1 (1 / 2) 0 0
  let γmax : Euc 1 := WithLp.toLp 2 fun _ ↦ 2
  let w₀ : WithLp 2 (Euc 1 × Euc 1) :=
    WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ 1, WithLp.toLp 2 fun _ ↦ 1)
  let α : NNReal := ⟨1 / 2, by norm_num⟩
  have hα_coe : (α : ℝ) = 1 / 2 := rfl
  have hα : 0 < α := NNReal.coe_pos.mp (by norm_num [hα_coe])
  have hαL : (α : ℝ) * (1 * (1 + 1 / (1 -
      weakConvexityBarEta s6N s6Z s6L (fun i ↦ (s6_hΛ i).isHermitian)))) < 2 := by
    rw [s6_barEta]; norm_num [hα_coe]
  have hstep : ∀ β : ℝ,
      pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R 1 2 α
        (WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ β, WithLp.toLp 2 fun _ ↦ 1)) =
      WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ β / 2, WithLp.toLp 2 fun _ ↦ 1) := fun β ↦ by
    have h := s6_pgdFixedStep_eq (a := 0) (η := 1) (μ := 2) (c₁ := 1) (c₂ := 1 / 2)
      (s₁ := 0) (s₂ := 0) zero_le_one (by norm_num) one_pos two_pos hα
      (WithLp.toLp 2 fun _ ↦ β, WithLp.toLp 2 fun _ ↦ 1) zero_lt_two
      (by norm_num) (by dsimp only; norm_num [hα_coe])
    refine h.trans (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)) <;> ext j <;>
      (dsimp only; norm_num [hα_coe])
  have hrun : ∀ k : ℕ, pgdFixedRun s6N (s6X 0) s6Z s6Y s6L R 1 2 α w₀ k =
      WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) ^ k, WithLp.toLp 2 fun _ ↦ 1) := by
    intro k; induction k with
    | zero => rw [pgdFixedRun_zero]; simp [w₀]
    | succ k ih =>
      rw [pgdFixedRun_succ, ih, hstep ((1 / 2 : ℝ) ^ k)]
      congr 2; ext j; simp [pow_succ, div_eq_mul_inv]
  have hw₀_top : tildeRL2 R w₀ ≠ ⊤ := by
    rw [tildeRL2_def, tildeR_def,
      VariationalAnalysis.charIndicator_of_mem (fun _ ↦ by norm_num [w₀]), add_zero]
    exact EReal.coe_ne_top _
  refine ⟨s6N, s6X 0, s6Z, s6Y, s6L, s6_hΛ, R, 1, 2, γmax, w₀, α, fun _ ↦ Nat.one_pos,
    s6_hη one_pos, two_pos, s6QuadR_ne_bot 1 (1 / 2) 0 0,
    s6QuadR_nonneg zero_le_one (by norm_num) 0 0,
    (s6QuadR_continuous 1 (1 / 2) 0 0).lowerSemicontinuous,
    s6QuadR_continuous 1 (1 / 2) 0 0, s6QuadR_isOneCoercive one_pos (by norm_num) 0 0,
    s6QuadR_convex_epigraph zero_le_one (by norm_num) 0 0,
    ⟨(0, 0), fun _ ↦ le_rfl, EReal.coe_ne_top _⟩, hw₀_top,
    fun _ ↦ by norm_num [w₀, γmax], hα, hαL, fun k _ ↦ by rw [hrun k]; norm_num [γmax], ?_⟩
  intro hmono
  have h01 := hmono (Nat.zero_le 1)
  dsimp only at h01
  rw [hrun 0, hrun 1, ← Phi_eq_PhiL2, ← Phi_eq_PhiL2, Phi_def, Phi_def, tildeR_def, tildeR_def,
    VariationalAnalysis.charIndicator_of_mem (by intro _; exact zero_le_one),
    VariationalAnalysis.charIndicator_of_mem (by intro _; exact zero_le_one), add_zero, add_zero]
    at h01
  change (relaxedValueFun s6N (s6X 0) s6Z s6Y s6L 1 2
      (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) ^ 0, WithLp.toLp 2 fun _ ↦ 1) : EReal) +
      R (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) ^ 0, WithLp.toLp 2 fun _ ↦ 1) ≤
    (relaxedValueFun s6N (s6X 0) s6Z s6Y s6L 1 2
      (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) ^ 1, WithLp.toLp 2 fun _ ↦ 1) : EReal) +
      R (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) ^ 1, WithLp.toLp 2 fun _ ↦ 1) at h01
  have hu0 := s6_relaxedValueFun_at_one (a := 0) one_pos ((1 / 2 : ℝ) ^ 0)
  have hu1 := s6_relaxedValueFun_at_one (a := 0) one_pos ((1 / 2 : ℝ) ^ 1)
  norm_num at hu0 hu1
  simp only [pow_zero, pow_one] at h01
  rw [hu0, hu1] at h01
  simp only [R, s6QuadR, ← EReal.coe_add, EReal.coe_le_coe_iff] at h01
  norm_num at h01

/-- Erratum 2 disproof (`FS-Theory.tex:2105, 2127–2131`): the $O(1/\sqrt{k+1})$ rate bound in
`thm:convergence` for `alg:pgd with bt` fails with the literal paper numerator $\theta^2$ in
$M_{\mathrm{paper}} = 2 t_0 \theta^2 (1 - \tau) / \max\{2\theta(1-\tau), t_0 L\}$, even when
$t_0 L \le 2$ and all iterates satisfy $\gamma^k \le \gamma_{\max}$. -/
theorem not_backtrack_rate_theta_sq :
    ∃ (n : Fin 1 → ℕ) (X Z : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ) (Y : ∀ i, Euc (n i))
      (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hΛ : ∀ i, (Λ i).PosDef)
      (R : Euc 1 × Euc 1 → EReal) (η μ τ θ : ℝ) (γmax : Euc 1) (wBar₀ : WithLp 2 (Euc 1 × Euc 1))
      (t₀ : NNReal) (k : ℕ),
      (∀ i, 0 < n i) ∧ weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η ∧ 0 < μ ∧
      (∀ w, R w ≠ ⊥) ∧ (∀ w, 0 ≤ R w) ∧ LowerSemicontinuous R ∧ Continuous R ∧ IsOneCoercive R ∧
      Convex ℝ {z : (Euc 1 × Euc 1) × ℝ | R z.1 ≤ (z.2 : EReal)} ∧
      (∃ w ∈ nonnegCone 1 1, R w ≠ ⊤) ∧ tildeRL2 R wBar₀ ≠ ⊤ ∧
      phiOpt n X Z Y Λ R η μ < PhiL2 n X Z Y Λ R η μ wBar₀ ∧
      (∀ j, wBar₀.ofLp.2 j < γmax j) ∧ τ ∈ Ioo 0 1 ∧ θ ∈ Ioo 0 1 ∧ 0 < t₀ ∧
      (t₀ : ℝ) * (η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))) ≤ 2 ∧
      (∀ m j, (pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ wBar₀ m).w.ofLp.2 j ≤ γmax j) ∧
      let L := η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))
      let M_paper := 2 * (t₀ : ℝ) * θ ^ 2 * (1 - τ) / max (2 * θ * (1 - τ)) ((t₀ : ℝ) * L)
      let w := fun m ↦ (pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ wBar₀ m).w
      Real.sqrt ((PhiL2 n X Z Y Λ R η μ (w 0)).toReal - (phiOpt n X Z Y Λ R η μ).toReal) /
          Real.sqrt (M_paper * ((k : ℝ) + 1)) <
        (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr k.succ_pos⟩
          (fun i ↦ ‖pgdGradMapping n X Z Y Λ R η μ t₀ (w i)‖) := by
  let R := s6QuadR (1 / 20) (1 / 2) 0 0
  let γmax : Euc 1 := WithLp.toLp 2 fun _ ↦ 2
  let wBar₀ : WithLp 2 (Euc 1 × Euc 1) :=
    WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ 11, WithLp.toLp 2 fun _ ↦ 1)
  let t₀ : NNReal := 1
  have ht₀ : 0 < t₀ := one_pos
  have hstep : ∀ {t : NNReal} (ht : 0 < t) (β : ℝ),
      pgdFixedStep s6N (s6X 3) s6Z s6Y s6L R 1 2 t
        (WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ β, WithLp.toLp 2 fun _ ↦ 1)) =
      WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ ((1 - 9 / 10 * (t : ℝ)) / (1 + (t : ℝ) / 10)) * β,
        WithLp.toLp 2 fun _ ↦ 1) := fun {t} ht β ↦ by
    have h := s6_pgdFixedStep_eq (a := 3) (η := 1) (μ := 2) (c₁ := 1 / 20) (c₂ := 1 / 2)
      (s₁ := 0) (s₂ := 0) (by norm_num) (by norm_num) one_pos two_pos ht
      (WithLp.toLp 2 fun _ ↦ β, WithLp.toLp 2 fun _ ↦ 1) zero_lt_two
      (by norm_num) (by
        have hd : (0 : ℝ) < 1 + 2 * (t : ℝ) * (1 / 2) := by positivity
        refine div_nonneg ?_ hd.le
        dsimp only; linarith [ht.le])
    refine h.trans (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)) <;> ext j <;> dsimp only
    · have hd : (0 : ℝ) < 1 + (t : ℝ) / 10 := by positivity
      field_simp [hd.ne']; ring
    · have hd : (0 : ℝ) < 1 + (t : ℝ) := by positivity
      field_simp [hd.ne']; ring
  have hw₀_eq : (pgdBacktrackIter s6N (s6X 3) s6Z s6Y s6L R 1 2 (1 / 100) (9 / 10) t₀ wBar₀ 0).w =
      WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ 1, WithLp.toLp 2 fun _ ↦ 1) := by
    rw [pgdBacktrackIter_zero, pgdBacktrackInit_def]
    dsimp only [wBar₀]
    rw [hstep ht₀ 11]
    congr 2; ext j; norm_num [t₀]
  have hst_snd : ∀ m : ℕ, ∃ β : ℝ,
      (pgdBacktrackIter s6N (s6X 3) s6Z s6Y s6L R 1 2 (1 / 100) (9 / 10) t₀ wBar₀ m).w =
        WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ β, WithLp.toLp 2 fun _ ↦ 1) := by
    intro m; induction m with
    | zero => exact ⟨1, hw₀_eq⟩
    | succ m ih =>
      obtain ⟨β, hβ⟩ := ih
      rw [pgdBacktrackIter_succ, pgdBacktrackNextState_def, hβ]
      have ht_pos := pgdBacktrackStepsize_pos s6N (s6X 3) s6Z s6Y s6L R 1 2 (1 / 100)
        (θ := 9 / 10) (by norm_num) ht₀
        (WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ β, WithLp.toLp 2 fun _ ↦ 1))
      exact ⟨_, hstep ht_pos β⟩
  have hwBar₀_top : tildeRL2 R wBar₀ ≠ ⊤ := by
    rw [tildeRL2_def, tildeR_def,
      VariationalAnalysis.charIndicator_of_mem (fun _ ↦ by norm_num [wBar₀]), add_zero]
    exact EReal.coe_ne_top _
  have hopt_ereal : phiOpt s6N (s6X 3) s6Z s6Y s6L R 1 2 = (1 : EReal) := by
    have h := s6_phiOpt_of_centered (a := 3) (η := 1) (c₁ := 1 / 20) (by norm_num) one_pos
    norm_num at h; exact h
  have hphi_wBar_gt : phiOpt s6N (s6X 3) s6Z s6Y s6L R 1 2 <
      PhiL2 s6N (s6X 3) s6Z s6Y s6L R 1 2 wBar₀ := by
    rw [hopt_ereal, ← Phi_eq_PhiL2, Phi_def, tildeR_def,
      VariationalAnalysis.charIndicator_of_mem (by intro _; norm_num [wBar₀]), add_zero]
    have hu := s6_relaxedValueFun_at_one (a := 3) one_pos 11
    norm_num at hu
    change (1 : EReal) < (relaxedValueFun s6N (s6X 3) s6Z s6Y s6L 1 2
        (WithLp.toLp 2 fun _ ↦ 11, WithLp.toLp 2 fun _ ↦ 1) : EReal) +
      R (WithLp.toLp 2 fun _ ↦ 11, WithLp.toLp 2 fun _ ↦ 1)
    rw [hu]; simp only [R, s6QuadR, ← EReal.coe_add, ← EReal.coe_one, EReal.coe_lt_coe_iff]
    norm_num
  refine ⟨s6N, s6X 3, s6Z, s6Y, s6L, s6_hΛ, R, 1, 2, 1 / 100, 9 / 10, γmax, wBar₀, t₀, 0,
    fun _ ↦ Nat.one_pos, s6_hη one_pos, two_pos, s6QuadR_ne_bot _ _ _ _,
    s6QuadR_nonneg (by norm_num) (by norm_num) 0 0,
    (s6QuadR_continuous _ _ _ _).lowerSemicontinuous, s6QuadR_continuous _ _ _ _,
    s6QuadR_isOneCoercive (by norm_num) (by norm_num) 0 0,
    s6QuadR_convex_epigraph (by norm_num) (by norm_num) 0 0,
    ⟨(0, 0), fun _ ↦ le_rfl, EReal.coe_ne_top _⟩, hwBar₀_top, hphi_wBar_gt,
    fun _ ↦ by norm_num [wBar₀, γmax], ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ht₀, by rw [s6_barEta]; norm_num [t₀],
    fun m j ↦ by obtain ⟨β, hβ⟩ := hst_snd m; rw [hβ]; norm_num [γmax], ?_⟩
  intro L M_paper w
  have hL_eq : L = 2 := by dsimp [L]; rw [s6_barEta]; norm_num
  have hM_eq : M_paper = 8019 / 10000 := by
    dsimp [M_paper]; rw [hL_eq]; norm_num [t₀]
  have hopt_eq : (phiOpt s6N (s6X 3) s6Z s6Y s6L R 1 2).toReal = 1 := by
    rw [hopt_ereal, EReal.toReal_one]
  have hw0_val : (PhiL2 s6N (s6X 3) s6Z s6Y s6L R 1 2 (w 0)).toReal = 3 / 2 := by
    dsimp [w]; rw [hw₀_eq, ← Phi_eq_PhiL2, Phi_def, tildeR_def,
      VariationalAnalysis.charIndicator_of_mem (by intro _; exact zero_le_one), add_zero]
    change ((relaxedValueFun s6N (s6X 3) s6Z s6Y s6L 1 2
        (WithLp.toLp 2 fun _ ↦ 1, WithLp.toLp 2 fun _ ↦ 1) : EReal) +
      R (WithLp.toLp 2 fun _ ↦ 1, WithLp.toLp 2 fun _ ↦ 1)).toReal = 3 / 2
    have hu := s6_relaxedValueFun_at_one (a := 3) one_pos 1
    norm_num at hu; rw [hu]; simp only [R, s6QuadR, ← EReal.coe_add, EReal.toReal_coe]; norm_num
  have hG0 : ‖pgdGradMapping s6N (s6X 3) s6Z s6Y s6L R 1 2 t₀ (w 0)‖ = 10 / 11 := by
    rw [pgdGradMapping_def, TauCeti.gradMapping_of_pos _ _ ht₀, ← pgdFixedStep_def]
    dsimp [w]; rw [hw₀_eq, hstep ht₀ 1, NNReal.coe_one, inv_one, one_smul]
    have hsq : ‖WithLp.toLp 2 (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ),
          WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) -
        WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ ((1 - 9 / 10 * (1 : ℝ)) / (1 + (1 : ℝ) / 10)) * 1,
          WithLp.toLp 2 fun _ ↦ (1 : ℝ))‖ ^ 2 = (10 / 11 : ℝ) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      norm_num
    simpa [t₀] using (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  simp only [zero_add, Finset.range_one, Finset.inf'_singleton, hG0, hw0_val, hopt_eq, hM_eq]
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num)), Real.sqrt_lt' (by positivity), mul_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Erratum 3 disproof (`FS-Theory.tex:2127–2131`): the unscaled proximal difference
$\|\tilde w^i - \mathrm{prox}_{r\widetilde R}(\tilde w^i - r\nabla u_{\eta,\mu}(\tilde w^i))\|$
violates the $O(1/\sqrt{k+1})$ rate bound of `thm:convergence` item (2) because the factor
$r^{-1}$ defining the gradient mapping is omitted. -/
theorem not_unscaled_prox_diff_le_gradMapping_rate :
    ∃ (n : Fin 1 → ℕ) (X Z : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ) (Y : ∀ i, Euc (n i))
      (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hΛ : ∀ i, (Λ i).PosDef)
      (R : Euc 1 × Euc 1 → EReal) (η μ : ℝ) (γmax : Euc 1) (w₀ : WithLp 2 (Euc 1 × Euc 1))
      (α : NNReal) (k : ℕ),
      (∀ i, 0 < n i) ∧ weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η ∧ 0 < μ ∧
      (∀ w, R w ≠ ⊥) ∧ (∀ w, 0 ≤ R w) ∧ LowerSemicontinuous R ∧ Continuous R ∧ IsOneCoercive R ∧
      Convex ℝ {z : (Euc 1 × Euc 1) × ℝ | R z.1 ≤ (z.2 : EReal)} ∧
      (∃ w ∈ nonnegCone 1 1, R w ≠ ⊤) ∧ tildeRL2 R w₀ ≠ ⊤ ∧
      (∀ j, w₀.ofLp.2 j < γmax j) ∧ 0 < α ∧
      (α : ℝ) * (η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))) < 2 ∧
      (∀ m j, (pgdFixedRun n X Z Y Λ R η μ α w₀ m).ofLp.2 j ≤ γmax j) ∧
      let L := η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))
      let M := (α : ℝ) * (1 - (α : ℝ) * L / 2)
      let w := pgdFixedRun n X Z Y Λ R η μ α w₀
      Real.sqrt ((PhiL2 n X Z Y Λ R η μ w₀).toReal - (phiOpt n X Z Y Λ R η μ).toReal) /
          Real.sqrt (M * ((k : ℝ) + 1)) <
        (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr k.succ_pos⟩
          (fun i ↦ ‖w i - pgdFixedStep n X Z Y Λ R η μ α (w i)‖) := by
  let R := s6QuadR (1 / 8) (1 / 16) 0 0
  let γmax : Euc 1 := WithLp.toLp 2 fun _ ↦ 2
  let w₀ : WithLp 2 (Euc 1 × Euc 1) :=
    WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ 1, WithLp.toLp 2 fun _ ↦ 1)
  let α : NNReal := 4
  have hα : 0 < α := by norm_num [α]
  have hαL : (α : ℝ) * ((1 / 8 : ℝ) * (1 + (1 / 8) / ((1 / 8) -
      weakConvexityBarEta s6N s6Z s6L (fun i ↦ (s6_hΛ i).isHermitian)))) < 2 := by
    rw [s6_barEta]; norm_num [α]
  have hstep : ∀ β : ℝ,
      pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R (1 / 8) (1 / 4) α
        (WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ β, WithLp.toLp 2 fun _ ↦ 1)) =
      WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ β / 2, WithLp.toLp 2 fun _ ↦ 1) := fun β ↦ by
    have h := s6_pgdFixedStep_eq (a := 0) (η := 1 / 8) (μ := 1 / 4) (c₁ := 1 / 8) (c₂ := 1 / 16)
      (s₁ := 0) (s₂ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα
      (WithLp.toLp 2 fun _ ↦ β, WithLp.toLp 2 fun _ ↦ 1) zero_lt_two
      (by norm_num) (by norm_num [α])
    refine h.trans (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)) <;> ext j <;>
      (dsimp only; norm_num [α])
  have hrun : ∀ m : ℕ, pgdFixedRun s6N (s6X 0) s6Z s6Y s6L R (1 / 8) (1 / 4) α w₀ m =
      WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) ^ m, WithLp.toLp 2 fun _ ↦ 1) := by
    intro m; induction m with
    | zero => rw [pgdFixedRun_zero]; simp [w₀]
    | succ m ih =>
      rw [pgdFixedRun_succ, ih, hstep ((1 / 2 : ℝ) ^ m)]
      congr 2; ext j; simp [pow_succ, div_eq_mul_inv]
  have hw₀_top : tildeRL2 R w₀ ≠ ⊤ := by
    rw [tildeRL2_def, tildeR_def,
      VariationalAnalysis.charIndicator_of_mem (fun _ ↦ by norm_num [w₀]), add_zero]
    exact EReal.coe_ne_top _
  refine ⟨s6N, s6X 0, s6Z, s6Y, s6L, s6_hΛ, R, 1 / 8, 1 / 4, γmax, w₀, α, 0,
    fun _ ↦ Nat.one_pos, s6_hη (by norm_num), by norm_num, s6QuadR_ne_bot _ _ _ _,
    s6QuadR_nonneg (by norm_num) (by norm_num) 0 0,
    (s6QuadR_continuous _ _ _ _).lowerSemicontinuous, s6QuadR_continuous _ _ _ _,
    s6QuadR_isOneCoercive (by norm_num) (by norm_num) 0 0,
    s6QuadR_convex_epigraph (by norm_num) (by norm_num) 0 0,
    ⟨(0, 0), fun _ ↦ le_rfl, EReal.coe_ne_top _⟩, hw₀_top,
    fun _ ↦ by norm_num [w₀, γmax], hα, hαL, fun m _ ↦ by rw [hrun m]; norm_num [γmax], ?_⟩
  intro L M w
  have hL_eq : L = 1 / 4 := by dsimp [L]; rw [s6_barEta]; norm_num
  have hM_eq : M = 2 := by dsimp [M]; rw [hL_eq]; norm_num [α]
  have hopt_eq : (phiOpt s6N (s6X 0) s6Z s6Y s6L R (1 / 8) (1 / 4)).toReal =
      (1 / 4 : ℝ) * Real.log (1 / 8) + 1 / 8 := by
    have h := s6_phiOpt_of_centered (a := 0) (η := 1 / 8) (c₁ := 1 / 8)
      (by norm_num) (by norm_num)
    rw [show ((1 / 8 : ℝ) / 2) = 1 / 16 by norm_num,
      show (2 * (1 / 8 : ℝ)) = 1 / 4 by norm_num] at h
    rw [h, EReal.toReal_coe]
  have hw0_val : (PhiL2 s6N (s6X 0) s6Z s6Y s6L R (1 / 8) (1 / 4) w₀).toReal =
      (1 / 4 : ℝ) * Real.log (1 / 8) + 1 / 4 := by
    rw [← Phi_eq_PhiL2, Phi_def, tildeR_def,
      VariationalAnalysis.charIndicator_of_mem (by intro _; norm_num [w₀]), add_zero]
    have hu := s6_relaxedValueFun_at_one (a := 0) (η := 1 / 8) (by norm_num) 1
    rw [show (2 * (1 / 8 : ℝ)) = 1 / 4 by norm_num] at hu
    change (relaxedValueFun s6N (s6X 0) s6Z s6Y s6L (1 / 8) (1 / 4) w₀.ofLp) = _ at hu
    rw [hu]; simp only [R, s6QuadR, ← EReal.coe_add, EReal.toReal_coe]; dsimp [w₀]; norm_num; ring
  have hdiff0 : ‖w 0 - pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R (1 / 8) (1 / 4) α (w 0)‖ =
      1 / 2 := by
    dsimp [w]
    rw [pgdFixedRun_zero]
    rw [show w₀ = WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ 1, WithLp.toLp 2 fun _ ↦ 1) from rfl,
      hstep 1]
    have hsq : ‖WithLp.toLp 2 (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ),
          WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) -
        WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ (1 : ℝ) / 2,
          WithLp.toLp 2 fun _ ↦ (1 : ℝ))‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  simp only [zero_add, Finset.range_one, Finset.inf'_singleton, hdiff0, hw0_val, hopt_eq, hM_eq]
  rw [show (1 / 4 * Real.log (1 / 8) + 1 / 4 - (1 / 4 * Real.log (1 / 8) + 1 / 8)) = 1 / 8 by
      ring,
    div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num)), Real.sqrt_lt' (by positivity), mul_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- Erratum 4 disproof (`FS-Theory.tex:510, 2050–2052`): without the initial stepsize bound
$t_0 L \le 2$, the unbacktracked initialization $w^0 = \mathrm{prox}_{t_0\widetilde R}(\bar w^0 -
t_0\nabla u_{\eta,\mu}(\bar w^0))$ of `alg:pgd with bt` can strictly increase $\Phi_{\eta,\mu}$
and escape $\mathcal{V}(\eta,\mu,\gamma_{\max},\zeta)$ for $\zeta > \Phi_{\eta,\mu}(\bar w^0)$,
even when all iterates satisfy $\gamma^k \le \gamma_{\max}$. -/
theorem not_backtrack_w0_le_wBar0_of_t0L_gt_two :
    ∃ (n : Fin 1 → ℕ) (X Z : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ) (Y : ∀ i, Euc (n i))
      (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hΛ : ∀ i, (Λ i).PosDef)
      (R : Euc 1 × Euc 1 → EReal) (η μ τ θ : ℝ) (γmax : Euc 1) (wBar₀ : WithLp 2 (Euc 1 × Euc 1))
      (t₀ : NNReal) (ζ : ℝ),
      (∀ i, 0 < n i) ∧ weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η ∧ 0 < μ ∧
      (∀ w, R w ≠ ⊥) ∧ (∀ w, 0 ≤ R w) ∧ LowerSemicontinuous R ∧ Continuous R ∧ IsOneCoercive R ∧
      Convex ℝ {z : (Euc 1 × Euc 1) × ℝ | R z.1 ≤ (z.2 : EReal)} ∧
      (∃ w ∈ nonnegCone 1 1, R w ≠ ⊤) ∧ tildeRL2 R wBar₀ ≠ ⊤ ∧
      phiOpt n X Z Y Λ R η μ < PhiL2 n X Z Y Λ R η μ wBar₀ ∧
      (∀ j, wBar₀.ofLp.2 j < γmax j) ∧ τ ∈ Ioo 0 1 ∧ θ ∈ Ioo 0 1 ∧ 0 < t₀ ∧
      (∀ k j, (pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ wBar₀ k).w.ofLp.2 j ≤ γmax j) ∧
      PhiL2 n X Z Y Λ R η μ wBar₀ <
        PhiL2 n X Z Y Λ R η μ (pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ wBar₀ 0).w ∧
      (PhiL2 n X Z Y Λ R η μ wBar₀).toReal < ζ ∧
      wBar₀.ofLp ∈ valueBoundSublevel n X Z Y Λ R η μ γmax ζ ∧
      (pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ wBar₀ 0).w.ofLp ∉
        valueBoundSublevel n X Z Y Λ R η μ γmax ζ := by
  let R := s6QuadR (1 / 16) (1 / 2) 0 0
  let γmax : Euc 1 := WithLp.toLp 2 fun _ ↦ 2
  let wBar₀ : WithLp 2 (Euc 1 × Euc 1) :=
    WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ 1, WithLp.toLp 2 fun _ ↦ 1)
  let t₀ : NNReal := 8
  have ht₀ : 0 < t₀ := by norm_num [t₀]
  have hstep : ∀ {t : NNReal} (ht : 0 < t) (β : ℝ),
      pgdFixedStep s6N (s6X 1) s6Z s6Y s6L R 1 2 t
        (WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ β, WithLp.toLp 2 fun _ ↦ 1)) =
      WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ ((1 - (t : ℝ) / 2) / (1 + (t : ℝ) / 8)) * β,
        WithLp.toLp 2 fun _ ↦ 1) := fun {t} ht β ↦ by
    have h := s6_pgdFixedStep_eq (a := 1) (η := 1) (μ := 2) (c₁ := 1 / 16) (c₂ := 1 / 2)
      (s₁ := 0) (s₂ := 0) (by norm_num) (by norm_num) one_pos two_pos ht
      (WithLp.toLp 2 fun _ ↦ β, WithLp.toLp 2 fun _ ↦ 1) zero_lt_two
      (by norm_num) (by
        have hd : (0 : ℝ) < 1 + 2 * (t : ℝ) * (1 / 2) := by positivity
        refine div_nonneg ?_ hd.le
        dsimp only; linarith [ht.le])
    refine h.trans (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)) <;> ext j <;> dsimp only
    · have hd : (0 : ℝ) < 1 + (t : ℝ) / 8 := by positivity
      field_simp [hd.ne']; ring
    · have hd : (0 : ℝ) < 1 + (t : ℝ) := by positivity
      field_simp [hd.ne']; ring
  have hw0_eq : (pgdBacktrackIter s6N (s6X 1) s6Z s6Y s6L R 1 2 (1 / 2) (1 / 2) t₀ wBar₀ 0).w =
      WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ -(3 / 2 : ℝ), WithLp.toLp 2 fun _ ↦ 1) := by
    rw [pgdBacktrackIter_zero, pgdBacktrackInit_def]
    dsimp only [wBar₀]
    rw [hstep ht₀ 1]
    congr 2; ext j; norm_num [t₀]
  have hst_snd : ∀ m : ℕ, ∃ β : ℝ,
      (pgdBacktrackIter s6N (s6X 1) s6Z s6Y s6L R 1 2 (1 / 2) (1 / 2) t₀ wBar₀ m).w =
        WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ β, WithLp.toLp 2 fun _ ↦ 1) := by
    intro m; induction m with
    | zero => exact ⟨-(3 / 2 : ℝ), hw0_eq⟩
    | succ m ih =>
      obtain ⟨β, hβ⟩ := ih
      rw [pgdBacktrackIter_succ, pgdBacktrackNextState_def, hβ]
      have ht_pos := pgdBacktrackStepsize_pos s6N (s6X 1) s6Z s6Y s6L R 1 2 (1 / 2)
        (θ := 1 / 2) (by norm_num) ht₀
        (WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ β, WithLp.toLp 2 fun _ ↦ 1))
      exact ⟨_, hstep ht_pos β⟩
  have hphi_wBar : PhiL2 s6N (s6X 1) s6Z s6Y s6L R 1 2 wBar₀ = ((21 / 16 : ℝ) : EReal) := by
    rw [← Phi_eq_PhiL2, Phi_def, tildeR_def,
      VariationalAnalysis.charIndicator_of_mem (by intro _; norm_num [wBar₀]), add_zero]
    have hu := s6_relaxedValueFun_at_one (a := 1) one_pos 1
    norm_num at hu
    rw [show wBar₀.ofLp = (WithLp.toLp 2 fun _ ↦ 1, WithLp.toLp 2 fun _ ↦ 1) from rfl, hu]
    simp only [R, s6QuadR, ← EReal.coe_add, EReal.coe_eq_coe_iff]; norm_num
  have hphi_wBar_gt : phiOpt s6N (s6X 1) s6Z s6Y s6L R 1 2 <
      PhiL2 s6N (s6X 1) s6Z s6Y s6L R 1 2 wBar₀ := by
    have hopt := s6_phiOpt_of_centered (a := 1) (η := 1) (c₁ := 1 / 16) (by norm_num) one_pos
    norm_num at hopt
    rw [hopt, hphi_wBar, ← EReal.coe_one, EReal.coe_lt_coe_iff]; norm_num
  have hphi_w0 : PhiL2 s6N (s6X 1) s6Z s6Y s6L R 1 2
      (pgdBacktrackIter s6N (s6X 1) s6Z s6Y s6L R 1 2 (1 / 2) (1 / 2) t₀ wBar₀ 0).w =
      ((109 / 64 : ℝ) : EReal) := by
    rw [hw0_eq, ← Phi_eq_PhiL2, Phi_def, tildeR_def,
      VariationalAnalysis.charIndicator_of_mem (by intro _; exact zero_le_one), add_zero]
    change (relaxedValueFun s6N (s6X 1) s6Z s6Y s6L 1 2
        (WithLp.toLp 2 fun _ ↦ -(3 / 2 : ℝ), WithLp.toLp 2 fun _ ↦ 1) : EReal) +
      R (WithLp.toLp 2 fun _ ↦ -(3 / 2 : ℝ), WithLp.toLp 2 fun _ ↦ 1) = _
    have hu := s6_relaxedValueFun_at_one (a := 1) one_pos (-(3 / 2 : ℝ))
    norm_num at hu; rw [hu]; simp only [R, s6QuadR, ← EReal.coe_add, EReal.coe_eq_coe_iff]; norm_num
  have hwBar₀_top : tildeRL2 R wBar₀ ≠ ⊤ := by
    rw [tildeRL2_def, tildeR_def,
      VariationalAnalysis.charIndicator_of_mem (fun _ ↦ by norm_num [wBar₀]), add_zero]
    exact EReal.coe_ne_top _
  let ζ : ℝ := 3 / 2
  refine ⟨s6N, s6X 1, s6Z, s6Y, s6L, s6_hΛ, R, 1, 2, 1 / 2, 1 / 2, γmax, wBar₀, t₀, ζ,
    fun _ ↦ Nat.one_pos, s6_hη one_pos, two_pos, s6QuadR_ne_bot _ _ _ _,
    s6QuadR_nonneg (by norm_num) (by norm_num) 0 0,
    (s6QuadR_continuous _ _ _ _).lowerSemicontinuous, s6QuadR_continuous _ _ _ _,
    s6QuadR_isOneCoercive (by norm_num) (by norm_num) 0 0,
    s6QuadR_convex_epigraph (by norm_num) (by norm_num) 0 0,
    ⟨(0, 0), fun _ ↦ le_rfl, EReal.coe_ne_top _⟩, hwBar₀_top, hphi_wBar_gt,
    fun _ ↦ by norm_num [wBar₀, γmax], ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ht₀,
    fun k j ↦ by obtain ⟨β, hβ⟩ := hst_snd k; rw [hβ]; norm_num [γmax],
    by rw [hphi_wBar, hphi_w0, EReal.coe_lt_coe_iff]; norm_num,
    by rw [hphi_wBar, EReal.toReal_coe]; norm_num [ζ], ?_, ?_⟩
  · rw [mem_valueBoundSublevel_iff]
    refine ⟨?_, fun _ ↦ by norm_num [wBar₀, γmax]⟩
    rw [add_assoc, ← tildeR_def, ← Phi_def, Phi_eq_PhiL2, hphi_wBar, EReal.coe_le_coe_iff]
    norm_num [ζ]
  · rw [mem_valueBoundSublevel_iff]
    intro ⟨hle, _⟩
    rw [add_assoc, ← tildeR_def, ← Phi_def, Phi_eq_PhiL2, hphi_w0, EReal.coe_le_coe_iff] at hle
    norm_num [ζ] at hle

/-- Erratum 5 disproof (`FS-Theory.tex:2048, 2053–2060`): even with $t_0 L \le 2$, non-terminating
$w^0 \in \mathcal{V}(\eta,\mu,\gamma_{\max},\zeta)$ with $\gamma^0 < \gamma_{\max}$, and
$\bar\omega = 1 + t_0 \sup_{w \in \mathcal{V}} \|\nabla u_{\eta,\mu}(w)\| \le 1 + \sqrt{2} < 3$,
the backtracking trial point $\mathrm{prox}_{t_0 \widetilde R}(w^0 - t_0 \nabla u_{\eta,\mu}(w^0))$
can lie outside $\mathfrak{D}(\bar\omega, 0) = \widetilde{\mathcal{V}}(\eta,\mu,\gamma_{\max},
\zeta,\bar\omega)$. -/
theorem not_backtrack_trial_mem_Dfr :
    ∃ (n : Fin 1 → ℕ) (X Z : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ) (Y : ∀ i, Euc (n i))
      (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hΛ : ∀ i, (Λ i).PosDef)
      (R : Euc 1 × Euc 1 → EReal) (η μ : ℝ) (γmax : Euc 1) (wBar₀ : WithLp 2 (Euc 1 × Euc 1))
      (t₀ : NNReal) (ζ : ℝ),
      (∀ i, 0 < n i) ∧ weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η ∧ 0 < μ ∧
      (∀ w, R w ≠ ⊥) ∧ (∀ w, 0 ≤ R w) ∧ LowerSemicontinuous R ∧ Continuous R ∧ IsOneCoercive R ∧
      Convex ℝ {z : (Euc 1 × Euc 1) × ℝ | R z.1 ≤ (z.2 : EReal)} ∧
      (∃ w ∈ nonnegCone 1 1, R w ≠ ⊤) ∧ tildeRL2 R wBar₀ ≠ ⊤ ∧
      phiOpt n X Z Y Λ R η μ < PhiL2 n X Z Y Λ R η μ wBar₀ ∧
      (∀ j, wBar₀.ofLp.2 j < γmax j) ∧ 0 < t₀ ∧
      (t₀ : ℝ) * (η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))) ≤ 2 ∧
      (PhiL2 n X Z Y Λ R η μ wBar₀).toReal < ζ ∧
      let w₀ := pgdFixedStep n X Z Y Λ R η μ t₀ wBar₀
      let ωBar := 1 + (t₀ : ℝ) * sSup
        {‖relaxedGradL2 n X Z Y Λ η μ (WithLp.toLp 2 w)‖ |
          w ∈ valueBoundSublevel n X Z Y Λ R η μ γmax ζ}
      w₀.ofLp ∈ valueBoundSublevel n X Z Y Λ R η μ γmax ζ ∧
      (∀ j, w₀.ofLp.2 j < γmax j) ∧
      (pgdFixedStep n X Z Y Λ R η μ t₀ w₀).ofLp ∉
        localizedDomainDfr n X Z Y Λ R η μ γmax ζ ωBar 0 := by
  let R := s6QuadR 1 (1 / 20) 0 100
  let γmax : Euc 1 := WithLp.toLp 2 fun _ ↦ 11
  let wBar₀ : WithLp 2 (Euc 1 × Euc 1) :=
    WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ 0, WithLp.toLp 2 fun _ ↦ 0)
  let t₀ : NNReal := 1
  have ht₀ : 0 < t₀ := one_pos
  let ζ : ℝ := (PhiL2 s6N (s6X 0) s6Z s6Y s6L R 1 2 wBar₀).toReal + 1
  have hgrad_bd : ∀ w ∈ nonnegCone 1 1,
      ‖relaxedGradL2 s6N (s6X 0) s6Z s6Y s6L 1 2 (WithLp.toLp 2 w)‖ ≤ Real.sqrt 2 := by
    intro w hw
    let d : ℝ := Real.sqrt ((w.2 0) ^ 2 + 8)
    let x₂ : ℝ := (w.2 0 + d) / 2
    have hw₂ : 0 ≤ w.2 0 := hw 0
    have hd_ge : Real.sqrt 8 ≤ d := Real.sqrt_le_sqrt (by linarith [sq_nonneg (w.2 0)])
    have hx₂_ge : Real.sqrt 2 ≤ x₂ := by
      have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      dsimp [x₂]; linarith
    have hx₂_pos : 0 < x₂ := lt_of_lt_of_le (Real.sqrt_pos.mpr two_pos) hx₂_ge
    have hx₂_eq : (1 : ℝ) * (x₂ - w.2 0) = 2 / x₂ := by
      have hsq : d ^ 2 = (w.2 0) ^ 2 + 8 := Real.sq_sqrt (by positivity)
      rw [eq_div_iff hx₂_pos.ne']; dsimp [x₂]
      linarith [show (1 : ℝ) * ((w.2 0 + d) / 2 - w.2 0) * ((w.2 0 + d) / 2) =
        (d ^ 2 - (w.2 0) ^ 2) / 4 by ring]
    rw [s6_relaxedGradL2_eq (a := 0) one_pos two_pos w hx₂_pos hx₂_eq]
    have hnorm : ‖WithLp.toLp 2 (WithLp.toLp 2 fun _ : Fin 1 ↦ (0 ^ 2 * 1 / (0 ^ 2 + 1)) * w.1 0,
        WithLp.toLp 2 fun _ : Fin 1 ↦ 1 * (w.2 0 - x₂))‖ = 2 / x₂ := by
      have h2 : 1 * (w.2 0 - x₂) = -(2 / x₂) := by linarith
      have hsq : ‖WithLp.toLp 2 (WithLp.toLp 2 fun _ : Fin 1 ↦ (0 ^ 2 * 1 / (0 ^ 2 + 1)) * w.1 0,
            WithLp.toLp 2 fun _ : Fin 1 ↦ 1 * (w.2 0 - x₂))‖ ^ 2 = (2 / x₂) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [h2, abs_of_pos hx₂_pos]
      exact (sq_eq_sq₀ (norm_nonneg _) (div_nonneg zero_le_two hx₂_pos.le)).mp hsq
    rw [hnorm, div_le_iff₀ hx₂_pos]
    calc (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
      _ ≤ Real.sqrt 2 * x₂ := mul_le_mul_of_nonneg_left hx₂_ge (Real.sqrt_nonneg 2)
  have hstep_0 : pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R 1 2 t₀ wBar₀ =
      WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ 0,
        WithLp.toLp 2 fun _ ↦ (10 + Real.sqrt 2) * 10 / 11) := by
    have hx₂_eq : (1 : ℝ) * (Real.sqrt 2 - (0 : ℝ)) = 2 / Real.sqrt 2 := by
      rw [sub_zero, one_mul, eq_div_iff (Real.sqrt_pos.mpr two_pos).ne',
        Real.mul_self_sqrt zero_le_two]
    have h := s6_pgdFixedStep_eq (a := 0) (η := 1) (μ := 2) (c₁ := 1) (c₂ := 1 / 20)
      (s₁ := 0) (s₂ := 100) zero_le_one (by norm_num) one_pos two_pos ht₀ wBar₀.ofLp
      (Real.sqrt_pos.mpr two_pos) hx₂_eq (by
        have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
        dsimp only [wBar₀, t₀]; rw [show (1 : NNReal).toReal = 1 from rfl]
        have hd : (0 : ℝ) < 1 + 2 * 1 * (1 / 20) := by positivity
        refine div_nonneg ?_ hd.le
        change (0 - 1 * (1 * (0 - Real.sqrt 2))) + 2 * 1 * (1 / 20) * 100 ≥ 0; linarith)
    refine h.trans (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)) <;> ext j <;>
      (dsimp only [wBar₀, t₀]; simp only [NNReal.coe_one])
    · norm_num
    · ring
  have hr : TauCeti.InGamma0 (tildeRL2 R) := inGamma0_tildeRL2 (s6QuadR_ne_bot _ _ _ _)
    (s6QuadR_continuous _ _ _ _).lowerSemicontinuous
    (s6QuadR_convex_epigraph zero_le_one (by norm_num) 0 100)
    ⟨(0, 0), fun _ ↦ le_rfl, EReal.coe_ne_top _⟩
  have hwBar₀_top : tildeRL2 R wBar₀ ≠ ⊤ := by
    rw [tildeRL2_def, tildeR_def,
      VariationalAnalysis.charIndicator_of_mem (fun _ ↦ by norm_num [wBar₀]), add_zero]
    exact EReal.coe_ne_top _
  have hphi_wBar_gt : phiOpt s6N (s6X 0) s6Z s6Y s6L R 1 2 <
      PhiL2 s6N (s6X 0) s6Z s6Y s6L R 1 2 wBar₀ := by
    let wStar : WithLp 2 (Euc 1 × Euc 1) :=
      WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ 0, WithLp.toLp 2 fun _ ↦ 100)
    have hopt_lt0 : phiOpt s6N (s6X 0) s6Z s6Y s6L R 1 2 < (0 : EReal) := by
      have hu_le := relaxedValueFun_le_of_pos s6N (s6X 0) s6Z s6Y s6L s6_hΛ (s6_hη one_pos)
        two_pos wStar.ofLp (u := wStar.ofLp) fun _ ↦ by norm_num [wStar]
      rw [lmeDiagNegLogLik_s6, couplingQuad_def, sub_self, sub_self, norm_zero, sq, mul_zero,
        add_zero, mul_zero, mul_zero, add_zero, zero_add] at hu_le
      have hlog50 : 0 < Real.log 50 := Real.log_pos (by norm_num)
      have hphi_wStar : PhiL2 s6N (s6X 0) s6Z s6Y s6L R 1 2 wStar < (0 : EReal) := by
        rw [← Phi_eq_PhiL2, Phi_def, tildeR_def,
          VariationalAnalysis.charIndicator_of_mem (fun _ ↦ by norm_num [wStar]), add_zero]
        have hR0 : R wStar.ofLp = 0 := by simp [R, s6QuadR, wStar]
        change (relaxedValueFun s6N (s6X 0) s6Z s6Y s6L 1 2 wStar.ofLp : EReal) + R wStar.ofLp < 0
        rw [hR0, add_zero, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
        linarith [show relaxedValueFun s6N (s6X 0) s6Z s6Y s6L 1 2 wStar.ofLp ≤
          -2 * Real.log 50 by simpa [wStar, show (100 : ℝ) / 2 = 50 by norm_num] using hu_le]
      exact (phiOpt_le s6N (s6X 0) s6Z s6Y s6L R 1 2 wStar).trans_lt hphi_wStar
    have hphi_wBar_pos : (0 : EReal) < PhiL2 s6N (s6X 0) s6Z s6Y s6L R 1 2 wBar₀ := by
      let x := relaxedSolMap s6N (s6X 0) s6Z s6Y s6L 1 2 wBar₀.ofLp
      have hx_pos := relaxedSolMap_pos_of_pos s6N (s6X 0) s6Z s6Y s6L s6_hΛ (s6_hη one_pos)
        two_pos wBar₀.ofLp
      have hu_eq := coe_relaxedValueFun_eq s6N (s6X 0) s6Z s6Y s6L s6_hΛ (s6_hη one_pos)
        zero_le_two wBar₀.ofLp
      rw [relaxedInnerObj_eq_coe_of_pos s6N (s6X 0) s6Z s6Y s6L 1 two_pos wBar₀.ofLp hx_pos,
        EReal.coe_eq_coe_iff] at hu_eq
      have hu_nn : 0 ≤ relaxedValueFun s6N (s6X 0) s6Z s6Y s6L 1 2 wBar₀.ofLp := by
        rw [hu_eq, lmeDiagNegLogLik_s6, couplingQuad_def, EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
          Real.norm_eq_abs, sq_abs, wBar₀, sub_zero]
        nlinarith [Real.log_le_sub_one_of_pos (div_pos (hx_pos 0) two_pos),
          sq_nonneg (x.1 0), sq_nonneg (x.2 0 - 1)]
      rw [← Phi_eq_PhiL2, Phi_def, tildeR_def,
        VariationalAnalysis.charIndicator_of_mem (fun _ ↦ by norm_num [wBar₀]), add_zero]
      have hR0 : R wBar₀.ofLp = ((500 : ℝ) : EReal) := by
        rw [show R wBar₀.ofLp = ((1 * (0 - 0) ^ 2 + 1 / 20 * (0 - 100) ^ 2 : ℝ) : EReal) from rfl,
          EReal.coe_eq_coe_iff]
        norm_num
      change (0 : EReal) < (relaxedValueFun s6N (s6X 0) s6Z s6Y s6L 1 2 wBar₀.ofLp : EReal) +
        R wBar₀.ofLp
      rw [hR0, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith
    exact hopt_lt0.trans hphi_wBar_pos
  have hw₀_top : tildeRL2 R (pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R 1 2 t₀ wBar₀) ≠ ⊤ := by
    rw [pgdFixedStep_def]
    exact TauCeti.apply_proxGradStep_ne_top _ hr.isProper hr.lowerSemicontinuous
      hr.convex_epigraph ht₀ _
  have hdesc := pgdFixedStep_sufficient_descent s6N (s6X 0) s6Z s6Y s6L hr ht₀
    (relaxedValueFun_quadratic_descent s6N (s6X 0) s6Z s6Y s6L s6_hΛ (s6_hη one_pos) zero_le_two)
    hwBar₀_top
  have hL_eq : (1 : ℝ) * (1 + 1 / (1 -
      weakConvexityBarEta s6N s6Z s6L (fun i ↦ (s6_hΛ i).isHermitian))) = 2 := by
    rw [s6_barEta]; norm_num
  have hphi_le : (PhiL2 s6N (s6X 0) s6Z s6Y s6L R 1 2
      (pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R 1 2 t₀ wBar₀)).toReal ≤ ζ := by
    have hnn : 0 ≤ (t₀ : ℝ) * (1 - (t₀ : ℝ) * 2 / 2) *
        ‖pgdGradMapping s6N (s6X 0) s6Z s6Y s6L R 1 2 t₀ wBar₀‖ ^ 2 := by norm_num [t₀]
    rw [hL_eq] at hdesc; dsimp [ζ]; linarith [hdesc, hnn]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  have hw₀_mem : (pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R 1 2 t₀ wBar₀).ofLp ∈
      valueBoundSublevel s6N (s6X 0) s6Z s6Y s6L R 1 2 γmax ζ := by
    rw [mem_valueBoundSublevel_iff]; refine ⟨?_, fun _ ↦ by rw [hstep_0]; dsimp [γmax]; linarith⟩
    rw [add_assoc, ← tildeR_def, ← Phi_def, Phi_eq_PhiL2]
    have hphi_bot : PhiL2 s6N (s6X 0) s6Z s6Y s6L R 1 2
        (pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R 1 2 t₀ wBar₀) ≠ ⊥ := by
      rw [PhiL2_def]
      exact TauCeti.erealCompositeObj_ne_bot
        (tildeRL2_ne_bot (s6QuadR_ne_bot 1 (1 / 20) 0 100)) _
    have hphi_top : PhiL2 s6N (s6X 0) s6Z s6Y s6L R 1 2
        (pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R 1 2 t₀ wBar₀) ≠ ⊤ := by
      rw [PhiL2_def, TauCeti.erealCompositeObj_def]
      exact EReal.add_ne_top (EReal.coe_ne_top _) hw₀_top
    rw [← EReal.coe_toReal hphi_top hphi_bot, EReal.coe_le_coe_iff]; exact hphi_le
  refine ⟨s6N, s6X 0, s6Z, s6Y, s6L, s6_hΛ, R, 1, 2, γmax, wBar₀, t₀, ζ,
    fun _ ↦ Nat.one_pos, s6_hη one_pos, two_pos, s6QuadR_ne_bot _ _ _ _,
    s6QuadR_nonneg zero_le_one (by norm_num) 0 100,
    (s6QuadR_continuous _ _ _ _).lowerSemicontinuous, s6QuadR_continuous _ _ _ _,
    s6QuadR_isOneCoercive one_pos (by norm_num) 0 100,
    s6QuadR_convex_epigraph zero_le_one (by norm_num) 0 100,
    ⟨(0, 0), fun _ ↦ le_rfl, EReal.coe_ne_top _⟩, hwBar₀_top, hphi_wBar_gt,
    fun _ ↦ by norm_num [wBar₀, γmax], ht₀, by rw [hL_eq]; norm_num [t₀], by dsimp [ζ]; linarith,
    hw₀_mem, fun _ ↦ by rw [hstep_0]; dsimp [γmax]; linarith, ?_⟩
  let w₀ := pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R 1 2 t₀ wBar₀
  let ωBar := 1 + (t₀ : ℝ) * sSup
    {‖relaxedGradL2 s6N (s6X 0) s6Z s6Y s6L 1 2 (WithLp.toLp 2 w)‖ |
      w ∈ valueBoundSublevel s6N (s6X 0) s6Z s6Y s6L R 1 2 γmax ζ}
  intro hmem_Dfr
  have hV_ne : {‖relaxedGradL2 s6N (s6X 0) s6Z s6Y s6L 1 2 (WithLp.toLp 2 w)‖ |
      w ∈ valueBoundSublevel s6N (s6X 0) s6Z s6Y s6L R 1 2 γmax ζ}.Nonempty :=
    ⟨_, w₀.ofLp, hw₀_mem, rfl⟩
  have hV_cone : ∀ w ∈ valueBoundSublevel s6N (s6X 0) s6Z s6Y s6L R 1 2 γmax ζ,
      w ∈ nonnegCone 1 1 := fun w hw ↦ by
    by_contra hnot
    rw [mem_valueBoundSublevel_iff, VariationalAnalysis.charIndicator_of_notMem hnot,
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr
        ⟨EReal.coe_ne_bot _, s6QuadR_ne_bot _ _ _ _ _⟩)] at hw
    exact EReal.coe_ne_top ζ (top_le_iff.mp hw.1)
  have hsup_le : sSup {‖relaxedGradL2 s6N (s6X 0) s6Z s6Y s6L 1 2 (WithLp.toLp 2 w)‖ |
      w ∈ valueBoundSublevel s6N (s6X 0) s6Z s6Y s6L R 1 2 γmax ζ} ≤ Real.sqrt 2 :=
    csSup_le hV_ne (by rintro _ ⟨w, hw, rfl⟩; exact hgrad_bd w (hV_cone w hw))
  have hsup_nn : 0 ≤ sSup {‖relaxedGradL2 s6N (s6X 0) s6Z s6Y s6L 1 2 (WithLp.toLp 2 w)‖ |
      w ∈ valueBoundSublevel s6N (s6X 0) s6Z s6Y s6L R 1 2 γmax ζ} :=
    le_csSup_of_le ⟨Real.sqrt 2, fun _ ⟨w, hw, h⟩ ↦ h ▸ hgrad_bd w (hV_cone w hw)⟩
      ⟨w₀.ofLp, hw₀_mem, rfl⟩ (norm_nonneg _)
  have hω_lt : ωBar < 3 := by dsimp [ωBar]; rw [show (t₀ : ℝ) = 1 from rfl, one_mul]; linarith
  have hDfr_le : ∀ z ∈ localizedDomainDfr s6N (s6X 0) s6Z s6Y s6L R 1 2 γmax ζ ωBar 0,
      z.2 0 ≤ γmax 0 + ωBar := by
    let S : Set (Euc 1 × Euc 1) := {z | z.2 0 ≤ γmax 0 + ωBar}
    have hS_cl : IsClosed S := isClosed_le
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd) continuous_const
    have hS_conv : Convex ℝ S := fun u hu v hv a b ha hb hab ↦ by
      simp only [S, Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
      nlinarith
    have hbase : valueBoundSublevel s6N (s6X 0) s6Z s6Y s6L R 1 2 γmax ζ +
        ωBar • unitClosedBallProd 1 1 ⊆ S := by
      rintro _ ⟨v, hv, _, ⟨b, hb, rfl⟩, rfl⟩
      rw [mem_valueBoundSublevel_iff] at hv; rw [mem_unitClosedBallProd_iff] at hb
      have hb₂₁ : |b.2 0| ≤ ‖b.2‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le b.2 0
      have hb₂ : b.2 0 ≤ 1 := (le_abs_self _).trans
        (hb₂₁.trans ((Prod.norm_def b ▸ le_max_right _ _).trans hb))
      change v.2 0 + ωBar * b.2 0 ≤ γmax 0 + ωBar; nlinarith [hv.2 0, show 0 ≤ ωBar by positivity]
    intro z hz
    rw [localizedDomainDfr_def, add_zero, add_zero, smoothedSublevelHull_def] at hz
    simp only [add_zero, zero_smul] at hz
    exact hS_cl.closure_subset_iff.mpr (convexHull_min hbase hS_conv) hz
  have hw₀_gt10 : 10 < w₀.ofLp.2 0 := by
    have hsqrt2_gt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    dsimp [w₀]; rw [hstep_0]; norm_num; linarith
  set y₀ : ℝ := w₀.ofLp.2 0
  have hy₀_gt10 : 10 < y₀ := hw₀_gt10
  let d' : ℝ := Real.sqrt (y₀ ^ 2 + 8)
  let x₂' : ℝ := (y₀ + d') / 2
  have hx₂'_gt : 10 < x₂' := by
    have hgt : y₀ < d' := Real.lt_sqrt_of_sq_lt (by linarith); dsimp [x₂']; linarith
  have hx₂'_eq : (1 : ℝ) * (x₂' - y₀) = 2 / x₂' := by
    have hsq : d' ^ 2 = y₀ ^ 2 + 8 := Real.sq_sqrt (by positivity)
    rw [eq_div_iff (by linarith)]; dsimp [x₂']
    linarith [show (1 : ℝ) * ((y₀ + d') / 2 - y₀) * ((y₀ + d') / 2) =
      (d' ^ 2 - y₀ ^ 2) / 4 by ring]
  have htrial := s6_pgdFixedStep_eq (a := 0) (η := 1) (μ := 2) (c₁ := 1) (c₂ := 1 / 20)
    (s₁ := 0) (s₂ := 100) zero_le_one (by norm_num) one_pos two_pos ht₀ w₀.ofLp
    (by linarith) hx₂'_eq (by
      have hd : (0 : ℝ) < 1 + 2 * (t₀ : ℝ) * (1 / 20) := by positivity
      refine div_nonneg ?_ hd.le; rw [show (t₀ : ℝ) = 1 from rfl]; linarith [hx₂'_gt])
  have htrial_snd : (pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R 1 2 t₀ w₀).ofLp.2 0 =
      (x₂' + 10) * 10 / 11 := by
    have hcomp := congrArg (fun u : WithLp 2 (Euc 1 × Euc 1) ↦ u.ofLp.2 0) htrial
    change (pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R 1 2 t₀ w₀).ofLp.2 0 = _ at hcomp
    rw [hcomp, show (t₀ : ℝ) = 1 from rfl]; ring
  have hupper := hDfr_le _ hmem_Dfr
  have h14 : (pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R 1 2 t₀ w₀).ofLp.2 0 ≤ 14 := by
    change (pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R 1 2 t₀ w₀).ofLp.2 0 ≤ (11 : ℝ) + ωBar
      at hupper
    linarith [hupper, hω_lt]
  linarith [htrial_snd, hx₂'_gt, h14]

/-- Literal backtracking condition disproof (`FS-Theory.tex:520`): under all standing LME and
PGD assumptions with $0 < t \le 2 (1 - \tau) / L$, the repaired test `pgdBacktrackCond`
($\tau / t$) holds while the literal paper test `pgdBacktrackCondLiteral` ($\tau t$) fails. -/
theorem not_pgdBacktrackCondLiteral_of_le :
    ∃ (n : Fin 1 → ℕ) (X Z : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ) (Y : ∀ i, Euc (n i))
      (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hΛ : ∀ i, (Λ i).PosDef)
      (R : Euc 1 × Euc 1 → EReal) (η μ τ : ℝ) (w : WithLp 2 (Euc 1 × Euc 1)) (t : NNReal),
      (∀ i, 0 < n i) ∧ weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η ∧ 0 < μ ∧
      (∀ w', R w' ≠ ⊥) ∧ (∀ w', 0 ≤ R w') ∧ LowerSemicontinuous R ∧ Continuous R ∧
      IsOneCoercive R ∧ Convex ℝ {z : (Euc 1 × Euc 1) × ℝ | R z.1 ≤ (z.2 : EReal)} ∧
      (∃ w' ∈ nonnegCone 1 1, R w' ≠ ⊤) ∧ tildeRL2 R w ≠ ⊤ ∧
      τ ∈ Ioo 0 1 ∧ 0 < t ∧
      let L := η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))
      (t : ℝ) ≤ 2 * (1 - τ) / L ∧
      pgdBacktrackCond n X Z Y Λ R η μ τ t w ∧
      ¬ pgdBacktrackCondLiteral n X Z Y Λ R η μ τ t w := by
  let R := s6QuadR (1 / 8) (1 / 16) 0 0
  let w : WithLp 2 (Euc 1 × Euc 1) :=
    WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ 1, WithLp.toLp 2 fun _ ↦ 1)
  let t : NNReal := 4
  have ht : 0 < t := by norm_num [t]
  have hstep : pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R (1 / 8) (1 / 4) t w =
      WithLp.toLp 2 (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ), WithLp.toLp 2 fun _ ↦ 1) := by
    have h := s6_pgdFixedStep_eq (a := 0) (η := 1 / 8) (μ := 1 / 4) (c₁ := 1 / 8) (c₂ := 1 / 16)
      (s₁ := 0) (s₂ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht w.ofLp
      zero_lt_two (by norm_num) (by norm_num [w, t])
    refine h.trans (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)) <;> ext j <;>
      (dsimp only [w, t]; norm_num)
  have hnorm_sq : ‖w - pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R (1 / 8) (1 / 4) t w‖ ^ 2 =
      1 / 4 := by
    rw [hstep, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    norm_num [w]
  have hphi_w : PhiL2 s6N (s6X 0) s6Z s6Y s6L R (1 / 8) (1 / 4) w =
      (((1 / 4 : ℝ) * Real.log (1 / 8) + 1 / 16 + 3 / 16 : ℝ) : EReal) := by
    rw [← Phi_eq_PhiL2, Phi_def, tildeR_def,
      VariationalAnalysis.charIndicator_of_mem (fun _ ↦ by norm_num [w]), add_zero]
    have hu := s6_relaxedValueFun_at_one (a := 0) (η := 1 / 8) (by norm_num) 1
    rw [show (2 * (1 / 8 : ℝ)) = 1 / 4 by norm_num] at hu
    change (relaxedValueFun s6N (s6X 0) s6Z s6Y s6L (1 / 8) (1 / 4) w.ofLp : EReal) + R w.ofLp = _
    rw [hu]; simp only [R, s6QuadR, ← EReal.coe_add, EReal.coe_eq_coe_iff]; dsimp [w]; ring
  have hphi_w' : PhiL2 s6N (s6X 0) s6Z s6Y s6L R (1 / 8) (1 / 4)
      (pgdFixedStep s6N (s6X 0) s6Z s6Y s6L R (1 / 8) (1 / 4) t w) =
      (((1 / 4 : ℝ) * Real.log (1 / 8) + 1 / 16 + 3 / 32 : ℝ) : EReal) := by
    rw [hstep, ← Phi_eq_PhiL2, Phi_def, tildeR_def,
      VariationalAnalysis.charIndicator_of_mem (fun _ ↦ by norm_num), add_zero]
    have hu := s6_relaxedValueFun_at_one (a := 0) (η := 1 / 8) (by norm_num) (1 / 2)
    rw [show (2 * (1 / 8 : ℝ)) = 1 / 4 by norm_num] at hu
    change (relaxedValueFun s6N (s6X 0) s6Z s6Y s6L (1 / 8) (1 / 4)
        (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ), WithLp.toLp 2 fun _ ↦ 1) : EReal) +
      R (WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ), WithLp.toLp 2 fun _ ↦ 1) = _
    rw [hu]; simp only [R, s6QuadR, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  have hw_top : tildeRL2 R w ≠ ⊤ := by
    rw [tildeRL2_def, tildeR_def,
      VariationalAnalysis.charIndicator_of_mem (fun _ ↦ by norm_num [w]), add_zero]
    exact EReal.coe_ne_top _
  refine ⟨s6N, s6X 0, s6Z, s6Y, s6L, s6_hΛ, R, 1 / 8, 1 / 4, 1 / 4, w, t,
    fun _ ↦ Nat.one_pos, s6_hη (by norm_num), by norm_num, s6QuadR_ne_bot _ _ _ _,
    s6QuadR_nonneg (by norm_num) (by norm_num) 0 0,
    (s6QuadR_continuous _ _ _ _).lowerSemicontinuous, s6QuadR_continuous _ _ _ _,
    s6QuadR_isOneCoercive (by norm_num) (by norm_num) 0 0,
    s6QuadR_convex_epigraph (by norm_num) (by norm_num) 0 0,
    ⟨(0, 0), fun _ ↦ le_rfl, EReal.coe_ne_top _⟩, hw_top, ⟨by norm_num, by norm_num⟩, ht, ?_,
    ?_, ?_⟩
  · rw [s6_barEta]; norm_num [t]
  · rw [pgdBacktrackCond_def, hphi_w', hphi_w, hnorm_sq, ← EReal.coe_add, EReal.coe_le_coe_iff]
    norm_num [t]; linarith
  · rw [pgdBacktrackCondLiteral_def, hphi_w', hphi_w, hnorm_sq, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    norm_num [t]; linarith

end Section6Errata

/-! ### Joint Non-Vacuity Witness for `thm:convergence` (`m = 2, p = 2, q = 2`) -/

section Witness

private lemma minEigenvalue_one_fin2 :
    minEigenvalue (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isHermitian_one = 1 := by
  apply le_antisymm
  · simpa [dotProduct] using minEigenvalue_mul_norm_sq_le_dotProduct
      (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isHermitian_one (EuclideanSpace.single 0 1)
  · rw [minEigenvalue_def, Finset.le_inf'_iff]; intro k _
    let h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := Matrix.isHermitian_one
    let v : Euc 2 := h1.eigenvectorBasis k
    have hv1 : ‖v‖ = 1 := h1.eigenvectorBasis.orthonormal.norm_eq_one k
    have hmul : v.ofLp = (h1.eigenvalues k) • v.ofLp := by
      simpa [Matrix.one_mulVec] using h1.mulVec_eigenvectorBasis k
    obtain ⟨j, hj⟩ := Function.ne_iff.mp fun h0 ↦ by
      have : v = 0 := WithLp.ofLp_injective 2 h0; rw [this, norm_zero] at hv1; norm_num at hv1
    exact (mul_right_cancel₀ hj (by
      simpa [one_mul, Pi.smul_apply, smul_eq_mul] using congrFun hmul j)).le

/-- Nontrivial (`m = 2, p = 2, q = 2`) non-vacuity witness with `0 < weakConvexityBarEta = 1`
verifying joint satisfiability of non-terminating `convergence_pgdFixedRun` and
`convergence_pgdBacktrackIter`. -/
theorem exists_convergence_witness :
    ∃ (n : Fin 2 → ℕ) (X Z : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ) (Y : ∀ i, Euc (n i))
      (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hΛ : ∀ i, (Λ i).PosDef)
      (R : Euc 2 × Euc 2 → EReal) (η μ τ θ : ℝ) (γmax : Euc 2) (w₀ : WithLp 2 (Euc 2 × Euc 2))
      (α t₀ : NNReal),
      0 < weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) ∧
      weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η ∧ 0 < μ ∧
      (∀ w, R w ≠ ⊥) ∧ LowerSemicontinuous R ∧ Continuous R ∧ IsOneCoercive R ∧
      Convex ℝ {z : (Euc 2 × Euc 2) × ℝ | R z.1 ≤ (z.2 : EReal)} ∧
      (∃ w ∈ nonnegCone 2 2, R w ≠ ⊤) ∧ tildeRL2 R w₀ ≠ ⊤ ∧
      (∀ j, w₀.ofLp.2 j < γmax j) ∧ 0 < α ∧
      (α : ℝ) * (η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))) < 2 ∧
      τ ∈ Ioo 0 1 ∧ θ ∈ Ioo 0 1 ∧ 0 < t₀ ∧
      (t₀ : ℝ) * (η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))) ≤ 2 ∧
      (∀ k j, (pgdFixedRun n X Z Y Λ R η μ α w₀ k).ofLp.2 j ≤ γmax j) ∧
      (∀ k j, (pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ w₀ k).w.ofLp.2 j ≤ γmax j) := by
  let n : Fin 2 → ℕ := fun _ ↦ 2
  let X : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ := fun _ ↦ 1
  let Z : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ := fun _ ↦ 1
  let Y : ∀ i, Euc (n i) := fun _ ↦ 0
  let Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ := fun _ ↦ 1
  have hΛ : ∀ i, (Λ i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hΛ_herm : ∀ i, (Λ i).IsHermitian := fun i ↦ (hΛ i).isHermitian
  have hnorm_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := le_antisymm Matrix.l2_opNorm_one_le
    (by have h := Matrix.norm_apply_le_l2_opNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
        simpa only [Matrix.one_apply_eq, norm_one] using h)
  have hnuGroup_eq : ∀ i : Fin 2, nuGroup n Z Λ hΛ_herm i = (1 / 2 : ℝ) := fun i ↦ by
    rw [nuGroup_of_pos n Z Λ hΛ_herm (i := i) Nat.zero_lt_two]
    dsimp [Z, Λ, n]; rw [minEigenvalue_one_fin2, hnorm_one]; norm_num
  have hnu_eq : weakConvexityNu n Z Λ hΛ_herm = (1 / 2 : ℝ) := by
    rw [weakConvexityNu_def]; split_ifs with hm
    · exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hnuGroup_eq i).le)
        ((hnuGroup_eq 0) ▸ Finset.le_sup' (nuGroup n Z Λ hΛ_herm) (Finset.mem_univ 0))
    · exact absurd Nat.zero_lt_two hm
  have hbarEta_eq : weakConvexityBarEta n Z Λ hΛ_herm = 1 := by
    rw [weakConvexityBarEta_def, hnu_eq]; norm_num
  have hη : weakConvexityBarEta n Z Λ hΛ_herm < (2 : ℝ) := by rw [hbarEta_eq]; exact one_lt_two
  let R : Euc 2 × Euc 2 → EReal := fun w ↦ ((‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 : ℝ) : EReal)
  have hR_bot : ∀ w, R w ≠ ⊥ := fun w ↦ EReal.coe_ne_bot _
  have hR_cont : Continuous R := continuous_coe_real_ereal.comp
    ((continuous_norm.comp continuous_fst).pow 2 |>.add
      ((continuous_norm.comp continuous_snd).pow 2))
  have hR_conv : Convex ℝ {z : (Euc 2 × Euc 2) × ℝ | R z.1 ≤ (z.2 : EReal)} := by
    have hnorm_sq : ∀ (u v : Euc 2) {a b : ℝ},
        0 ≤ a → 0 ≤ b → a + b = 1 → ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
      intro u v a b ha hb hab
      have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
        calc ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
          _ = a * ‖u‖ + b * ‖v‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have hsq : ‖a • u + b • v‖ ^ 2 ≤ (a * ‖u‖ + b * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hid : (a + b) * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) - (a * ‖u‖ + b * ‖v‖) ^ 2 =
          a * b * (‖u‖ - ‖v‖) ^ 2 := by ring
      rw [hab, one_mul] at hid
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖u‖ - ‖v‖)]
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, R, EReal.coe_le_coe_iff] at hz₁ hz₂ ⊢
    have h1 := hnorm_sq z₁.1.1 z₂.1.1 ha hb hab
    have h2 := hnorm_sq z₁.1.2 z₂.1.2 ha hb hab
    change ‖a • z₁.1.1 + b • z₂.1.1‖ ^ 2 + ‖a • z₁.1.2 + b • z₂.1.2‖ ^ 2 ≤ a * z₁.2 + b * z₂.2
    linarith [mul_le_mul_of_nonneg_left hz₁ ha, mul_le_mul_of_nonneg_left hz₂ hb]
  have hR_coer : IsOneCoercive R := by
    refine ⟨1, one_pos, 1, one_pos, fun w hw ↦ ?_⟩
    rw [EReal.coe_le_coe_iff, one_mul]
    have hsq : ‖w‖ ^ 2 ≤ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
      rw [Prod.norm_def]; rcases le_total ‖w.1‖ ‖w.2‖ with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg ‖w.1‖]
      · rw [max_eq_left h]; linarith [sq_nonneg ‖w.2‖]
    nlinarith [sq_nonneg (‖w‖ - 1)]
  let γmax : Euc 2 := WithLp.toLp 2 fun _ ↦ 10
  let w₀ : WithLp 2 (Euc 2 × Euc 2) := 0
  let α : NNReal := ⟨1 / 4, by norm_num⟩
  let t₀ : NNReal := ⟨1 / 4, by norm_num⟩
  have hα_coe : (α : ℝ) = 1 / 4 := rfl
  have ht₀_coe : (t₀ : ℝ) = 1 / 4 := rfl
  have hα : 0 < α := NNReal.coe_pos.mp (by norm_num [hα_coe])
  have ht₀ : 0 < t₀ := NNReal.coe_pos.mp (by norm_num [ht₀_coe])
  have hL_eq : (2 : ℝ) * (1 + 2 / (2 - weakConvexityBarEta n Z Λ hΛ_herm)) = 6 := by
    rw [hbarEta_eq]; norm_num
  have hαL : (α : ℝ) * (2 * (1 + 2 / (2 - weakConvexityBarEta n Z Λ hΛ_herm))) < 2 := by
    rw [hL_eq]; norm_num [hα_coe]
  have ht₀L : (t₀ : ℝ) * (2 * (1 + 2 / (2 - weakConvexityBarEta n Z Λ hΛ_herm))) ≤ 2 := by
    rw [hL_eq]; norm_num [ht₀_coe]
  have hw₀_top : tildeRL2 R w₀ ≠ ⊤ := by
    rw [tildeRL2_def, tildeR_def,
      VariationalAnalysis.charIndicator_of_mem (fun _ ↦ by norm_num [w₀]), add_zero]
    exact EReal.coe_ne_top _
  have hphi_w₀_lt : (PhiL2 n X Z Y Λ R 2 1 w₀).toReal < 4 := by
    let xHat : Euc 2 × Euc 2 := (0, WithLp.toLp 2 fun _ ↦ 1)
    have hx_pos : ∀ j : Fin 2, 0 < xHat.2 j := fun _ ↦ one_pos
    have hu_le : relaxedValueFun n X Z Y Λ 2 1 (0, 0) ≤ 2 * Real.log 2 + 2 := by
      have h1 := relaxedValueFun_le_of_pos n X Z Y Λ hΛ hη one_pos ((0 : Euc 2), (0 : Euc 2))
        (u := xHat) hx_pos
      have hlme : lmeDiagNegLogLik n X Z Y Λ xHat.1 xHat.2 = 2 * Real.log 2 := by
        rw [lmeDiagNegLogLik_def, lmeNegLogLik_def]
        have hdet : ∀ i : Fin 2, (omegaMat (Z i) (Λ i) (Matrix.diagonal xHat.2.ofLp)).det = 4 := by
          intro i
          have heq : omegaMat (Z i) (Λ i) (Matrix.diagonal xHat.2.ofLp) =
              Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ)) := by
            dsimp only [Z, Λ, xHat, n]
            change omegaMat (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
              (Matrix.diagonal fun _ : Fin 2 ↦ (1 : ℝ)) = _
            rw [omegaMat_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
            ext r s
            simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]
            split_ifs <;> norm_num
          rw [heq, Matrix.det_diagonal]; norm_num
        simp only [Y, xHat, WithLp.ofLp_zero, Matrix.mulVec_zero, sub_zero, dotProduct_zero,
          zero_add, hdet, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Fin.sum_univ_two]
        ring
      have hcpl : couplingQuad 2 (xHat.1 - 0) (xHat.2 - 0) = 2 := by
        rw [couplingQuad_def, sub_zero, sub_zero, norm_zero, sq, mul_zero, zero_add,
          EuclideanSpace.norm_sq_eq]
        norm_num [xHat]
      rw [hlme, hcpl] at h1
      simpa [xHat] using h1
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp zero_lt_two]
      have hexp := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        show Nat.factorial 2 = 2 by rfl, Nat.cast_ofNat] at hexp
      linarith
    rw [← Phi_eq_PhiL2, Phi_def, tildeR_def,
      VariationalAnalysis.charIndicator_of_mem (fun _ ↦ le_rfl), add_zero]
    change ((relaxedValueFun n X Z Y Λ 2 1 (0, 0) : EReal) + R (0, 0)).toReal < 4
    have hR0 : R (0, 0) = 0 := by simp [R]
    rw [hR0, add_zero, EReal.toReal_coe]
    linarith
  have hγ_of_phi_le : ∀ w : WithLp 2 (Euc 2 × Euc 2),
      tildeRL2 R w ≠ ⊤ → (PhiL2 n X Z Y Λ R 2 1 w).toReal ≤ 4 →
      ∀ j, w.ofLp.2 j ≤ γmax j := by
    intro w hw_top hphi j
    have hw_cone : w.ofLp ∈ nonnegCone 2 2 := by
      by_contra hnot; rw [tildeRL2_def] at hw_top
      exact hw_top (tildeR_eq_top_of_not_nonneg hR_bot hnot)
    let x := relaxedSolMap n X Z Y Λ 2 1 w.ofLp
    have hx_pos := relaxedSolMap_pos_of_pos n X Z Y Λ hΛ hη one_pos w.ofLp
    have hu_eq := coe_relaxedValueFun_eq n X Z Y Λ hΛ hη zero_le_one w.ofLp
    rw [relaxedInnerObj_eq_coe_of_pos n X Z Y Λ 2 one_pos w.ofLp hx_pos,
      EReal.coe_eq_coe_iff] at hu_eq
    have hphi_eq : (PhiL2 n X Z Y Λ R 2 1 w).toReal =
        relaxedValueFun n X Z Y Λ 2 1 w.ofLp + (‖w.ofLp.1‖ ^ 2 + ‖w.ofLp.2‖ ^ 2) := by
      rw [← Phi_eq_PhiL2, Phi_def, tildeR_def, VariationalAnalysis.charIndicator_of_mem hw_cone,
        add_zero]
      change ((relaxedValueFun n X Z Y Λ 2 1 w.ofLp : EReal) +
        ((‖w.ofLp.1‖ ^ 2 + ‖w.ofLp.2‖ ^ 2 : ℝ) : EReal)).toReal = _
      rw [← EReal.coe_add, EReal.toReal_coe]
    have hlme_nn : 0 ≤ lmeDiagNegLogLik n X Z Y Λ x.1 x.2 := by
      rw [lmeDiagNegLogLik_def, lmeNegLogLik_def]
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (by norm_num) (add_nonneg ?_ ?_)
      · have hpd := posDef_omegaDiag (Z i) (Λ i) x.2 (hΛ i) fun k ↦ (hx_pos k).le
        have hinv := (Matrix.PosDef.inv hpd).posSemidef
        rw [← omegaDiag_def]
        exact hinv.dotProduct_mulVec_nonneg _
      · have hdiag : omegaMat (Z i) (Λ i) (Matrix.diagonal x.2.ofLp) =
            Matrix.diagonal fun k ↦ x.2 k + 1 := by
          dsimp only [Z, Λ, n]
          change omegaMat (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (Matrix.diagonal x.2.ofLp) = _
          rw [omegaMat_def, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
          ext r s
          simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]
          split_ifs <;> simp [add_comm]
        rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two]
        exact Real.log_nonneg (by nlinarith [(hx_pos 0).le, (hx_pos 1).le])
    have hbar_cpl : -(∑ k : Fin 2, w.ofLp.2 k) ≤
        -1 * ∑ k : Fin 2, Real.log (x.2 k / 1) +
          couplingQuad 2 (x.1 - w.ofLp.1) (x.2 - w.ofLp.2) := by
      have hterm : ∀ k : Fin 2, -w.ofLp.2 k ≤ -Real.log (x.2 k) + (x.2 k - w.ofLp.2 k) ^ 2 := by
        intro k
        have hlog := Real.log_le_sub_one_of_pos (hx_pos k)
        nlinarith [sq_nonneg (x.2 k - w.ofLp.2 k - 1 / 2)]
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib] at hsum
      have hcpl : ∑ k : Fin 2, (x.2 k - w.ofLp.2 k) ^ 2 ≤
          couplingQuad 2 (x.1 - w.ofLp.1) (x.2 - w.ofLp.2) := by
        rw [couplingQuad_def, EuclideanSpace.norm_sq_eq (x.2 - w.ofLp.2)]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg ‖x.1 - w.ofLp.1‖]
      simp only [div_one, neg_one_mul]
      linarith
    have hw_sum : ∑ k : Fin 2, w.ofLp.2 k ≤ 2 * ‖w.ofLp.2‖ := by
      have h1 : ∀ k : Fin 2, w.ofLp.2 k ≤ ‖w.ofLp.2‖ := fun k ↦
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w.ofLp.2 k)
      exact (Finset.sum_le_sum fun k _ ↦ h1 k).trans_eq (by simp)
    have hnorm_lt : ‖w.ofLp.2‖ < 4 := by
      have hsq_le : (‖w.ofLp.2‖ - 1) ^ 2 < 3 ^ 2 := by
        nlinarith [sq_nonneg ‖w.ofLp.1‖, hphi, hphi_eq, hu_eq, hlme_nn, hbar_cpl, hw_sum]
      nlinarith [norm_nonneg w.ofLp.2]
    have hj : w.ofLp.2 j ≤ ‖w.ofLp.2‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w.ofLp.2 j)
    change w.ofLp.2 j ≤ 10; linarith
  have hr := inGamma0_tildeRL2 hR_bot hR_cont.lowerSemicontinuous hR_conv
    ⟨(0, 0), fun _ ↦ le_rfl, EReal.coe_ne_top _⟩
  have hsmooth := relaxedValueFun_quadratic_descent n X Z Y Λ hΛ hη zero_le_one
  have hL_pos : 0 < 2 * (1 + 2 / (2 - weakConvexityBarEta n Z Λ hΛ_herm)) := by
    rw [hL_eq]; norm_num
  have hfixed_inv : ∀ k : ℕ, tildeRL2 R (pgdFixedRun n X Z Y Λ R 2 1 α w₀ k) ≠ ⊤ ∧
      (PhiL2 n X Z Y Λ R 2 1 (pgdFixedRun n X Z Y Λ R 2 1 α w₀ k)).toReal ≤ 4 := by
    intro k; induction k with
    | zero => rw [pgdFixedRun_zero]; exact ⟨hw₀_top, hphi_w₀_lt.le⟩
    | succ k ih =>
      rw [pgdFixedRun_succ]
      have hk_top := TauCeti.apply_proxGradStep_ne_top (relaxedGradL2 n X Z Y Λ 2 1)
        hr.isProper hr.lowerSemicontinuous hr.convex_epigraph hα
        (pgdFixedRun n X Z Y Λ R 2 1 α w₀ k)
      rw [← pgdFixedStep_def] at hk_top
      have hdesc := pgdFixedStep_sufficient_descent n X Z Y Λ hr hα hsmooth ih.1
      have hnn : 0 ≤ (α : ℝ) * (1 - (α : ℝ) *
          (2 * (1 + 2 / (2 - weakConvexityBarEta n Z Λ hΛ_herm))) / 2) *
          ‖pgdGradMapping n X Z Y Λ R 2 1 α (pgdFixedRun n X Z Y Λ R 2 1 α w₀ k)‖ ^ 2 :=
        mul_nonneg (mul_nonneg (NNReal.coe_nonneg α) (by linarith [hαL])) (sq_nonneg _)
      exact ⟨hk_top, by linarith [hdesc, hnn, ih.2]⟩
  have hbt_inv : ∀ k : ℕ,
      tildeRL2 R (pgdBacktrackIter n X Z Y Λ R 2 1 (1 / 2) (1 / 2) t₀ w₀ k).w ≠ ⊤ ∧
      (PhiL2 n X Z Y Λ R 2 1
        (pgdBacktrackIter n X Z Y Λ R 2 1 (1 / 2) (1 / 2) t₀ w₀ k).w).toReal ≤ 4 := by
    intro k; induction k with
    | zero =>
      rw [pgdBacktrackIter_zero, pgdBacktrackInit_def]
      have hk_top := TauCeti.apply_proxGradStep_ne_top (relaxedGradL2 n X Z Y Λ 2 1)
        hr.isProper hr.lowerSemicontinuous hr.convex_epigraph ht₀ w₀
      rw [← pgdFixedStep_def] at hk_top
      have hdesc := pgdFixedStep_sufficient_descent n X Z Y Λ hr ht₀ hsmooth hw₀_top
      have hnn : 0 ≤ (t₀ : ℝ) * (1 - (t₀ : ℝ) *
          (2 * (1 + 2 / (2 - weakConvexityBarEta n Z Λ hΛ_herm))) / 2) *
          ‖pgdGradMapping n X Z Y Λ R 2 1 t₀ w₀‖ ^ 2 :=
        mul_nonneg (mul_nonneg (NNReal.coe_nonneg t₀) (by linarith [ht₀L])) (sq_nonneg _)
      exact ⟨hk_top, by dsimp only; linarith [hdesc, hnn, hphi_w₀_lt]⟩
    | succ k ih =>
      rw [pgdBacktrackIter_succ, pgdBacktrackNextState_def]; dsimp only
      set st := pgdBacktrackIter n X Z Y Λ R 2 1 (1 / 2) (1 / 2) t₀ w₀ k
      have hk_top := TauCeti.apply_proxGradStep_ne_top (relaxedGradL2 n X Z Y Λ 2 1)
        hr.isProper hr.lowerSemicontinuous hr.convex_epigraph
        (pgdBacktrackStepsize_pos n X Z Y Λ R 2 1 (1 / 2) (θ := 1 / 2) (by norm_num) ht₀ st.w) st.w
      rw [← pgdFixedStep_def] at hk_top
      have hdesc := pgdBacktrackStep_sufficient_descent n X Z Y Λ (τ := 1 / 2) (θ := 1 / 2)
        hr ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ht₀ hL_pos hsmooth ih.1
      rw [pgdBacktrackStep_def] at hdesc
      have hnn : 0 ≤ (2 * (t₀ : ℝ) * (1 / 2) * (1 / 2) * (1 - 1 / 2)) /
          max (2 * (1 / 2 : ℝ) * (1 - 1 / 2)) ((t₀ : ℝ) *
            (2 * (1 + 2 / (2 - weakConvexityBarEta n Z Λ hΛ_herm)))) *
          ‖pgdGradMapping n X Z Y Λ R 2 1 t₀ st.w‖ ^ 2 := by
        rw [hL_eq]; positivity
      exact ⟨hk_top, by linarith [hdesc, hnn, ih.2]⟩
  exact ⟨n, X, Z, Y, Λ, hΛ, R, 2, 1, 1 / 2, 1 / 2, γmax, w₀, α, t₀,
    by rw [hbarEta_eq]; exact one_pos, hη, one_pos, hR_bot, hR_cont.lowerSemicontinuous, hR_cont,
    hR_coer, hR_conv, ⟨0, fun _ ↦ le_rfl, EReal.coe_ne_top _⟩, hw₀_top,
    fun _ ↦ by norm_num [w₀, γmax], hα, hαL, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ht₀, ht₀L,
    fun k j ↦ hγ_of_phi_le _ (hfixed_inv k).1 (hfixed_inv k).2 j,
    fun k j ↦ hγ_of_phi_le _ (hbt_inv k).1 (hbt_inv k).2 j⟩

end Witness

end Papers.arxiv_2209_10575
