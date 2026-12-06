module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Muhammad Umar B. Niazi, Philip E. Paré,
and Karl H. Johansson, "Feedback Design for Devising Optimal Epidemic Control Policies",
arXiv:2211.11258v2 (source file arXiv_-_01Apr23.tex, 2023-04-01; initial arXiv 2022-11-21),
https://arxiv.org/abs/2211.11258.
Original paper copyright (c) 2022-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Papers.arxiv_2211_11258.System

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Robust Observer Design, SDP Feasibility, and Estimation Error Stability

Formalization of Section 5 (uncertain nonlinear system `(10)`, robust observer `(11)`,
semidefinite program `(12)`, estimation error dynamics `(13)`, and Theorem 5.1 together with
its local-domain, asymptotic convergence, and counterexample results) from Niazi, Paré, and
Johansson, *Feedback Design for Devising Optimal Epidemic Control Policies*
(`arXiv:2211.11258v2`, source file `arXiv_-_01Apr23.tex`).
The closed-loop feedback pipeline (Section 3 / Figure 1), concrete non-vacuity witnesses, and
Theorem 5.1 counterexamples are formalized in `Papers/arxiv_2211_11258/FeedbackPipeline.lean`.

## Main declarations

- **Uncertain system `(10)`**: `Papers.arxiv_2211_11258.IsUncertainTrajectoryOn`,
  `Papers.arxiv_2211_11258.inducedModelUncertainty`,
  `Papers.arxiv_2211_11258.inducedMeasurementNoise`,
  `Papers.arxiv_2211_11258.isUncertainTrajectoryOn_of_isSystemTrajectoryOn`,
  `Papers.arxiv_2211_11258.inducedUncertainties_eq_zero_of_exact`,
  `Papers.arxiv_2211_11258.inducedUncertainties_fun_eq_zero_of_exact`.
- **Observer `(11)` and error dynamics**: `Papers.arxiv_2211_11258.observerM`,
  `Papers.arxiv_2211_11258.observerN`, `Papers.arxiv_2211_11258.observerQ`,
  `Papers.arxiv_2211_11258.IsObserverTrajectoryOn`, `Papers.arxiv_2211_11258.observerEta`,
  `Papers.arxiv_2211_11258.sub_eq_observerEta_sub`,
  `Papers.arxiv_2211_11258.mulVec_sub_observerQ_eq`,
  `Papers.arxiv_2211_11258.hasDerivWithinAt_observerEta`.
- **SDP `(12)` and LMI bounds**: `Papers.arxiv_2211_11258.lmi1Mat`,
  `Papers.arxiv_2211_11258.lmi2Mat`, `Papers.arxiv_2211_11258.lmi3Mat`,
  `Papers.arxiv_2211_11258.observerJ`, `Papers.arxiv_2211_11258.observerL`,
  `Papers.arxiv_2211_11258.IsObserverSDPFeasible`, `Papers.arxiv_2211_11258.isSymm_lmi1Mat`,
  `Papers.arxiv_2211_11258.exists_not_isSymm_lmi1Mat_unhatted`,
  `Papers.arxiv_2211_11258.isSymm_lmi2Mat`, `Papers.arxiv_2211_11258.isSymm_lmi3Mat`,
  `Papers.arxiv_2211_11258.mul_observerJ_eq`, `Papers.arxiv_2211_11258.mul_observerL_eq`,
  `Papers.arxiv_2211_11258.mul_observerM_eq`, `Papers.arxiv_2211_11258.mul_observerN_eq`,
  `Papers.arxiv_2211_11258.sq_norm_sub_mul_le_of_lmi2`,
  `Papers.arxiv_2211_11258.nonneg_of_lmi3`, `Papers.arxiv_2211_11258.sq_norm_mul_le_of_lmi3`,
  `Papers.arxiv_2211_11258.opNorm_toEuclideanLin_le_sqrt_of_lmi3`,
  `Papers.arxiv_2211_11258.exists_pos_quadratic_bound_of_lmi1`.
- **Theorem 5.1 and convergence corollaries**:
  `Papers.arxiv_2211_11258.observer_iss_error_bound`,
  `Papers.arxiv_2211_11258.observer_iss_error_bound_fixed_t0`,
  `Papers.arxiv_2211_11258.observer_iss_error_bound_of_isOutputLipschitzOn`,
  `Papers.arxiv_2211_11258.observer_asymptotic_convergence`.

## Source correspondence

- Source file: `arXiv_-_01Apr23.tex` (`arXiv:2211.11258v2`).
- Section 5:
  - Eqs. `(10a)`–`(10b)` (`arXiv_-_01Apr23.tex:360-366`):
    `Papers.arxiv_2211_11258.IsUncertainTrajectoryOn`,
    `Papers.arxiv_2211_11258.inducedModelUncertainty`,
    `Papers.arxiv_2211_11258.inducedMeasurementNoise`,
    `Papers.arxiv_2211_11258.isUncertainTrajectoryOn_of_isSystemTrajectoryOn`.
  - Eqs. `(11a)`–`(11c)` (`arXiv_-_01Apr23.tex:376-388`):
    `Papers.arxiv_2211_11258.observerM`,
    `Papers.arxiv_2211_11258.observerN`, `Papers.arxiv_2211_11258.observerQ`,
    `Papers.arxiv_2211_11258.IsObserverTrajectoryOn`.
  - Eqs. `(12a)`–`(12e)` (`arXiv_-_01Apr23.tex:392-416`):
    `Papers.arxiv_2211_11258.lmi1Mat`, `Papers.arxiv_2211_11258.lmi2Mat`,
    `Papers.arxiv_2211_11258.lmi3Mat`, `Papers.arxiv_2211_11258.observerJ`,
    `Papers.arxiv_2211_11258.observerL`, `Papers.arxiv_2211_11258.IsObserverSDPFeasible`.
  - Eq. `(13)` (`arXiv_-_01Apr23.tex:428-440`) and Theorem 5.1 (`arXiv_-_01Apr23.tex:419-425`):
    `Papers.arxiv_2211_11258.observerEta`, `Papers.arxiv_2211_11258.sub_eq_observerEta_sub`,
    `Papers.arxiv_2211_11258.hasDerivWithinAt_observerEta`,
    `Papers.arxiv_2211_11258.observer_iss_error_bound`,
    `Papers.arxiv_2211_11258.observer_iss_error_bound_fixed_t0`,
    `Papers.arxiv_2211_11258.observer_asymptotic_convergence`.

## Formalization Notes

1. Eq. `(12b)` (`arXiv_-_01Apr23.tex:398-401`) prints the `(2,1)` block as `G^\T (P - R \hat{C})^\T`
   instead of `\hat{G}^\T (P - R \hat{C})^\T` (and line 437 prints `N G \tilde{f}` instead of
   `N \hat{G} \tilde{f}`); `Papers.arxiv_2211_11258.lmi1Mat` uses `\hat{G}` for symmetry and
   dimension compatibility with the `(1,2)` block `(P - R \hat{C}) \hat{G}` (see
   `Papers.arxiv_2211_11258.exists_not_isSymm_lmi1Mat_unhatted`).
2. Theorem 5.1 assumes `(2)` only on `H '' \mathcal{X}`, whereas the observer evaluates
   `f(q(t), \bar{u}(t))` outside `H '' \mathcal{X}`; Theorem 5.1 is proved under
   `Papers.arxiv_2211_11258.IsGlobalFirstArgLipschitz` (plus a local-domain corollary under
   `Papers.arxiv_2211_11258.IsOutputLipschitzOn` when `x(t)` and a preimage of `q(t)` remain in
   `X_dom`, and counterexample
   `Papers.arxiv_2211_11258.exists_counterexample_local_lipschitz_theorem1`).
3. Theorem 5.1 (`arXiv_-_01Apr23.tex:422-424`) writes `\beta(\|x(t_0) - \hat{x}(t_0)\|, t_1)`
   instead of `t_1 - t_0`; both the uniform `t_1 - t_0` bound and the fixed-`t_0` `t_1`-argument
   bound are proved (see `Papers.arxiv_2211_11258.not_uniform_beta_t1_theorem1`), together with
   explicit regularity `ContinuousOn v (Icc t₀ t₁)` and `MemLp w ∞` for the `L^∞` endpoint
   bounds (see `Papers.arxiv_2211_11258.exists_counterexample_discontinuous_noise_theorem1`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2211_11258

/-! ### 1. Linear-Algebra and Calculus Helpers -/

section Helpers

private lemma inner_eq_dot {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma norm_sq_eq_dot {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot]

private lemma toEucl_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.mulVec_mulVec]

private lemma toEucl_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  ext i; simp

private lemma toEucl_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  simp [map_add]

private lemma toEucl_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  simp [map_sub]

private lemma hasDerivWithinAt_toEucl {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x' : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun u ↦ M.toEuclideanLin (x u)) (M.toEuclideanLin x') s t :=
  M.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hx

private lemma hasDerivWithinAt_dot_mulVec {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) {η : ℝ → EuclideanSpace ℝ (Fin n)} {η' : EuclideanSpace ℝ (Fin n)}
    {s : Set ℝ} {t : ℝ} (hη : HasDerivWithinAt η η' s t) :
    HasDerivWithinAt (fun u ↦ (η u).ofLp ⬝ᵥ P *ᵥ (η u).ofLp)
      (2 * ((η t).ofLp ⬝ᵥ P *ᵥ η'.ofLp)) s t := by
  have hi : (fun u ↦ (η u).ofLp ⬝ᵥ P *ᵥ (η u).ofLp) =
      fun u ↦ ⟪η u, P.toEuclideanLin (η u)⟫_ℝ :=
    funext fun u ↦ (inner_eq_dot (η u) (P.toEuclideanLin (η u))).symm
  rw [hi]
  refine (HasDerivWithinAt.inner ℝ hη (hasDerivWithinAt_toEucl P hη)).congr_deriv ?_
  rw [inner_eq_dot, inner_eq_dot]
  change (η t).ofLp ⬝ᵥ P *ᵥ η'.ofLp + η'.ofLp ⬝ᵥ P *ᵥ (η t).ofLp = _
  rw [hP.dotProduct_mulVec_comm, two_mul]

private lemma fromBlocks_dot_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (x : m → ℝ) (y : n → ℝ) :
    (Sum.elim x y) ⬝ᵥ (Matrix.fromBlocks A B C D) *ᵥ (Sum.elim x y) =
      x ⬝ᵥ A *ᵥ x + x ⬝ᵥ B *ᵥ y + y ⬝ᵥ C *ᵥ x + y ⬝ᵥ D *ᵥ y := by
  simp only [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]; ring

private lemma exists_pos_quad_lb {ι : Type*} [Fintype ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) :
    ∃ c > (0 : ℝ), ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
  classical
  let q : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪x, M.toEuclideanLin.toContinuousLinearMap x⟫_ℝ
  have hq : ∀ x : EuclideanSpace ℝ ι, q x = x.ofLp ⬝ᵥ M *ᵥ x.ofLp :=
    fun x ↦ by simp [q, inner_eq_dot]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn
    ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp⟩
    (Continuous.inner (𝕜 := ℝ) continuous_id
      M.toEuclideanLin.toContinuousLinearMap.continuous).continuousOn
  have hx₀_ne : x₀.ofLp ≠ 0 := fun hz ↦ by
    have h1 : ‖x₀‖ = 1 := by simpa using hx₀_mem
    have h0 : x₀ = 0 := (WithLp.ofLp_injective 2) hz
    rw [h0, norm_zero] at h1; norm_num at h1
  refine ⟨q x₀, by rw [hq]; simpa [star_trivial] using hM.dotProduct_mulVec_pos hx₀_ne, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp [hq]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hmin : q x₀ ≤ q ((‖x‖⁻¹) • x) := hx₀_min (by simp [norm_smul, hx_pos.ne'])
    have hqu : q ((‖x‖⁻¹) • x) = (‖x‖ ^ 2)⁻¹ * q x := by
      rw [hq, hq]
      change ((‖x‖⁻¹) • x.ofLp) ⬝ᵥ M *ᵥ ((‖x‖⁻¹) • x.ofLp) = (‖x‖ ^ 2)⁻¹ * (x.ofLp ⬝ᵥ M *ᵥ x.ofLp)
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
    rw [hqu] at hmin
    have hsc := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖x‖)
    have hcan : ((‖x‖ ^ 2)⁻¹ * q x) * ‖x‖ ^ 2 = q x := by field_simp [hx_pos.ne']
    rw [hcan] at hsc; simpa only [hq] using hsc

private lemma dot_mulVec_le_opNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ⬝ᵥ M *ᵥ x.ofLp ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ ^ 2 := by
  rw [← inner_eq_dot]
  calc ⟪x, M.toEuclideanLin x⟫_ℝ ≤ ‖x‖ * ‖M.toEuclideanLin x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖) := by
        gcongr; exact M.toEuclideanLin.toContinuousLinearMap.le_opNorm x
    _ = ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ ^ 2 := by ring

private lemma ae_affine_exp_comparison {t₀ t₁ γ c : ℝ} (ht₀₁ : t₀ < t₁) (hγ : 0 < γ)
    {V V' : ℝ → ℝ} (hV_cont : ContinuousOn V (Icc t₀ t₁))
    (hV_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt V (V' t) (Icc t₀ t₁) t)
    (hV_ae : ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), V' t ≤ -γ * V t + c)
    (hV'_bdd : ∃ B : ℝ, ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), ‖V' t‖ ≤ B) :
    V t₁ ≤ V t₀ * Real.exp (-γ * (t₁ - t₀)) + (c / γ) * (1 - Real.exp (-γ * (t₁ - t₀))) := by
  let W := fun s ↦ Real.exp (γ * s) * V s
  let W' := fun s ↦ Real.exp (γ * s) * (γ * V s + V' s)
  have hW_deriv : ∀ t ∈ Ioo t₀ t₁, HasDerivAt W (W' t) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (γ * s)) (γ * Real.exp (γ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul γ).exp
    exact (hexp.mul ((hV_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2))).congr_deriv (by dsimp only [W']; ring)
  have hIoo_ae : ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), t ∈ Ioo t₀ t₁ := by
    have hsub : Icc t₀ t₁ \ Ioo t₀ t₁ ⊆ ({t₀, t₁} : Set ℝ) := fun s hs ↦ by
      rcases hs.1.1.eq_or_lt with rfl | hgt; · exact Or.inl rfl
      rcases hs.1.2.eq_or_lt with rfl | hlt; · exact Or.inr rfl
      exact False.elim (hs.2 ⟨hgt, hlt⟩)
    have hnull := measure_mono_null hsub
      ((Set.toFinite ({t₀, t₁} : Set ℝ)).countable.measure_zero volume)
    exact (ae_restrict_iff' measurableSet_Icc).mpr <| by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht hi; by_contra hn; exact ht ⟨hi, hn⟩
  obtain ⟨B_V', hB_V'⟩ := hV'_bdd
  obtain ⟨B_V, hB_V⟩ := isCompact_Icc.exists_bound_of_continuousOn hV_cont
  have hW_int : IntervalIntegrable (deriv W) volume t₀ t₁ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht₀₁.le]
    refine IntegrableOn.of_bound measure_Icc_lt_top (aestronglyMeasurable_deriv W _)
      (Real.exp (|γ| * max |t₀| |t₁|) * (|γ| * B_V + B_V')) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hIoo_ae, hB_V'] with t hti hto hV't
    rw [(hW_deriv t hto).deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hBe : Real.exp (γ * t) ≤ Real.exp (|γ| * max |t₀| |t₁|) := Real.exp_le_exp.mpr <| by
      have ha : |t| ≤ max |t₀| |t₁| := abs_le.mpr
        ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le t₀).trans hti.1),
          hti.2.trans ((le_abs_self t₁).trans (le_max_right _ _))⟩
      calc γ * t ≤ |γ * t| := le_abs_self _
        _ = |γ| * |t| := abs_mul γ t
        _ ≤ |γ| * max |t₀| |t₁| := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    have hs : |γ * V t + V' t| ≤ |γ| * B_V + B_V' := by
      have hVb : |V t| ≤ B_V := by simpa [Real.norm_eq_abs] using hB_V t hti
      calc |γ * V t + V' t| ≤ |γ * V t| + |V' t| := abs_add_le _ _
        _ = |γ| * |V t| + |V' t| := by rw [abs_mul]
        _ ≤ |γ| * B_V + B_V' := by gcongr; simpa [Real.norm_eq_abs] using hV't
    exact mul_le_mul hBe hs (abs_nonneg _) (Real.exp_pos _).le
  have hftc : ∫ t in t₀..t₁, deriv W t = W t₁ - W t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀₁.le
      ((Continuous.continuousOn (by fun_prop)).mul hV_cont)
      (fun t ht ↦ (hW_deriv t ht).deriv ▸ hW_deriv t ht) hW_int
  have hmono := Measure.restrict_mono (Ioc_subset_Icc_self (a := t₀) (b := t₁))
    (le_rfl : volume ≤ volume)
  have hW_le : ∀ᵐ t ∂(volume.restrict (Ioc t₀ t₁)), deriv W t ≤ c * Real.exp (γ * t) := by
    filter_upwards [ae_mono hmono hIoo_ae, ae_mono hmono hV_ae] with t hto hae
    rw [(hW_deriv t hto).deriv]; dsimp only [W']
    exact (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hRHS_int : IntervalIntegrable (fun t ↦ c * Real.exp (γ * t)) volume t₀ t₁ :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hRHS_eq : ∫ t in t₀..t₁, c * Real.exp (γ * t) =
      (c / γ) * Real.exp (γ * t₁) - (c / γ) * Real.exp (γ * t₀) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ (c / γ) * Real.exp (γ * s))
      (fun t _ ↦ ?_) hRHS_int
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (γ * s)) (γ * Real.exp (γ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul γ).exp
    exact (hexp.const_mul (c / γ)).congr_deriv (by field_simp [hγ.ne'])
  have hmono_int : ∫ t in t₀..t₁, deriv W t ≤ ∫ t in t₀..t₁, c * Real.exp (γ * t) := by
    rw [intervalIntegral.integral_of_le ht₀₁.le, intervalIntegral.integral_of_le ht₀₁.le]
    exact integral_mono_ae hW_int.1 hRHS_int.1 hW_le
  rw [hftc, hRHS_eq] at hmono_int
  have hsc := mul_le_mul_of_nonneg_left (show W t₁ ≤ W t₀ + (c / γ) * Real.exp (γ * t₁) -
    (c / γ) * Real.exp (γ * t₀) by linarith) (Real.exp_pos (-γ * t₁)).le
  have hl : Real.exp (-γ * t₁) * W t₁ = V t₁ := by
    dsimp only [W]; rw [← mul_assoc, ← Real.exp_add, show -γ * t₁ + γ * t₁ = 0 by ring,
      Real.exp_zero, one_mul]
  have hr1 : Real.exp (-γ * t₁) * W t₀ = V t₀ * Real.exp (-γ * (t₁ - t₀)) := by
    dsimp only [W]; rw [← mul_assoc, ← Real.exp_add, show -γ * t₁ + γ * t₀ = -γ * (t₁ - t₀) by ring,
      mul_comm]
  have hr2 : Real.exp (-γ * t₁) * ((c / γ) * Real.exp (γ * t₁)) = c / γ := by
    rw [mul_left_comm, ← Real.exp_add, show -γ * t₁ + γ * t₁ = 0 by ring, Real.exp_zero, mul_one]
  have hr3 : Real.exp (-γ * t₁) * ((c / γ) * Real.exp (γ * t₀)) =
      (c / γ) * Real.exp (-γ * (t₁ - t₀)) := by
    rw [mul_left_comm, ← Real.exp_add, show -γ * t₁ + γ * t₀ = -γ * (t₁ - t₀) by ring]
  rw [hl, mul_sub, mul_add, hr1, hr2, hr3] at hsc; linarith

end Helpers

/-! ### 2. Uncertain Nonlinear Epidemic System `(10)` -/

section UncertainSystem

/-- Trajectory of the uncertain nonlinear system `(10)`. -/
def IsUncertainTrajectoryOn {nx nf nH ny nu : ℕ}
    (Ahat : Matrix (Fin nx) (Fin nx) ℝ) (Ghat : Matrix (Fin nx) (Fin nf) ℝ)
    (Chat : Matrix (Fin ny) (Fin nx) ℝ) (H : Matrix (Fin nH) (Fin nx) ℝ)
    (f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf))
    (uBar : ℝ → EuclideanSpace ℝ (Fin nu)) (w : ℝ → EuclideanSpace ℝ (Fin nx))
    (v : ℝ → EuclideanSpace ℝ (Fin ny)) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (yBar : ℝ → EuclideanSpace ℝ (Fin ny)) (t₀ t₁ : ℝ) : Prop :=
  ContinuousOn x (Icc t₀ t₁) ∧
    (∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (Ahat.toEuclideanLin (x t) +
      Ghat.toEuclideanLin (f (H.toEuclideanLin (x t)) (uBar t)) + w t) (Icc t₀ t₁) t) ∧
    (∀ t ∈ Icc t₀ t₁, yBar t = Chat.toEuclideanLin (x t) + v t)

/-- Definitional characterization of `Papers.arxiv_2211_11258.IsUncertainTrajectoryOn`. -/
@[grind =]
theorem isUncertainTrajectoryOn_iff {nx nf nH ny nu : ℕ}
    {Ahat : Matrix (Fin nx) (Fin nx) ℝ} {Ghat : Matrix (Fin nx) (Fin nf) ℝ}
    {Chat : Matrix (Fin ny) (Fin nx) ℝ} {H : Matrix (Fin nH) (Fin nx) ℝ}
    {f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf)}
    {uBar : ℝ → EuclideanSpace ℝ (Fin nu)} {w : ℝ → EuclideanSpace ℝ (Fin nx)}
    {v : ℝ → EuclideanSpace ℝ (Fin ny)} {x : ℝ → EuclideanSpace ℝ (Fin nx)}
    {yBar : ℝ → EuclideanSpace ℝ (Fin ny)} {t₀ t₁ : ℝ} :
    IsUncertainTrajectoryOn Ahat Ghat Chat H f uBar w v x yBar t₀ t₁ ↔
      ContinuousOn x (Icc t₀ t₁) ∧
        (∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (Ahat.toEuclideanLin (x t) +
          Ghat.toEuclideanLin (f (H.toEuclideanLin (x t)) (uBar t)) + w t) (Icc t₀ t₁) t) ∧
        (∀ t ∈ Icc t₀ t₁, yBar t = Chat.toEuclideanLin (x t) + v t) := Iff.rfl

/-- Induced model uncertainty
`w(t) = (A - Ahat) x(t) + G f(H x(t), u(t)) - Ghat f(H x(t), uBar(t))`. -/
noncomputable def inducedModelUncertainty {nx nf nH nu : ℕ}
    (A Ahat : Matrix (Fin nx) (Fin nx) ℝ) (G Ghat : Matrix (Fin nx) (Fin nf) ℝ)
    (H : Matrix (Fin nH) (Fin nx) ℝ)
    (f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf))
    (u uBar : ℝ → EuclideanSpace ℝ (Fin nu)) (x : ℝ → EuclideanSpace ℝ (Fin nx)) (t : ℝ) :
    EuclideanSpace ℝ (Fin nx) :=
  (A - Ahat).toEuclideanLin (x t) + G.toEuclideanLin (f (H.toEuclideanLin (x t)) (u t)) -
    Ghat.toEuclideanLin (f (H.toEuclideanLin (x t)) (uBar t))

/-- Evaluation lemma for `Papers.arxiv_2211_11258.inducedModelUncertainty`. -/
@[simp, grind =]
theorem inducedModelUncertainty_apply {nx nf nH nu : ℕ}
    (A Ahat : Matrix (Fin nx) (Fin nx) ℝ) (G Ghat : Matrix (Fin nx) (Fin nf) ℝ)
    (H : Matrix (Fin nH) (Fin nx) ℝ)
    (f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf))
    (u uBar : ℝ → EuclideanSpace ℝ (Fin nu)) (x : ℝ → EuclideanSpace ℝ (Fin nx)) (t : ℝ) :
    inducedModelUncertainty A Ahat G Ghat H f u uBar x t =
      (A - Ahat).toEuclideanLin (x t) + G.toEuclideanLin (f (H.toEuclideanLin (x t)) (u t)) -
        Ghat.toEuclideanLin (f (H.toEuclideanLin (x t)) (uBar t)) := by rfl

/-- Induced measurement noise `v(t) = (C - Chat) x(t) + δy(t)`. -/
noncomputable def inducedMeasurementNoise {nx ny : ℕ}
    (C Chat : Matrix (Fin ny) (Fin nx) ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (δy : ℝ → EuclideanSpace ℝ (Fin ny)) (t : ℝ) : EuclideanSpace ℝ (Fin ny) :=
  (C - Chat).toEuclideanLin (x t) + δy t

/-- Evaluation lemma for `Papers.arxiv_2211_11258.inducedMeasurementNoise`. -/
@[simp, grind =]
theorem inducedMeasurementNoise_apply {nx ny : ℕ}
    (C Chat : Matrix (Fin ny) (Fin nx) ℝ) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (δy : ℝ → EuclideanSpace ℝ (Fin ny)) (t : ℝ) :
    inducedMeasurementNoise C Chat x δy t = (C - Chat).toEuclideanLin (x t) + δy t := by rfl

section UncertainBridge

variable {nx nf nH ny nu : ℕ} {A Ahat : Matrix (Fin nx) (Fin nx) ℝ}
  {G Ghat : Matrix (Fin nx) (Fin nf) ℝ} {C Chat : Matrix (Fin ny) (Fin nx) ℝ}
  {H : Matrix (Fin nH) (Fin nx) ℝ}
  {f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf)}
  {u δu uBar : ℝ → EuclideanSpace ℝ (Fin nu)} {x : ℝ → EuclideanSpace ℝ (Fin nx)}
  {y δy yBar : ℝ → EuclideanSpace ℝ (Fin ny)} {t₀ t₁ : ℝ}

/-- **Exact algebraic bridge from `(1)` + `(4)` to `(10)`**. -/
theorem isUncertainTrajectoryOn_of_isSystemTrajectoryOn
    (hsys : IsSystemTrajectoryOn A G C H f rfl u x y t₀ t₁)
    (hdata : IsInputOutputDataOn u δu uBar y δy yBar t₀ t₁) :
    IsUncertainTrajectoryOn Ahat Ghat Chat H f uBar
      (inducedModelUncertainty A Ahat G Ghat H f u uBar x)
      (inducedMeasurementNoise C Chat x δy) x yBar t₀ t₁ := by
  rw [isSystemTrajectoryOn_iff] at hsys; rw [isInputOutputDataOn_iff] at hdata
  refine ⟨hsys.1, fun t ht ↦ (hsys.2.1 t ht).congr_deriv ?_, fun t ht ↦ ?_⟩
  · rw [inducedModelUncertainty_apply, toEucl_sub]; abel
  · rw [hdata.2 t ht, hsys.2.2 t ht, inducedMeasurementNoise_apply, toEucl_sub]; abel

/-- **Zero-uncertainty specialization** on `[t₀, t₁]`. -/
theorem inducedUncertainties_eq_zero_of_exact
    (hA : Ahat = A) (hG : Ghat = G) (hC : Chat = C)
    (hdata : IsInputOutputDataOn u δu uBar y δy yBar t₀ t₁)
    (hδu : ∀ t ∈ Icc t₀ t₁, δu t = 0) (hδy : ∀ t ∈ Icc t₀ t₁, δy t = 0) :
    (∀ t ∈ Icc t₀ t₁, inducedModelUncertainty A Ahat G Ghat H f u uBar x t = 0) ∧
      (∀ t ∈ Icc t₀ t₁, inducedMeasurementNoise C Chat x δy t = 0) := by
  rw [isInputOutputDataOn_iff] at hdata
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · subst hA hG; simp [inducedModelUncertainty_apply, hdata.1 t ht, hδu t ht]
  · subst hC; simp [inducedMeasurementNoise_apply, hδy t ht]

/-- Global zero-uncertainty specialization when `uBar = u` and `δy = 0` everywhere. -/
theorem inducedUncertainties_fun_eq_zero_of_exact
    (hA : Ahat = A) (hG : Ghat = G) (hC : Chat = C) (hu : uBar = u) (hδy : δy = 0) :
    inducedModelUncertainty A Ahat G Ghat H f u uBar x = 0 ∧
      inducedMeasurementNoise C Chat x δy = 0 := by
  subst hA hG hC hu hδy
  constructor <;> funext t <;> simp [inducedModelUncertainty_apply, inducedMeasurementNoise_apply]

end UncertainBridge

end UncertainSystem

/-! ### 3. Observer `(11)` and Error System -/

section ObserverDynamics

/-- Observer system matrix `M = Ahat - L * Chat * Ahat - J * Chat` in `(11)`. -/
def observerM {nx ny : ℕ} (Ahat : Matrix (Fin nx) (Fin nx) ℝ)
    (Chat : Matrix (Fin ny) (Fin nx) ℝ) (J L : Matrix (Fin nx) (Fin ny) ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ := Ahat - L * Chat * Ahat - J * Chat

/-- Definitional unfolding of `Papers.arxiv_2211_11258.observerM`. -/
theorem observerM_def {nx ny : ℕ} (Ahat : Matrix (Fin nx) (Fin nx) ℝ)
    (Chat : Matrix (Fin ny) (Fin nx) ℝ) (J L : Matrix (Fin nx) (Fin ny) ℝ) :
    observerM Ahat Chat J L = Ahat - L * Chat * Ahat - J * Chat := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_11258.observerM`. -/
@[simp, grind =]
theorem observerM_apply {nx ny : ℕ} (Ahat : Matrix (Fin nx) (Fin nx) ℝ)
    (Chat : Matrix (Fin ny) (Fin nx) ℝ) (J L : Matrix (Fin nx) (Fin ny) ℝ) (i j : Fin nx) :
    observerM Ahat Chat J L i j = (Ahat - L * Chat * Ahat - J * Chat) i j := by rfl

/-- Observer injection matrix `N = 1 - L * Chat` in `(11)`. -/
def observerN {nx ny : ℕ} (Chat : Matrix (Fin ny) (Fin nx) ℝ)
    (L : Matrix (Fin nx) (Fin ny) ℝ) : Matrix (Fin nx) (Fin nx) ℝ := 1 - L * Chat

/-- Definitional unfolding of `Papers.arxiv_2211_11258.observerN`. -/
theorem observerN_def {nx ny : ℕ} (Chat : Matrix (Fin ny) (Fin nx) ℝ)
    (L : Matrix (Fin nx) (Fin ny) ℝ) : observerN Chat L = 1 - L * Chat := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2211_11258.observerN`. -/
@[simp, grind =]
theorem observerN_apply {nx ny : ℕ} (Chat : Matrix (Fin ny) (Fin nx) ℝ)
    (L : Matrix (Fin nx) (Fin ny) ℝ) (i j : Fin nx) :
    observerN Chat L i j = ((1 : Matrix (Fin nx) (Fin nx) ℝ) - L * Chat) i j := by rfl

/-- Observer nonlinearity argument `q(t) = H xHat + K (yBar - Chat xHat)` in `(11)`. -/
noncomputable def observerQ {nx nH ny : ℕ} (H : Matrix (Fin nH) (Fin nx) ℝ)
    (K : Matrix (Fin nH) (Fin ny) ℝ) (Chat : Matrix (Fin ny) (Fin nx) ℝ)
    (xHat : EuclideanSpace ℝ (Fin nx)) (yBar : EuclideanSpace ℝ (Fin ny)) :
    EuclideanSpace ℝ (Fin nH) :=
  H.toEuclideanLin xHat + K.toEuclideanLin (yBar - Chat.toEuclideanLin xHat)

/-- Evaluation lemma for `Papers.arxiv_2211_11258.observerQ`. -/
@[simp, grind =]
theorem observerQ_apply {nx nH ny : ℕ} (H : Matrix (Fin nH) (Fin nx) ℝ)
    (K : Matrix (Fin nH) (Fin ny) ℝ) (Chat : Matrix (Fin ny) (Fin nx) ℝ)
    (xHat : EuclideanSpace ℝ (Fin nx)) (yBar : EuclideanSpace ℝ (Fin ny)) :
    observerQ H K Chat xHat yBar =
      H.toEuclideanLin xHat + K.toEuclideanLin (yBar - Chat.toEuclideanLin xHat) := by rfl

/-- Trajectory of the robust state observer `(11)`. -/
def IsObserverTrajectoryOn {nx nf nH ny nu : ℕ}
    (Ahat : Matrix (Fin nx) (Fin nx) ℝ) (Ghat : Matrix (Fin nx) (Fin nf) ℝ)
    (Chat : Matrix (Fin ny) (Fin nx) ℝ) (H : Matrix (Fin nH) (Fin nx) ℝ)
    (f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf))
    (J L : Matrix (Fin nx) (Fin ny) ℝ) (K : Matrix (Fin nH) (Fin ny) ℝ)
    (uBar : ℝ → EuclideanSpace ℝ (Fin nu)) (yBar : ℝ → EuclideanSpace ℝ (Fin ny))
    (z xHat : ℝ → EuclideanSpace ℝ (Fin nx)) (yHat : ℝ → EuclideanSpace ℝ (Fin ny))
    (t₀ t₁ : ℝ) : Prop :=
  let M := observerM Ahat Chat J L
  let N := observerN Chat L
  ContinuousOn z (Icc t₀ t₁) ∧
    (∀ t ∈ Icc t₀ t₁, HasDerivWithinAt z (M.toEuclideanLin (z t) +
      (M * L + J).toEuclideanLin (yBar t) +
      (N * Ghat).toEuclideanLin (f (observerQ H K Chat (xHat t) (yBar t)) (uBar t)))
      (Icc t₀ t₁) t) ∧
    (∀ t ∈ Icc t₀ t₁, xHat t = z t + L.toEuclideanLin (yBar t)) ∧
    (∀ t ∈ Icc t₀ t₁, yHat t = Chat.toEuclideanLin (xHat t))

/-- Definitional characterization of `Papers.arxiv_2211_11258.IsObserverTrajectoryOn`. -/
@[grind =]
theorem isObserverTrajectoryOn_iff {nx nf nH ny nu : ℕ}
    {Ahat : Matrix (Fin nx) (Fin nx) ℝ} {Ghat : Matrix (Fin nx) (Fin nf) ℝ}
    {Chat : Matrix (Fin ny) (Fin nx) ℝ} {H : Matrix (Fin nH) (Fin nx) ℝ}
    {f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf)}
    {J L : Matrix (Fin nx) (Fin ny) ℝ} {K : Matrix (Fin nH) (Fin ny) ℝ}
    {uBar : ℝ → EuclideanSpace ℝ (Fin nu)} {yBar : ℝ → EuclideanSpace ℝ (Fin ny)}
    {z xHat : ℝ → EuclideanSpace ℝ (Fin nx)} {yHat : ℝ → EuclideanSpace ℝ (Fin ny)}
    {t₀ t₁ : ℝ} :
    IsObserverTrajectoryOn Ahat Ghat Chat H f J L K uBar yBar z xHat yHat t₀ t₁ ↔
      ContinuousOn z (Icc t₀ t₁) ∧
        (∀ t ∈ Icc t₀ t₁, HasDerivWithinAt z ((observerM Ahat Chat J L).toEuclideanLin (z t) +
          (observerM Ahat Chat J L * L + J).toEuclideanLin (yBar t) +
          (observerN Chat L * Ghat).toEuclideanLin
            (f (observerQ H K Chat (xHat t) (yBar t)) (uBar t))) (Icc t₀ t₁) t) ∧
        (∀ t ∈ Icc t₀ t₁, xHat t = z t + L.toEuclideanLin (yBar t)) ∧
        (∀ t ∈ Icc t₀ t₁, yHat t = Chat.toEuclideanLin (xHat t)) := Iff.rfl

/-- Auxiliary error state `η(t) = N x(t) - z(t)` from Eq. `(13)`. -/
noncomputable def observerEta {nx ny : ℕ} (Chat : Matrix (Fin ny) (Fin nx) ℝ)
    (L : Matrix (Fin nx) (Fin ny) ℝ) (x z : ℝ → EuclideanSpace ℝ (Fin nx)) (t : ℝ) :
    EuclideanSpace ℝ (Fin nx) := (observerN Chat L).toEuclideanLin (x t) - z t

/-- Evaluation lemma for `Papers.arxiv_2211_11258.observerEta`. -/
@[simp, grind =]
theorem observerEta_apply {nx ny : ℕ} (Chat : Matrix (Fin ny) (Fin nx) ℝ)
    (L : Matrix (Fin nx) (Fin ny) ℝ) (x z : ℝ → EuclideanSpace ℝ (Fin nx)) (t : ℝ) :
    observerEta Chat L x z t = (observerN Chat L).toEuclideanLin (x t) - z t := by rfl

section ErrorDynamicsAPI

variable {nx nf nH ny nu : ℕ}
  {Ahat : Matrix (Fin nx) (Fin nx) ℝ} {Ghat : Matrix (Fin nx) (Fin nf) ℝ}
  {Chat : Matrix (Fin ny) (Fin nx) ℝ} {H : Matrix (Fin nH) (Fin nx) ℝ}
  {f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf)}
  {J L : Matrix (Fin nx) (Fin ny) ℝ} {K : Matrix (Fin nH) (Fin ny) ℝ}
  {uBar : ℝ → EuclideanSpace ℝ (Fin nu)} {w : ℝ → EuclideanSpace ℝ (Fin nx)}
  {v : ℝ → EuclideanSpace ℝ (Fin ny)} {x z xHat : ℝ → EuclideanSpace ℝ (Fin nx)}
  {yBar yHat : ℝ → EuclideanSpace ℝ (Fin ny)} {t₀ t₁ : ℝ}

/-- Estimation error decomposition `(13)`: `x(t) - xHat(t) = η(t) - L v(t)`. -/
theorem sub_eq_observerEta_sub
    (hunc : IsUncertainTrajectoryOn Ahat Ghat Chat H f uBar w v x yBar t₀ t₁)
    (hobs : IsObserverTrajectoryOn Ahat Ghat Chat H f J L K uBar yBar z xHat yHat t₀ t₁)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    x t - xHat t = observerEta Chat L x z t - L.toEuclideanLin (v t) := by
  rw [isUncertainTrajectoryOn_iff] at hunc; rw [isObserverTrajectoryOn_iff] at hobs
  rw [hobs.2.2.1 t ht, hunc.2.2 t ht, observerEta_apply, observerN_def, toEucl_sub,
    toEucl_one, toEucl_mul, map_add]
  abel

/-- Difference in the nonlinearity's first argument:
`H x(t) - q(t) = (H - K Chat) (η(t) - L v(t)) - K v(t)`. -/
theorem mulVec_sub_observerQ_eq
    (hunc : IsUncertainTrajectoryOn Ahat Ghat Chat H f uBar w v x yBar t₀ t₁)
    (hobs : IsObserverTrajectoryOn Ahat Ghat Chat H f J L K uBar yBar z xHat yHat t₀ t₁)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    H.toEuclideanLin (x t) - observerQ H K Chat (xHat t) (yBar t) =
      (H - K * Chat).toEuclideanLin (observerEta Chat L x z t - L.toEuclideanLin (v t)) -
        K.toEuclideanLin (v t) := by
  have hyBar : yBar t = Chat.toEuclideanLin (x t) + v t := by
    rw [isUncertainTrajectoryOn_iff] at hunc; exact hunc.2.2 t ht
  rw [observerQ_apply, hyBar, toEucl_sub, toEucl_mul, ← sub_eq_observerEta_sub hunc hobs ht]
  simp only [map_add, map_sub]; abel

/-- **Error dynamics ODE** for `η(t) = N x(t) - z(t)` on `[t₀, t₁]`. -/
theorem hasDerivWithinAt_observerEta
    (hunc : IsUncertainTrajectoryOn Ahat Ghat Chat H f uBar w v x yBar t₀ t₁)
    (hobs : IsObserverTrajectoryOn Ahat Ghat Chat H f J L K uBar yBar z xHat yHat t₀ t₁)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    HasDerivWithinAt (observerEta Chat L x z)
      ((observerM Ahat Chat J L).toEuclideanLin (observerEta Chat L x z t) +
        (observerN Chat L * Ghat).toEuclideanLin (f (H.toEuclideanLin (x t)) (uBar t) -
          f (observerQ H K Chat (xHat t) (yBar t)) (uBar t)) +
        (observerN Chat L).toEuclideanLin (w t) -
        (observerM Ahat Chat J L * L + J).toEuclideanLin (v t)) (Icc t₀ t₁) t := by
  rw [isUncertainTrajectoryOn_iff] at hunc; rw [isObserverTrajectoryOn_iff] at hobs
  have hsub : HasDerivWithinAt (observerEta Chat L x z)
      ((observerN Chat L).toEuclideanLin (Ahat.toEuclideanLin (x t) +
        Ghat.toEuclideanLin (f (H.toEuclideanLin (x t)) (uBar t)) + w t) -
        ((observerM Ahat Chat J L).toEuclideanLin (z t) +
          (observerM Ahat Chat J L * L + J).toEuclideanLin (yBar t) +
          (observerN Chat L * Ghat).toEuclideanLin
            (f (observerQ H K Chat (xHat t) (yBar t)) (uBar t)))) (Icc t₀ t₁) t :=
    (hasDerivWithinAt_toEucl (observerN Chat L) (hunc.2.1 t ht)).sub (hobs.2.1 t ht)
  refine hsub.congr_deriv ?_
  have hmat :
      observerM Ahat Chat J L * observerN Chat L + (observerM Ahat Chat J L * L + J) * Chat =
        observerN Chat L * Ahat := by
    rw [observerM_def, observerN_def]
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc]; abel
  have hmat_x : (observerM Ahat Chat J L).toEuclideanLin ((observerN Chat L).toEuclideanLin (x t)) +
      (observerM Ahat Chat J L * L + J).toEuclideanLin (Chat.toEuclideanLin (x t)) =
      (observerN Chat L).toEuclideanLin (Ahat.toEuclideanLin (x t)) := by
    rw [← toEucl_mul, ← toEucl_mul, ← toEucl_add, hmat, toEucl_mul]
  rw [hunc.2.2 t ht, observerEta_apply]
  simp only [map_add, map_sub, toEucl_mul] at hmat_x ⊢
  rw [← hmat_x]; abel

end ErrorDynamicsAPI

end ObserverDynamics

/-! ### 4. Semidefinite Program `(12)` and LMI Quadratic Bounds -/

section ObserverSDP

/-- First LMI block matrix in `(12b)`. -/
def lmi1Mat {nx nf ny : ℕ} (Ahat : Matrix (Fin nx) (Fin nx) ℝ)
    (Ghat : Matrix (Fin nx) (Fin nf) ℝ) (Chat : Matrix (Fin ny) (Fin nx) ℝ)
    (P Q : Matrix (Fin nx) (Fin nx) ℝ) (R S : Matrix (Fin nx) (Fin ny) ℝ) :
    Matrix (Fin nx ⊕ Fin nf) (Fin nx ⊕ Fin nf) ℝ :=
  Matrix.fromBlocks (symPart (P * Ahat - R * Chat * Ahat - S * Chat) + Q)
    ((P - R * Chat) * Ghat) (((P - R * Chat) * Ghat)ᵀ) (-1)

/-- Definitional unfolding of `Papers.arxiv_2211_11258.lmi1Mat`. -/
theorem lmi1Mat_def {nx nf ny : ℕ} (Ahat : Matrix (Fin nx) (Fin nx) ℝ)
    (Ghat : Matrix (Fin nx) (Fin nf) ℝ) (Chat : Matrix (Fin ny) (Fin nx) ℝ)
    (P Q : Matrix (Fin nx) (Fin nx) ℝ) (R S : Matrix (Fin nx) (Fin ny) ℝ) :
    lmi1Mat Ahat Ghat Chat P Q R S =
      Matrix.fromBlocks (symPart (P * Ahat - R * Chat * Ahat - S * Chat) + Q)
        ((P - R * Chat) * Ghat) (((P - R * Chat) * Ghat)ᵀ) (-1) := by rfl

/-- Symmetry of `Papers.arxiv_2211_11258.lmi1Mat` whenever `Q` is symmetric. -/
theorem isSymm_lmi1Mat {nx nf ny : ℕ} (Ahat : Matrix (Fin nx) (Fin nx) ℝ)
    (Ghat : Matrix (Fin nx) (Fin nf) ℝ) (Chat : Matrix (Fin ny) (Fin nx) ℝ)
    (P : Matrix (Fin nx) (Fin nx) ℝ) {Q : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.IsSymm)
    (R S : Matrix (Fin nx) (Fin ny) ℝ) : (lmi1Mat Ahat Ghat Chat P Q R S).IsSymm :=
  Matrix.IsSymm.fromBlocks ((isSymm_symPart _).add hQ) rfl Matrix.isSymm_one.neg

/-- **Counterexample to the unhatted `(2,1)` block in Eq. `(12b)`** (`arXiv_-_01Apr23.tex:400`):
using `Gᵀ * (P - R * Chat)ᵀ` in place of `Ghatᵀ * (P - R * Chat)ᵀ` yields a non-symmetric matrix
when `(P - R * Chat) * G ≠ (P - R * Chat) * Ghat`. -/
theorem exists_not_isSymm_lmi1Mat_unhatted :
    ∃ (Ahat G Ghat Chat P Q R S : Matrix (Fin 1) (Fin 1) ℝ),
      ¬ (Matrix.fromBlocks (symPart (P * Ahat - R * Chat * Ahat - S * Chat) + Q)
          ((P - R * Chat) * Ghat) (Gᵀ * (P - R * Chat)ᵀ) (-1)).IsSymm := by
  refine ⟨0, 1, 0, 0, 1, 1, 0, 0, fun h ↦ ?_⟩
  have h12 := congrFun (congrFun h.eq (Sum.inl 0)) (Sum.inr 0)
  norm_num at h12

/-- Second LMI block matrix in `(12c)`. -/
noncomputable def lmi2Mat {nx nH ny : ℕ} (Chat : Matrix (Fin ny) (Fin nx) ℝ)
    (H : Matrix (Fin nH) (Fin nx) ℝ) (K : Matrix (Fin nH) (Fin ny) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (ℓ : ℝ) : Matrix (Fin nx ⊕ Fin nH) (Fin nx ⊕ Fin nH) ℝ :=
  Matrix.fromBlocks (-Q) ((H - K * Chat)ᵀ) (H - K * Chat)
    (-(1 / ℓ ^ 2) • (1 : Matrix (Fin nH) (Fin nH) ℝ))

/-- Definitional unfolding of `Papers.arxiv_2211_11258.lmi2Mat`. -/
theorem lmi2Mat_def {nx nH ny : ℕ} (Chat : Matrix (Fin ny) (Fin nx) ℝ)
    (H : Matrix (Fin nH) (Fin nx) ℝ) (K : Matrix (Fin nH) (Fin ny) ℝ)
    (Q : Matrix (Fin nx) (Fin nx) ℝ) (ℓ : ℝ) :
    lmi2Mat Chat H K Q ℓ = Matrix.fromBlocks (-Q) ((H - K * Chat)ᵀ) (H - K * Chat)
      (-(1 / ℓ ^ 2) • (1 : Matrix (Fin nH) (Fin nH) ℝ)) := by rfl

/-- Symmetry of `Papers.arxiv_2211_11258.lmi2Mat` whenever `Q` is symmetric. -/
theorem isSymm_lmi2Mat {nx nH ny : ℕ} (Chat : Matrix (Fin ny) (Fin nx) ℝ)
    (H : Matrix (Fin nH) (Fin nx) ℝ) (K : Matrix (Fin nH) (Fin ny) ℝ)
    {Q : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.IsSymm) (ℓ : ℝ) : (lmi2Mat Chat H K Q ℓ).IsSymm :=
  Matrix.IsSymm.fromBlocks hQ.neg (Matrix.transpose_transpose _) (Matrix.isSymm_one.smul _)

/-- Third LMI block matrix in `(12d)`. -/
def lmi3Mat {nx ny : ℕ} (R : Matrix (Fin nx) (Fin ny) ℝ) (μ : ℝ) :
    Matrix (Fin nx ⊕ Fin ny) (Fin nx ⊕ Fin ny) ℝ :=
  Matrix.fromBlocks (-μ • (1 : Matrix (Fin nx) (Fin nx) ℝ)) R (Rᵀ) (-1)

/-- Definitional unfolding of `Papers.arxiv_2211_11258.lmi3Mat`. -/
theorem lmi3Mat_def {nx ny : ℕ} (R : Matrix (Fin nx) (Fin ny) ℝ) (μ : ℝ) :
    lmi3Mat R μ = Matrix.fromBlocks (-μ • (1 : Matrix (Fin nx) (Fin nx) ℝ)) R (Rᵀ) (-1) := by rfl

/-- Symmetry of `Papers.arxiv_2211_11258.lmi3Mat`. -/
theorem isSymm_lmi3Mat {nx ny : ℕ} (R : Matrix (Fin nx) (Fin ny) ℝ) (μ : ℝ) :
    (lmi3Mat R μ).IsSymm :=
  Matrix.IsSymm.fromBlocks (Matrix.isSymm_one.smul _) rfl Matrix.isSymm_one.neg

/-- Observer gain `J = P⁻¹ * S` recovered from `(P, S)` in `(12)`. -/
noncomputable def observerJ {nx ny : ℕ} (P : Matrix (Fin nx) (Fin nx) ℝ)
    (S : Matrix (Fin nx) (Fin ny) ℝ) : Matrix (Fin nx) (Fin ny) ℝ := P⁻¹ * S

/-- Definitional unfolding of `Papers.arxiv_2211_11258.observerJ`. -/
theorem observerJ_def {nx ny : ℕ} (P : Matrix (Fin nx) (Fin nx) ℝ)
    (S : Matrix (Fin nx) (Fin ny) ℝ) : observerJ P S = P⁻¹ * S := by rfl

/-- Observer gain `L = P⁻¹ * R` recovered from `(P, R)` in `(12)`. -/
noncomputable def observerL {nx ny : ℕ} (P : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nx) (Fin ny) ℝ) : Matrix (Fin nx) (Fin ny) ℝ := P⁻¹ * R

/-- Definitional unfolding of `Papers.arxiv_2211_11258.observerL`. -/
theorem observerL_def {nx ny : ℕ} (P : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nx) (Fin ny) ℝ) : observerL P R = P⁻¹ * R := by rfl

/-- Feasibility of the observer synthesis SDP `(12)`. -/
def IsObserverSDPFeasible {nx nf nH ny : ℕ} (Ahat : Matrix (Fin nx) (Fin nx) ℝ)
    (Ghat : Matrix (Fin nx) (Fin nf) ℝ) (Chat : Matrix (Fin ny) (Fin nx) ℝ)
    (H : Matrix (Fin nH) (Fin nx) ℝ) (ℓ : ℝ) (P Q : Matrix (Fin nx) (Fin nx) ℝ)
    (R S : Matrix (Fin nx) (Fin ny) ℝ) (K : Matrix (Fin nH) (Fin ny) ℝ) (μ : ℝ) : Prop :=
  0 < ℓ ∧ P.PosDef ∧ Q.PosDef ∧ (-lmi1Mat Ahat Ghat Chat P Q R S).PosDef ∧
    (-lmi2Mat Chat H K Q ℓ).PosSemidef ∧ (-lmi3Mat R μ).PosSemidef

/-- Definitional characterization of `Papers.arxiv_2211_11258.IsObserverSDPFeasible`. -/
@[grind =]
theorem isObserverSDPFeasible_iff {nx nf nH ny : ℕ} {Ahat : Matrix (Fin nx) (Fin nx) ℝ}
    {Ghat : Matrix (Fin nx) (Fin nf) ℝ} {Chat : Matrix (Fin ny) (Fin nx) ℝ}
    {H : Matrix (Fin nH) (Fin nx) ℝ} {ℓ : ℝ} {P Q : Matrix (Fin nx) (Fin nx) ℝ}
    {R S : Matrix (Fin nx) (Fin ny) ℝ} {K : Matrix (Fin nH) (Fin ny) ℝ} {μ : ℝ} :
    IsObserverSDPFeasible Ahat Ghat Chat H ℓ P Q R S K μ ↔
      0 < ℓ ∧ P.PosDef ∧ Q.PosDef ∧ (-lmi1Mat Ahat Ghat Chat P Q R S).PosDef ∧
        (-lmi2Mat Chat H K Q ℓ).PosSemidef ∧ (-lmi3Mat R μ).PosSemidef := Iff.rfl

/-- `P * observerJ P S = S` when `P` is positive definite. -/
theorem mul_observerJ_eq {nx ny : ℕ} {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosDef)
    (S : Matrix (Fin nx) (Fin ny) ℝ) : P * observerJ P S = S :=
  Matrix.mul_nonsing_inv_cancel_left P S (isUnit_iff_ne_zero.mpr hP.det_pos.ne')

/-- `P * observerL P R = R` when `P` is positive definite. -/
theorem mul_observerL_eq {nx ny : ℕ} {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosDef)
    (R : Matrix (Fin nx) (Fin ny) ℝ) : P * observerL P R = R :=
  Matrix.mul_nonsing_inv_cancel_left P R (isUnit_iff_ne_zero.mpr hP.det_pos.ne')

/-- `P * observerM Ahat Chat (observerJ P S) (observerL P R) = P Ahat - R Chat Ahat - S Chat`. -/
theorem mul_observerM_eq {nx ny : ℕ} (Ahat : Matrix (Fin nx) (Fin nx) ℝ)
    (Chat : Matrix (Fin ny) (Fin nx) ℝ) {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosDef)
    (R S : Matrix (Fin nx) (Fin ny) ℝ) :
    P * observerM Ahat Chat (observerJ P S) (observerL P R) =
      P * Ahat - R * Chat * Ahat - S * Chat := by
  rw [observerM_def, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_observerL_eq hP R, ← Matrix.mul_assoc, mul_observerJ_eq hP S]

/-- `P * observerN Chat (observerL P R) = P - R * Chat`. -/
theorem mul_observerN_eq {nx ny : ℕ} (Chat : Matrix (Fin ny) (Fin nx) ℝ)
    {P : Matrix (Fin nx) (Fin nx) ℝ} (hP : P.PosDef) (R : Matrix (Fin nx) (Fin ny) ℝ) :
    P * observerN Chat (observerL P R) = P - R * Chat := by
  rw [observerN_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_observerL_eq hP R]

/-- Schur-complement quadratic bound from `(-lmi2Mat Chat H K Q ℓ).PosSemidef`. -/
theorem sq_norm_sub_mul_le_of_lmi2 {nx nH ny : ℕ}
    {Chat : Matrix (Fin ny) (Fin nx) ℝ} {H : Matrix (Fin nH) (Fin nx) ℝ}
    {K : Matrix (Fin nH) (Fin ny) ℝ} {Q : Matrix (Fin nx) (Fin nx) ℝ} {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hlmi2 : (-lmi2Mat Chat H K Q ℓ).PosSemidef)
    (z : EuclideanSpace ℝ (Fin nx)) :
    ℓ ^ 2 * ‖(H - K * Chat).toEuclideanLin z‖ ^ 2 ≤ z.ofLp ⬝ᵥ Q *ᵥ z.ofLp := by
  let B := H - K * Chat; let u := z.ofLp; let y := ℓ ^ 2 • (B *ᵥ u)
  have hneg : -lmi2Mat Chat H K Q ℓ =
      Matrix.fromBlocks Q (-Bᵀ) (-B) ((1 / ℓ ^ 2) • (1 : Matrix (Fin nH) (Fin nH) ℝ)) := by
    rw [lmi2Mat_def, Matrix.fromBlocks_neg, neg_neg, ← neg_smul, neg_neg]
  have hpsd := hlmi2.dotProduct_mulVec_nonneg (Sum.elim u y)
  rw [star_trivial, hneg, fromBlocks_dot_mulVec] at hpsd
  have hc1 : u ⬝ᵥ (-Bᵀ) *ᵥ y = -(y ⬝ᵥ B *ᵥ u) := by
    rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm]
  have hc2 : y ⬝ᵥ (-B) *ᵥ u = -(y ⬝ᵥ B *ᵥ u) := by rw [Matrix.neg_mulVec, dotProduct_neg]
  have hd2 : y ⬝ᵥ ((1 / ℓ ^ 2) • (1 : Matrix (Fin nH) (Fin nH) ℝ)) *ᵥ y =
      (1 / ℓ ^ 2) * (y ⬝ᵥ y) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hyc : y ⬝ᵥ B *ᵥ u = ℓ ^ 2 * ((B *ᵥ u) ⬝ᵥ (B *ᵥ u)) := by
    dsimp only [y]; rw [smul_dotProduct, smul_eq_mul]
  have hysq : y ⬝ᵥ y = ℓ ^ 4 * ((B *ᵥ u) ⬝ᵥ (B *ᵥ u)) := by
    dsimp only [y]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hc1, hc2, hd2, hyc, hysq] at hpsd; rw [norm_sq_eq_dot]
  change ℓ ^ 2 * ((B *ᵥ u) ⬝ᵥ (B *ᵥ u)) ≤ u ⬝ᵥ Q *ᵥ u
  have hsimp : (1 / ℓ ^ 2) * (ℓ ^ 4 * ((B *ᵥ u) ⬝ᵥ (B *ᵥ u))) =
      ℓ ^ 2 * ((B *ᵥ u) ⬝ᵥ (B *ᵥ u)) := by field_simp [hℓ.ne']
  linarith

/-- Nonnegativity `0 ≤ μ` from `(-lmi3Mat R μ).PosSemidef` when `0 < nx`. -/
theorem nonneg_of_lmi3 {nx ny : ℕ} (hnx : 0 < nx) {R : Matrix (Fin nx) (Fin ny) ℝ} {μ : ℝ}
    (hlmi3 : (-lmi3Mat R μ).PosSemidef) : 0 ≤ μ := by
  simpa [lmi3Mat_def] using hlmi3.diag_nonneg (i := Sum.inl ⟨0, hnx⟩)

/-- Quadratic norm bound `‖R.toEuclideanLin v‖ ^ 2 ≤ μ * ‖v‖ ^ 2` from `(-lmi3Mat R μ).PosSemidef`.
-/
theorem sq_norm_mul_le_of_lmi3 {nx ny : ℕ} {R : Matrix (Fin nx) (Fin ny) ℝ} {μ : ℝ}
    (hμ : 0 ≤ μ) (hlmi3 : (-lmi3Mat R μ).PosSemidef) (v : EuclideanSpace ℝ (Fin ny)) :
    ‖R.toEuclideanLin v‖ ^ 2 ≤ μ * ‖v‖ ^ 2 := by
  have hneg : -lmi3Mat R μ =
      Matrix.fromBlocks (μ • (1 : Matrix (Fin nx) (Fin nx) ℝ)) (-R) (-Rᵀ) 1 := by
    rw [lmi3Mat_def, Matrix.fromBlocks_neg, ← neg_smul, neg_neg, neg_neg]
  have hRT : ∀ u : Fin nx → ℝ, (Rᵀ *ᵥ u) ⬝ᵥ (Rᵀ *ᵥ u) ≤ μ * (u ⬝ᵥ u) := fun u ↦ by
    have hpsd := hlmi3.dotProduct_mulVec_nonneg (Sum.elim u (Rᵀ *ᵥ u))
    rw [star_trivial, hneg, fromBlocks_dot_mulVec] at hpsd
    have h1 : u ⬝ᵥ (μ • (1 : Matrix (Fin nx) (Fin nx) ℝ)) *ᵥ u = μ * (u ⬝ᵥ u) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have h2 : u ⬝ᵥ (-R) *ᵥ (Rᵀ *ᵥ u) = -((Rᵀ *ᵥ u) ⬝ᵥ (Rᵀ *ᵥ u)) := by
      rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        dotProduct_comm]
    have h3 : (Rᵀ *ᵥ u) ⬝ᵥ (-Rᵀ) *ᵥ u = -((Rᵀ *ᵥ u) ⬝ᵥ (Rᵀ *ᵥ u)) := by
      rw [Matrix.neg_mulVec, dotProduct_neg]
    rw [h1, h2, h3, Matrix.one_mulVec] at hpsd; linarith
  by_cases hw : R.toEuclideanLin v = 0
  · rw [hw, norm_zero, zero_pow two_ne_zero]; exact mul_nonneg hμ (sq_nonneg ‖v‖)
  · have hw_pos : 0 < ‖R.toEuclideanLin v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    let u := (R.toEuclideanLin v).ofLp
    let RTu : EuclideanSpace ℝ (Fin ny) := WithLp.toLp 2 (Rᵀ *ᵥ u)
    have hw_sq : ‖R.toEuclideanLin v‖ ^ 2 = ⟪v, RTu⟫_ℝ := by
      rw [norm_sq_eq_dot, inner_eq_dot]; change u ⬝ᵥ R *ᵥ v.ofLp = v.ofLp ⬝ᵥ (Rᵀ *ᵥ u)
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have hsq : (‖R.toEuclideanLin v‖ ^ 2) ^ 2 ≤ ‖v‖ ^ 2 * ‖RTu‖ ^ 2 := by
      calc (‖R.toEuclideanLin v‖ ^ 2) ^ 2 = ⟪v, RTu⟫_ℝ ^ 2 := by rw [hw_sq]
        _ ≤ (‖v‖ * ‖RTu‖) ^ 2 := sq_le_sq.mpr (by
            simpa [abs_of_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg RTu))]
              using abs_real_inner_le_norm v RTu)
        _ = ‖v‖ ^ 2 * ‖RTu‖ ^ 2 := by ring
    have hRTu_sq : ‖RTu‖ ^ 2 = (Rᵀ *ᵥ u) ⬝ᵥ (Rᵀ *ᵥ u) := norm_sq_eq_dot RTu
    have hpow : ‖R.toEuclideanLin v‖ ^ 2 * ‖R.toEuclideanLin v‖ ^ 2 ≤
        (μ * ‖v‖ ^ 2) * ‖R.toEuclideanLin v‖ ^ 2 := by
      calc ‖R.toEuclideanLin v‖ ^ 2 * ‖R.toEuclideanLin v‖ ^ 2
          = (‖R.toEuclideanLin v‖ ^ 2) ^ 2 := by ring
        _ ≤ ‖v‖ ^ 2 * ‖RTu‖ ^ 2 := hsq
        _ = ‖v‖ ^ 2 * ((Rᵀ *ᵥ u) ⬝ᵥ (Rᵀ *ᵥ u)) := by rw [hRTu_sq]
        _ ≤ ‖v‖ ^ 2 * (μ * (u ⬝ᵥ u)) := mul_le_mul_of_nonneg_left (hRT u) (sq_nonneg ‖v‖)
        _ = (μ * ‖v‖ ^ 2) * ‖R.toEuclideanLin v‖ ^ 2 := by
            rw [show u ⬝ᵥ u = ‖R.toEuclideanLin v‖ ^ 2 from (norm_sq_eq_dot _).symm]; ring
    exact le_of_mul_le_mul_right hpow hw_pos

/-- Operator-norm bound `‖R.toEuclideanLin.toContinuousLinearMap‖ ≤ √μ` and `sigmaMax R ≤ √μ`. -/
theorem opNorm_toEuclideanLin_le_sqrt_of_lmi3 {nx ny : ℕ}
    {R : Matrix (Fin nx) (Fin ny) ℝ} {μ : ℝ} (hμ : 0 ≤ μ) (hlmi3 : (-lmi3Mat R μ).PosSemidef) :
    ‖R.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt μ ∧ sigmaMax R ≤ Real.sqrt μ := by
  have hop : ‖R.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt μ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg μ) fun v ↦
      le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg μ) (norm_nonneg v))
    rw [mul_pow, Real.sq_sqrt hμ]; exact sq_norm_mul_le_of_lmi3 hμ hlmi3 v
  exact ⟨hop, by rwa [sigmaMax_eq_opNorm]⟩

/-- Strict dissipation inequality from `(-lmi1Mat Ahat Ghat Chat P Q R S).PosDef`. -/
theorem exists_pos_quadratic_bound_of_lmi1 {nx nf ny : ℕ}
    {Ahat : Matrix (Fin nx) (Fin nx) ℝ} {Ghat : Matrix (Fin nx) (Fin nf) ℝ}
    {Chat : Matrix (Fin ny) (Fin nx) ℝ} {P Q : Matrix (Fin nx) (Fin nx) ℝ}
    {R S : Matrix (Fin nx) (Fin ny) ℝ} (hP : P.PosDef)
    (hlmi1 : (-lmi1Mat Ahat Ghat Chat P Q R S).PosDef) :
    ∃ ε > (0 : ℝ), ∀ (η : EuclideanSpace ℝ (Fin nx)) (fTilde : EuclideanSpace ℝ (Fin nf)),
      2 * (η.ofLp ⬝ᵥ P *ᵥ ((observerM Ahat Chat (observerJ P S) (observerL P R)).toEuclideanLin η +
          (observerN Chat (observerL P R) * Ghat).toEuclideanLin fTilde).ofLp) +
        η.ofLp ⬝ᵥ Q *ᵥ η.ofLp - ‖fTilde‖ ^ 2 ≤ -ε * (‖η‖ ^ 2 + ‖fTilde‖ ^ 2) := by
  let M := observerM Ahat Chat (observerJ P S) (observerL P R)
  let N := observerN Chat (observerL P R)
  have hid : ∀ (η : EuclideanSpace ℝ (Fin nx)) (fTilde : EuclideanSpace ℝ (Fin nf)),
      (Sum.elim η.ofLp fTilde.ofLp) ⬝ᵥ lmi1Mat Ahat Ghat Chat P Q R S *ᵥ
          (Sum.elim η.ofLp fTilde.ofLp) =
        2 * (η.ofLp ⬝ᵥ P *ᵥ (M.toEuclideanLin η + (N * Ghat).toEuclideanLin fTilde).ofLp) +
          η.ofLp ⬝ᵥ Q *ᵥ η.ofLp - ‖fTilde‖ ^ 2 := fun η fTilde ↦ by
    have hX := (mul_observerM_eq Ahat Chat hP R S).symm
    have hY : (P - R * Chat) * Ghat = P * (N * Ghat) := by
      rw [← Matrix.mul_assoc, mul_observerN_eq Chat hP R]
    rw [lmi1Mat_def, fromBlocks_dot_mulVec]
    change η.ofLp ⬝ᵥ (symPart (P * Ahat - R * Chat * Ahat - S * Chat) + Q) *ᵥ η.ofLp +
      η.ofLp ⬝ᵥ ((P - R * Chat) * Ghat) *ᵥ fTilde.ofLp +
      fTilde.ofLp ⬝ᵥ (((P - R * Chat) * Ghat)ᵀ) *ᵥ η.ofLp +
      fTilde.ofLp ⬝ᵥ (-1) *ᵥ fTilde.ofLp = _
    rw [Matrix.add_mulVec, dotProduct_add, dotProduct_symPart_mulVec, hX, hY]
    have h12 : fTilde.ofLp ⬝ᵥ ((P * (N * Ghat))ᵀ) *ᵥ η.ofLp =
        η.ofLp ⬝ᵥ (P * (N * Ghat)) *ᵥ fTilde.ofLp := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have h22 : fTilde.ofLp ⬝ᵥ (-1 : Matrix (Fin nf) (Fin nf) ℝ) *ᵥ fTilde.ofLp = -‖fTilde‖ ^ 2 := by
      rw [Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, norm_sq_eq_dot]
    have hrhs : (M.toEuclideanLin η + (N * Ghat).toEuclideanLin fTilde).ofLp =
        M *ᵥ η.ofLp + (N * Ghat) *ᵥ fTilde.ofLp := rfl
    rw [h12, h22, hrhs, Matrix.mulVec_add, dotProduct_add, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]; ring
  by_cases hne : 0 < nx ∨ 0 < nf
  · have : Nonempty (Fin nx ⊕ Fin nf) :=
      hne.elim (fun h ↦ ⟨Sum.inl ⟨0, h⟩⟩) (fun h ↦ ⟨Sum.inr ⟨0, h⟩⟩)
    obtain ⟨ε, hε, hlow⟩ := exists_pos_quad_lb hlmi1
    refine ⟨ε, hε, fun η fTilde ↦ ?_⟩
    let u : EuclideanSpace ℝ (Fin nx ⊕ Fin nf) := WithLp.toLp 2 (Sum.elim η.ofLp fTilde.ofLp)
    have hu_sq : ‖u‖ ^ 2 = ‖η‖ ^ 2 + ‖fTilde‖ ^ 2 := by
      rw [norm_sq_eq_dot, norm_sq_eq_dot, norm_sq_eq_dot]
      simp [u, dotProduct, Fintype.sum_sum_type]
    have hbound := hlow u; rw [hu_sq] at hbound
    have hneg_lmi : u.ofLp ⬝ᵥ (-lmi1Mat Ahat Ghat Chat P Q R S) *ᵥ u.ofLp =
        -(u.ofLp ⬝ᵥ lmi1Mat Ahat Ghat Chat P Q R S *ᵥ u.ofLp) := by
      rw [Matrix.neg_mulVec, dotProduct_neg]
    rw [hneg_lmi, hid η fTilde] at hbound; linarith
  · refine ⟨1, zero_lt_one, fun η fTilde ↦ ?_⟩
    have hη0 : η = 0 := by ext i; exact absurd i.isLt (by omega)
    have hf0 : fTilde = 0 := by ext i; exact absurd i.isLt (by omega)
    subst hη0 hf0; simp

end ObserverSDP

/-! ### 5. Theorem 5.1 (Eq. `(13)` and ISS Estimate) and Convergence Corollaries -/

section Theorem1

private lemma young_mul_le {a b δ : ℝ} (hδ : 0 < δ) : 2 * a * b ≤ δ * a ^ 2 + δ⁻¹ * b ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt δ * a - (Real.sqrt δ)⁻¹ * b) ^ 2 := sq_nonneg _
  have hc : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ).ne'
  have hexp : (Real.sqrt δ * a - (Real.sqrt δ)⁻¹ * b) ^ 2 =
      δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2 := by
    calc (Real.sqrt δ * a - (Real.sqrt δ)⁻¹ * b) ^ 2
        = (Real.sqrt δ) ^ 2 * a ^ 2 - 2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * a * b +
          ((Real.sqrt δ) ^ 2)⁻¹ * b ^ 2 := by ring
      _ = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2 := by rw [Real.sq_sqrt hδ.le, hc]; ring
  linarith

private lemma lmi_pointwise_dissipation
    {ε pMax qMax ℓ nBK nPN nPMLJ ηN V ηQ a b dN fN d2 d_dist W Vm : ℝ}
    (hε : 0 < ε) (hpMax : 0 < pMax) (hqMax : 0 < qMax)
    (hV : V ≤ pMax * ηN ^ 2) (hηQ : ηQ ≤ qMax * ηN ^ 2)
    (hb : 0 ≤ b) (hba : b ≤ ℓ * ((nBK + 1) * Vm))
    (hlmi1 : dN + ηQ - fN ^ 2 ≤ -ε * ηN ^ 2) (hlip : fN ≤ a + b) (hfN : 0 ≤ fN)
    (ha2 : a ^ 2 ≤ ηQ) (hd_nn : 0 ≤ d_dist) (hd_in : d2 ≤ 2 * ηN * d_dist)
    (hd_dist : d_dist ≤ (nPN + 1) * W + (nPMLJ + 1) * Vm) :
    dN + d2 ≤ -(ε / (2 * pMax)) * V + ((8 / ε) * (nPN + 1) ^ 2 * W ^ 2 +
      ((1 + (ε / (4 * qMax))⁻¹) * ℓ ^ 2 * (nBK + 1) ^ 2 + (8 / ε) * (nPMLJ + 1) ^ 2) * Vm ^ 2) := by
  have hδ : 0 < ε / (4 * qMax) := by positivity
  have hf_sq : fN ^ 2 ≤ (1 + ε / (4 * qMax)) * a ^ 2 + (1 + (ε / (4 * qMax))⁻¹) * b ^ 2 := by
    have h1 : fN ^ 2 ≤ (a + b) ^ 2 := by gcongr
    have h2 := young_mul_le (a := a) (b := b) hδ; linarith
  have hb_sq : b ^ 2 ≤ ℓ ^ 2 * (nBK + 1) ^ 2 * Vm ^ 2 := by
    have := pow_le_pow_left₀ hb hba 2
    linarith [show (ℓ * ((nBK + 1) * Vm)) ^ 2 = ℓ ^ 2 * (nBK + 1) ^ 2 * Vm ^ 2 by ring]
  have hf_sub : fN ^ 2 - ηQ ≤
      (ε / 4) * ηN ^ 2 + (1 + (ε / (4 * qMax))⁻¹) * ℓ ^ 2 * (nBK + 1) ^ 2 * Vm ^ 2 := by
    have hQ1 : (ε / (4 * qMax)) * ηQ ≤ (ε / 4) * ηN ^ 2 := by
      calc (ε / (4 * qMax)) * ηQ ≤ (ε / (4 * qMax)) * (qMax * ηN ^ 2) :=
            mul_le_mul_of_nonneg_left hηQ hδ.le
        _ = (ε / 4) * ηN ^ 2 := by field_simp [hqMax.ne']
    have h1 := mul_le_mul_of_nonneg_left ha2 (by positivity : 0 ≤ 1 + ε / (4 * qMax))
    have h2 := mul_le_mul_of_nonneg_left hb_sq (by positivity : 0 ≤ 1 + (ε / (4 * qMax))⁻¹)
    linarith
  have hy2 : 2 * ηN * d_dist ≤ (ε / 4) * ηN ^ 2 + (4 / ε) * d_dist ^ 2 := by
    have h2 := young_mul_le (a := ηN) (b := d_dist) (δ := ε / 4) (by positivity)
    rwa [show (ε / 4)⁻¹ = 4 / ε by rw [inv_div]] at h2
  have hd_sq : d_dist ^ 2 ≤ 2 * (nPN + 1) ^ 2 * W ^ 2 + 2 * (nPMLJ + 1) ^ 2 * Vm ^ 2 := by
    have h1 := pow_le_pow_left₀ hd_nn hd_dist 2
    have h2 : ((nPN + 1) * W + (nPMLJ + 1) * Vm) ^ 2 ≤
        2 * ((nPN + 1) * W) ^ 2 + 2 * ((nPMLJ + 1) * Vm) ^ 2 := by
      nlinarith [sq_nonneg ((nPN + 1) * W - (nPMLJ + 1) * Vm)]
    linarith [show 2 * ((nPN + 1) * W) ^ 2 + 2 * ((nPMLJ + 1) * Vm) ^ 2 =
      2 * (nPN + 1) ^ 2 * W ^ 2 + 2 * (nPMLJ + 1) ^ 2 * Vm ^ 2 by ring]
  have h4eps : (4 / ε) * d_dist ^ 2 ≤
      (8 / ε) * (nPN + 1) ^ 2 * W ^ 2 + (8 / ε) * (nPMLJ + 1) ^ 2 * Vm ^ 2 := by
    calc (4 / ε) * d_dist ^ 2
        ≤ (4 / ε) * (2 * (nPN + 1) ^ 2 * W ^ 2 + 2 * (nPMLJ + 1) ^ 2 * Vm ^ 2) :=
          mul_le_mul_of_nonneg_left hd_sq (by positivity)
      _ = (8 / ε) * (nPN + 1) ^ 2 * W ^ 2 + (8 / ε) * (nPMLJ + 1) ^ 2 * Vm ^ 2 := by ring
  have hV_decay : -(ε / 2) * ηN ^ 2 ≤ -(ε / (2 * pMax)) * V := by
    have h1 : (ε / (2 * pMax)) * V ≤ (ε / 2) * ηN ^ 2 := by
      calc (ε / (2 * pMax)) * V ≤ (ε / (2 * pMax)) * (pMax * ηN ^ 2) :=
            mul_le_mul_of_nonneg_left hV (by positivity)
        _ = (ε / 2) * ηN ^ 2 := by field_simp [hpMax.ne']
    linarith
  linarith

private lemma lmi_terminal_from_V
    {pMin pMax γ C_w C_v nL Δt η0 η1 e0 e1 W Vm V0 V1 : ℝ}
    (hpMin : 0 < pMin) (hpMax : pMin ≤ pMax) (hγ : 0 < γ) (hCw : 0 < C_w) (hCv : 0 < C_v)
    (hnL : 0 ≤ nL) (hΔt : 0 ≤ Δt) (hη0 : 0 ≤ η0)
    (hW : 0 ≤ W) (hVm : 0 ≤ Vm) (hV1_low : pMin * η1 ^ 2 ≤ V1) (hV0_up : V0 ≤ pMax * η0 ^ 2)
    (hV_comp : V1 ≤ V0 * Real.exp (-γ * Δt) + ((C_w * W ^ 2 + C_v * Vm ^ 2) / γ) *
      (1 - Real.exp (-γ * Δt)))
    (he1_up : e1 ≤ η1 + nL * Vm) (hη0_up : η0 ≤ e0 + nL * Vm) :
    e1 ≤ Real.sqrt (pMax / pMin) * e0 * Real.exp (-(γ / 2) * Δt) +
      Real.sqrt (C_w / (pMin * γ)) * W +
      (Real.sqrt (pMax / pMin) * nL + nL + Real.sqrt (C_v / (pMin * γ))) * Vm := by
  have hpMax_pos : 0 < pMax := lt_of_lt_of_le hpMin hpMax
  have h1m : 1 - Real.exp (-γ * Δt) ≤ 1 := by linarith [Real.exp_pos (-γ * Δt)]
  have hV_t1 : pMin * η1 ^ 2 ≤ pMax * η0 ^ 2 * Real.exp (-γ * Δt) +
      (C_w * W ^ 2 + C_v * Vm ^ 2) / γ := by
    calc pMin * η1 ^ 2 ≤ V1 := hV1_low
      _ ≤ V0 * Real.exp (-γ * Δt) + ((C_w * W ^ 2 + C_v * Vm ^ 2) / γ) *
          (1 - Real.exp (-γ * Δt)) := hV_comp
      _ ≤ (pMax * η0 ^ 2) * Real.exp (-γ * Δt) + (C_w * W ^ 2 + C_v * Vm ^ 2) / γ := by
          gcongr; exact mul_le_of_le_one_right (by positivity) h1m
  let C := Real.sqrt (pMax / pMin); let c := γ / 2
  let c₁ := Real.sqrt (C_w / (pMin * γ)); let cv := Real.sqrt (C_v / (pMin * γ))
  have hη_t1 : η1 ≤ C * η0 * Real.exp (-c * Δt) + c₁ * W + cv * Vm := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hdiv := (le_div_iff₀' hpMin).mpr hV_t1
    have hsq_exp : (Real.exp (-c * Δt)) ^ 2 = Real.exp (-γ * Δt) := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp only [c]; ring
    have hsq_eq : η1 ^ 2 ≤ (C * η0 * Real.exp (-c * Δt)) ^ 2 + (c₁ * W) ^ 2 + (cv * Vm) ^ 2 := by
      calc η1 ^ 2 ≤ (pMax * η0 ^ 2 * Real.exp (-γ * Δt) +
              (C_w * W ^ 2 + C_v * Vm ^ 2) / γ) / pMin := hdiv
        _ = (pMax / pMin) * η0 ^ 2 * Real.exp (-γ * Δt) +
            (C_w / (pMin * γ)) * W ^ 2 + (C_v / (pMin * γ)) * Vm ^ 2 := by
            field_simp [hpMin.ne', hγ.ne']; ring
        _ = _ := by
            dsimp only [C, c₁, cv]
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hsq_exp,
              Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hA : 0 ≤ C * η0 * Real.exp (-c * Δt) := by positivity
    have hB : 0 ≤ c₁ * W := by positivity
    have hC : 0 ≤ cv * Vm := by positivity
    nlinarith [mul_nonneg hA hB, mul_nonneg hA hC, mul_nonneg hB hC]
  have hcomb : C * η0 * Real.exp (-c * Δt) ≤ C * e0 * Real.exp (-c * Δt) + C * nL * Vm := by
    have hexp1 : Real.exp (-c * Δt) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hγ.le zero_le_two)) hΔt)
    calc C * η0 * Real.exp (-c * Δt) ≤ C * (e0 + nL * Vm) * Real.exp (-c * Δt) := by gcongr
      _ = C * e0 * Real.exp (-c * Δt) + C * nL * Vm * Real.exp (-c * Δt) := by ring
      _ ≤ C * e0 * Real.exp (-c * Δt) + C * nL * Vm * 1 := by gcongr
      _ = C * e0 * Real.exp (-c * Δt) + C * nL * Vm := by ring
  dsimp only [C, c, c₁, cv] at hη_t1 hcomb; linarith

private lemma norm_lin_four_le {n₁ n₂ n₃ n₄ n : ℕ}
    {M₁ : Matrix (Fin n) (Fin n₁) ℝ} {M₂ : Matrix (Fin n) (Fin n₂) ℝ}
    {M₃ : Matrix (Fin n) (Fin n₃) ℝ} {M₄ : Matrix (Fin n) (Fin n₄) ℝ}
    {x₁ : EuclideanSpace ℝ (Fin n₁)} {x₂ : EuclideanSpace ℝ (Fin n₂)}
    {x₃ : EuclideanSpace ℝ (Fin n₃)} {x₄ : EuclideanSpace ℝ (Fin n₄)}
    {b₁ b₂ b₃ b₄ : ℝ} (h₁ : ‖x₁‖ ≤ b₁) (h₂ : ‖x₂‖ ≤ b₂) (h₃ : ‖x₃‖ ≤ b₃) (h₄ : ‖x₄‖ ≤ b₄) :
    ‖M₁.toEuclideanLin x₁ + M₂.toEuclideanLin x₂ + M₃.toEuclideanLin x₃ - M₄.toEuclideanLin x₄‖ ≤
      ‖M₁.toEuclideanLin.toContinuousLinearMap‖ * b₁ +
        ‖M₂.toEuclideanLin.toContinuousLinearMap‖ * b₂ +
        ‖M₃.toEuclideanLin.toContinuousLinearMap‖ * b₃ +
        ‖M₄.toEuclideanLin.toContinuousLinearMap‖ * b₄ := by
  have hb₁ : ‖M₁.toEuclideanLin x₁‖ ≤ ‖M₁.toEuclideanLin.toContinuousLinearMap‖ * b₁ :=
    (M₁.toEuclideanLin.toContinuousLinearMap.le_opNorm x₁).trans
      (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
  have hb₂ : ‖M₂.toEuclideanLin x₂‖ ≤ ‖M₂.toEuclideanLin.toContinuousLinearMap‖ * b₂ :=
    (M₂.toEuclideanLin.toContinuousLinearMap.le_opNorm x₂).trans
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
  have hb₃ : ‖M₃.toEuclideanLin x₃‖ ≤ ‖M₃.toEuclideanLin.toContinuousLinearMap‖ * b₃ :=
    (M₃.toEuclideanLin.toContinuousLinearMap.le_opNorm x₃).trans
      (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))
  have hb₄ : ‖M₄.toEuclideanLin x₄‖ ≤ ‖M₄.toEuclideanLin.toContinuousLinearMap‖ * b₄ :=
    (M₄.toEuclideanLin.toContinuousLinearMap.le_opNorm x₄).trans
      (mul_le_mul_of_nonneg_left h₄ (norm_nonneg _))
  calc ‖M₁.toEuclideanLin x₁ + M₂.toEuclideanLin x₂ + M₃.toEuclideanLin x₃ -
          M₄.toEuclideanLin x₄‖
      ≤ ‖M₁.toEuclideanLin x₁ + M₂.toEuclideanLin x₂ + M₃.toEuclideanLin x₃‖ +
          ‖M₄.toEuclideanLin x₄‖ := norm_sub_le _ _
    _ ≤ ‖M₁.toEuclideanLin x₁ + M₂.toEuclideanLin x₂‖ + ‖M₃.toEuclideanLin x₃‖ +
          ‖M₄.toEuclideanLin x₄‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖M₁.toEuclideanLin x₁‖ + ‖M₂.toEuclideanLin x₂‖ + ‖M₃.toEuclideanLin x₃‖ +
          ‖M₄.toEuclideanLin x₄‖ := by gcongr; exact norm_add_le _ _
    _ ≤ _ := add_le_add (add_le_add (add_le_add hb₁ hb₂) hb₃) hb₄

private lemma observer_exp_iss_bound_core {nx nf nH ny : ℕ} (hnx : 0 < nx)
    {Ahat : Matrix (Fin nx) (Fin nx) ℝ} {Ghat : Matrix (Fin nx) (Fin nf) ℝ}
    {Chat : Matrix (Fin ny) (Fin nx) ℝ} {H : Matrix (Fin nH) (Fin nx) ℝ}
    {ℓ μ : ℝ} {P Q : Matrix (Fin nx) (Fin nx) ℝ}
    {R S : Matrix (Fin nx) (Fin ny) ℝ} {K : Matrix (Fin nH) (Fin ny) ℝ}
    (hfeas : IsObserverSDPFeasible Ahat Ghat Chat H ℓ P Q R S K μ) :
    ∃ (C c c₁ c₂ : ℝ), 1 ≤ C ∧ 0 < c ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {nu : ℕ}
        {f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf)}
        {t₀ t₁ : ℝ} {uBar : ℝ → EuclideanSpace ℝ (Fin nu)}
        {w : ℝ → EuclideanSpace ℝ (Fin nx)} {v : ℝ → EuclideanSpace ℝ (Fin ny)}
        {x z xHat : ℝ → EuclideanSpace ℝ (Fin nx)} {yBar yHat : ℝ → EuclideanSpace ℝ (Fin ny)},
        t₀ < t₁ →
        (∀ t ∈ Icc t₀ t₁, ‖f (H.toEuclideanLin (x t)) (uBar t) -
          f (observerQ H K Chat (xHat t) (yBar t)) (uBar t)‖ ≤
          ℓ * ‖H.toEuclideanLin (x t) - observerQ H K Chat (xHat t) (yBar t)‖) →
        ContinuousOn v (Icc t₀ t₁) → MemLp w ∞ (volume.restrict (Icc t₀ t₁)) →
        IsUncertainTrajectoryOn Ahat Ghat Chat H f uBar w v x yBar t₀ t₁ →
        IsObserverTrajectoryOn Ahat Ghat Chat H f (observerJ P S) (observerL P R) K
          uBar yBar z xHat yHat t₀ t₁ →
        ‖x t₁ - xHat t₁‖ ≤ C * ‖x t₀ - xHat t₀‖ * Real.exp (-c * (t₁ - t₀)) +
            c₁ * signalLInfNorm w t₀ t₁ + c₂ * signalLInfNorm v t₀ t₁ := by
  rw [isObserverSDPFeasible_iff] at hfeas
  rcases hfeas with ⟨hℓ, hP, hQ, hlmi1, hlmi2, _⟩
  have : Nonempty (Fin nx) := ⟨⟨0, hnx⟩⟩
  obtain ⟨pMin, hpMin, hpMin_le⟩ := exists_pos_quad_lb hP
  obtain ⟨ε, hε, hlmi1_bound⟩ := exists_pos_quadratic_bound_of_lmi1 hP hlmi1
  let L := observerL P R; let J := observerJ P S
  let M := observerM Ahat Chat J L; let N := observerN Chat L
  let pMax := max (‖P.toEuclideanLin.toContinuousLinearMap‖) pMin
  let qMax := max (‖Q.toEuclideanLin.toContinuousLinearMap‖) 1
  let B_K := (H - K * Chat) * L + K
  let nL := ‖L.toEuclideanLin.toContinuousLinearMap‖
  let nPN := ‖(P * N).toEuclideanLin.toContinuousLinearMap‖
  let nPMLJ := ‖(P * (M * L + J)).toEuclideanLin.toContinuousLinearMap‖
  let nBK := ‖B_K.toEuclideanLin.toContinuousLinearMap‖
  let C_w := (8 / ε) * (nPN + 1) ^ 2
  let C_v := (1 + (ε / (4 * qMax))⁻¹) * ℓ ^ 2 * (nBK + 1) ^ 2 + (8 / ε) * (nPMLJ + 1) ^ 2
  let γ := ε / (2 * pMax)
  have hpMax : 0 < pMax := lt_of_lt_of_le hpMin (le_max_right _ _)
  have hqMax : 0 < qMax := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hγ : 0 < γ := by positivity
  have hC_ge1 : 1 ≤ Real.sqrt (pMax / pMin) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt ((one_le_div hpMin).mpr (le_max_right _ _))
  have hc₂ : 0 < Real.sqrt (pMax / pMin) * nL + nL + Real.sqrt (C_v / (pMin * γ)) := by
    have : 0 ≤ Real.sqrt (pMax / pMin) * nL + nL := by positivity
    have : 0 < Real.sqrt (C_v / (pMin * γ)) := Real.sqrt_pos.mpr (by positivity)
    linarith
  refine ⟨Real.sqrt (pMax / pMin), γ / 2, Real.sqrt (C_w / (pMin * γ)),
    Real.sqrt (pMax / pMin) * nL + nL + Real.sqrt (C_v / (pMin * γ)), hC_ge1, by positivity,
    Real.sqrt_pos.mpr (by positivity), hc₂, ?_⟩
  intro nu f t₀ t₁ uBar w v x z xHat yBar yHat ht₀₁ hfl_lip hv_cont hw_mem hunc hobs
  let η := observerEta Chat L x z
  let fTilde := fun t ↦
    f (H.toEuclideanLin (x t)) (uBar t) - f (observerQ H K Chat (xHat t) (yBar t)) (uBar t)
  let V := fun t ↦ (η t).ofLp ⬝ᵥ P *ᵥ (η t).ofLp
  let η' := fun t ↦ M.toEuclideanLin (η t) + (N * Ghat).toEuclideanLin (fTilde t) +
    N.toEuclideanLin (w t) - (M * L + J).toEuclideanLin (v t)
  let V' := fun t ↦ 2 * ((η t).ofLp ⬝ᵥ P *ᵥ (η' t).ofLp)
  have hη_cont : ContinuousOn η (Icc t₀ t₁) := by
    rw [isUncertainTrajectoryOn_iff] at hunc; rw [isObserverTrajectoryOn_iff] at hobs
    exact (N.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn hunc.1).sub hobs.1
  have hV_cont : ContinuousOn V (Icc t₀ t₁) := fun t ht ↦ by
    have h3 : V = fun s ↦ ⟪η s, P.toEuclideanLin (η s)⟫_ℝ :=
      funext fun s ↦ (inner_eq_dot (η s) (P.toEuclideanLin (η s))).symm
    rw [h3]
    exact (hη_cont t ht).inner
      (P.toEuclideanLin.toContinuousLinearMap.continuous.continuousWithinAt.comp
        (hη_cont t ht) (mapsTo_univ _ _))
  have hv_pt : ∀ t ∈ Icc t₀ t₁, ‖v t‖ ≤ signalLInfNorm v t₀ t₁ := fun t ht ↦
    norm_apply_le_signalLInfNorm_of_continuousWithinAt ht₀₁ ht
      (ContinuousOn.memLp_top_Icc hv_cont) (hv_cont t ht)
  have hw_ae := ae_norm_le_signalLInfNorm hw_mem
  have hq_id : ∀ t ∈ Icc t₀ t₁, H.toEuclideanLin (x t) - observerQ H K Chat (xHat t) (yBar t) =
      (H - K * Chat).toEuclideanLin (η t) - B_K.toEuclideanLin (v t) := fun t ht ↦ by
    rw [mulVec_sub_observerQ_eq hunc hobs ht]; dsimp only [B_K, η]
    rw [toEucl_add, toEucl_mul, map_sub]; abel
  have hp_up : ∀ z' : EuclideanSpace ℝ (Fin nx), z'.ofLp ⬝ᵥ P *ᵥ z'.ofLp ≤ pMax * ‖z'‖ ^ 2 :=
    fun z' ↦ (dot_mulVec_le_opNorm P z').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hq_up : ∀ z' : EuclideanSpace ℝ (Fin nx), z'.ofLp ⬝ᵥ Q *ᵥ z'.ofLp ≤ qMax * ‖z'‖ ^ 2 :=
    fun z' ↦ (dot_mulVec_le_opNorm Q z').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hV_ae : ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)),
      V' t ≤ -γ * V t + (C_w * signalLInfNorm w t₀ t₁ ^ 2 + C_v * signalLInfNorm v t₀ t₁ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hw_ae] with t ht hwt
    let d_vec := P.toEuclideanLin (N.toEuclideanLin (w t) - (M * L + J).toEuclideanLin (v t))
    have hsplit : V' t = 2 * ((η t).ofLp ⬝ᵥ P *ᵥ (M.toEuclideanLin (η t) +
        (N * Ghat).toEuclideanLin (fTilde t)).ofLp) + 2 * ⟪η t, d_vec⟫_ℝ := by
      have hlin : (η' t).ofLp = (M.toEuclideanLin (η t) +
            (N * Ghat).toEuclideanLin (fTilde t)).ofLp +
          (N.toEuclideanLin (w t) - (M * L + J).toEuclideanLin (v t)).ofLp := by
        ext i; dsimp only [η']; simp only [PiLp.add_apply, PiLp.sub_apply, Pi.add_apply]; ring
      dsimp only [V']; rw [hlin, Matrix.mulVec_add, dotProduct_add, mul_add, inner_eq_dot]; rfl
    have hd_norm : ‖d_vec‖ ≤ (nPN + 1) * signalLInfNorm w t₀ t₁ +
        (nPMLJ + 1) * signalLInfNorm v t₀ t₁ := by
      rw [show d_vec = (P * N).toEuclideanLin (w t) - (P * (M * L + J)).toEuclideanLin (v t) by
        dsimp only [d_vec]; rw [map_sub, toEucl_mul, toEucl_mul]]
      have hW_nn : 0 ≤ signalLInfNorm w t₀ t₁ := signalLInfNorm_nonneg w t₀ t₁
      have hV_nn : 0 ≤ signalLInfNorm v t₀ t₁ := signalLInfNorm_nonneg v t₀ t₁
      calc ‖(P * N).toEuclideanLin (w t) - (P * (M * L + J)).toEuclideanLin (v t)‖
          ≤ ‖(P * N).toEuclideanLin (w t)‖ + ‖(P * (M * L + J)).toEuclideanLin (v t)‖ :=
            norm_sub_le _ _
        _ ≤ nPN * ‖w t‖ + nPMLJ * ‖v t‖ := by
            gcongr
            · exact (P * N).toEuclideanLin.toContinuousLinearMap.le_opNorm (w t)
            · exact (P * (M * L + J)).toEuclideanLin.toContinuousLinearMap.le_opNorm (v t)
        _ ≤ (nPN + 1) * signalLInfNorm w t₀ t₁ + (nPMLJ + 1) * signalLInfNorm v t₀ t₁ :=
            add_le_add
              (mul_le_mul (le_add_of_nonneg_right zero_le_one) hwt (norm_nonneg _) (by positivity))
              (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hv_pt t ht) (norm_nonneg _)
                (by positivity))
    have hft_le : ‖fTilde t‖ ≤ ℓ * ‖(H - K * Chat).toEuclideanLin (η t)‖ + ℓ * (nBK * ‖v t‖) := by
      have h1 := hfl_lip t ht; rw [hq_id t ht] at h1
      have htri : ‖(H - K * Chat).toEuclideanLin (η t) - B_K.toEuclideanLin (v t)‖ ≤
          ‖(H - K * Chat).toEuclideanLin (η t)‖ + nBK * ‖v t‖ := by
        calc ‖(H - K * Chat).toEuclideanLin (η t) - B_K.toEuclideanLin (v t)‖
            ≤ ‖(H - K * Chat).toEuclideanLin (η t)‖ + ‖B_K.toEuclideanLin (v t)‖ :=
              norm_sub_le _ _
          _ ≤ ‖(H - K * Chat).toEuclideanLin (η t)‖ + nBK * ‖v t‖ := by
              gcongr; exact B_K.toEuclideanLin.toContinuousLinearMap.le_opNorm (v t)
      exact h1.trans ((mul_le_mul_of_nonneg_left htri hℓ.le).trans_eq (by ring))
    have hba : ℓ * (nBK * ‖v t‖) ≤ ℓ * ((nBK + 1) * signalLInfNorm v t₀ t₁) := by
      have := hv_pt t ht; gcongr; linarith
    have hlmi1_t : 2 * ((η t).ofLp ⬝ᵥ P *ᵥ (M.toEuclideanLin (η t) +
          (N * Ghat).toEuclideanLin (fTilde t)).ofLp) +
        (η t).ofLp ⬝ᵥ Q *ᵥ (η t).ofLp - ‖fTilde t‖ ^ 2 ≤ -ε * ‖η t‖ ^ 2 :=
      (hlmi1_bound (η t) (fTilde t)).trans (by nlinarith [sq_nonneg ‖fTilde t‖])
    rw [hsplit]
    exact lmi_pointwise_dissipation hε hpMax hqMax (hp_up (η t)) (hq_up (η t))
      (by positivity) hba hlmi1_t hft_le (norm_nonneg _)
      (by simpa [mul_pow] using sq_norm_sub_mul_le_of_lmi2 hℓ hlmi2 (η t)) (norm_nonneg _)
      ((mul_le_mul_of_nonneg_left (abs_le.mp (abs_real_inner_le_norm (η t) d_vec)).2
        zero_le_two).trans_eq (by ring))
      hd_norm
  have hV'_bdd : ∃ B : ℝ, ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), ‖V' t‖ ≤ B := by
    obtain ⟨B_η, hB_η⟩ := isCompact_Icc.exists_bound_of_continuousOn hη_cont
    let B_fT := ℓ * (‖(H - K * Chat).toEuclideanLin.toContinuousLinearMap‖ * B_η +
      nBK * signalLInfNorm v t₀ t₁)
    let B_η' := ‖M.toEuclideanLin.toContinuousLinearMap‖ * B_η +
      ‖(N * Ghat).toEuclideanLin.toContinuousLinearMap‖ * B_fT +
      ‖N.toEuclideanLin.toContinuousLinearMap‖ * signalLInfNorm w t₀ t₁ +
      ‖(M * L + J).toEuclideanLin.toContinuousLinearMap‖ * signalLInfNorm v t₀ t₁
    refine ⟨2 * B_η * ‖P.toEuclideanLin.toContinuousLinearMap‖ * B_η', ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, hw_ae] with t ht hwt
    have hB_η_nn : 0 ≤ B_η := (norm_nonneg (η t)).trans (hB_η t ht)
    have hfTt : ‖fTilde t‖ ≤ B_fT := by
      have h1 := hfl_lip t ht; rw [hq_id t ht] at h1
      have h2 : ‖(H - K * Chat).toEuclideanLin (η t) - B_K.toEuclideanLin (v t)‖ ≤
          ‖(H - K * Chat).toEuclideanLin.toContinuousLinearMap‖ * B_η +
          nBK * signalLInfNorm v t₀ t₁ := by
        calc ‖(H - K * Chat).toEuclideanLin (η t) - B_K.toEuclideanLin (v t)‖
            ≤ ‖(H - K * Chat).toEuclideanLin (η t)‖ + ‖B_K.toEuclideanLin (v t)‖ :=
              norm_sub_le _ _
          _ ≤ ‖(H - K * Chat).toEuclideanLin.toContinuousLinearMap‖ * ‖η t‖ + nBK * ‖v t‖ := by
              gcongr
              · exact (H - K * Chat).toEuclideanLin.toContinuousLinearMap.le_opNorm (η t)
              · exact B_K.toEuclideanLin.toContinuousLinearMap.le_opNorm (v t)
          _ ≤ _ := by gcongr; exacts [hB_η t ht, hv_pt t ht]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hℓ.le)
    have hη't : ‖η' t‖ ≤ B_η' :=
      norm_lin_four_le (hB_η t ht) hfTt hwt (hv_pt t ht)
    dsimp only [V']; rw [← inner_eq_dot, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    have hPη' : ‖P.toEuclideanLin (η' t)‖ ≤ ‖P.toEuclideanLin.toContinuousLinearMap‖ * B_η' :=
      (P.toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hη't (norm_nonneg _))
    calc 2 * |⟪η t, P.toEuclideanLin (η' t)⟫_ℝ|
        ≤ 2 * (‖η t‖ * ‖P.toEuclideanLin (η' t)‖) := by gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ 2 * (B_η * (‖P.toEuclideanLin.toContinuousLinearMap‖ * B_η')) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hB_η t ht) hPη' (norm_nonneg _) hB_η_nn) zero_le_two
      _ = 2 * B_η * ‖P.toEuclideanLin.toContinuousLinearMap‖ * B_η' := by ring
  have hV_comp := ae_affine_exp_comparison ht₀₁ hγ hV_cont
    (fun t ht ↦ hasDerivWithinAt_dot_mulVec hP.isHermitian.eq
      (hasDerivWithinAt_observerEta hunc hobs ht)) hV_ae hV'_bdd
  have he_t1 : ‖x t₁ - xHat t₁‖ ≤ ‖η t₁‖ + nL * signalLInfNorm v t₀ t₁ := by
    rw [sub_eq_observerEta_sub hunc hobs ⟨ht₀₁.le, le_rfl⟩]
    calc ‖η t₁ - L.toEuclideanLin (v t₁)‖ ≤ ‖η t₁‖ + ‖L.toEuclideanLin (v t₁)‖ := norm_sub_le _ _
      _ ≤ ‖η t₁‖ + nL * ‖v t₁‖ := by
          gcongr; exact L.toEuclideanLin.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖η t₁‖ + nL * signalLInfNorm v t₀ t₁ := by gcongr; exact hv_pt t₁ ⟨ht₀₁.le, le_rfl⟩
  have hη_t0 : ‖η t₀‖ ≤ ‖x t₀ - xHat t₀‖ + nL * signalLInfNorm v t₀ t₁ := by
    have herr0 := sub_eq_observerEta_sub hunc hobs ⟨le_rfl, ht₀₁.le⟩
    rw [show η t₀ = (x t₀ - xHat t₀) + L.toEuclideanLin (v t₀) by dsimp only [η]; rw [herr0]; abel]
    calc ‖(x t₀ - xHat t₀) + L.toEuclideanLin (v t₀)‖
        ≤ ‖x t₀ - xHat t₀‖ + ‖L.toEuclideanLin (v t₀)‖ := norm_add_le _ _
      _ ≤ ‖x t₀ - xHat t₀‖ + nL * ‖v t₀‖ := by
          gcongr; exact L.toEuclideanLin.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖x t₀ - xHat t₀‖ + nL * signalLInfNorm v t₀ t₁ := by
          gcongr; exact hv_pt t₀ ⟨le_rfl, ht₀₁.le⟩
  exact lmi_terminal_from_V hpMin (le_max_right _ _) hγ (by positivity) (by positivity)
    (norm_nonneg _) (sub_nonneg.mpr ht₀₁.le) (norm_nonneg _)
    (signalLInfNorm_nonneg w t₀ t₁) (signalLInfNorm_nonneg v t₀ t₁)
    (hpMin_le (η t₁)) (hp_up (η t₀)) hV_comp he_t1 hη_t0

section Theorem1Statements

variable {nx nf nH ny nu : ℕ}
  {Ahat : Matrix (Fin nx) (Fin nx) ℝ} {Ghat : Matrix (Fin nx) (Fin nf) ℝ}
  {Chat : Matrix (Fin ny) (Fin nx) ℝ} {H : Matrix (Fin nH) (Fin nx) ℝ}
  {f : EuclideanSpace ℝ (Fin nH) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nf)}
  {U_dom : Set (EuclideanSpace ℝ (Fin nu))} {ℓ μ : ℝ}
  {P Q : Matrix (Fin nx) (Fin nx) ℝ} {R S : Matrix (Fin nx) (Fin ny) ℝ}
  {K : Matrix (Fin nH) (Fin ny) ℝ}

/-- **Theorem 5.1 (`arXiv_-_01Apr23.tex:419-425`, uniform elapsed-time form)**. -/
theorem observer_iss_error_bound
    (hfeas : IsObserverSDPFeasible Ahat Ghat Chat H ℓ P Q R S K μ)
    (hlip : IsGlobalFirstArgLipschitz f U_dom ℓ) :
    ∃ (β : ℝ → ℝ → ℝ) (α₁ α₂ : ℝ → ℝ),
      ODE.IsClassKL β ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
      ∀ {t₀ t₁ : ℝ} {uBar : ℝ → EuclideanSpace ℝ (Fin nu)}
        {w : ℝ → EuclideanSpace ℝ (Fin nx)} {v : ℝ → EuclideanSpace ℝ (Fin ny)}
        {x z xHat : ℝ → EuclideanSpace ℝ (Fin nx)} {yBar yHat : ℝ → EuclideanSpace ℝ (Fin ny)},
        t₀ < t₁ → (∀ t ∈ Icc t₀ t₁, uBar t ∈ U_dom) → ContinuousOn v (Icc t₀ t₁) →
        MemLp w ∞ (volume.restrict (Icc t₀ t₁)) →
        IsUncertainTrajectoryOn Ahat Ghat Chat H f uBar w v x yBar t₀ t₁ →
        IsObserverTrajectoryOn Ahat Ghat Chat H f (observerJ P S) (observerL P R) K
          uBar yBar z xHat yHat t₀ t₁ →
        ‖x t₁ - xHat t₁‖ ≤ β ‖x t₀ - xHat t₀‖ (t₁ - t₀) +
          α₁ (signalLInfNorm w t₀ t₁) + α₂ (signalLInfNorm v t₀ t₁) := by
  by_cases hnx : 0 < nx
  · obtain ⟨C, c, c₁, c₂, hC, hc, hc₁, hc₂, hcore⟩ := observer_exp_iss_bound_core hnx hfeas
    refine ⟨fun r s ↦ C * r * Real.exp (-c * s), fun r ↦ c₁ * r, fun r ↦ c₂ * r,
      ODE.isClassKL_mul_exp (lt_of_lt_of_le zero_lt_one hC) hc, ODE.isClassKInf_mul_left hc₁,
      ODE.isClassKInf_mul_left hc₂, fun ht₀₁ huBar hv hw hunc hobs ↦ ?_⟩
    rw [isGlobalFirstArgLipschitz_iff] at hlip
    exact hcore ht₀₁ (fun t ht ↦ hlip.2 _ _ _ (huBar t ht)) hv hw hunc hobs
  · obtain rfl := Nat.eq_zero_of_not_pos hnx
    refine ⟨fun r s ↦ 1 * r * Real.exp (-1 * s), fun r ↦ 1 * r, fun r ↦ 1 * r,
      ODE.isClassKL_mul_exp zero_lt_one zero_lt_one, ODE.isClassKInf_mul_left zero_lt_one,
      ODE.isClassKInf_mul_left zero_lt_one,
      fun {t₀ t₁} _ w v x _ xHat _ _ _ _ _ _ _ _ ↦ ?_⟩
    rw [Subsingleton.elim (x t₁) (xHat t₁), sub_self, norm_zero]
    have h1 := norm_nonneg (x t₀ - xHat t₀); have h2 := Real.exp_pos (-1 * (t₁ - t₀))
    have h3 := signalLInfNorm_nonneg w t₀ t₁; have h4 := signalLInfNorm_nonneg v t₀ t₁
    positivity

/-- **Theorem 5.1 (fixed-`t₀` `t₁`-argument form, `arXiv_-_01Apr23.tex:422-424`)**. -/
theorem observer_iss_error_bound_fixed_t0
    (hfeas : IsObserverSDPFeasible Ahat Ghat Chat H ℓ P Q R S K μ)
    (hlip : IsGlobalFirstArgLipschitz f U_dom ℓ) (t₀ : ℝ) :
    ∃ (β : ℝ → ℝ → ℝ) (α₁ α₂ : ℝ → ℝ),
      ODE.IsClassKL β ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
      ∀ {t₁ : ℝ} {uBar : ℝ → EuclideanSpace ℝ (Fin nu)}
        {w : ℝ → EuclideanSpace ℝ (Fin nx)} {v : ℝ → EuclideanSpace ℝ (Fin ny)}
        {x z xHat : ℝ → EuclideanSpace ℝ (Fin nx)} {yBar yHat : ℝ → EuclideanSpace ℝ (Fin ny)},
        t₀ < t₁ → (∀ t ∈ Icc t₀ t₁, uBar t ∈ U_dom) → ContinuousOn v (Icc t₀ t₁) →
        MemLp w ∞ (volume.restrict (Icc t₀ t₁)) →
        IsUncertainTrajectoryOn Ahat Ghat Chat H f uBar w v x yBar t₀ t₁ →
        IsObserverTrajectoryOn Ahat Ghat Chat H f (observerJ P S) (observerL P R) K
          uBar yBar z xHat yHat t₀ t₁ →
        ‖x t₁ - xHat t₁‖ ≤ β ‖x t₀ - xHat t₀‖ t₁ +
          α₁ (signalLInfNorm w t₀ t₁) + α₂ (signalLInfNorm v t₀ t₁) := by
  by_cases hnx : 0 < nx
  · obtain ⟨C, c, c₁, c₂, hC, hc, hc₁, hc₂, hcore⟩ := observer_exp_iss_bound_core hnx hfeas
    have hC'_pos : 0 < C * Real.exp (c * t₀) :=
      mul_pos (lt_of_lt_of_le zero_lt_one hC) (Real.exp_pos _)
    refine ⟨fun r s ↦ (C * Real.exp (c * t₀)) * r * Real.exp (-c * s),
      fun r ↦ c₁ * r, fun r ↦ c₂ * r, ODE.isClassKL_mul_exp hC'_pos hc,
      ODE.isClassKInf_mul_left hc₁, ODE.isClassKInf_mul_left hc₂,
      fun {t₁} uBar w v x z xHat yBar yHat ht₀₁ huBar hv hw hunc hobs ↦ ?_⟩
    rw [isGlobalFirstArgLipschitz_iff] at hlip
    have hbound := hcore ht₀₁ (fun t ht ↦ hlip.2 _ _ _ (huBar t ht)) hv hw hunc hobs
    have hexp_eq : C * ‖x t₀ - xHat t₀‖ * Real.exp (-c * (t₁ - t₀)) =
        (C * Real.exp (c * t₀)) * ‖x t₀ - xHat t₀‖ * Real.exp (-c * t₁) := by
      calc C * ‖x t₀ - xHat t₀‖ * Real.exp (-c * (t₁ - t₀))
          = C * ‖x t₀ - xHat t₀‖ * (Real.exp (c * t₀) * Real.exp (-c * t₁)) := by
            rw [← Real.exp_add]; congr 2; ring
        _ = (C * Real.exp (c * t₀)) * ‖x t₀ - xHat t₀‖ * Real.exp (-c * t₁) := by ring
    simpa only [hexp_eq] using hbound
  · obtain rfl := Nat.eq_zero_of_not_pos hnx
    refine ⟨fun r s ↦ 1 * r * Real.exp (-1 * s), fun r ↦ 1 * r, fun r ↦ 1 * r,
      ODE.isClassKL_mul_exp zero_lt_one zero_lt_one, ODE.isClassKInf_mul_left zero_lt_one,
      ODE.isClassKInf_mul_left zero_lt_one,
      fun {t₁} _ w v x _ xHat _ _ _ _ _ _ _ _ ↦ ?_⟩
    rw [Subsingleton.elim (x t₁) (xHat t₁), sub_self, norm_zero]
    have h1 := norm_nonneg (x t₀ - xHat t₀); have h2 := Real.exp_pos (-1 * t₁)
    have h3 := signalLInfNorm_nonneg w t₀ t₁; have h4 := signalLInfNorm_nonneg v t₀ t₁
    positivity

/-- **Local-domain Lipschitz corollary of Theorem 5.1** under
`IsOutputLipschitzOn H f X_dom U_dom ℓ`. -/
theorem observer_iss_error_bound_of_isOutputLipschitzOn
    {X_dom : Set (EuclideanSpace ℝ (Fin nx))}
    (hfeas : IsObserverSDPFeasible Ahat Ghat Chat H ℓ P Q R S K μ)
    (hlip : IsOutputLipschitzOn H f X_dom U_dom ℓ) :
    ∃ (β : ℝ → ℝ → ℝ) (α₁ α₂ : ℝ → ℝ),
      ODE.IsClassKL β ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
      ∀ {t₀ t₁ : ℝ} {uBar : ℝ → EuclideanSpace ℝ (Fin nu)}
        {w : ℝ → EuclideanSpace ℝ (Fin nx)} {v : ℝ → EuclideanSpace ℝ (Fin ny)}
        {x z xHat : ℝ → EuclideanSpace ℝ (Fin nx)} {yBar yHat : ℝ → EuclideanSpace ℝ (Fin ny)},
        t₀ < t₁ → (∀ t ∈ Icc t₀ t₁, uBar t ∈ U_dom) →
        (∀ t ∈ Icc t₀ t₁, x t ∈ X_dom ∧ ∃ xq ∈ X_dom, observerQ H K Chat (xHat t) (yBar t) =
          H.toEuclideanLin xq) →
        ContinuousOn v (Icc t₀ t₁) → MemLp w ∞ (volume.restrict (Icc t₀ t₁)) →
        IsUncertainTrajectoryOn Ahat Ghat Chat H f uBar w v x yBar t₀ t₁ →
        IsObserverTrajectoryOn Ahat Ghat Chat H f (observerJ P S) (observerL P R) K
          uBar yBar z xHat yHat t₀ t₁ →
        ‖x t₁ - xHat t₁‖ ≤ β ‖x t₀ - xHat t₀‖ (t₁ - t₀) +
          α₁ (signalLInfNorm w t₀ t₁) + α₂ (signalLInfNorm v t₀ t₁) := by
  by_cases hnx : 0 < nx
  · obtain ⟨C, c, c₁, c₂, hC, hc, hc₁, hc₂, hcore⟩ := observer_exp_iss_bound_core hnx hfeas
    refine ⟨fun r s ↦ C * r * Real.exp (-c * s), fun r ↦ c₁ * r, fun r ↦ c₂ * r,
      ODE.isClassKL_mul_exp (lt_of_lt_of_le zero_lt_one hC) hc, ODE.isClassKInf_mul_left hc₁,
      ODE.isClassKInf_mul_left hc₂,
      fun {t₀ t₁} uBar w v x z xHat yBar yHat ht₀₁ huBar hdom hv hw hunc hobs ↦ ?_⟩
    rw [isOutputLipschitzOn_iff] at hlip
    refine hcore ht₀₁ (fun t ht ↦ ?_) hv hw hunc hobs
    obtain ⟨hx_dom, xq, hxq_dom, hq_eq⟩ := hdom t ht
    rw [hq_eq]; exact hlip.2 (x t) hx_dom xq hxq_dom (uBar t) (huBar t ht)
  · obtain rfl := Nat.eq_zero_of_not_pos hnx
    refine ⟨fun r s ↦ 1 * r * Real.exp (-1 * s), fun r ↦ 1 * r, fun r ↦ 1 * r,
      ODE.isClassKL_mul_exp zero_lt_one zero_lt_one, ODE.isClassKInf_mul_left zero_lt_one,
      ODE.isClassKInf_mul_left zero_lt_one,
      fun {t₀ t₁} _ w v x _ xHat _ _ _ _ _ _ _ _ _ ↦ ?_⟩
    rw [Subsingleton.elim (x t₁) (xHat t₁), sub_self, norm_zero]
    have h1 := norm_nonneg (x t₀ - xHat t₀); have h2 := Real.exp_pos (-1 * (t₁ - t₀))
    have h3 := signalLInfNorm_nonneg w t₀ t₁; have h4 := signalLInfNorm_nonneg v t₀ t₁
    positivity

/-- **Asymptotic convergence corollary (Section 5)** when `w = 0` and `v = 0` on `[t₀, ∞)`. -/
theorem observer_asymptotic_convergence
    (hfeas : IsObserverSDPFeasible Ahat Ghat Chat H ℓ P Q R S K μ)
    (hlip : IsGlobalFirstArgLipschitz f U_dom ℓ) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ {t₀ : ℝ} {uBar : ℝ → EuclideanSpace ℝ (Fin nu)}
        {w : ℝ → EuclideanSpace ℝ (Fin nx)} {v : ℝ → EuclideanSpace ℝ (Fin ny)}
        {x z xHat : ℝ → EuclideanSpace ℝ (Fin nx)} {yBar yHat : ℝ → EuclideanSpace ℝ (Fin ny)},
        (∀ t, t₀ ≤ t → uBar t ∈ U_dom) → (∀ t, t₀ ≤ t → w t = 0) → (∀ t, t₀ ≤ t → v t = 0) →
        (∀ t, t₀ < t → IsUncertainTrajectoryOn Ahat Ghat Chat H f uBar w v x yBar t₀ t) →
        (∀ t, t₀ < t → IsObserverTrajectoryOn Ahat Ghat Chat H f (observerJ P S) (observerL P R) K
          uBar yBar z xHat yHat t₀ t) →
        (∀ t, t₀ ≤ t → ‖x t - xHat t‖ ≤ β ‖x t₀ - xHat t₀‖ (t - t₀)) ∧
          Tendsto (fun t ↦ x t - xHat t) atTop (𝓝 0) := by
  by_cases hnx : 0 < nx
  · obtain ⟨C, c, _c₁, _c₂, hC, hc, _, _, hcore⟩ := observer_exp_iss_bound_core hnx hfeas
    let β : ℝ → ℝ → ℝ := fun r s ↦ C * r * Real.exp (-c * s)
    have hβ : ODE.IsClassKL β := ODE.isClassKL_mul_exp (lt_of_lt_of_le zero_lt_one hC) hc
    refine ⟨β, hβ, fun {t₀ uBar w v x z xHat yBar yHat} huBar hw hv hunc hobs ↦ ?_⟩
    rw [isGlobalFirstArgLipschitz_iff] at hlip
    have hdecay : ∀ t, t₀ ≤ t → ‖x t - xHat t‖ ≤ β ‖x t₀ - xHat t₀‖ (t - t₀) := fun t ht ↦ by
      rcases ht.eq_or_lt with rfl | ht_lt
      · dsimp only [β]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
        exact le_mul_of_one_le_left (norm_nonneg _) hC
      · have hw0 : signalLInfNorm w t₀ t = 0 := le_antisymm
          (signalLInfNorm_le_of_forall_mem_Icc le_rfl fun s hs ↦ by rw [hw s hs.1, norm_zero])
          (signalLInfNorm_nonneg w t₀ t)
        have hv0 : signalLInfNorm v t₀ t = 0 := le_antisymm
          (signalLInfNorm_le_of_forall_mem_Icc le_rfl fun s hs ↦ by rw [hv s hs.1, norm_zero])
          (signalLInfNorm_nonneg v t₀ t)
        have hbound := hcore ht_lt (fun s hs ↦ hlip.2 _ _ _ (huBar s hs.1))
          (continuousOn_const.congr fun s hs ↦ hv s hs.1)
          (ContinuousOn.memLp_top_Icc (continuousOn_const.congr fun s hs ↦ hw s hs.1))
          (hunc t ht_lt) (hobs t ht_lt)
        rwa [hw0, hv0, mul_zero, mul_zero, add_zero, add_zero] at hbound
    refine ⟨hdecay, squeeze_zero_norm'
      (by filter_upwards [eventually_ge_atTop t₀] with t ht; exact hdecay t ht)
      ((hβ.tendsto_right (norm_nonneg _)).comp
        (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id))⟩
  · obtain rfl := Nat.eq_zero_of_not_pos hnx
    refine ⟨fun r s ↦ 1 * r * Real.exp (-1 * s),
      ODE.isClassKL_mul_exp zero_lt_one zero_lt_one,
      fun {t₀} _ _ _ x _ xHat _ _ _ _ _ _ _ ↦ ⟨fun t _ ↦ ?_, ?_⟩⟩
    · rw [Subsingleton.elim (x t) (xHat t), sub_self, norm_zero]
      have h1 := norm_nonneg (x t₀ - xHat t₀); have h2 := Real.exp_pos (-1 * (t - t₀))
      positivity
    · have h0 : (fun t ↦ x t - xHat t) = fun _ ↦ 0 :=
        funext fun t ↦ by rw [Subsingleton.elim (x t) (xHat t), sub_self]
      rw [h0]; exact tendsto_const_nhds

end Theorem1Statements

end Theorem1

attribute [nolint defsWithUnderscore]
  IsUncertainTrajectoryOn inducedModelUncertainty inducedMeasurementNoise observerM observerN
  observerQ IsObserverTrajectoryOn observerEta lmi1Mat lmi2Mat lmi3Mat observerJ observerL
  IsObserverSDPFeasible

end Papers.arxiv_2211_11258

end
