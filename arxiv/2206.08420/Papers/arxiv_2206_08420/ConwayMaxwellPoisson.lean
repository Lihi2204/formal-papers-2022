module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Jeremias Knoblauch,
   François-Xavier Briol, Chris. J. Oates, "Generalised Bayesian Inference for Discrete
   Intractable Likelihood", arXiv:2206.08420 (v2), https://arxiv.org/abs/2206.08420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08420.Calibration
public import Papers.arxiv_2206_08420.WorkedExamples

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Conway–Maxwell–Poisson Model and Derivative Verification (`subsec: CMP`, `apx:example_3`)

Formalizes the univariate Conway–Maxwell–Poisson (CMP) model (`main_text.tex:399-403`) and the
verification of `HasDerivativeAssumption` in Appendix E.3 (`supplement_text.tex:964-985`) under
standard Lean axioms for `arXiv:2206.08420v2`:
- `cmpUnnorm`, `cmpPartition`, `cmpPMF`, summability on $(0, \infty)^2 \cup ((0, 1) \times \{0\})$,
  and exact reduction to `poissonPMF` when $\theta_2 = 1$;
- Boundary discrepancies at $\theta = (1, 0)$ (non-summable normalizer) and $\theta_1 = 0$ (loss of
  strict positivity) on the paper's claimed domain $[0, 1] \times \{0\}$ (`main_text.tex:402`,
  `## Formalization Notes` Item 4);
- $C^3$ regularity of `cmpPartition` on $(0, \infty)^2$ via smooth cutoff series;
- Exact gradients of `rPlus cmpPMF` and `rMinus cmpPMF ^ 2`, disproofs of the missing factor `2` in
  `supplement_text.tex:969` and the literal sup-norm bounds in `supplement_text.tex:974-975,
  981-982` (`## Formalization Notes` Item 4);
- Verification of `HasDerivativeAssumption` for `cmpPMF` under the log-weighted moment condition,
  the polynomial moment corollary, and the unconditional well-specified `p = cmpPMF θstar`
  corollary.
-/

public section

namespace Papers.arxiv_2206_08420

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### Definitions, Summability, Boundary Discrepancies, and Poisson Specialization (`subsec: CMP`)
-/

section CMPDefinitions

/-- Unnormalized density $\tilde{p}_\theta(x) = \theta_1^x (x!)^{-\theta_2}$ of the
Conway–Maxwell–Poisson model (`main_text.tex:402`) on `ℕ`. -/
noncomputable def cmpUnnorm (θ : EuclideanSpace ℝ (Fin 2)) (x : X (fun _ : Fin 1 ↦ ℕ)) : ℝ :=
  (θ 0) ^ (x 0) * ((x 0).factorial : ℝ) ^ (-θ 1)

/-- Unfolding equation for `cmpUnnorm`. -/
theorem cmpUnnorm_def (θ : EuclideanSpace ℝ (Fin 2)) (x : X (fun _ : Fin 1 ↦ ℕ)) :
    cmpUnnorm θ x = (θ 0) ^ (x 0) * ((x 0).factorial : ℝ) ^ (-θ 1) := by rfl

/-- Pointwise evaluation of `cmpUnnorm`. -/
@[simp] theorem cmpUnnorm_apply (θ : EuclideanSpace ℝ (Fin 2)) (x : X (fun _ : Fin 1 ↦ ℕ)) :
    cmpUnnorm θ x = (θ 0) ^ (x 0) * ((x 0).factorial : ℝ) ^ (-θ 1) := by rfl

/-- Normalizing constant $Z_\theta = \sum_{y=0}^\infty \tilde{p}_\theta(y)$ of the CMP model. -/
noncomputable def cmpPartition (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑' x : X (fun _ : Fin 1 ↦ ℕ), cmpUnnorm θ x

/-- Unfolding equation for `cmpPartition`. -/
theorem cmpPartition_def (θ : EuclideanSpace ℝ (Fin 2)) :
    cmpPartition θ = ∑' x : X (fun _ : Fin 1 ↦ ℕ), cmpUnnorm θ x := by rfl

/-- Normalized probability mass function $p_\theta(x) = \tilde{p}_\theta(x) / Z_\theta$ of the
Conway–Maxwell–Poisson model (`main_text.tex:402`). -/
noncomputable def cmpPMF (θ : EuclideanSpace ℝ (Fin 2)) (x : X (fun _ : Fin 1 ↦ ℕ)) : ℝ :=
  cmpUnnorm θ x / cmpPartition θ

/-- Unfolding equation for `cmpPMF`. -/
theorem cmpPMF_def (θ : EuclideanSpace ℝ (Fin 2)) (x : X (fun _ : Fin 1 ↦ ℕ)) :
    cmpPMF θ x = cmpUnnorm θ x / cmpPartition θ := by rfl

/-- Pointwise evaluation of `cmpPMF`. -/
@[simp] theorem cmpPMF_apply (θ : EuclideanSpace ℝ (Fin 2)) (x : X (fun _ : Fin 1 ↦ ℕ)) :
    cmpPMF θ x = cmpUnnorm θ x / cmpPartition θ := by rfl

private abbrev natXEquiv : X (fun _ : Fin 1 ↦ ℕ) ≃ ℕ :=
  ⟨fun x ↦ x 0, fun n _ ↦ n, fun x ↦ funext fun i ↦ by rw [Fin.eq_zero i], fun _ ↦ rfl⟩

/-- Strict positivity of `cmpUnnorm θ x` whenever `0 < θ 0`. -/
theorem cmpUnnorm_pos {θ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ 0)
    (x : X (fun _ : Fin 1 ↦ ℕ)) : 0 < cmpUnnorm θ x :=
  mul_pos (pow_pos hθ₀ _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _)

private lemma cmpUnnorm_eq_exp {θ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ 0)
    (x : X (fun _ : Fin 1 ↦ ℕ)) :
    cmpUnnorm θ x =
      Real.exp ((x 0 : ℝ) * Real.log (θ 0) - θ 1 * Real.log ((x 0).factorial : ℝ)) := by
  rw [cmpUnnorm_def, ← Real.exp_log hθ₀, ← Real.exp_nat_mul, Real.exp_log hθ₀,
    Real.rpow_def_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (x 0))), ← Real.exp_add]
  congr 1; ring

private lemma summable_poly_mul_pow_mul_factorial_rpow (M : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {ν : ℝ} (hν : 0 < ν) :
    Summable (fun y : ℕ ↦ ((y : ℝ) + 1) ^ M * R ^ y * (y.factorial : ℝ) ^ (-ν)) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun y hy ↦ ?_
    have hy0 : y ≠ 0 := by simpa using hy
    simp [zero_pow hy0]
  · let u : ℕ → ℝ := fun y ↦ ((y : ℝ) + 1) ^ M * R ^ y * (y.factorial : ℝ) ^ (-ν)
    have hpos : ∀ y : ℕ, 0 < u y := fun y ↦
      mul_pos (mul_pos (pow_pos (by positivity) M) (pow_pos hR_pos y))
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos y)) _)
    have hratio : ∀ y : ℕ, ‖u (y + 1)‖ / ‖u y‖ =
        (((y : ℝ) + 2) / ((y : ℝ) + 1)) ^ M * R * ((y : ℝ) + 1) ^ (-ν) := fun y ↦ by
      rw [Real.norm_of_nonneg (hpos _).le, Real.norm_of_nonneg (hpos _).le]
      dsimp only [u]
      have hfac : ((y + 1).factorial : ℝ) ^ (-ν) =
          ((y : ℝ) + 1) ^ (-ν) * (y.factorial : ℝ) ^ (-ν) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
        push_cast; rfl
      rw [hfac, pow_succ R y, div_pow]
      push_cast
      have h1 : ((y : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (y.factorial : ℝ) ^ (-ν) ≠ 0 :=
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos y)) _).ne'
      have h3 : R ^ y ≠ 0 := (pow_pos hR_pos y).ne'
      field_simp [h1, h2, h3, pow_ne_zero M h1]
      ring
    have htend : Tendsto (fun y : ℕ ↦ ‖u (y + 1)‖ / ‖u y‖) atTop (𝓝 0) := by
      simp_rw [hratio]
      have hdiv : Tendsto (fun y : ℕ ↦ ((y : ℝ) + 2) / ((y : ℝ) + 1)) atTop (𝓝 1) := by
        have heq : (fun y : ℕ ↦ ((y : ℝ) + 2) / ((y : ℝ) + 1)) =
            fun y : ℕ ↦ 1 + ((y : ℝ) + 1)⁻¹ := funext fun y ↦ by
          have h1 : ((y : ℝ) + 1) ≠ 0 := by positivity
          field_simp [h1]; ring
        rw [heq]
        simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      have hpowM : Tendsto (fun y : ℕ ↦ (((y : ℝ) + 2) / ((y : ℝ) + 1)) ^ M * R) atTop (𝓝 R) := by
        simpa using (hdiv.pow M).mul_const R
      have hrpow : Tendsto (fun y : ℕ ↦ ((y : ℝ) + 1) ^ (-ν)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hν).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using hpowM.mul hrpow
    exact summable_of_ratio_test_tendsto_lt_one zero_lt_one
      (Eventually.of_forall fun y ↦ (hpos y).ne') htend

/-- Summability of `cmpUnnorm θ` on $(0, \infty)^2$. -/
theorem cmpUnnorm_summable {θ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ 0) (hθ₁ : 0 < θ 1) :
    Summable (cmpUnnorm θ) := by
  have hs := summable_poly_mul_pow_mul_factorial_rpow 0 hθ₀.le hθ₁
  refine (natXEquiv.summable_iff.mpr hs).congr fun x ↦ ?_
  simp

/-- Summability of `cmpUnnorm θ` on `[0, 1) × {0}`, where `cmpPartition θ = (1 - θ 0)⁻¹`. -/
theorem cmpUnnorm_summable_zero_disp {θ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 ≤ θ 0)
    (hθ₀_lt : θ 0 < 1) (hθ₁ : θ 1 = 0) :
    Summable (cmpUnnorm θ) ∧ cmpPartition θ = (1 - θ 0)⁻¹ := by
  have hg := hasSum_geometric_of_lt_one hθ₀ hθ₀_lt
  have hsum : HasSum (cmpUnnorm θ) (1 - θ 0)⁻¹ :=
    (natXEquiv.hasSum_iff.mpr hg).congr_fun fun x ↦ by
      simp [hθ₁]
  exact ⟨hsum.summable, hsum.tsum_eq⟩

/-- **Formalization note (`## Formalization Notes` Item 4, `main_text.tex:402`)**: at
`(1, 0) ∈ [0, 1] × {0}`, `cmpUnnorm` is identically `1`, so it is NOT summable and fails to define
a normalized probability distribution. -/
theorem cmp_boundary_one_zero_not_summable :
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    ¬ Summable (cmpUnnorm θ) ∧ cmpPartition θ = 0 ∧ (∀ x, cmpPMF θ x = 0) ∧
      ¬ IsPosProbDist (cmpPMF θ) := by
  intro θ
  have h1 : ∀ x : X (fun _ : Fin 1 ↦ ℕ), cmpUnnorm θ x = 1 := fun x ↦ by
    simp [θ]
  have hinf : Infinite (X (fun _ : Fin 1 ↦ ℕ)) :=
    natXEquiv.infinite_iff.mpr inferInstance
  have hns : ¬ Summable (cmpUnnorm θ) := fun hsum ↦ by
    have hconst : Summable (fun _ : X (fun _ : Fin 1 ↦ ℕ) ↦ (1 : ℝ)) := hsum.congr h1
    have h0 := hconst.tendsto_cofinite_zero
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)
  have hZ0 : cmpPartition θ = 0 := tsum_eq_zero_of_not_summable hns
  have hpmf0 : ∀ x, cmpPMF θ x = 0 := fun x ↦ by simp [hZ0]
  refine ⟨hns, hZ0, hpmf0, fun hp ↦ ?_⟩
  have hpos := hp.pos (fun _ ↦ 0)
  rw [hpmf0] at hpos
  exact lt_irrefl 0 hpos

/-- **Formalization note (`## Formalization Notes` Item 4, `main_text.tex:402`)**: for any `θ` with
`θ 0 = 0` (such as `(0, 0) ∈ [0, 1] × {0}`), `cmpUnnorm θ x` and `cmpPMF θ x` vanish for all
`x ≥ 1`, so `cmpPMF θ` is NOT a strictly positive probability distribution (`IsPosProbDist`). -/
theorem cmp_boundary_zero_not_pos (θ : EuclideanSpace ℝ (Fin 2)) (hθ₀ : θ 0 = 0) :
    (∀ x : X (fun _ : Fin 1 ↦ ℕ), 1 ≤ x 0 → cmpUnnorm θ x = 0 ∧ cmpPMF θ x = 0) ∧
      ¬ IsPosProbDist (cmpPMF θ) := by
  have hv : ∀ x : X (fun _ : Fin 1 ↦ ℕ), 1 ≤ x 0 → cmpUnnorm θ x = 0 ∧ cmpPMF θ x = 0 :=
    fun x hx ↦ by
      have h0 : cmpUnnorm θ x = 0 := by
        rw [cmpUnnorm_def, hθ₀, zero_pow (Nat.ne_of_gt hx), zero_mul]
      exact ⟨h0, by rw [cmpPMF_def, h0, zero_div]⟩
  refine ⟨hv, fun hp ↦ ?_⟩
  have hpos := hp.pos (fun _ ↦ 1)
  rw [(hv (fun _ ↦ 1) le_rfl).2] at hpos
  exact lt_irrefl 0 hpos

/-- Strict positivity of `cmpPartition θ` on `(0, ∞)^2`. -/
theorem cmpPartition_pos {θ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ 0) (hθ₁ : 0 < θ 1) :
    0 < cmpPartition θ :=
  (cmpUnnorm_summable hθ₀ hθ₁).tsum_pos (fun x ↦ (cmpUnnorm_pos hθ₀ x).le) (fun _ ↦ 0)
    (cmpUnnorm_pos hθ₀ _)

/-- `cmpPMF θ` is a positive probability distribution for every `θ` in `(0, ∞)^2`. -/
theorem cmpPMF_isPosProbDist {θ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ 0) (hθ₁ : 0 < θ 1) :
    IsPosProbDist (cmpPMF θ) := by
  have hsum := cmpUnnorm_summable hθ₀ hθ₁
  have hZ := cmpPartition_pos hθ₀ hθ₁
  refine (isPosProbDist_iff _).mpr ⟨fun x ↦ div_pos (cmpUnnorm_pos hθ₀ x) hZ, hsum.div_const _, ?_⟩
  simp_rw [cmpPMF_def, tsum_div_const]
  exact div_self hZ.ne'

/-- `cmpPMF θ` is also a positive probability distribution on the interior dispersion-zero edge
`(0, 1) × {0}`. -/
theorem cmpPMF_isPosProbDist_zero_disp {θ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ 0)
    (hθ₀_lt : θ 0 < 1) (hθ₁ : θ 1 = 0) : IsPosProbDist (cmpPMF θ) := by
  obtain ⟨hsum, hZeq⟩ := cmpUnnorm_summable_zero_disp hθ₀.le hθ₀_lt hθ₁
  have hZ : 0 < cmpPartition θ := by rw [hZeq]; exact inv_pos.mpr (sub_pos.mpr hθ₀_lt)
  refine (isPosProbDist_iff _).mpr ⟨fun x ↦ div_pos (cmpUnnorm_pos hθ₀ x) hZ, hsum.div_const _, ?_⟩
  simp_rw [cmpPMF_def, tsum_div_const]
  exact div_self hZ.ne'

/-- When $\theta_2 = 1$ ($\theta_1 > 0$), `cmpPMF θ` recovers the standard Poisson model
`poissonPMF` (`main_text.tex:402`). -/
theorem cmpPMF_one_eq_poisson {θ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ 0) (hθ₁ : θ 1 = 1) :
    cmpPMF θ = poissonPMF (WithLp.toLp 2 fun _ : Fin 1 ↦ θ 0) := by
  have hunn : ∀ x : X (fun _ : Fin 1 ↦ ℕ),
      cmpUnnorm θ x = Real.exp (θ 0) * poissonPMF (WithLp.toLp 2 fun _ : Fin 1 ↦ θ 0) x :=
    fun x ↦ by
      rw [cmpUnnorm_def, hθ₁, poissonPMF_def, Real.rpow_neg_one, ← div_eq_mul_inv,
        ← mul_div_assoc]
      have hexp : Real.exp (θ 0) * Real.exp (-(θ 0)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      congr 1
      calc (θ 0) ^ (x 0) = (Real.exp (θ 0) * Real.exp (-(θ 0))) * (θ 0) ^ (x 0) := by
            rw [hexp, one_mul]
        _ = Real.exp (θ 0) * (Real.exp (-(θ 0)) * (θ 0) ^ (x 0)) := by ring
  have hZ : cmpPartition θ = Real.exp (θ 0) := by
    rw [cmpPartition_def]
    simp_rw [hunn, tsum_mul_left]
    rw [(poissonPMF_isPosProbDist hθ₀).tsum_eq_one, mul_one]
  funext x
  rw [cmpPMF_apply, hunn x, hZ, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

end CMPDefinitions

/-! ### Smoothness of `cmpPartition` and `cmpPMF` on $(0, \infty)^2$ -/

section CMPSmoothness

private noncomputable def proj2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma proj2_apply (i : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) : proj2 i θ = θ i := rfl

private lemma norm_proj2_le (i : Fin 2) : ‖proj2 i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun θ ↦ ?_
  rw [one_mul, proj2_apply]
  simpa using PiLp.norm_apply_le θ i

private lemma log_factorial_le_sq (y : ℕ) : Real.log (y.factorial : ℝ) ≤ (y : ℝ) ^ 2 := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y))]
    have hlog : Real.log ((y : ℝ) + 1) ≤ (y : ℝ) := by
      simpa using Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (y : ℝ) + 1)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) y]

private lemma exists_bound_iteratedDeriv_of_const_outside {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {L R c : ℝ} (hL : ∀ t < L, φ t = c)
    (hR : ∀ t, R < t → φ t = c) (m : ℕ) (_hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖iteratedDeriv m φ t‖ ≤ C := by
  have hcont : Continuous (fun t ↦ ‖iteratedDeriv m φ t‖) :=
    (hφ.continuous_iteratedDeriv (m := m) (by simp)).norm
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.bddAbove_image hcont.continuousOn
  refine ⟨max C₀ 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases htL : t < L
  · have hev : φ =ᶠ[𝓝 t] fun _ ↦ c := Filter.Eventually.mono (isOpen_Iio.mem_nhds htL) hL
    have hevF : iteratedFDeriv ℝ m φ t = iteratedFDeriv ℝ m (fun _ : ℝ ↦ c) t :=
      (hev.iteratedFDeriv ℝ m).eq_of_nhds
    have h0 : iteratedDeriv m φ t = 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv, hevF, iteratedFDeriv_const_of_ne (by omega : m ≠ 0)]
      simp
    rw [h0, norm_zero]; exact le_max_right _ _
  · by_cases htR : R < t
    · have hev : φ =ᶠ[𝓝 t] fun _ ↦ c := Filter.Eventually.mono (isOpen_Ioi.mem_nhds htR) hR
      have hevF : iteratedFDeriv ℝ m φ t = iteratedFDeriv ℝ m (fun _ : ℝ ↦ c) t :=
        (hev.iteratedFDeriv ℝ m).eq_of_nhds
      have h0 : iteratedDeriv m φ t = 0 := by
        rw [iteratedDeriv_eq_iteratedFDeriv, hevF, iteratedFDeriv_const_of_ne (by omega : m ≠ 0)]
        simp
      rw [h0, norm_zero]; exact le_max_right _ _
    · have htIcc : t ∈ Set.Icc L R := ⟨not_lt.mp htL, not_lt.mp htR⟩
      exact (hC₀ ⟨t, htIcc, rfl⟩).trans (le_max_left _ _)

private lemma norm_iteratedFDeriv_proj2_le (i : Fin 2) (θ : EuclideanSpace ℝ (Fin 2))
    (j : ℕ) (hj : 1 ≤ j) : ‖iteratedFDeriv ℝ j (proj2 i) θ‖ ≤ 1 := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hj₂
  · rw [norm_iteratedFDeriv_one, (proj2 i).fderiv]; exact norm_proj2_le i
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have hid : iteratedFDeriv ℝ (k + 2) (proj2 i) θ = 0 := by
      have hfd : (fun y ↦ fderiv ℝ (⇑(proj2 i)) y) = fun _ ↦ proj2 i :=
        funext fun _ ↦ (proj2 i).fderiv
      rw [iteratedFDeriv_succ_eq_comp_right]
      have hf1 : iteratedFDeriv ℝ (k + 1) (fun y ↦ fderiv ℝ (⇑(proj2 i)) y) θ = 0 := by
        rw [hfd, iteratedFDeriv_const_of_ne (by omega : k + 1 ≠ 0)]; rfl
      change (continuousMultilinearCurryRightEquiv' ℝ (k + 1)
        (EuclideanSpace ℝ (Fin 2)) ℝ).symm
        (iteratedFDeriv ℝ (k + 1) (fun y ↦ fderiv ℝ (⇑(proj2 i)) y) θ) = 0
      rw [hf1, map_zero]
    simp [hid]

private lemma norm_iteratedFDeriv_comp_proj2_le (i : Fin 2) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) {M : ℝ}
    (hM : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ u : ℝ, ‖iteratedDeriv m g u‖ ≤ M)
    (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (θ : EuclideanSpace ℝ (Fin 2)) :
    ‖iteratedFDeriv ℝ k (g ∘ proj2 i) θ‖ ≤
      (∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ)) * M := by
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 1 le_rfl (by omega) 0)
  have hfdb := ContDiffAt.norm_iteratedFDeriv_comp_le_sum (E := EuclideanSpace ℝ (Fin 2))
    (F := ℝ) (G := ℝ) ((hg.of_le (by simp)).contDiffAt (x := proj2 i θ))
    ((proj2 i).contDiff (n := k)).contDiffAt
    (fun j hj₁ _ ↦ norm_iteratedFDeriv_proj2_le i θ j hj₁)
  have hsum : (∑ c : OrderedFinpartition k, ‖iteratedFDeriv ℝ c.length g (proj2 i θ)‖) ≤
      (∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ)) * M := by
    have hcard : ∀ c : OrderedFinpartition k, ‖iteratedFDeriv ℝ c.length g (proj2 i θ)‖ ≤ M :=
      fun c ↦ by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hM c.length (Nat.succ_le_of_lt (c.length_pos (by omega)))
          (c.length_le.trans hk3) _
    refine (Finset.sum_le_sum fun c _ ↦ hcard c).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hM_nn
    exact Finset.single_le_sum (f := fun m ↦ (Fintype.card (OrderedFinpartition m) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
  refine hfdb.trans ?_
  simpa only [max_self, one_pow, one_mul] using hsum

/-- Smoothness $C^3$ of `cmpPartition` on $(0, \infty)^2$. -/
theorem cmpPartition_contDiffOn :
    ContDiffOn ℝ 3 cmpPartition {θ : EuclideanSpace ℝ (Fin 2) | 0 < θ 0 ∧ 0 < θ 1} := by
  intro θ₀ ⟨hθ₀_pos, hθ₁_pos⟩
  let b₁ : ℝ := θ₀ 0 + 1
  let a₂ : ℝ := θ₀ 1 / 2
  let b₂ : ℝ := θ₀ 1 + 1
  let δ : ℝ := a₂ / 2
  have hδ_pos : 0 < δ := by positivity
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    {θ | 0 < θ 0 ∧ θ 0 < b₁ ∧ a₂ < θ 1 ∧ θ 1 < b₂}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const (proj2 0).continuous).inter
      ((isOpen_lt (proj2 0).continuous continuous_const).inter
        ((isOpen_lt continuous_const (proj2 1).continuous).inter
          (isOpen_lt (proj2 1).continuous continuous_const)))
  have hθ₀_V : θ₀ ∈ V := ⟨hθ₀_pos, by dsimp [b₁]; linarith, by dsimp [a₂]; linarith,
    by dsimp [b₂]; linarith⟩
  let clamp1 : ℝ → ℝ := fun t ↦
    t * Real.smoothTransition (t + 1) * (1 - Real.smoothTransition (t - b₁))
  let clamp2 : ℝ → ℝ := fun t ↦
    δ + (t - δ) * Real.smoothTransition ((t - δ) / δ) * (1 - Real.smoothTransition (t - b₂))
  have hc1_cd : ContDiff ℝ (⊤ : ℕ∞) clamp1 :=
    (contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hc2_cd : ContDiff ℝ (⊤ : ℕ∞) clamp2 :=
    contDiff_const.add
      (((contDiff_id.sub contDiff_const).mul
        (Real.smoothTransition.contDiff.comp
          ((contDiff_id.sub contDiff_const).div_const δ))).mul
        (contDiff_const.sub (Real.smoothTransition.contDiff.comp
          (contDiff_id.sub contDiff_const))))
  have hc1_outL : ∀ t < -1, clamp1 t = 0 := fun t ht ↦ by
    have : Real.smoothTransition (t + 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [clamp1, this]
  have hc1_outR : ∀ t, b₁ + 1 < t → clamp1 t = 0 := fun t ht ↦ by
    have : Real.smoothTransition (t - b₁) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [clamp1, this]
  have hc1_bd : ∀ t : ℝ, |clamp1 t| ≤ b₁ + 1 := fun t ↦ by
    by_cases htL : t < -1
    · rw [hc1_outL t htL, abs_zero]; positivity
    · by_cases htR : b₁ + 1 < t
      · rw [hc1_outR t htR, abs_zero]; positivity
      · have htabs : |t| ≤ b₁ + 1 := abs_le.mpr ⟨by dsimp [b₁]; linarith, by linarith⟩
        have hs1 : |Real.smoothTransition (t + 1)| ≤ 1 := abs_le.mpr
          ⟨by linarith [Real.smoothTransition.nonneg (t + 1)], Real.smoothTransition.le_one _⟩
        have hs2 : |1 - Real.smoothTransition (t - b₁)| ≤ 1 := abs_le.mpr
          ⟨by linarith [Real.smoothTransition.le_one (t - b₁)],
           by linarith [Real.smoothTransition.nonneg (t - b₁)]⟩
        dsimp only [clamp1]; rw [abs_mul, abs_mul]
        calc |t| * |Real.smoothTransition (t + 1)| * |1 - Real.smoothTransition (t - b₁)|
          _ ≤ (b₁ + 1) * 1 * 1 := mul_le_mul (mul_le_mul htabs hs1 (abs_nonneg _) (by positivity))
              hs2 (abs_nonneg _) (by positivity)
          _ = b₁ + 1 := by ring
  have hc1_eq : ∀ t : ℝ, 0 ≤ t → t ≤ b₁ → clamp1 t = t := fun t ht0 htb ↦ by
    have hs1 : Real.smoothTransition (t + 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have hs2 : Real.smoothTransition (t - b₁) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [clamp1, hs1, hs2]
  have hc2_outL : ∀ t < δ, clamp2 t = δ := fun t ht ↦ by
    have : Real.smoothTransition ((t - δ) / δ) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)
    simp [clamp2, this]
  have hc2_outR : ∀ t, b₂ + 1 < t → clamp2 t = δ := fun t ht ↦ by
    have : Real.smoothTransition (t - b₂) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [clamp2, this]
  have hc2_ge : ∀ t : ℝ, δ ≤ clamp2 t := fun t ↦ by
    by_cases ht : t ≤ δ
    · have : Real.smoothTransition ((t - δ) / δ) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)
      simp [clamp2, this]
    · have h1 : 0 ≤ (t - δ) := by linarith
      have h2 : 0 ≤ Real.smoothTransition ((t - δ) / δ) := Real.smoothTransition.nonneg _
      have h3 : 0 ≤ 1 - Real.smoothTransition (t - b₂) :=
        sub_nonneg.mpr (Real.smoothTransition.le_one _)
      dsimp only [clamp2]
      linarith [mul_nonneg (mul_nonneg h1 h2) h3]
  have hc2_eq : ∀ t : ℝ, a₂ ≤ t → t ≤ b₂ → clamp2 t = t := fun t hta htb ↦ by
    have ha2 : 1 ≤ (t - δ) / δ := (one_le_div hδ_pos).mpr (by dsimp [δ]; linarith)
    have hs1 : Real.smoothTransition ((t - δ) / δ) = 1 :=
      Real.smoothTransition.one_of_one_le ha2
    have hs2 : Real.smoothTransition (t - b₂) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    dsimp only [clamp2]; rw [hs1, hs2]; ring
  have mk_bd (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {L R c : ℝ}
      (hL : ∀ t < L, φ t = c) (hR : ∀ t, R < t → φ t = c) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ t : ℝ, ‖iteratedDeriv m φ t‖ ≤ M := by
    obtain ⟨C1, hC1_nn, hC1⟩ := exists_bound_iteratedDeriv_of_const_outside hφ hL hR 1 le_rfl
    obtain ⟨C2, hC2_nn, hC2⟩ := exists_bound_iteratedDeriv_of_const_outside hφ hL hR 2 (by norm_num)
    obtain ⟨C3, hC3_nn, hC3⟩ := exists_bound_iteratedDeriv_of_const_outside hφ hL hR 3 (by norm_num)
    refine ⟨max C1 (max C2 C3), le_trans hC1_nn (le_max_left _ _), fun m hm1 hm3 t ↦ ?_⟩
    interval_cases m
    · exact (hC1 t).trans (le_max_left _ _)
    · exact (hC2 t).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hC3 t).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨M1_raw, _, hM1⟩ := mk_bd clamp1 hc1_cd hc1_outL hc1_outR
  obtain ⟨M2_raw, _, hM2⟩ := mk_bd clamp2 hc2_cd hc2_outL hc2_outR
  let K_part : ℝ := ∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ)
  let M1 : ℝ := K_part * M1_raw
  let M2 : ℝ := K_part * M2_raw
  let φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := clamp1 ∘ proj2 0
  let φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := clamp2 ∘ proj2 1
  have hφ₁_cd : ContDiff ℝ 3 φ₁ := (hc1_cd.of_le (by simp)).comp (proj2 0).contDiff
  have hφ₂_cd : ContDiff ℝ 3 φ₂ := (hc2_cd.of_le (by simp)).comp (proj2 1).contDiff
  have hφ₁_bd : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ θ, ‖iteratedFDeriv ℝ k φ₁ θ‖ ≤ M1 :=
    fun k hk1 hk3 θ ↦ norm_iteratedFDeriv_comp_proj2_le 0 hc1_cd hM1 k hk1 hk3 θ
  have hφ₂_bd : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ θ, ‖iteratedFDeriv ℝ k φ₂ θ‖ ≤ M2 :=
    fun k hk1 hk3 θ ↦ norm_iteratedFDeriv_comp_proj2_le 1 hc2_cd hM2 k hk1 hk3 θ
  let R₁ : ℝ := max 1 (b₁ + 1)
  have hR₁_ge1 : 1 ≤ R₁ := le_max_left _ _
  let K₁ : ℝ := max 1 M1 ^ 3 * K_part
  let K₂ : ℝ := max 1 M2 ^ 3 * K_part
  let C_tot : ℝ := 8 * K₁ * K₂
  have hK_part_ge1 : 1 ≤ K_part := by
    have h0 : (Fintype.card (OrderedFinpartition 0) : ℝ) ≤ K_part :=
      Finset.single_le_sum (f := fun m ↦ (Fintype.card (OrderedFinpartition m) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (by norm_num))
    have hc : 1 ≤ Fintype.card (OrderedFinpartition 0) := by
      have : Nonempty (OrderedFinpartition 0) := ⟨default⟩
      exact Fintype.card_pos
    exact (by exact_mod_cast hc : (1 : ℝ) ≤ Fintype.card (OrderedFinpartition 0)).trans h0
  have hK₁_ge1 : 1 ≤ K₁ := by
    dsimp only [K₁]
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ max 1 M1 ^ 3 * K_part :=
          mul_le_mul (one_le_pow₀ (le_max_left 1 M1)) hK_part_ge1 zero_le_one (by positivity)
  have hK₂_ge1 : 1 ≤ K₂ := by
    dsimp only [K₂]
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ max 1 M2 ^ 3 * K_part :=
          mul_le_mul (one_le_pow₀ (le_max_left 1 M2)) hK_part_ge1 zero_le_one (by positivity)
  let cmpCut : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun y θ ↦
    (φ₁ θ) ^ y * Real.exp (-Real.log (y.factorial : ℝ) * φ₂ θ)
  let v : ℕ → ℕ → ℝ := fun _ y ↦ C_tot * ((y : ℝ) + 1) ^ 9 * R₁ ^ y * (y.factorial : ℝ) ^ (-δ)
  have hcut_cd : ∀ y : ℕ, ContDiff ℝ 3 (cmpCut y) := fun y ↦
    (hφ₁_cd.pow y).mul (Real.contDiff_exp.comp (contDiff_const.mul hφ₂_cd))
  have hv_sum : ∀ k : ℕ, (k : ℕ∞) ≤ 3 → Summable (v k) := fun _ _ ↦ by
    have hs := (summable_poly_mul_pow_mul_factorial_rpow 9 (zero_le_one.trans hR₁_ge1)
      hδ_pos).mul_left C_tot
    refine hs.congr fun y ↦ ?_; dsimp only [v]; ring
  have hcut_bd : ∀ (k : ℕ) (y : ℕ) (θ : EuclideanSpace ℝ (Fin 2)), (k : ℕ∞) ≤ 3 →
      ‖iteratedFDeriv ℝ k (cmpCut y) θ‖ ≤ v k y := fun k y θ hkN ↦ by
    have hk3 : k ≤ 3 := by exact_mod_cast hkN
    let g_y : ℝ → ℝ := fun u ↦ u ^ y
    let h_y : ℝ → ℝ := fun w ↦ Real.exp (-Real.log (y.factorial : ℝ) * w)
    have hgy_cd : ContDiff ℝ 3 g_y := contDiff_id.pow y
    have hhy_cd : ContDiff ℝ 3 h_y := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hgy_bd : ∀ j : ℕ, j ≤ 3 →
        ‖iteratedFDeriv ℝ j (g_y ∘ φ₁) θ‖ ≤ K₁ * ((y : ℝ) + 1) ^ 3 * R₁ ^ y := fun j hj3 ↦ by
      have hj_pow : ∀ m : ℕ, m ≤ 3 → ‖iteratedDeriv m g_y (φ₁ θ)‖ ≤ ((y : ℝ) + 1) ^ 3 * R₁ ^ y :=
        fun m hm3 ↦ by
          rw [iteratedDeriv_pow y m, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), norm_pow,
            Real.norm_eq_abs]
          have hdf : (y.descFactorial m : ℝ) ≤ ((y : ℝ) + 1) ^ 3 := by
            have h1 : y.descFactorial m ≤ y ^ m := Nat.descFactorial_le_pow y m
            have h2 : (y ^ m : ℝ) ≤ ((y : ℝ) + 1) ^ m := by
              exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ y) m
            exact (by exact_mod_cast h1 : (y.descFactorial m : ℝ) ≤ (y : ℝ) ^ m).trans
              (h2.trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) y]) hm3))
          have hr : |φ₁ θ| ^ (y - m) ≤ R₁ ^ y :=
            (pow_le_pow_left₀ (abs_nonneg _) ((hc1_bd (proj2 0 θ)).trans (le_max_right _ _))
              (y - m)).trans (pow_le_pow_right₀ hR₁_ge1 (Nat.sub_le y m))
          exact mul_le_mul hdf hr (by positivity) (by positivity)
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · rw [norm_iteratedFDeriv_zero]
        have h0 := hj_pow 0 (by omega)
        rw [iteratedDeriv_zero] at h0
        dsimp only [Function.comp_apply]
        calc ‖g_y (φ₁ θ)‖ ≤ ((y : ℝ) + 1) ^ 3 * R₁ ^ y := h0
          _ ≤ K₁ * (((y : ℝ) + 1) ^ 3 * R₁ ^ y) :=
              le_mul_of_one_le_left (by positivity) hK₁_ge1
          _ = K₁ * ((y : ℝ) + 1) ^ 3 * R₁ ^ y := by ring
      · have hfdb := ContDiffAt.norm_iteratedFDeriv_comp_le_sum (E := EuclideanSpace ℝ (Fin 2))
          (F := ℝ) (G := ℝ) ((hgy_cd.of_le (by exact_mod_cast hj3)).contDiffAt)
          ((hφ₁_cd.of_le (by exact_mod_cast hj3)).contDiffAt)
          (fun m hm1 hm2 ↦ hφ₁_bd m hm1 (hm2.trans hj3) θ)
        have hsum : (∑ c : OrderedFinpartition j, ‖iteratedFDeriv ℝ c.length g_y (φ₁ θ)‖) ≤
            K_part * (((y : ℝ) + 1) ^ 3 * R₁ ^ y) := by
          have hc : ∀ c : OrderedFinpartition j,
              ‖iteratedFDeriv ℝ c.length g_y (φ₁ θ)‖ ≤ ((y : ℝ) + 1) ^ 3 * R₁ ^ y := fun c ↦ by
            rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
            exact hj_pow c.length (c.length_le.trans hj3)
          refine (Finset.sum_le_sum fun c _ ↦ hc c).trans ?_
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Finset.single_le_sum (f := fun m ↦ (Fintype.card (OrderedFinpartition m) : ℝ))
            (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
        refine hfdb.trans ?_
        have hpow : max 1 M1 ^ j ≤ max 1 M1 ^ 3 := pow_le_pow_right₀ (le_max_left _ _) hj3
        calc max 1 M1 ^ j * ∑ c : OrderedFinpartition j, ‖iteratedFDeriv ℝ c.length g_y (φ₁ θ)‖
          _ ≤ max 1 M1 ^ 3 * (K_part * (((y : ℝ) + 1) ^ 3 * R₁ ^ y)) :=
              mul_le_mul hpow hsum (by positivity) (by positivity)
          _ = K₁ * ((y : ℝ) + 1) ^ 3 * R₁ ^ y := by dsimp only [K₁]; ring
    have hhy_bd : ∀ j : ℕ, j ≤ 3 →
        ‖iteratedFDeriv ℝ j (h_y ∘ φ₂) θ‖ ≤
          K₂ * ((y : ℝ) + 1) ^ 6 * (y.factorial : ℝ) ^ (-δ) := fun j hj3 ↦ by
      have hlog_nn : 0 ≤ Real.log (y.factorial : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.factorial_pos y)
      have hj_exp : ∀ m : ℕ, m ≤ 3 →
          ‖iteratedDeriv m h_y (φ₂ θ)‖ ≤ ((y : ℝ) + 1) ^ 6 * (y.factorial : ℝ) ^ (-δ) :=
        fun m hm3 ↦ by
          have hid := congr_fun (iteratedDeriv_exp_const_mul m (-Real.log (y.factorial : ℝ))) (φ₂ θ)
          change iteratedDeriv m h_y (φ₂ θ) = _ at hid
          rw [hid, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg hlog_nn,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          have hlog_pow : Real.log (y.factorial : ℝ) ^ m ≤ ((y : ℝ) + 1) ^ 6 := by
            have h1 : Real.log (y.factorial : ℝ) ≤ ((y : ℝ) + 1) ^ 2 :=
              (log_factorial_le_sq y).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) y])
            have h2 : 1 ≤ ((y : ℝ) + 1) ^ 2 :=
              one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) y])
            calc Real.log (y.factorial : ℝ) ^ m
              _ ≤ (((y : ℝ) + 1) ^ 2) ^ m := pow_le_pow_left₀ hlog_nn h1 m
              _ ≤ (((y : ℝ) + 1) ^ 2) ^ 3 := pow_le_pow_right₀ h2 hm3
              _ = ((y : ℝ) + 1) ^ 6 := by ring
          have hexp_le : Real.exp (-Real.log (y.factorial : ℝ) * φ₂ θ) ≤
              (y.factorial : ℝ) ^ (-δ) := by
            rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos y)), Real.exp_le_exp]
            have hle : δ ≤ φ₂ θ := hc2_ge (proj2 1 θ)
            rw [neg_mul, mul_neg, neg_le_neg_iff]
            exact mul_le_mul_of_nonneg_left hle hlog_nn
          exact mul_le_mul hlog_pow hexp_le (Real.exp_pos _).le (by positivity)
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · rw [norm_iteratedFDeriv_zero]
        have h0 := hj_exp 0 (by omega)
        rw [iteratedDeriv_zero] at h0
        dsimp only [Function.comp_apply]
        calc ‖h_y (φ₂ θ)‖ ≤ ((y : ℝ) + 1) ^ 6 * (y.factorial : ℝ) ^ (-δ) := h0
          _ ≤ K₂ * (((y : ℝ) + 1) ^ 6 * (y.factorial : ℝ) ^ (-δ)) :=
              le_mul_of_one_le_left (by positivity) hK₂_ge1
          _ = K₂ * ((y : ℝ) + 1) ^ 6 * (y.factorial : ℝ) ^ (-δ) := by ring
      · have hfdb := ContDiffAt.norm_iteratedFDeriv_comp_le_sum (E := EuclideanSpace ℝ (Fin 2))
          (F := ℝ) (G := ℝ) ((hhy_cd.of_le (by exact_mod_cast hj3)).contDiffAt)
          ((hφ₂_cd.of_le (by exact_mod_cast hj3)).contDiffAt)
          (fun m hm1 hm2 ↦ hφ₂_bd m hm1 (hm2.trans hj3) θ)
        have hsum : (∑ c : OrderedFinpartition j, ‖iteratedFDeriv ℝ c.length h_y (φ₂ θ)‖) ≤
            K_part * (((y : ℝ) + 1) ^ 6 * (y.factorial : ℝ) ^ (-δ)) := by
          have hc : ∀ c : OrderedFinpartition j,
              ‖iteratedFDeriv ℝ c.length h_y (φ₂ θ)‖ ≤
                ((y : ℝ) + 1) ^ 6 * (y.factorial : ℝ) ^ (-δ) := fun c ↦ by
            rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
            exact hj_exp c.length (c.length_le.trans hj3)
          refine (Finset.sum_le_sum fun c _ ↦ hc c).trans ?_
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Finset.single_le_sum (f := fun m ↦ (Fintype.card (OrderedFinpartition m) : ℝ))
            (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
        refine hfdb.trans ?_
        have hpow : max 1 M2 ^ j ≤ max 1 M2 ^ 3 := pow_le_pow_right₀ (le_max_left _ _) hj3
        calc max 1 M2 ^ j * ∑ c : OrderedFinpartition j, ‖iteratedFDeriv ℝ c.length h_y (φ₂ θ)‖
          _ ≤ max 1 M2 ^ 3 * (K_part * (((y : ℝ) + 1) ^ 6 * (y.factorial : ℝ) ^ (-δ))) :=
              mul_le_mul hpow hsum (by positivity) (by positivity)
          _ = K₂ * ((y : ℝ) + 1) ^ 6 * (y.factorial : ℝ) ^ (-δ) := by dsimp only [K₂]; ring
    have hmul := norm_iteratedFDeriv_mul_le (hgy_cd.comp hφ₁_cd) (hhy_cd.comp hφ₂_cd) θ
      (by exact_mod_cast hk3 : (k : WithTop ℕ∞) ≤ 3)
    change ‖iteratedFDeriv ℝ k (cmpCut y) θ‖ ≤ _ at hmul
    refine hmul.trans ?_
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (g_y ∘ φ₁) θ‖ *
          ‖iteratedFDeriv ℝ (k - i) (h_y ∘ φ₂) θ‖ ≤
        (k.choose i : ℝ) * ((K₁ * ((y : ℝ) + 1) ^ 3 * R₁ ^ y) *
          (K₂ * ((y : ℝ) + 1) ^ 6 * (y.factorial : ℝ) ^ (-δ))) := fun i hi ↦ by
      have hi3 : i ≤ 3 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hk3
      have hki3 : k - i ≤ 3 := (Nat.sub_le k i).trans hk3
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hgy_bd i hi3) (hhy_bd (k - i) hki3) (norm_nonneg _) (by positivity))
        (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hsum_choose : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) ≤ 8 := by
      have hs : ∑ i ∈ Finset.range (k + 1), k.choose i = 2 ^ k := Nat.sum_range_choose k
      have hs_real : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 ^ k : ℝ) := by
        exact_mod_cast hs
      rw [hs_real]
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk3).trans_eq (by norm_num)
    calc (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) *
          ((K₁ * ((y : ℝ) + 1) ^ 3 * R₁ ^ y) *
            (K₂ * ((y : ℝ) + 1) ^ 6 * (y.factorial : ℝ) ^ (-δ)))
      _ ≤ 8 * ((K₁ * ((y : ℝ) + 1) ^ 3 * R₁ ^ y) *
            (K₂ * ((y : ℝ) + 1) ^ 6 * (y.factorial : ℝ) ^ (-δ))) :=
          mul_le_mul_of_nonneg_right hsum_choose (by positivity)
      _ = v k y := by dsimp only [v, C_tot]; ring
  have htsum_cd : ContDiff ℝ 3 (fun θ ↦ ∑' y : ℕ, cmpCut y θ) :=
    contDiff_tsum hcut_cd hv_sum hcut_bd
  have hev : cmpPartition =ᶠ[𝓝 θ₀] fun θ ↦ ∑' y : ℕ, cmpCut y θ := by
    refine Filter.eventually_of_mem (hV_open.mem_nhds hθ₀_V) fun θ hθV ↦ ?_
    have heq_y : ∀ y : ℕ, cmpCut y θ = cmpUnnorm θ (fun _ ↦ y) := fun y ↦ by
      have hc1 : φ₁ θ = θ 0 := hc1_eq (θ 0) hθV.1.le hθV.2.1.le
      have hc2 : φ₂ θ = θ 1 := hc2_eq (θ 1) hθV.2.2.1.le hθV.2.2.2.le
      dsimp only [cmpCut]
      rw [hc1, hc2, cmpUnnorm_def, Real.rpow_def_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos y))]
      congr 2; ring
    rw [cmpPartition_def, ← natXEquiv.symm.tsum_eq]
    exact tsum_congr fun y ↦ (heq_y y).symm
  exact ((htsum_cd.contDiffAt).congr_of_eventuallyEq hev).contDiffWithinAt

end CMPSmoothness

/-! ### Ratio Formulas, Exact Gradients, and Appendix E.3 Notes (`apx:example_3`) -/

section CMPRatiosAndNotes

/-- Forward ratio of `cmpUnnorm` (`supplement_text.tex:966`). -/
theorem rPlus_cmpUnnorm {θ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : θ 0 ≠ 0)
    (x : X (fun _ : Fin 1 ↦ ℕ)) :
    rPlus cmpUnnorm 0 x θ = ((x 0 : ℝ) + 1) ^ (θ 1) / θ 0 := by
  have hcp : coordPlusX (0 : Fin 1) x 0 = x 0 + 1 := by
    rw [coordPlusX_apply_self, axisPlusX_of_noMax, Order.succ_eq_add_one]
  rw [rPlus_apply, cmpUnnorm_apply, cmpUnnorm_apply, hcp, pow_succ (θ 0) (x 0)]
  have hfac : (((x 0 + 1).factorial : ℝ)) ^ (-θ 1) =
      ((x 0 : ℝ) + 1) ^ (-θ 1) * ((x 0).factorial : ℝ) ^ (-θ 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    push_cast; rfl
  rw [hfac]
  have h1 : (θ 0) ^ (x 0) ≠ 0 := pow_ne_zero _ hθ₀
  have h2 : ((x 0).factorial : ℝ) ^ (-θ 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (x 0))) _).ne'
  have h3 : ((x 0 : ℝ) + 1) ^ (-θ 1) = (((x 0 : ℝ) + 1) ^ (θ 1))⁻¹ :=
    Real.rpow_neg (by positivity) _
  rw [h3]
  field_simp [hθ₀, h1, h2]

/-- Forward ratio of `cmpPMF` on $(0, \infty)^2$ (`supplement_text.tex:966`). -/
theorem rPlus_cmpPMF {θ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ 0) (hθ₁ : 0 < θ 1)
    (x : X (fun _ : Fin 1 ↦ ℕ)) :
    rPlus cmpPMF 0 x θ = ((x 0 : ℝ) + 1) ^ (θ 1) / θ 0 := by
  rw [show cmpPMF = fun ϑ y ↦ cmpUnnorm ϑ y / cmpPartition ϑ from rfl,
    rPlus_div cmpUnnorm cmpPartition 0 x (cmpPartition_pos hθ₀ hθ₁).ne',
    rPlus_cmpUnnorm hθ₀.ne' x]

/-- Backward ratio of `cmpPMF` vanishes at `x 0 = 0`. -/
theorem rMinus_cmpPMF_zero (θ : EuclideanSpace ℝ (Fin 2)) {x : X (fun _ : Fin 1 ↦ ℕ)}
    (hx : x 0 = 0) : rMinus cmpPMF 0 x θ = 0 := by
  have hxeq : x = fun _ ↦ 0 := funext fun i ↦ by rw [Fin.eq_zero i, hx]
  have hcm0 : coordMinus (0 : Fin 1) (embedX (fun _ : Fin 1 ↦ (0 : ℕ))) 0 = none := by
    rw [coordMinus_apply_self, embedX_apply]
    exact axisMinus_some_of_isMin_noMax (isMin_bot : IsMin (0 : ℕ))
  rw [rMinus_apply, hxeq, extZero_eq_zero_of_eq_none _ (i := 0) hcm0, zero_div]

/-- Backward ratio of `cmpPMF` at interior points `x 0 ≥ 1` (`supplement_text.tex:966`). -/
theorem rMinus_cmpPMF_succ {θ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ 0) (hθ₁ : 0 < θ 1)
    {x : X (fun _ : Fin 1 ↦ ℕ)} (hx : 1 ≤ x 0) :
    rMinus cmpPMF 0 x θ = (x 0 : ℝ) ^ (θ 1) / θ 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
  have hxeq : x = coordPlusX (0 : Fin 1) (fun _ ↦ n) := funext fun i ↦ by
    rw [Fin.eq_zero i, hn, Nat.succ_eq_add_one, coordPlusX_apply_self, axisPlusX_of_noMax,
      Order.succ_eq_add_one]
  conv_lhs => rw [hxeq, ← rPlus_eq_rMinus_coordPlusX, rPlus_cmpPMF hθ₀ hθ₁]
  simp [hn, Nat.succ_eq_add_one]

private lemma hasFDerivAt_inv_rpow (c : ℝ) (hc : 0 < c) (α : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ 0) :
    HasFDerivAt (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ c ^ (α * ϑ 1) * (ϑ 0)⁻¹)
      ((-(c ^ (α * θ 1) / (θ 0) ^ 2)) • (proj2 0) +
        (α * c ^ (α * θ 1) * Real.log c / θ 0) • (proj2 1)) θ := by
  let h0 := (hasDerivAt_inv hθ₀.ne').comp_hasFDerivAt θ (proj2 0).hasFDerivAt
  have hrp : HasDerivAt (fun t : ℝ ↦ c ^ (α * t)) (α * c ^ (α * θ 1) * Real.log c) (θ 1) := by
    have hexp : (fun t : ℝ ↦ c ^ (α * t)) = fun t ↦ Real.exp ((α * Real.log c) * t) :=
      funext fun t ↦ by rw [Real.rpow_def_of_pos hc]; ring_nf
    rw [hexp]
    refine ((hasDerivAt_id (θ 1)).const_mul (α * Real.log c)).exp.congr_deriv ?_
    simp only [id, mul_one, Real.rpow_def_of_pos hc]
    rw [show Real.log c * (α * θ 1) = α * Real.log c * θ 1 by ring]
    ring
  let h1 := hrp.comp_hasFDerivAt θ (proj2 1).hasFDerivAt
  exact (h1.mul h0).congr_fderiv (by
    ext ϑ
    simp [proj2_apply]
    field_simp [hθ₀.ne'])

/-- Exact gradient of $r_{j+}(x, \theta) = r_{j-}(x+1, \theta)$ (`supplement_text.tex:969`). -/
theorem gradVec_rPlus_cmpPMF {θ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ 0) (hθ₁ : 0 < θ 1)
    (x : X (fun _ : Fin 1 ↦ ℕ)) :
    gradVec (rPlus cmpPMF 0 x) θ = WithLp.toLp 2
      ![ -(((x 0 : ℝ) + 1) ^ (θ 1) / (θ 0) ^ 2),
         ((x 0 : ℝ) + 1) ^ (θ 1) * Real.log ((x 0 : ℝ) + 1) / θ 0 ] := by
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {ϑ | 0 < ϑ 0 ∧ 0 < ϑ 1}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const (proj2 0).continuous).inter
      (isOpen_lt continuous_const (proj2 1).continuous)
  have hev : rPlus cmpPMF 0 x =ᶠ[𝓝 θ]
      fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ ((x 0 : ℝ) + 1) ^ (1 * ϑ 1) * (ϑ 0)⁻¹ :=
    Filter.eventually_of_mem (hV.mem_nhds ⟨hθ₀, hθ₁⟩) fun ϑ hϑ ↦ by
      simp only [rPlus_cmpPMF hϑ.1 hϑ.2, one_mul, div_eq_mul_inv]
  rw [gradVec_congr_nhds hev]
  have hf := hasFDerivAt_inv_rpow ((x 0 : ℝ) + 1) (by positivity) 1 hθ₀
  ext i; fin_cases i
  · rw [gradVec_apply, hf.fderiv]
    simp [proj2_apply, EuclideanSpace.single]
  · rw [gradVec_apply, hf.fderiv]
    simp [proj2_apply, EuclideanSpace.single]

/-- Exact gradient of $r_{j-}(0, \theta)^2$ vanishes identically. -/
theorem gradVec_rMinus_sq_cmpPMF_zero (θ : EuclideanSpace ℝ (Fin 2))
    {x : X (fun _ : Fin 1 ↦ ℕ)} (hx : x 0 = 0) :
    gradVec (fun ϑ ↦ rMinus cmpPMF 0 x ϑ ^ 2) θ = 0 := by
  have heq : (fun ϑ ↦ rMinus cmpPMF 0 x ϑ ^ 2) = fun _ ↦ 0 :=
    funext fun ϑ ↦ by rw [rMinus_cmpPMF_zero ϑ hx, zero_pow (by norm_num)]
  rw [heq]
  ext i; simp [gradVec_apply]

/-- Exact gradient of $r_{j-}(x, \theta)^2$ for $x \ge 1$ on $(0, \infty)^2$
(`supplement_text.tex:969`, including the exact factor `2` missing in the paper). -/
theorem gradVec_rMinus_sq_cmpPMF {θ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ 0) (hθ₁ : 0 < θ 1)
    {x : X (fun _ : Fin 1 ↦ ℕ)} (hx : 1 ≤ x 0) :
    gradVec (fun ϑ ↦ rMinus cmpPMF 0 x ϑ ^ 2) θ = WithLp.toLp 2
      ![ -(2 * (x 0 : ℝ) ^ (2 * θ 1) / (θ 0) ^ 3),
         2 * (x 0 : ℝ) ^ (2 * θ 1) * Real.log (x 0 : ℝ) / (θ 0) ^ 2 ] := by
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {ϑ | 0 < ϑ 0 ∧ 0 < ϑ 1}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const (proj2 0).continuous).inter
      (isOpen_lt continuous_const (proj2 1).continuous)
  have hev : (fun ϑ ↦ rMinus cmpPMF 0 x ϑ ^ 2) =ᶠ[𝓝 θ]
      fun ϑ ↦ ((x 0 : ℝ) ^ (1 * ϑ 1) * (ϑ 0)⁻¹) ^ 2 :=
    Filter.eventually_of_mem (hV.mem_nhds ⟨hθ₀, hθ₁⟩) fun ϑ hϑ ↦ by
      dsimp only
      rw [rMinus_cmpPMF_succ hϑ.1 hϑ.2 hx, one_mul, div_eq_mul_inv]
  rw [gradVec_congr_nhds hev]
  have hf := hasFDerivAt_inv_rpow (x 0 : ℝ) (by exact_mod_cast hx) 1 hθ₀
  have hsq : HasFDerivAt (fun ϑ ↦ ((x 0 : ℝ) ^ (1 * ϑ 1) * (ϑ 0)⁻¹) ^ 2)
      ((2 * ((x 0 : ℝ) ^ (1 * θ 1) * (θ 0)⁻¹)) •
        ((-( (x 0 : ℝ) ^ (1 * θ 1) / (θ 0) ^ 2)) • proj2 0 +
          (1 * (x 0 : ℝ) ^ (1 * θ 1) * Real.log (x 0 : ℝ) / θ 0) • proj2 1)) θ := by
    simpa [pow_one] using hf.pow 2
  have hpow2 : ((x 0 : ℝ) ^ (θ 1)) * ((x 0 : ℝ) ^ (θ 1)) = (x 0 : ℝ) ^ (2 * θ 1) := by
    rw [← Real.rpow_add (by exact_mod_cast hx), two_mul]
  ext i; fin_cases i
  · rw [gradVec_apply, hsq.fderiv]
    simp [proj2_apply, EuclideanSpace.single]
    field_simp [hθ₀.ne']
    rw [← hpow2]; ring
  · rw [gradVec_apply, hsq.fderiv]
    simp [proj2_apply, EuclideanSpace.single]
    field_simp [hθ₀.ne']
    rw [← hpow2]; ring

/-- Boundary limit `t ^ (2 * θ₂) * log t → 0` as `t → 0+` for `θ₂ > 0`
(`supplement_text.tex:971`). -/
theorem tendsto_rpow_mul_log_nhdsGT_zero {θ₂ : ℝ} (hθ₂ : 0 < θ₂) :
    Tendsto (fun t : ℝ ↦ t ^ (2 * θ₂) * Real.log t) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun u : ℝ ↦ -Real.log u / u ^ (2 * θ₂)) atTop (𝓝 0) := by
    simpa only [neg_div, neg_zero] using
      (isLittleO_log_rpow_atTop (by positivity : 0 < 2 * θ₂)).tendsto_div_nhds_zero.neg
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  refine (h0.comp hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply, Real.log_inv, neg_neg, Real.inv_rpow ht.le, div_inv_eq_mul,
    mul_comm]

/-- **Formalization note (`## Formalization Notes` Item 4, `supplement_text.tex:969`)**: the
literal formula for `∇_θ (r_{j-}(x, θ)^2)` in `supplement_text.tex:969` omits the factor of `2`
in both components. -/
theorem cmp_grad_rMinusSq_literal_false :
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x₁ : X (fun _ : Fin 1 ↦ ℕ) := fun _ ↦ 1
    let x₂ : X (fun _ : Fin 1 ↦ ℕ) := fun _ ↦ 2
    gradVec (fun ϑ ↦ rMinus cmpPMF 0 x₁ ϑ ^ 2) θ 0 ≠
      -((x₁ 0 : ℝ) ^ (2 * θ 1) / (θ 0) ^ 3) ∧
    gradVec (fun ϑ ↦ rMinus cmpPMF 0 x₂ ϑ ^ 2) θ 1 ≠
      (x₂ 0 : ℝ) ^ (2 * θ 1) * Real.log (x₂ 0 : ℝ) / (θ 0) ^ 2 := by
  intro θ x₁ x₂
  have hθ₀ : 0 < θ 0 := by simp [θ]
  have hθ₁ : 0 < θ 1 := by simp [θ]
  have g1 := gradVec_rMinus_sq_cmpPMF hθ₀ hθ₁ (x := x₁) le_rfl
  have g2 := gradVec_rMinus_sq_cmpPMF hθ₀ hθ₁ (x := x₂) (by decide)
  constructor
  · rw [g1]
    simp [θ, x₁]
  · rw [g2]
    simp [θ, x₂]
    norm_num

/-- **Formalization note (`## Formalization Notes` Item 4, `supplement_text.tex:974, 981`)**: the
Euclidean sup-norm over `U` of `‖∇_θ r_{j+}(x, θ)‖` is strictly smaller than the $\ell^1$
coordinatewise bound `|·| + |·|`, refuting literal `=`. -/
theorem cmp_sup_norm_grad_rPlus_literal_false :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {θ | θ 0 ∈ Set.Ioo 1 2 ∧ θ 1 ∈ Set.Ioo 1 2}
    let x : X (fun _ : Fin 1 ↦ ℕ) := fun _ ↦ 1
    (⨆ θ : U, ‖gradVec (rPlus cmpPMF 0 x) θ.1‖) <
      |((x 0 : ℝ) + 1) ^ (2 : ℝ) / (1 : ℝ) ^ 2| +
        |((x 0 : ℝ) + 1) ^ (2 : ℝ) * Real.log ((x 0 : ℝ) + 1) / (1 : ℝ)| := by
  intro U x
  have hbd : ∀ θ : U, ‖gradVec (rPlus cmpPMF 0 x) θ.1‖ ≤ √(16 + 16 * Real.log 2 ^ 2) := by
    rintro ⟨θ, hθ₀, hθ₁⟩
    have hp₀ : 0 < θ 0 := zero_lt_one.trans hθ₀.1
    have hp₁ : 0 < θ 1 := zero_lt_one.trans hθ₁.1
    rw [gradVec_rPlus_cmpPMF hp₀ hp₁ x, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, x]
    norm_num
    refine Real.sqrt_le_sqrt ?_
    have hr : (2 : ℝ) ^ (θ 1) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ₁.2.le).trans_eq (by norm_num)
    have hr_nn : 0 ≤ (2 : ℝ) ^ (θ 1) := (Real.rpow_pos_of_pos (by norm_num) _).le
    have hc0 : ((2 : ℝ) ^ (θ 1) / θ 0 ^ 2) ^ 2 ≤ 16 := by
      have hden : 1 ≤ θ 0 ^ 2 := one_le_pow₀ hθ₀.1.le
      rw [div_pow]
      exact (div_le_self (by positivity) (by nlinarith)).trans (by nlinarith)
    have hc1 : (((2 : ℝ) ^ (θ 1) * Real.log 2 / θ 0) ^ 2) ≤ 16 * Real.log 2 ^ 2 := by
      rw [div_pow]
      have hden : 1 ≤ θ 0 ^ 2 := one_le_pow₀ hθ₀.1.le
      have hmul : ((2 : ℝ) ^ (θ 1) * Real.log 2) ^ 2 ≤ 16 * Real.log 2 ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      exact (div_le_self (by positivity) hden).trans hmul
    linarith
  have hiSup : (⨆ θ : U, ‖gradVec (rPlus cmpPMF 0 x) θ.1‖) ≤ √(16 + 16 * Real.log 2 ^ 2) :=
    Real.iSup_le hbd (Real.sqrt_nonneg _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrhs_eq : |((x 0 : ℝ) + 1) ^ (2 : ℝ) / (1 : ℝ) ^ 2| +
      |((x 0 : ℝ) + 1) ^ (2 : ℝ) * Real.log ((x 0 : ℝ) + 1) / (1 : ℝ)| =
      4 + 4 * Real.log 2 := by
    simp only [x]; norm_num; exact hlog2.le
  rw [hrhs_eq]
  have hlt : √(16 + 16 * Real.log 2 ^ 2) < 4 + 4 * Real.log 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  exact hiSup.trans_lt hlt

/-- **Formalization note (`## Formalization Notes` Item 4, `supplement_text.tex:975, 982`)**:
without the missing factor of `2`, both `=` and `≤` in the literal sup-norm bound for
`∇_θ (r_{j-}(x, θ)^2)` fail (`|`...`| + |`...`|` is strictly *less* than the true supremum). -/
theorem cmp_sup_norm_grad_rMinusSq_literal_false :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {θ | θ 0 ∈ Set.Ioo 1 2 ∧ θ 1 ∈ Set.Ioo 1 2}
    let x : X (fun _ : Fin 1 ↦ ℕ) := fun _ ↦ 2
    |(x 0 : ℝ) ^ (2 * (2 : ℝ)) / (1 : ℝ) ^ 3| +
      |(x 0 : ℝ) ^ (2 * (2 : ℝ)) * Real.log (x 0 : ℝ) / (1 : ℝ) ^ 2| <
      ⨆ θ : U, ‖gradVec (fun ϑ ↦ rMinus cmpPMF 0 x ϑ ^ 2) θ.1‖ := by
  intro U x
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![101 / 100, 59 / 30]
  have hθ₀_U : θ₀ ∈ U := by
    refine ⟨⟨by norm_num [θ₀], by norm_num [θ₀]⟩, ⟨by norm_num [θ₀], by norm_num [θ₀]⟩⟩
  have hθ₀_pos0 : 0 < θ₀ 0 := by norm_num [θ₀]
  have hθ₀_pos1 : 0 < θ₀ 1 := by norm_num [θ₀]
  have hbdd : BddAbove (Set.range fun θ : U ↦
      ‖gradVec (fun ϑ ↦ rMinus cmpPMF 0 x ϑ ^ 2) θ.1‖) := by
    refine ⟨64 + 64 * Real.log 2, ?_⟩
    rintro _ ⟨⟨θ, hθ₀, hθ₁⟩, rfl⟩
    dsimp only
    rw [gradVec_rMinus_sq_cmpPMF (zero_lt_one.trans hθ₀.1) (zero_lt_one.trans hθ₁.1)
      (x := x) (by decide)]
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, x]
    norm_num
    have hr : (2 : ℝ) ^ (2 * θ 1) ≤ 16 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [hθ₁.2] : 2 * θ 1 ≤ 4)).trans_eq (by norm_num)
    have hr_nn : 0 ≤ (2 : ℝ) ^ (2 * θ 1) := (Real.rpow_pos_of_pos (by norm_num) _).le
    have hlog_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hd1 : 1 ≤ θ 0 ^ 3 := one_le_pow₀ hθ₀.1.le
    have hd2 : 1 ≤ θ 0 ^ 2 := one_le_pow₀ hθ₀.1.le
    have hc0 : (2 * (2 : ℝ) ^ (2 * θ 1) / θ 0 ^ 3) ^ 2 ≤ 32 ^ 2 := by
      rw [div_pow]
      exact (div_le_self (by positivity) (one_le_pow₀ hd1)).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have hc1 : (2 * (2 : ℝ) ^ (2 * θ 1) * Real.log 2 / θ 0 ^ 2) ^ 2 ≤ (32 * Real.log 2) ^ 2 := by
      rw [div_pow]
      exact (div_le_self (by positivity) (one_le_pow₀ hd2)).trans
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hlog_nn) 2)
    have hsum_sq : (2 * (2 : ℝ) ^ (2 * θ 1) / θ 0 ^ 3) ^ 2 +
        (2 * (2 : ℝ) ^ (2 * θ 1) * Real.log 2 / θ 0 ^ 2) ^ 2 ≤
        (64 + 64 * Real.log 2) ^ 2 := by
      nlinarith
    exact (Real.sqrt_le_sqrt hsum_sq).trans_eq (Real.sqrt_sq (by positivity))
  have h15 : (2 : ℝ) ^ (1 / 15 : ℝ) < 21 / 20 := by
    have hp : (2 : ℝ) < ((21 / 20 : ℝ) ^ (15 : ℕ)) := by norm_num
    have hr := Real.rpow_lt_rpow (by positivity) hp (by norm_num : (0 : ℝ) < 1 / 15)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hr
    simpa using hr
  have hrpow_ge : (320 / 21 : ℝ) ≤ (2 : ℝ) ^ (59 / 15 : ℝ) := by
    have h2 : (2 : ℝ) ^ (59 / 15 : ℝ) = 16 / (2 : ℝ) ^ (1 / 15 : ℝ) := by
      rw [show (59 / 15 : ℝ) = 4 - (1 / 15 : ℝ) by norm_num, Real.rpow_sub (by norm_num)]
      norm_num
    rw [h2, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
    nlinarith [h15.le]
  have hval_ge : 29 < ‖gradVec (fun ϑ ↦ rMinus cmpPMF 0 x ϑ ^ 2) θ₀‖ := by
    have hc0 : ‖gradVec (fun ϑ ↦ rMinus cmpPMF 0 x ϑ ^ 2) θ₀ 0‖ ≤
        ‖gradVec (fun ϑ ↦ rMinus cmpPMF 0 x ϑ ^ 2) θ₀‖ := PiLp.norm_apply_le _ 0
    refine lt_of_lt_of_le ?_ hc0
    rw [gradVec_rMinus_sq_cmpPMF hθ₀_pos0 hθ₀_pos1 (x := x) (by decide)]
    simp only [Matrix.cons_val_zero, Real.norm_eq_abs, θ₀, x]
    norm_num
    rw [abs_of_pos (by positivity), lt_div_iff₀ (by positivity)]
    norm_num
    linarith [hrpow_ge]
  have hlog2_le : Real.log 2 ≤ 19 / 24 := by
    have h2 : (2 : ℝ) = (4 / 3 : ℝ) ^ 2 * (9 / 8 : ℝ) := by norm_num
    have hl1 : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    have hl2 : Real.log (9 / 8 : ℝ) ≤ 1 / 8 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
    rw [h2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith
  have hlhs_lt : |(x 0 : ℝ) ^ (2 * (2 : ℝ)) / (1 : ℝ) ^ 3| +
      |(x 0 : ℝ) ^ (2 * (2 : ℝ)) * Real.log (x 0 : ℝ) / (1 : ℝ) ^ 2| < 29 := by
    simp only [x]
    norm_num
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [abs_of_pos hlog2_pos]
    linarith [hlog2_le]
  exact hlhs_lt.trans (hval_ge.trans_le (le_ciSup hbdd ⟨θ₀, hθ₀_U⟩))

end CMPRatiosAndNotes

/-! ### Verification of `HasDerivativeAssumption` for CMP (`apx:example_3`) -/

section CMPDerivativeAssumption

private lemma norm_iteratedFDeriv_inv_comp_proj0 {a₁ : ℝ} (ha₁ : 0 < a₁)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (_hU : IsOpen U) (hU_sub : ∀ θ ∈ U, a₁ < θ 0) :
    ContDiffOn ℝ 3 (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ (ϑ 0)⁻¹) U ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, m ≤ 3 → ∀ θ ∈ U,
      ‖iteratedFDeriv ℝ m (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ (ϑ 0)⁻¹) θ‖ ≤ C := by
  have hcd : ContDiffOn ℝ 3 (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ (ϑ 0)⁻¹) U :=
    ((proj2 0).contDiff (n := 3)).contDiffOn.inv fun θ hθ ↦ (ha₁.trans (hU_sub θ hθ)).ne'
  let M : ℝ := max a₁⁻¹ (max (a₁ ^ 2)⁻¹ (max (2 * (a₁ ^ 3)⁻¹) (6 * (a₁ ^ 4)⁻¹)))
  have hM_nn : 0 ≤ M := le_trans (inv_nonneg.mpr ha₁.le) (le_max_left _ _)
  let K_part : ℝ := ∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ)
  refine ⟨hcd, K_part * M + M, by positivity, fun m hm3 θ hθ ↦ ?_⟩
  have ht : 0 < θ 0 := ha₁.trans (hU_sub θ hθ)
  have hlo : a₁ ≤ θ 0 := (hU_sub θ hθ).le
  have hinv_bd : ∀ k : ℕ, k ≤ 3 → ‖iteratedDeriv k (fun u : ℝ ↦ u⁻¹) (θ 0)‖ ≤ M := by
    intro k hk3
    interval_cases k
    · rw [iteratedDeriv_zero, Real.norm_of_nonneg (inv_pos.mpr ht).le]
      exact (inv_anti₀ ha₁ hlo).trans (le_max_left _ _)
    · rw [iteratedDeriv_one, (hasDerivAt_inv ht.ne').deriv, norm_neg,
        Real.norm_of_nonneg (inv_pos.mpr (pow_pos ht 2)).le]
      exact (inv_anti₀ (pow_pos ha₁ 2) (pow_le_pow_left₀ ha₁.le hlo 2)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hev : iteratedDeriv 1 (fun u : ℝ ↦ u⁻¹) =ᶠ[𝓝 (θ 0)] fun u ↦ -(u ^ 2)⁻¹ :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun u hu ↦ by
          rw [iteratedDeriv_one, (hasDerivAt_inv hu.ne').deriv]
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hd : HasDerivAt (fun u : ℝ ↦ -(u ^ 2)⁻¹) (2 * (θ 0 ^ 3)⁻¹) (θ 0) := by
        convert ((hasDerivAt_pow 2 (θ 0)).inv (pow_ne_zero 2 ht.ne')).neg using 1
        simp only [Nat.cast_ofNat]; field_simp [ht.ne']; ring
      rw [hd.deriv, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos ha₁ 3) (pow_le_pow_left₀ ha₁.le hlo 3)) (by norm_num)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · have hev : iteratedDeriv 2 (fun u : ℝ ↦ u⁻¹) =ᶠ[𝓝 (θ 0)] fun u ↦ 2 * (u ^ 3)⁻¹ :=
        Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun u hu ↦ by
          have hev1 : iteratedDeriv 1 (fun v : ℝ ↦ v⁻¹) =ᶠ[𝓝 u] fun v ↦ -(v ^ 2)⁻¹ :=
            Filter.Eventually.mono (isOpen_Ioi.mem_nhds hu) fun v hv ↦ by
              rw [iteratedDeriv_one, (hasDerivAt_inv hv.ne').deriv]
          rw [iteratedDeriv_succ, hev1.deriv_eq]
          have hd : HasDerivAt (fun v : ℝ ↦ -(v ^ 2)⁻¹) (2 * (u ^ 3)⁻¹) u := by
            convert ((hasDerivAt_pow 2 u).inv (pow_ne_zero 2 hu.ne')).neg using 1
            simp only [Nat.cast_ofNat]; field_simp [hu.ne']; ring
          exact hd.deriv
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hd : HasDerivAt (fun u : ℝ ↦ 2 * (u ^ 3)⁻¹) (-(6 * (θ 0 ^ 4)⁻¹)) (θ 0) := by
        convert ((hasDerivAt_pow 3 (θ 0)).inv (pow_ne_zero 3 ht.ne')).const_mul 2 using 1
        simp only [Nat.cast_ofNat]; field_simp [ht.ne']; ring
      rw [hd.deriv, norm_neg, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos ha₁ 4) (pow_le_pow_left₀ ha₁.le hlo 4)) (by norm_num)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [norm_iteratedFDeriv_zero]
    have h0 := hinv_bd 0 (by omega)
    rw [iteratedDeriv_zero] at h0
    exact h0.trans (le_add_of_nonneg_left (by positivity))
  · have hinv_at : ContDiffAt ℝ m (fun u : ℝ ↦ u⁻¹) (proj2 0 θ) :=
      contDiffAt_id.inv ht.ne'
    have hfdb := ContDiffAt.norm_iteratedFDeriv_comp_le_sum (E := EuclideanSpace ℝ (Fin 2))
      (F := ℝ) (G := ℝ) hinv_at ((proj2 0).contDiff (n := m)).contDiffAt
      (fun j hj₁ _ ↦ norm_iteratedFDeriv_proj2_le 0 θ j hj₁)
    have hsum : (∑ c : OrderedFinpartition m,
          ‖iteratedFDeriv ℝ c.length (fun u : ℝ ↦ u⁻¹) (proj2 0 θ)‖) ≤ K_part * M := by
      have hc : ∀ c : OrderedFinpartition m,
          ‖iteratedFDeriv ℝ c.length (fun u : ℝ ↦ u⁻¹) (proj2 0 θ)‖ ≤ M := fun c ↦ by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, proj2_apply]
        exact hinv_bd c.length (c.length_le.trans hm3)
      refine (Finset.sum_le_sum fun c _ ↦ hc c).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hM_nn
      exact Finset.single_le_sum (f := fun j ↦ (Fintype.card (OrderedFinpartition j) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
    refine hfdb.trans ?_
    simpa only [max_self, one_pow, one_mul] using
      hsum.trans (le_add_of_nonneg_right hM_nn)

private lemma norm_iteratedFDeriv_invSq_comp_proj0 {a₁ : ℝ} (ha₁ : 0 < a₁)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hU_sub : ∀ θ ∈ U, a₁ < θ 0) :
    ContDiffOn ℝ 3 (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ (ϑ 0 ^ 2)⁻¹) U ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, m ≤ 3 → ∀ θ ∈ U,
      ‖iteratedFDeriv ℝ m (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ (ϑ 0 ^ 2)⁻¹) θ‖ ≤ C := by
  obtain ⟨hcd, C₁, hC₁_nn, hC₁⟩ := norm_iteratedFDeriv_inv_comp_proj0 ha₁ hU hU_sub
  refine ⟨(hcd.mul hcd).congr (fun θ _ ↦ by rw [sq, mul_inv]), 8 * C₁ ^ 2, by positivity,
    fun m hm3 θ hθ ↦ ?_⟩
  have hmN : (m : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hm3
  have heq : (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ (ϑ 0 ^ 2)⁻¹) =
      fun ϑ ↦ (ϑ 0)⁻¹ * (ϑ 0)⁻¹ := funext fun ϑ ↦ by rw [sq, mul_inv]
  rw [heq, ← iteratedFDerivWithin_of_isOpen m hU hθ]
  refine (norm_iteratedFDerivWithin_mul_le hcd hcd hU.uniqueDiffOn hθ hmN).trans ?_
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ (ϑ 0)⁻¹) U θ‖ *
        ‖iteratedFDerivWithin ℝ (m - i) (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ (ϑ 0)⁻¹) U θ‖ ≤
      (m.choose i : ℝ) * C₁ ^ 2 := fun i hi ↦ by
    have hi3 : i ≤ 3 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hm3
    have hmi3 : m - i ≤ 3 := (Nat.sub_le m i).trans hm3
    rw [iteratedFDerivWithin_of_isOpen i hU hθ, iteratedFDerivWithin_of_isOpen (m - i) hU hθ,
      mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hC₁ i hi3 θ hθ) (hC₁ (m - i) hmi3 θ hθ) (norm_nonneg _) hC₁_nn)
      (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum_choose : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) ≤ 8 := by
    have hs : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = (2 ^ m : ℝ) := by
      exact_mod_cast Nat.sum_range_choose m
    rw [hs]
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm3).trans_eq (by norm_num)
  exact mul_le_mul_of_nonneg_right hsum_choose (by positivity)

private lemma norm_iteratedFDeriv_rpow_comp_proj1 {c : ℝ} (hc : 1 ≤ c) {α b₂ : ℝ} (hα : 0 ≤ α)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_sub : ∀ θ ∈ U, θ 1 < b₂) :
    ContDiffOn ℝ 3 (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ c ^ (α * ϑ 1)) U ∧
    ∀ m : ℕ, m ≤ 3 → ∀ θ ∈ U,
      ‖iteratedFDeriv ℝ m (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ c ^ (α * ϑ 1)) θ‖ ≤
        ((∑ j ∈ Finset.range 4, (Fintype.card (OrderedFinpartition j) : ℝ)) + 1) *
          (max 1 α) ^ 3 * (1 + Real.log c) ^ 3 * c ^ (α * b₂) := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  let f : ℝ → ℝ := fun t ↦ Real.exp ((α * Real.log c) * t)
  have hf_eq : (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ c ^ (α * ϑ 1)) = f ∘ proj2 1 := funext fun ϑ ↦ by
    dsimp only [Function.comp_apply, f]; rw [Real.rpow_def_of_pos hc_pos, proj2_apply]; ring_nf
  have hf_cd : ContDiff ℝ 3 f := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  let K_part : ℝ := ∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ)
  let K : ℝ := (K_part + 1) * (max 1 α) ^ 3
  refine ⟨hf_eq ▸ (hf_cd.comp (proj2 1).contDiff).contDiffOn, fun m hm3 θ hθ ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log c := Real.log_nonneg hc
  have hm_bd : ∀ k : ℕ, k ≤ 3 → ‖iteratedDeriv k f (θ 1)‖ ≤
      (max 1 α) ^ 3 * (1 + Real.log c) ^ 3 * c ^ (α * b₂) := fun k hk3 ↦ by
    have hid := congr_fun (iteratedDeriv_exp_const_mul k (α * Real.log c)) (θ 1)
    change iteratedDeriv k f (θ 1) = _ at hid
    rw [hid, norm_mul, norm_pow, Real.norm_of_nonneg (mul_nonneg hα hlog_nn),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hpow : (α * Real.log c) ^ k ≤ (max 1 α) ^ 3 * (1 + Real.log c) ^ 3 := by
      have h1 : α * Real.log c ≤ max 1 α * (1 + Real.log c) :=
        mul_le_mul (le_max_right _ _) (by linarith) hlog_nn (by positivity)
      have h2 : 1 ≤ max 1 α * (1 + Real.log c) :=
        one_le_mul_of_one_le_of_one_le (le_max_left _ _) (by linarith)
      exact ((pow_le_pow_left₀ (mul_nonneg hα hlog_nn) h1 k).trans
        (pow_le_pow_right₀ h2 hk3)).trans_eq (mul_pow _ _ 3)
    have hexp : Real.exp ((α * Real.log c) * θ 1) ≤ c ^ (α * b₂) := by
      rw [Real.rpow_def_of_pos hc_pos, Real.exp_le_exp]
      nlinarith [(hU_sub θ hθ).le, mul_nonneg hα hlog_nn]
    exact mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
  rw [hf_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [norm_iteratedFDeriv_zero]
    have h0 := hm_bd 0 (by omega)
    rw [iteratedDeriv_zero] at h0
    dsimp only [Function.comp_apply]
    refine h0.trans ?_
    have hK_le : (max 1 α) ^ 3 ≤ K := by
      dsimp only [K]
      nlinarith [show 0 ≤ K_part by positivity, show 0 ≤ (max 1 α) ^ 3 by positivity]
    have hm_nn : 0 ≤ (1 + Real.log c) ^ 3 * c ^ (α * b₂) := by positivity
    calc (max 1 α) ^ 3 * (1 + Real.log c) ^ 3 * c ^ (α * b₂)
      _ = (max 1 α) ^ 3 * ((1 + Real.log c) ^ 3 * c ^ (α * b₂)) := by ring
      _ ≤ K * ((1 + Real.log c) ^ 3 * c ^ (α * b₂)) := mul_le_mul_of_nonneg_right hK_le hm_nn
      _ = (K_part + 1) * (max 1 α) ^ 3 * (1 + Real.log c) ^ 3 * c ^ (α * b₂) := by
          dsimp only [K]; ring
  · have hfdb := ContDiffAt.norm_iteratedFDeriv_comp_le_sum (E := EuclideanSpace ℝ (Fin 2))
      (F := ℝ) (G := ℝ) (hf_cd.of_le (by exact_mod_cast hm3)).contDiffAt
      ((proj2 1).contDiff (n := m)).contDiffAt
      (fun j hj₁ _ ↦ norm_iteratedFDeriv_proj2_le 1 θ j hj₁)
    have hsum : (∑ c' : OrderedFinpartition m, ‖iteratedFDeriv ℝ c'.length f (proj2 1 θ)‖) ≤
        K_part * ((max 1 α) ^ 3 * (1 + Real.log c) ^ 3 * c ^ (α * b₂)) := by
      have hc' : ∀ c' : OrderedFinpartition m,
          ‖iteratedFDeriv ℝ c'.length f (proj2 1 θ)‖ ≤
            (max 1 α) ^ 3 * (1 + Real.log c) ^ 3 * c ^ (α * b₂) := fun c' ↦ by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, proj2_apply]
        exact hm_bd c'.length (c'.length_le.trans hm3)
      refine (Finset.sum_le_sum fun c' _ ↦ hc' c').trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact Finset.single_le_sum (f := fun j ↦ (Fintype.card (OrderedFinpartition j) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
    refine hfdb.trans ?_
    simpa only [max_self, one_pow, one_mul] using
      hsum.trans <| by
        nlinarith [show 0 ≤ (max 1 α) ^ 3 * ((1 + Real.log c) ^ 3 * c ^ (α * b₂)) by positivity]

/-- **Verification of `HasDerivativeAssumption` for the Conway–Maxwell–Poisson model**
(`apx:example_3`, `supplement_text.tex:964-985`) on any open set `U ⊆ Ioo a₁ b₁ × Ioo a₂ b₂`
(`0 < a₁, 0 < a₂`) under the log-weighted moment condition
$\mathbb{E}_{X \sim p}[(X + 1)^{2 b_2} (1 + \log(X + 1))^3] < \infty$. -/
theorem cmp_hasDerivativeAssumption {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {p : X (fun _ : Fin 1 ↦ ℕ) → ℝ}
    (hp_mom : Integrable (fun x : X (fun _ : Fin 1 ↦ ℕ) ↦
      ((x 0 : ℝ) + 1) ^ (2 * b₂) * (1 + Real.log ((x 0 : ℝ) + 1)) ^ 3) (posProbMeasure p))
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hU_sub : ∀ θ ∈ U, θ 0 ∈ Set.Ioo a₁ b₁ ∧ θ 1 ∈ Set.Ioo a₂ b₂) :
    HasDerivativeAssumption p cmpPMF U := by
  by_cases hU_ne : U.Nonempty
  · have hb₂_pos : 0 < b₂ := ha₂.trans ((hU_sub hU_ne.some hU_ne.some_mem).2.1.trans
      (hU_sub hU_ne.some hU_ne.some_mem).2.2)
    have hU_dom : U ⊆ {θ : EuclideanSpace ℝ (Fin 2) | 0 < θ 0 ∧ 0 < θ 1} := fun θ hθ ↦
      ⟨ha₁.trans (hU_sub θ hθ).1.1, ha₂.trans (hU_sub θ hθ).2.1⟩
    have hZ_cd : ContDiffOn ℝ 3 cmpPartition U := cmpPartition_contDiffOn.mono hU_dom
    have hpos : ∀ x : X (fun _ : Fin 1 ↦ ℕ), ∀ θ ∈ U, 0 < cmpPMF θ x := fun x θ hθ ↦
      div_pos (cmpUnnorm_pos (hU_dom hθ).1 x) (cmpPartition_pos (hU_dom hθ).1 (hU_dom hθ).2)
    have hcd : ∀ x : X (fun _ : Fin 1 ↦ ℕ), ContDiffOn ℝ 3 (fun θ ↦ cmpPMF θ x) U := fun x ↦ by
      have h1 : ContDiffOn ℝ 3 (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (θ 0) ^ (x 0)) U :=
        ((proj2 0).contDiff (n := 3)).contDiffOn.pow (x 0)
      have h2 : ContDiffOn ℝ 3 (fun θ : EuclideanSpace ℝ (Fin 2) ↦
          ((x 0).factorial : ℝ) ^ (-θ 1)) U := by
        have heq : (fun θ : EuclideanSpace ℝ (Fin 2) ↦ ((x 0).factorial : ℝ) ^ (-θ 1)) =
            fun θ ↦ Real.exp (-Real.log ((x 0).factorial : ℝ) * proj2 1 θ) := funext fun θ ↦ by
          rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (x 0))), proj2_apply]
          congr 1; ring
        rw [heq]
        exact (Real.contDiff_exp.comp (contDiff_const.mul (proj2 1).contDiff)).contDiffOn
      exact (h1.mul h2).div hZ_cd fun θ hθ ↦ (cmpPartition_pos (hU_dom hθ).1 (hU_dom hθ).2).ne'
    obtain ⟨hinv_cd, C₁, hC₁_nn, hC₁⟩ :=
      norm_iteratedFDeriv_inv_comp_proj0 ha₁ hU fun θ hθ ↦ (hU_sub θ hθ).1.1
    obtain ⟨hinvSq_cd, C₂, hC₂_nn, hC₂⟩ :=
      norm_iteratedFDeriv_invSq_comp_proj0 ha₁ hU fun θ hθ ↦ (hU_sub θ hθ).1.1
    refine (hasDerivativeAssumption_iff _ _ _).mpr ⟨hcd, hpos, fun j s ↦ ⟨?_, ?_⟩⟩
    · rw [Fin.eq_zero j]
      refine ⟨fun x ↦ (8 * C₁ * (∑ m ∈ Finset.range 4,
          (Fintype.card (OrderedFinpartition m) : ℝ) + 1)) *
          (((x 0 : ℝ) + 1) ^ (2 * b₂) * (1 + Real.log ((x 0 : ℝ) + 1)) ^ 3),
        hp_mom.const_mul _, fun x θ hθ ↦ ?_⟩
      have hsN : (s.val + 1 : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (by omega : s.val + 1 ≤ 3)
      have hev : rPlus cmpPMF 0 x =ᶠ[𝓝 θ]
          fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ ((x 0 : ℝ) + 1) ^ (1 * ϑ 1) * (ϑ 0)⁻¹ :=
        Filter.eventually_of_mem (hU.mem_nhds hθ) fun ϑ hϑ ↦ by
          simp only [rPlus_cmpPMF (hU_dom hϑ).1 (hU_dom hϑ).2 x, one_mul, div_eq_mul_inv]
      rw [(hev.iteratedFDeriv ℝ (s.val + 1)).eq_of_nhds,
        ← iteratedFDerivWithin_of_isOpen (s.val + 1) hU hθ]
      obtain ⟨hg_cd, hK₁⟩ := norm_iteratedFDeriv_rpow_comp_proj1
        (c := (x 0 : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) (x 0)]) zero_le_one
        fun ϑ hϑ ↦ (hU_sub ϑ hϑ).2.2
      let K₁ : ℝ := ∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ) + 1
      have hK₁_nn : 0 ≤ K₁ := by positivity
      have hlog_nn : 0 ≤ (1 + Real.log ((x 0 : ℝ) + 1)) ^ 3 :=
        pow_nonneg (by linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (x 0)] :
          (1 : ℝ) ≤ (x 0 : ℝ) + 1)]) 3
      have hrpow_nn : 0 ≤ ((x 0 : ℝ) + 1) ^ (1 * b₂) := Real.rpow_nonneg (by positivity) _
      have hrpow2_nn : 0 ≤ ((x 0 : ℝ) + 1) ^ (2 * b₂) := Real.rpow_nonneg (by positivity) _
      have hmul := norm_iteratedFDerivWithin_mul_le hg_cd hinv_cd hU.uniqueDiffOn hθ hsN
      refine hmul.trans ?_
      have hterm : ∀ i ∈ Finset.range (s.val + 1 + 1),
          ((s.val + 1).choose i : ℝ) *
            ‖iteratedFDerivWithin ℝ i
              (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ ((x 0 : ℝ) + 1) ^ (1 * ϑ 1)) U θ‖ *
            ‖iteratedFDerivWithin ℝ (s.val + 1 - i)
              (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ (ϑ 0)⁻¹) U θ‖ ≤
          ((s.val + 1).choose i : ℝ) *
            ((K₁ * (1 + Real.log ((x 0 : ℝ) + 1)) ^ 3 * ((x 0 : ℝ) + 1) ^ (1 * b₂)) * C₁) :=
        fun i hi ↦ by
          have hi3 : i ≤ 3 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans (by omega)
          have hsi3 : s.val + 1 - i ≤ 3 := (Nat.sub_le (s.val + 1) i).trans (by omega)
          have hK₁' := hK₁ i hi3 θ hθ
          rw [show (max 1 (1 : ℝ)) ^ 3 = (1 : ℝ) by norm_num, mul_one] at hK₁'
          rw [iteratedFDerivWithin_of_isOpen i hU hθ,
            iteratedFDerivWithin_of_isOpen (s.val + 1 - i) hU hθ, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hK₁' (hC₁ (s.val + 1 - i) hsi3 θ hθ) (norm_nonneg _)
              (mul_nonneg (mul_nonneg hK₁_nn hlog_nn) hrpow_nn))
            (Nat.cast_nonneg _)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have hsum_choose : (∑ i ∈ Finset.range (s.val + 1 + 1),
          ((s.val + 1).choose i : ℝ)) ≤ 8 := by
        have hs : (∑ i ∈ Finset.range (s.val + 1 + 1), ((s.val + 1).choose i : ℝ)) =
            (2 ^ (s.val + 1) : ℝ) := by exact_mod_cast Nat.sum_range_choose (s.val + 1)
        rw [hs]
        exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : s.val + 1 ≤ 3)).trans_eq
          (by norm_num)
      have hpow_le : ((x 0 : ℝ) + 1) ^ (1 * b₂) ≤ ((x 0 : ℝ) + 1) ^ (2 * b₂) := by
        rw [one_mul]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) (x 0)])
          (by linarith)
      calc (∑ i ∈ Finset.range (s.val + 1 + 1), ((s.val + 1).choose i : ℝ)) *
            ((K₁ * (1 + Real.log ((x 0 : ℝ) + 1)) ^ 3 * ((x 0 : ℝ) + 1) ^ (1 * b₂)) * C₁)
        _ ≤ 8 * ((K₁ * (1 + Real.log ((x 0 : ℝ) + 1)) ^ 3 * ((x 0 : ℝ) + 1) ^ (2 * b₂)) * C₁) :=
            mul_le_mul hsum_choose (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hK₁_nn hlog_nn)) hC₁_nn)
              (mul_nonneg (mul_nonneg (mul_nonneg hK₁_nn hlog_nn) hrpow_nn) hC₁_nn) (by norm_num)
        _ = (8 * C₁ * (∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ) + 1)) *
              (((x 0 : ℝ) + 1) ^ (2 * b₂) * (1 + Real.log ((x 0 : ℝ) + 1)) ^ 3) := by
            dsimp only [K₁]; ring
    · rw [Fin.eq_zero j]
      refine ⟨fun x ↦ (8 * C₂ * ((∑ m ∈ Finset.range 4,
          (Fintype.card (OrderedFinpartition m) : ℝ)) * 8 + 8)) *
          (((x 0 : ℝ) + 1) ^ (2 * b₂) * (1 + Real.log ((x 0 : ℝ) + 1)) ^ 3),
        hp_mom.const_mul _, fun x θ hθ ↦ ?_⟩
      by_cases hx0 : x 0 = 0
      · have hzero : (fun ϑ ↦ rMinus cmpPMF 0 x ϑ ^ 2) = fun _ ↦ 0 :=
          funext fun ϑ ↦ by rw [rMinus_cmpPMF_zero ϑ hx0, zero_pow (by norm_num)]
        rw [hzero, show (iteratedFDeriv ℝ (s.val + 1) (fun _ ↦ (0 : ℝ)) θ) = 0 from by
          rw [iteratedFDeriv_const_of_ne (by omega : s.val + 1 ≠ 0)]; rfl, norm_zero]
        have hlog_nn : 0 ≤ (1 + Real.log ((x 0 : ℝ) + 1)) ^ 3 :=
          pow_nonneg (by linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (x 0)] :
            (1 : ℝ) ≤ (x 0 : ℝ) + 1)]) 3
        positivity
      · have hx1 : 1 ≤ x 0 := Nat.one_le_iff_ne_zero.mpr hx0
        have hsN : (s.val + 1 : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (by omega : s.val + 1 ≤ 3)
        have hev : (fun ϑ ↦ rMinus cmpPMF 0 x ϑ ^ 2) =ᶠ[𝓝 θ]
            fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ (x 0 : ℝ) ^ (2 * ϑ 1) * (ϑ 0 ^ 2)⁻¹ :=
          Filter.eventually_of_mem (hU.mem_nhds hθ) fun ϑ hϑ ↦ by
            dsimp only
            rw [rMinus_cmpPMF_succ (hU_dom hϑ).1 (hU_dom hϑ).2 hx1, div_pow,
              ← Real.rpow_natCast ((x 0 : ℝ) ^ (ϑ 1)) 2,
              ← Real.rpow_mul (by positivity), div_eq_mul_inv]
            congr 2; push_cast; ring
        rw [(hev.iteratedFDeriv ℝ (s.val + 1)).eq_of_nhds,
          ← iteratedFDerivWithin_of_isOpen (s.val + 1) hU hθ]
        obtain ⟨hg_cd, hK₂⟩ := norm_iteratedFDeriv_rpow_comp_proj1
          (c := (x 0 : ℝ)) (by exact_mod_cast hx1) (by norm_num : (0 : ℝ) ≤ 2)
          fun ϑ hϑ ↦ (hU_sub ϑ hϑ).2.2
        let K₂ : ℝ :=
          (∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ) + 1) * 8
        have hK₂_nn : 0 ≤ K₂ := by positivity
        have hx0_ge1 : (1 : ℝ) ≤ (x 0 : ℝ) := by exact_mod_cast hx1
        have hlog0_nn : 0 ≤ (1 + Real.log (x 0 : ℝ)) ^ 3 :=
          pow_nonneg (by linarith [Real.log_nonneg hx0_ge1]) 3
        have hlog1_nn : 0 ≤ (1 + Real.log ((x 0 : ℝ) + 1)) ^ 3 :=
          pow_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (x 0 : ℝ) + 1)]) 3
        have hrpow0_nn : 0 ≤ (x 0 : ℝ) ^ (2 * b₂) := Real.rpow_nonneg (by positivity) _
        have hrpow1_nn : 0 ≤ ((x 0 : ℝ) + 1) ^ (2 * b₂) := Real.rpow_nonneg (by positivity) _
        have hmul := norm_iteratedFDerivWithin_mul_le hg_cd hinvSq_cd hU.uniqueDiffOn hθ hsN
        refine hmul.trans ?_
        have hterm : ∀ i ∈ Finset.range (s.val + 1 + 1),
            ((s.val + 1).choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i
                (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ (x 0 : ℝ) ^ (2 * ϑ 1)) U θ‖ *
              ‖iteratedFDerivWithin ℝ (s.val + 1 - i)
                (fun ϑ : EuclideanSpace ℝ (Fin 2) ↦ (ϑ 0 ^ 2)⁻¹) U θ‖ ≤
            ((s.val + 1).choose i : ℝ) *
              ((K₂ * (1 + Real.log (x 0 : ℝ)) ^ 3 * (x 0 : ℝ) ^ (2 * b₂)) * C₂) :=
          fun i hi ↦ by
            have hi3 : i ≤ 3 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans (by omega)
            have hsi3 : s.val + 1 - i ≤ 3 := (Nat.sub_le (s.val + 1) i).trans (by omega)
            have hK₂' := hK₂ i hi3 θ hθ
            rw [show (max 1 (2 : ℝ)) ^ 3 = (8 : ℝ) by norm_num] at hK₂'
            rw [iteratedFDerivWithin_of_isOpen i hU hθ,
              iteratedFDerivWithin_of_isOpen (s.val + 1 - i) hU hθ, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hK₂' (hC₂ (s.val + 1 - i) hsi3 θ hθ) (norm_nonneg _)
                (mul_nonneg (mul_nonneg hK₂_nn hlog0_nn) hrpow0_nn))
              (Nat.cast_nonneg _)
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.sum_mul]
        have hsum_choose : (∑ i ∈ Finset.range (s.val + 1 + 1),
            ((s.val + 1).choose i : ℝ)) ≤ 8 := by
          have hs : (∑ i ∈ Finset.range (s.val + 1 + 1), ((s.val + 1).choose i : ℝ)) =
              (2 ^ (s.val + 1) : ℝ) := by exact_mod_cast Nat.sum_range_choose (s.val + 1)
          rw [hs]
          exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : s.val + 1 ≤ 3)).trans_eq
            (by norm_num)
        have hpow_le : (x 0 : ℝ) ^ (2 * b₂) ≤ ((x 0 : ℝ) + 1) ^ (2 * b₂) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        have hlog_le : (1 + Real.log (x 0 : ℝ)) ^ 3 ≤ (1 + Real.log ((x 0 : ℝ) + 1)) ^ 3 :=
          pow_le_pow_left₀ (by linarith [Real.log_nonneg hx0_ge1])
            (by linarith [Real.log_le_log (zero_lt_one.trans_le hx0_ge1) (by linarith :
              (x 0 : ℝ) ≤ (x 0 : ℝ) + 1)]) 3
        calc (∑ i ∈ Finset.range (s.val + 1 + 1), ((s.val + 1).choose i : ℝ)) *
              ((K₂ * (1 + Real.log (x 0 : ℝ)) ^ 3 * (x 0 : ℝ) ^ (2 * b₂)) * C₂)
          _ ≤ 8 * ((K₂ * (1 + Real.log ((x 0 : ℝ) + 1)) ^ 3 * ((x 0 : ℝ) + 1) ^ (2 * b₂)) * C₂) :=
              mul_le_mul hsum_choose (mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hlog_le hK₂_nn) hpow_le
                  hrpow0_nn (mul_nonneg hK₂_nn hlog1_nn)) hC₂_nn)
                (mul_nonneg (mul_nonneg (mul_nonneg hK₂_nn hlog0_nn) hrpow0_nn) hC₂_nn)
                (by norm_num)
          _ = (8 * C₂ * ((∑ m ∈ Finset.range 4,
                (Fintype.card (OrderedFinpartition m) : ℝ)) * 8 + 8)) *
                (((x 0 : ℝ) + 1) ^ (2 * b₂) * (1 + Real.log ((x 0 : ℝ) + 1)) ^ 3) := by
              dsimp only [K₂]; ring
  · have hU_empty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hU_ne
    rw [hU_empty]
    refine (hasDerivativeAssumption_iff _ _ _).mpr
      ⟨fun _ _ h ↦ absurd h (Set.notMem_empty _), fun _ _ h ↦ absurd h (Set.notMem_empty _),
        fun _ _ ↦ ⟨⟨0, integrable_zero _ _ _, fun _ _ h ↦ absurd h (Set.notMem_empty _)⟩,
         ⟨0, integrable_zero _ _ _, fun _ _ h ↦ absurd h (Set.notMem_empty _)⟩⟩⟩

/-- **Polynomial-moment corollary of `cmp_hasDerivativeAssumption`**: finite `(2 * b₂ + 3)`-th
moment suffices since `(1 + Real.log (x + 1)) ^ 3 ≤ (x + 1) ^ 3`. -/
theorem cmp_hasDerivativeAssumption_of_moment {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {p : X (fun _ : Fin 1 ↦ ℕ) → ℝ}
    (hp_mom : Integrable (fun x : X (fun _ : Fin 1 ↦ ℕ) ↦
      ((x 0 : ℝ) + 1) ^ (2 * b₂ + 3)) (posProbMeasure p))
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hU_sub : ∀ θ ∈ U, θ 0 ∈ Set.Ioo a₁ b₁ ∧ θ 1 ∈ Set.Ioo a₂ b₂) :
    HasDerivativeAssumption p cmpPMF U := by
  have hp_w : Integrable (fun x : X (fun _ : Fin 1 ↦ ℕ) ↦
      ((x 0 : ℝ) + 1) ^ (2 * b₂) * (1 + Real.log ((x 0 : ℝ) + 1)) ^ 3) (posProbMeasure p) := by
    refine hp_mom.mono' .of_discrete (ae_of_all _ fun x ↦ ?_)
    have hx1 : (1 : ℝ) ≤ (x 0 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (x 0)]
    have hlog : 1 + Real.log ((x 0 : ℝ) + 1) ≤ (x 0 : ℝ) + 1 := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx1)]
    have hlog_nn : 0 ≤ 1 + Real.log ((x 0 : ℝ) + 1) := by linarith [Real.log_nonneg hx1]
    have hpow : (1 + Real.log ((x 0 : ℝ) + 1)) ^ 3 ≤ ((x 0 : ℝ) + 1) ^ (3 : ℝ) := by
      have h3 := pow_le_pow_left₀ hlog_nn hlog 3
      rwa [← Real.rpow_natCast ((x 0 : ℝ) + 1) 3] at h3
    rw [Real.norm_of_nonneg
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg hlog_nn 3)),
      Real.rpow_add (zero_lt_one.trans_le hx1)]
    exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by positivity) _)
  exact cmp_hasDerivativeAssumption ha₁ ha₂ hp_w hU hU_sub

/-- Every CMP distribution `cmpPMF θstar` (`0 < θstar 0, 0 < θstar 1`) has finite polynomial moments
of all orders. -/
theorem cmpPMF_moment_integrable {θstar : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θstar 0)
    (hθ₁ : 0 < θstar 1) (M : ℝ) :
    Integrable (fun x : X (fun _ : Fin 1 ↦ ℕ) ↦ ((x 0 : ℝ) + 1) ^ M)
      (posProbMeasure (cmpPMF θstar)) := by
  have hp := cmpPMF_isPosProbDist hθ₀ hθ₁
  have hZpos := cmpPartition_pos hθ₀ hθ₁
  rw [integrable_posProbMeasure_iff hp.nonneg]
  have hs := (summable_poly_mul_pow_mul_factorial_rpow (Nat.ceil (max M 0)) hθ₀.le hθ₁).div_const
    (cmpPartition θstar)
  have hsX : Summable (fun x : X (fun _ : Fin 1 ↦ ℕ) ↦
      ((x 0 : ℝ) + 1) ^ (Nat.ceil (max M 0)) * (θstar 0) ^ (x 0) *
        ((x 0).factorial : ℝ) ^ (-θstar 1) / cmpPartition θstar) :=
    (natXEquiv.summable_iff.mpr hs).congr fun _ ↦ rfl
  refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hp.nonneg x) (norm_nonneg _))
    (fun x ↦ ?_) hsX
  have hx1 : (1 : ℝ) ≤ (x 0 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (x 0)]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), cmpPMF_apply, cmpUnnorm_apply,
    div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hZpos.le
  have hexp : M ≤ ((Nat.ceil (max M 0) : ℕ) : ℝ) := (le_max_left M 0).trans (Nat.le_ceil _)
  have hrpow : ((x 0 : ℝ) + 1) ^ M ≤ ((x 0 : ℝ) + 1) ^ (Nat.ceil (max M 0)) := by
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hx1 hexp
  calc (θstar 0) ^ (x 0) * ((x 0).factorial : ℝ) ^ (-θstar 1) * ((x 0 : ℝ) + 1) ^ M
    _ ≤ (θstar 0) ^ (x 0) * ((x 0).factorial : ℝ) ^ (-θstar 1) *
          ((x 0 : ℝ) + 1) ^ (Nat.ceil (max M 0)) :=
        mul_le_mul_of_nonneg_left hrpow (cmpUnnorm_pos hθ₀ x).le
    _ = ((x 0 : ℝ) + 1) ^ (Nat.ceil (max M 0)) * (θstar 0) ^ (x 0) *
          ((x 0).factorial : ℝ) ^ (-θstar 1) := by ring

/-- Under any finite `(2 * θ 1)`-th moment of `p`, the score ratios of `cmpPMF θ` lie in
`L^2(p)`. -/
theorem cmpPMF_inL2Vec {p : X (fun _ : Fin 1 ↦ ℕ) → ℝ} (hp : IsPosProbDist p)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ 0) (hθ₁ : 0 < θ 1)
    (hp_mom : Integrable (fun x : X (fun _ : Fin 1 ↦ ℕ) ↦ ((x 0 : ℝ) + 1) ^ (2 * θ 1))
      (posProbMeasure p)) : InL2Vec p (scoreRatio (cmpPMF θ)) := by
  have hpθ := cmpPMF_isPosProbDist hθ₀ hθ₁
  rw [inL2Vec_iff]
  intro j; rw [Fin.eq_zero j]
  have hp_sum : Summable (fun x : X (fun _ : Fin 1 ↦ ℕ) ↦ p x * ((x 0 : ℝ) + 1) ^ (2 * θ 1)) := by
    have h1 := (integrable_posProbMeasure_iff hp.nonneg).mp hp_mom
    refine h1.congr fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hp.nonneg x) (sq_nonneg _)) (fun x ↦ ?_)
    ((hp.summable.mul_left 2).add ((hp_sum.mul_left ((θ 0) ^ 2)⁻¹).mul_left 2))
  rw [scoreRatio_eq_one_sub (hpθ.ne_zero x) 0, ← rMinus_apply]
  have hr2 : rMinus cmpPMF 0 x θ ^ 2 ≤ ((θ 0) ^ 2)⁻¹ * ((x 0 : ℝ) + 1) ^ (2 * θ 1) := by
    by_cases hx0 : x 0 = 0
    · rw [rMinus_cmpPMF_zero θ hx0, zero_pow (by norm_num)]
      positivity
    · have hx1 : 1 ≤ x 0 := Nat.one_le_iff_ne_zero.mpr hx0
      rw [rMinus_cmpPMF_succ hθ₀ hθ₁ hx1, div_pow, ← Real.rpow_natCast ((x 0 : ℝ) ^ (θ 1)) 2,
        ← Real.rpow_mul (by positivity), div_eq_inv_mul]
      push_cast; rw [mul_comm (θ 1) 2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hsq : (1 - rMinus cmpPMF 0 x θ) ^ 2 ≤
      2 + 2 * (((θ 0) ^ 2)⁻¹ * ((x 0 : ℝ) + 1) ^ (2 * θ 1)) := by
    nlinarith [sq_nonneg (1 + rMinus cmpPMF 0 x θ)]
  have hmul := mul_le_mul_of_nonneg_left hsq (hp.nonneg x)
  linarith

/-- **Well-specified CMP `HasDerivativeAssumption`**: when data are generated from `cmpPMF θstar`
(`0 < θstar 0, 0 < θstar 1`), `HasDerivativeAssumption (cmpPMF θstar) cmpPMF U` holds
unconditionally on every open rectangle `U ⊆ Ioo a₁ b₁ × Ioo a₂ b₂` (`0 < a₁, 0 < a₂`). -/
theorem cmp_hasDerivativeAssumption_self {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {θstar : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θstar 0) (hθ₁ : 0 < θstar 1)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hU_sub : ∀ θ ∈ U, θ 0 ∈ Set.Ioo a₁ b₁ ∧ θ 1 ∈ Set.Ioo a₂ b₂) :
    HasDerivativeAssumption (cmpPMF θstar) cmpPMF U :=
  cmp_hasDerivativeAssumption_of_moment ha₁ ha₂ (cmpPMF_moment_integrable hθ₀ hθ₁ _) hU hU_sub

end CMPDerivativeAssumption

end Papers.arxiv_2206_08420
