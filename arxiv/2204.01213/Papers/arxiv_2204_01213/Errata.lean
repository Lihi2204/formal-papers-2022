module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Hagemeyer, "Learning Linear
   Symmetries in Data Using Moment Matching", arXiv:2204.01213 (v1),
   https://arxiv.org/abs/2204.01213. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01213.MultipleSymmetries
public import Papers.arxiv_2204_01213.SampleBounds

/-!
# Counterexamples to Unamended Source Statements

This module formalizes compiling counterexamples on genuine carriers for three mathematical
discrepancies in Colin Hagemeyer, *Learning Linear Symmetries in Data Using Moment Matching*
(`arXiv:2204.01213v1`):

1. **Proposition 9 (`Involution_Learning.tex`, lines 557–562)**:
   - The inequality `P_CLT(μ̂ | Σ, m₀) > P_CLT(μ̂ | Σ, m₁)` is reversed relative to the proof
     (`P_CLT(μ̂ | Σ, m₀) < P_CLT(μ̂ | Σ, m₁)`), falsified at `N = 1`, `λ̂_i = 1`, `x̄_i = 0`.
   - The threshold omits the absolute value on `x̄_i` (`x̄_i / √λ̂_i > ...` instead of
     `|x̄_i| / √λ̂_i > ...`), falsified at `N = 1`, `λ̂_i = 1`, `x̄_i = -2`.
2. **Corollary 3 (`Involution_Learning.tex`, lines 691–696)**:
   - The estimator uses the signed threshold `𝕀(μ̂_i < a_n)` instead of `𝕀(|μ̂_i| < a_n)`, which
     converges to `1 ≠ 0 = T_i(P)` whenever `μ_i < 0` and `a_n → 0`.
   - The asymptotic rate condition `√n / a_n → 0` and `a_n → 0` is jointly unsatisfiable
     (since `√n = (√n / a_n) * a_n → 0`); the intended condition is `(√n * a_n)⁻¹ → 0`.
3. **Lemma 1 (`\label{downward}`, `Involution_Learning.tex`, lines 474–477)**:
   - Without excluding distributions that place positive mass on the coordinate hyperplanes
     `v^⊥ = {x | ⟪v, x⟫ = 0}` (such as `μ = δ_0`), the origin `0` does not lie in `G(X_F^+)` when
     `F ≠ ∅`, and the summing identity `∑_{g ∈ G} g_*(μ ↾ X_F^+) = |stab_G(F)| μ` fails.
-/

public section

open Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace Topology NNReal ENNReal

namespace Papers.arxiv_2204_01213

section Erratum1_Proposition9

/-- **Counterexample 1a (Proposition 9, `arXiv:2204.01213v1`, lines 557–562)**:
At `N = 1`, `λ̂_i = 1`, and `x̄_i = 0`, we have `P_CLT(0 | m₀) > P_CLT(0 | m₁)`, whereas the
right-hand threshold inequality `0 / √1 > √(2 ln 2) / 1` is false. -/
theorem erratum_prop9_reversed_inequality :
    let v₀ : ℝ≥0 := ⟨(1 : ℝ) / (1 : ℕ), by positivity⟩
    let v₁ : ℝ≥0 := ⟨(1 : ℝ) + (1 : ℝ) / (1 : ℕ), by positivity⟩
    ProbabilityTheory.gaussianPDFReal 0 v₁ 0 < ProbabilityTheory.gaussianPDFReal 0 v₀ 0 ∧
      ¬ ((0 : ℝ) / Real.sqrt 1 > Real.sqrt (((1 : ℕ) + 1 : ℝ) * Real.log ((1 : ℕ) + 1)) /
        (1 : ℕ)) := by
  intro v₀ v₁
  refine ⟨?_, ?_⟩
  · refine (prop_clt_bayesian_model_selection_gt (N := 1) (by omega)
      (lam := 1) zero_lt_one (x := 0)).mpr ?_
    simp only [abs_zero, Real.sqrt_one, div_one, Nat.cast_one]
    have hlog : 0 < Real.log (1 + 1) := Real.log_pos (by norm_num)
    exact Real.sqrt_pos.mpr (by linarith)
  · simp only [zero_div, gt_iff_lt, not_lt]
    positivity

/-- **Counterexample 1b (Proposition 9, `arXiv:2204.01213v1`, lines 557–562)**:
At `N = 1`, `λ̂_i = 1`, and `x̄_i = -2`, the reversed inequality `P_CLT(-2 | m₀) < P_CLT(-2 | m₁)`
holds, yet the un-absoluted condition `(-2) / √1 > √(2 ln 2) / 1` fails because `x̄_i < 0`. -/
theorem erratum_prop9_missing_abs :
    let v₀ : ℝ≥0 := ⟨(1 : ℝ) / (1 : ℕ), by positivity⟩
    let v₁ : ℝ≥0 := ⟨(1 : ℝ) + (1 : ℝ) / (1 : ℕ), by positivity⟩
    ProbabilityTheory.gaussianPDFReal 0 v₀ (-2) < ProbabilityTheory.gaussianPDFReal 0 v₁ (-2) ∧
      ¬ ((-2 : ℝ) / Real.sqrt 1 > Real.sqrt (((1 : ℕ) + 1 : ℝ) * Real.log ((1 : ℕ) + 1)) /
        (1 : ℕ)) := by
  intro v₀ v₁
  refine ⟨?_, ?_⟩
  · refine (prop_clt_bayesian_model_selection (N := 1) (by omega)
      (lam := 1) zero_lt_one (x := -2)).mpr ?_
    simp only [abs_neg, abs_of_pos (show (0 : ℝ) < 2 by norm_num), Real.sqrt_one, div_one,
      Nat.cast_one]
    have hlog_lt : Real.log 2 < 2 := by
      have hexp : (2 : ℝ) < Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ)
          linarith
        have h2 : (4 : ℝ) ≤ Real.exp 2 := by
          calc
            (4 : ℝ) = (2 : ℝ) * 2 := by norm_num
            _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h1 h1 (by norm_num) (by positivity)
            _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        linarith
      calc
        Real.log 2 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) hexp
        _ = 2 := Real.log_exp 2
    have hprod : (1 + 1 : ℝ) * Real.log (1 + 1) < 4 := by
      norm_num at hlog_lt ⊢
      linarith
    have hfour : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    calc
      Real.sqrt ((1 + 1 : ℝ) * Real.log (1 + 1)) < Real.sqrt 4 :=
        Real.sqrt_lt_sqrt (by positivity) hprod
      _ = 2 := by rw [hfour, Real.sqrt_sq (by norm_num)]
  · simp only [gt_iff_lt, not_lt]
    have h1 : (-2 : ℝ) / Real.sqrt 1 < 0 := by norm_num
    have h2 : 0 ≤ Real.sqrt (((1 : ℕ) + 1 : ℝ) * Real.log ((1 : ℕ) + 1)) / (1 : ℕ) := by
      positivity
    linarith

end Erratum1_Proposition9

section Erratum2_Corollary3

/-- **Counterexample 2a (Corollary 3, `arXiv:2204.01213v1`, lines 691–696)**:
For the Dirac point-mass distribution `μ = δ_{-e₀}` on `EuclideanSpace ℝ (Fin 1)`, the true
coordinate mean is `μ₀ = -1 ≠ 0` (`popIndicator (-1) = 0`), and the sample mean is constantly
`μ̂_n = -e₀`. For any positive threshold sequence `a_n → 0`, the un-repaired signed indicator
`𝕀(μ̂_{n,0} < a_n)` equals `1` for every `n : ℕ` (converging to `1 ≠ 0`), whereas the repaired
modulus indicator `estIndicator μ̂_{n,0} a_n = 𝕀(|μ̂_{n,0}| < a_n)` converges to `0`. -/
theorem erratum_coro3_signed_threshold
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_zero : Tendsto a atTop (𝓝 0)) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac (-e₀)
    let μ_hat : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ => -e₀
    let signedEst : ℕ → ℝ := fun n => if ⟪μ_hat n, e₀⟫ < a n then 1 else 0
    let absEst : ℕ → ℝ := fun n => estIndicator ⟪μ_hat n, e₀⟫ (a n)
    ⟪∫ x, x ∂μ, e₀⟫ = -1 ∧
      Tendsto signedEst atTop (𝓝 1) ∧
      Tendsto absEst atTop (𝓝 (popIndicator ⟪∫ x, x ∂μ, e₀⟫)) := by
  intro e₀ μ μ_hat signedEst absEst
  have he₀_norm : ⟪e₀, e₀⟫ = 1 := by
    simp [e₀]
  have hmean : (∫ x, x ∂μ) = -e₀ :=
    integral_dirac (fun x => x) (-e₀)
  have hcoord : ⟪∫ x, x ∂μ, e₀⟫ = -1 := by
    rw [hmean, inner_neg_left, he₀_norm]
  have hhat_coord : ∀ n, ⟪μ_hat n, e₀⟫ = -1 := by
    intro n
    change ⟪-e₀, e₀⟫ = -1
    rw [inner_neg_left, he₀_norm]
  refine ⟨hcoord, ?_, ?_⟩
  · have hconst : signedEst = fun _ => (1 : ℝ) := by
      ext n
      simp only [signedEst, hhat_coord n]
      exact ite_eq_left_iff.mpr fun hnot => absurd (by linarith [ha_pos n]) hnot
    rw [hconst]
    exact tendsto_const_nhds
  · rw [hcoord, popIndicator_of_ne_zero (by norm_num)]
    have ha_lt : ∀ᶠ n in atTop, a n < 1 := ha_zero.eventually (gt_mem_nhds zero_lt_one)
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [ha_lt] with n hn
    simp only [absEst, hhat_coord n]
    exact estIndicator_of_ge (by rw [abs_neg, abs_one]; exact hn.le)

/-- **Counterexample 2b (Corollary 3 rate condition, `arXiv:2204.01213v1`, line 695)**:
No sequence `a : ℕ → ℝ` can simultaneously satisfy `a_n → 0` and `√n / a_n → 0` as `n → ∞`,
since their product `√n` diverges to `+∞`. -/
theorem erratum_coro3_rate_contradiction :
    ¬ ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => Real.sqrt n / a n) atTop (𝓝 0) := by
  rintro ⟨a, ha_pos, ha0, hdiv0⟩
  have hprod : Tendsto (fun n : ℕ => (Real.sqrt n / a n) * a n) atTop (𝓝 (0 * 0)) :=
    hdiv0.mul ha0
  rw [zero_mul] at hprod
  have hsqrt_zero : Tendsto (fun n : ℕ => Real.sqrt n) atTop (𝓝 0) := by
    refine Tendsto.congr (fun n => div_mul_cancel₀ _ (ha_pos n).ne') hprod
  have h2 : ∀ᶠ n : ℕ in atTop, Real.sqrt n < 1 := hsqrt_zero.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h2
  have hle : Real.sqrt ((max N 4 : ℕ) : ℝ) < 1 := hN (max N 4) (le_max_left _ _)
  have hfour : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  have hge : (2 : ℝ) ≤ Real.sqrt ((max N 4 : ℕ) : ℝ) := by
    calc
      (2 : ℝ) = Real.sqrt 4 := by rw [hfour, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt ((max N 4 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast le_max_right N 4)
  linarith [Real.zero_lt_one]

end Erratum2_Corollary3

section Erratum3_Lemma1

/-- **Counterexample 3 (Lemma 1 `\label{downward}`, `arXiv:2204.01213v1`, lines 474–477)**:
On `EuclideanSpace ℝ (Fin 1)` with Dirac point mass `μ = δ_0` at the origin, symmetry group
`G = {1, -1}`, and `F = {e₀}`, the origin `0` is omitted from `⋃ g ∈ G, g '' positiveCone F`
(so `G(X_F^+) ≠ Set.univ`), and `μ.restrict (positiveCone F) = 0`, so the group-averaging measure
identity `∑ g ∈ G, g_*(μ ↾ X_F^+) = |stab_G(F)| μ` fails (`0 ≠ 2`). -/
theorem erratum_lemma1_hyperplane_mass :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let F : Set (EuclideanSpace ℝ (Fin 1)) := {e₀}
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let idMap : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := LinearMap.id
    let G : Set (EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) := {idMap, -idMap}
    (0 : EuclideanSpace ℝ (Fin 1)) ∉ (⋃ g ∈ G, (g : EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1)) '' positiveCone F) ∧
      ((μ.restrict (positiveCone F)).map idMap Set.univ +
        (μ.restrict (positiveCone F)).map (-idMap) Set.univ) ≠ 2 * μ Set.univ := by
  intro e₀ F μ idMap G
  have hzero_not_mem : ∀ x ∈ positiveCone F, x ≠ 0 := by
    intro x hx h0
    have hpos := (mem_positiveCone_iff F x).mp hx e₀ (Set.mem_singleton e₀)
    rw [h0, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have hrest_zero : μ.restrict (positiveCone F) = 0 := by
    rw [Measure.restrict_eq_zero,
      Measure.dirac_apply' _ (measurableSet_positiveCone (Set.finite_singleton e₀))]
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ positiveCone F
    · exact absurd rfl (hzero_not_mem 0 h0)
    · simp
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    rintro ⟨g, hgG, x, hx, hgx⟩
    have hx0 : x = 0 := by
      rcases Set.mem_insert_iff.mp hgG with rfl | hneg
      · simpa [idMap] using hgx
      · have hneg' : g = -idMap := Set.mem_singleton_iff.mp hneg
        rw [hneg'] at hgx
        simp only [idMap, LinearMap.neg_apply, LinearMap.id_coe, id_eq, neg_eq_zero] at hgx
        exact hgx
    exact hzero_not_mem x hx hx0
  · simp only [hrest_zero, Measure.map_zero, FunLike.coe_zero, Pi.zero_apply, add_zero,
      μ, Measure.dirac_apply_of_mem (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1))), mul_one,
      ne_eq]
    norm_num

end Erratum3_Lemma1

end Papers.arxiv_2204_01213
