module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamadou Lamine Diop, William Kengne,
   "Statistical learning for $\psi$-weakly dependent processes", arXiv:2210.00088,
   https://arxiv.org/abs/2210.00088. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00088.BernoulliWeakDependence

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Section 4 Lag-Window $\theta$-Weak Dependence Inheritance and Disproof

Formalizes hereditary $\theta$-weak dependence of the $p$-lag supervised window process
$Z_t = ((V_{t-1}, \dots, V_{t-p}), Y_t)$ from a bounded $\theta$-weakly dependent process
$V_t = (Y_t, \chi_t)$ (Section 4.2 item (iii), `Stat_learn_weak_dep_v28_bis.tex:834`):

- `lag_window_same_theta_coeff_false`: standard-Lean-axioms counterexample refuting for every
  `p ≥ 1` and covariate dimension `dx` the literal "same coefficients $\theta(j)$" claim of `L834`
  under all Section 4.2 standing hypotheses (`IsAffineCausalExogModel`, `AssumptionAPsi`,
  `CovariateARProcess`, `ContractionACX`, stationarity, ergodicity, and boundedness).
- `theta_weak_dep_lag_window_process`: repaired hereditary $\theta$-weak dependence bound with
  lag-shifted modulus `r ↦ if r < p then C₀ else (p + 1) * θV (r - p)`.
- `theta_weak_dep_lag_preserves_exp_sqrt`, `theta_weak_dep_lag_preserves_riemannian`: preservation
  of both geometric $\mathcal{O}(\exp(-\kappa\sqrt{j}))$ and Riemannian
  $\mathcal{O}((\log j / j)^{\gamma - 1})$ decay rates under lag shifting (`L842`, `L850`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2210_00088

section LagThetaInheritance

private lemma prod_norm_le_l1 {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (a b : WithLp 1 (E₁ × E₂)) :
    ‖WithLp.ofLp a - WithLp.ofLp b‖ ≤ ‖a - b‖ := by
  have heq : ‖a - b‖ = ‖(WithLp.ofLp a).1 - (WithLp.ofLp b).1‖ +
      ‖(WithLp.ofLp a).2 - (WithLp.ofLp b).2‖ := by
    rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]
    rfl
  rw [heq, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))

private lemma fst_norm_le_l1 {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (a b : WithLp 1 (E₁ × E₂)) :
    ‖(WithLp.ofLp a).1 - (WithLp.ofLp b).1‖ ≤ ‖a - b‖ := by
  have heq : ‖a - b‖ = ‖(WithLp.ofLp a).1 - (WithLp.ofLp b).1‖ +
      ‖(WithLp.ofLp a).2 - (WithLp.ofLp b).2‖ := by
    rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]
    rfl
  rw [heq]
  exact le_add_of_nonneg_right (norm_nonneg _)

private lemma cont_of_inLambdaOne {E : Type*} [NormedAddCommGroup E] {w : ℕ}
    {h : (Fin w → E) → ℝ} (hh : InLambdaOne E h) : Continuous h := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  by_cases hw : w = 0
  · refine ⟨1, one_pos, fun y _ ↦ ?_⟩
    have hxy : x = y := funext fun i ↦ Fin.elim0 (hw ▸ i)
    subst hxy; simpa using hε
  · refine ⟨ε / w, div_pos hε (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw)), fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have hne : (Finset.univ : Finset (Fin w)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hw⟩⟩
    calc |h y - h x| ≤ ∑ i : Fin w, ‖y i - x i‖ := by
          simpa [l1TupleDist_def] using (inLambdaOne_iff.mp hh).2 y x
      _ < ∑ _i : Fin w, (ε / w) := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ by
          simpa [dist_eq_norm] using (dist_le_pi_dist y x i).trans_lt hy
      _ = ε := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp

private lemma clamp_one_abs_le (x : ℝ) : |max (-1 : ℝ) (min 1 x)| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clamp_one_lip (x y : ℝ) :
    |max (-1 : ℝ) (min 1 x) - max (-1 : ℝ) (min 1 y)| ≤ |x - y| := by
  have hmin : ∀ a b : ℝ, min 1 a - min 1 b ≤ |a - b| := fun a b ↦ by
    have h1 : min 1 a ≤ 1 + |a - b| :=
      (min_le_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
    have h2 : min 1 a ≤ b + |a - b| :=
      (min_le_right _ _).trans (by linarith [le_abs_self (a - b)])
    linarith [le_min h1 h2, show min (1 + |a - b|) (b + |a - b|) = min 1 b + |a - b| from by
      rw [min_add_add_right]]
  have hmax : ∀ a b : ℝ, max (-1 : ℝ) (min 1 a) - max (-1 : ℝ) (min 1 b) ≤ |a - b| := fun a b ↦ by
    have h1 : (-1 : ℝ) ≤ max (-1) (min 1 b) + |a - b| :=
      (le_max_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
    have h2 : min 1 a ≤ max (-1) (min 1 b) + |a - b| := by
      linarith [hmin a b, le_max_right (-1 : ℝ) (min 1 b)]
    linarith [max_le h1 h2]
  exact abs_le.mpr ⟨by linarith [hmax y x, abs_sub_comm x y], hmax x y⟩

/-- Hereditary $\theta$-weak dependence of the lag-$p$ supervised process
`Z_t = ((V_{t-1}, ..., V_{t-p}), Y_t)` from a bounded $\theta$-weakly dependent process
`V_t = (Y_t, χ_t)` (`L834`), with exact lag-shifted modulus
`θZ r = if r < p then max (2 * (p + 1) * max B 0) ((p + 1) * θV 0) else (p + 1) * θV (r - p)`.
-/
theorem theta_weak_dep_lag_window_process {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p dx : ℕ}
    {V : ℤ → Ω → ℝ × EuclideanSpace ℝ (Fin dx)} {θV : ℕ → ℝ} {B : ℝ}
    (hV_meas : ∀ t, Measurable (V t))
    (hV_bdd : ∀ t ω, ‖WithLp.toLp 1 (V t ω)‖ ≤ B)
    (hθV_anti : Antitone θV) (hθV_nn : ∀ r, 0 ≤ θV r) (hθV_lim : Tendsto θV atTop (𝓝 0))
    (hθV : ∀ (u v : ℕ)
        (g₁ : (Fin u → WithLp 1 (ℝ × EuclideanSpace ℝ (Fin dx))) → ℝ)
        (g₂ : (Fin v → WithLp 1 (ℝ × EuclideanSpace ℝ (Fin dx))) → ℝ),
        InLambdaOne _ g₁ → (∀ x, |g₁ x| ≤ 1) → InLambdaOne _ g₂ →
        ∀ (s : Fin u → ℤ) (t : Fin v → ℤ) (r : ℕ),
          Monotone s → Monotone t → (∀ i j, s i + (r : ℤ) ≤ t j) →
          |cov[fun ω ↦ g₁ (fun i ↦ WithLp.toLp 1 (V (s i) ω)),
               fun ω ↦ g₂ (fun j ↦ WithLp.toLp 1 (V (t j) ω)); P]| ≤
            (v : ℝ) * l1TupleLip g₂ * θV r) :
    let Z : ℤ → Ω → (Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) × ℝ :=
      fun t ω ↦ (fun k : Fin p ↦ V (t - (k.val + 1 : ℤ)) ω, (V t ω).1)
    let C₀ : ℝ := max (2 * ((p + 1 : ℕ) : ℝ) * max B 0) (((p + 1 : ℕ) : ℝ) * θV 0)
    let θZ : ℕ → ℝ := fun r ↦ if r < p then C₀ else ((p + 1 : ℕ) : ℝ) * θV (r - p)
    Antitone θZ ∧ (∀ r, 0 ≤ θZ r) ∧ Tendsto θZ atTop (𝓝 0) ∧
      ∀ (u v : ℕ)
        (g₁ : (Fin u → WithLp 1 ((Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) × ℝ)) → ℝ)
        (g₂ : (Fin v → WithLp 1 ((Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) × ℝ)) → ℝ),
        InLambdaOne _ g₁ → (∀ x, |g₁ x| ≤ 1) → InLambdaOne _ g₂ →
        ∀ (s : Fin u → ℤ) (t : Fin v → ℤ) (r : ℕ),
          Monotone s → Monotone t → (∀ i j, s i + (r : ℤ) ≤ t j) →
          |cov[fun ω ↦ g₁ (fun i ↦ WithLp.toLp 1 (Z (s i) ω)),
               fun ω ↦ g₂ (fun j ↦ WithLp.toLp 1 (Z (t j) ω)); P]| ≤
            (v : ℝ) * l1TupleLip g₂ * θZ r := by
  intro Z C₀ θZ
  have hC₀_nn : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
  have hθZ_anti : Antitone θZ := by
    intro a b hab
    dsimp only [θZ]
    by_cases ha : a < p <;> by_cases hb : b < p
    · simp [ha, hb]
    · simp only [ha, ↓reduceIte, hb]
      exact (mul_le_mul_of_nonneg_left (hθV_anti (Nat.zero_le _)) (by positivity)).trans
        (le_max_right _ _)
    · omega
    · simp only [ha, ↓reduceIte, hb]
      exact mul_le_mul_of_nonneg_left (hθV_anti (Nat.sub_le_sub_right hab p)) (by positivity)
  have hθZ_nn : ∀ r, 0 ≤ θZ r := fun r ↦ by
    dsimp only [θZ]
    split_ifs
    · exact hC₀_nn
    · exact mul_nonneg (by positivity) (hθV_nn _)
  have hθZ_lim : Tendsto θZ atTop (𝓝 0) := by
    have ht_shift : Tendsto (fun r : ℕ ↦ ((p + 1 : ℕ) : ℝ) * θV (r - p)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℕ ↦ θV (r - p)) atTop (𝓝 0) :=
        hθV_lim.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N + p, fun n hn ↦ by omega⟩)
      simpa using h1.const_mul ((p + 1 : ℕ) : ℝ)
    refine ht_shift.congr' (eventually_atTop.mpr ⟨p, fun r hr ↦ ?_⟩)
    have hnot : ¬ r < p := by omega
    simp [θZ, hnot]
  refine ⟨hθZ_anti, hθZ_nn, hθZ_lim, ?_⟩
  intro u v g₁ g₂ hg₁ hg₁_bdd hg₂ s t r hs ht hst
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · have hconst : ∀ ω₁ ω₂, g₁ (fun i ↦ WithLp.toLp 1 (Z (s i) ω₁)) =
        g₁ (fun i ↦ WithLp.toLp 1 (Z (s i) ω₂)) := fun ω₁ ω₂ ↦
      congrArg g₁ (funext fun i ↦ Fin.elim0 i)
    have hΩ : Nonempty Ω := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have h1 := measure_univ (μ := P)
      rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at h1
      exact one_ne_zero h1.symm
    obtain ⟨ω₀⟩ := hΩ
    have hfun : (fun ω ↦ g₁ (fun i ↦ WithLp.toLp 1 (Z (s i) ω))) =
        fun _ ↦ g₁ (fun i ↦ WithLp.toLp 1 (Z (s i) ω₀)) := funext fun ω ↦ hconst ω ω₀
    rw [hfun, ProbabilityTheory.covariance_const_left, abs_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (l1TupleLip_nonneg g₂)) (hθZ_nn r)
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · have hconst : ∀ ω₁ ω₂, g₂ (fun j ↦ WithLp.toLp 1 (Z (t j) ω₁)) =
        g₂ (fun j ↦ WithLp.toLp 1 (Z (t j) ω₂)) := fun ω₁ ω₂ ↦
      congrArg g₂ (funext fun j ↦ Fin.elim0 j)
    have hΩ : Nonempty Ω := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have h1 := measure_univ (μ := P)
      rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at h1
      exact one_ne_zero h1.symm
    obtain ⟨ω₀⟩ := hΩ
    have hfun : (fun ω ↦ g₂ (fun j ↦ WithLp.toLp 1 (Z (t j) ω))) =
        fun _ ↦ g₂ (fun j ↦ WithLp.toLp 1 (Z (t j) ω₀)) := funext fun ω ↦ hconst ω ω₀
    rw [hfun, ProbabilityTheory.covariance_const_right, abs_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (l1TupleLip_nonneg g₂)) (hθZ_nn r)
  have hZ_meas : ∀ t', Measurable (Z t') := fun t' ↦
    (measurable_pi_iff.mpr fun k ↦ hV_meas _).prodMk (measurable_fst.comp (hV_meas t'))
  have hZ_bdd : ∀ t' ω, ‖WithLp.toLp 1 (Z t' ω)‖ ≤ ((p + 1 : ℕ) : ℝ) * max B 0 := by
    intro t' ω
    rw [WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd]
    have hX : ‖(Z t' ω).1‖ ≤ (p : ℝ) * max B 0 := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right B 0))]
      intro k
      have hk := (prod_norm_le_l1 (WithLp.toLp 1 (V (t' - (k.val + 1 : ℤ)) ω)) 0).trans
        (by simpa using hV_bdd (t' - (k.val + 1 : ℤ)) ω)
      have h1p : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.one_le_of_lt k.isLt
      have hmax : max B 0 ≤ (p : ℝ) * max B 0 :=
        le_mul_of_one_le_left (le_max_right B 0) h1p
      simpa using hk.trans (le_trans (le_max_left B 0) hmax)
    have hY : ‖(Z t' ω).2‖ ≤ max B 0 := by
      have h0 : ‖(Z t' ω).2‖ ≤ ‖WithLp.toLp 1 (V t' ω)‖ := by
        simpa [Z] using fst_norm_le_l1 (WithLp.toLp 1 (V t' ω)) 0
      exact h0.trans ((hV_bdd t' ω).trans (le_max_left B 0))
    calc ‖(Z t' ω).1‖ + ‖(Z t' ω).2‖ ≤ (p : ℝ) * max B 0 + max B 0 := add_le_add hX hY
      _ = ((p + 1 : ℕ) : ℝ) * max B 0 := by push_cast; ring
  by_cases hrp : r < p
  · simp only [θZ, hrp, ↓reduceIte]
    let X' : Ω → ℝ := fun ω ↦ g₁ (fun i ↦ WithLp.toLp 1 (Z (s i) ω))
    let Y₀ : Ω → ℝ := fun ω ↦ g₂ (fun j ↦ WithLp.toLp 1 (Z (t j) ω))
    let Y' : Ω → ℝ := fun ω ↦ g₂ (fun j ↦ WithLp.toLp 1 (Z (t j) ω)) - g₂ 0
    have hmeas1 : Measurable X' := (cont_of_inLambdaOne hg₁).measurable.comp
      (measurable_pi_iff.mpr fun i ↦
        (WithLp.prod_continuous_toLp 1 _ _).measurable.comp (hZ_meas (s i)))
    have hmeas2 : Measurable Y₀ := (cont_of_inLambdaOne hg₂).measurable.comp
      (measurable_pi_iff.mpr fun j ↦
        (WithLp.prod_continuous_toLp 1 _ _).measurable.comp (hZ_meas (t j)))
    have hX'_mem : MemLp X' 2 P := MemLp.of_bound hmeas1.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg₁_bdd _)
    obtain ⟨B₂, hB₂⟩ := (inLambdaOne_iff.mp hg₂).1
    have hY₀_mem : MemLp Y₀ 2 P := MemLp.of_bound hmeas2.aestronglyMeasurable B₂
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hB₂ _)
    have hY'_eq : Y' = Y₀ - fun _ ↦ g₂ 0 := rfl
    have hcov_shift : cov[X', Y₀; P] = cov[X', Y'; P] := by
      rw [hY'_eq, ProbabilityTheory.covariance_sub_right hX'_mem hY₀_mem (memLp_const _),
        ProbabilityTheory.covariance_const_right, sub_zero]
    have hY'_bound : ∀ ω, |Y' ω| ≤ (v : ℝ) * l1TupleLip g₂ * (((p + 1 : ℕ) : ℝ) * max B 0) := by
      intro ω
      refine (abs_sub_le_l1TupleLip_mul_l1TupleDist hg₂ _ 0).trans ?_
      have hl1 : l1TupleDist (fun j ↦ WithLp.toLp 1 (Z (t j) ω)) 0 ≤
          (v : ℝ) * (((p + 1 : ℕ) : ℝ) * max B 0) := by
        rw [l1TupleDist_def]
        calc ∑ j : Fin v, ‖WithLp.toLp 1 (Z (t j) ω) - 0‖
            ≤ ∑ _j : Fin v, ((p + 1 : ℕ) : ℝ) * max B 0 :=
              Finset.sum_le_sum fun j _ ↦ by simpa using hZ_bdd (t j) ω
          _ = (v : ℝ) * (((p + 1 : ℕ) : ℝ) * max B 0) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      calc l1TupleLip g₂ * l1TupleDist (fun j ↦ WithLp.toLp 1 (Z (t j) ω)) 0
          ≤ l1TupleLip g₂ * ((v : ℝ) * (((p + 1 : ℕ) : ℝ) * max B 0)) :=
            mul_le_mul_of_nonneg_left hl1 (l1TupleLip_nonneg g₂)
        _ = (v : ℝ) * l1TupleLip g₂ * (((p + 1 : ℕ) : ℝ) * max B 0) := by ring
    have hY'_mem : MemLp Y' 2 P := MemLp.of_bound
      (hmeas2.sub measurable_const).aestronglyMeasurable
      ((v : ℝ) * l1TupleLip g₂ * (((p + 1 : ℕ) : ℝ) * max B 0))
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hY'_bound ω)
    let K2 : ℝ := (v : ℝ) * l1TupleLip g₂ * (((p + 1 : ℕ) : ℝ) * max B 0)
    have hK2_nn : 0 ≤ K2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (l1TupleLip_nonneg g₂))
      (by positivity)
    have h1 : |∫ ω, (X' * Y') ω ∂P| ≤ K2 := by
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ ω, |(X' * Y') ω| ∂P ≤ ∫ _ω, K2 ∂P :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const _) (Eventually.of_forall fun ω ↦ by
                dsimp only
                rw [Pi.mul_apply, abs_mul]
                exact (mul_le_mul (hg₁_bdd _) (hY'_bound ω) (abs_nonneg _) zero_le_one).trans_eq
                  (one_mul _))
        _ = K2 := by simp
    have h2 : |∫ ω, X' ω ∂P| ≤ 1 := by
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ ω, |X' ω| ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const _) (Eventually.of_forall fun ω ↦ hg₁_bdd _)
        _ = 1 := by simp
    have h3 : |∫ ω, Y' ω ∂P| ≤ K2 := by
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ ω, |Y' ω| ∂P ≤ ∫ _ω, K2 ∂P :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const _) (Eventually.of_forall fun ω ↦ hY'_bound ω)
        _ = K2 := by simp
    rw [hcov_shift, ProbabilityTheory.covariance_eq_sub hX'_mem hY'_mem]
    have htri : |P[X' * Y'] - P[X'] * P[Y']| ≤ 2 * K2 := by
      calc |P[X' * Y'] - P[X'] * P[Y']| ≤ |P[X' * Y']| + |P[X'] * P[Y']| := abs_sub _ _
        _ = |P[X' * Y']| + |P[X']| * |P[Y']| := by rw [abs_mul]
        _ ≤ K2 + 1 * K2 := add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) zero_le_one)
        _ = 2 * K2 := by ring
    refine htri.trans ?_
    calc 2 * K2 = (v : ℝ) * l1TupleLip g₂ * (2 * ((p + 1 : ℕ) : ℝ) * max B 0) := by
          dsimp [K2]; ring
      _ ≤ (v : ℝ) * l1TupleLip g₂ * C₀ :=
          mul_le_mul_of_nonneg_left (le_max_left _ _)
            (mul_nonneg (Nat.cast_nonneg _) (l1TupleLip_nonneg g₂))
  · simp only [θZ, hrp, ↓reduceIte]
    let u' := u * (p + 1)
    let v' := v * (p + 1)
    let EV1 := WithLp 1 (ℝ × EuclideanSpace ℝ (Fin dx))
    let rawS : Fin u' → ℤ := fun idx ↦
      let ik := finProdFinEquiv.symm idx
      Fin.cases (s ik.1) (fun k : Fin p ↦ s ik.1 - (k.val + 1 : ℤ)) ik.2
    let rawT : Fin v' → ℤ := fun idx ↦
      let jk := finProdFinEquiv.symm idx
      Fin.cases (t jk.1) (fun k : Fin p ↦ t jk.1 - (k.val + 1 : ℤ)) jk.2
    let σS := Tuple.sort rawS
    let σT := Tuple.sort rawT
    let s' : Fin u' → ℤ := rawS ∘ σS
    let t' : Fin v' → ℤ := rawT ∘ σT
    have hs'_mono : Monotone s' := Tuple.monotone_sort rawS
    have ht'_mono : Monotone t' := Tuple.monotone_sort rawT
    have hgap' : ∀ a : Fin u', ∀ b : Fin v', s' a + ((r - p : ℕ) : ℤ) ≤ t' b := by
      intro a b
      have ha_le : ∃ i : Fin u, s' a ≤ s i := by
        rcases hia : finProdFinEquiv.symm (σS a) with ⟨i, m⟩
        refine ⟨i, ?_⟩
        dsimp only [s', Function.comp_apply, rawS]
        rw [hia]
        dsimp only
        cases m using Fin.cases with
        | zero => simp
        | succ k => simp; omega
      have hb_ge : ∃ j : Fin v, t j - (p : ℤ) ≤ t' b := by
        rcases hjb : finProdFinEquiv.symm (σT b) with ⟨j, m⟩
        refine ⟨j, ?_⟩
        dsimp only [t', Function.comp_apply, rawT]
        rw [hjb]
        dsimp only
        cases m using Fin.cases with
        | zero => simp
        | succ k =>
          simp only [Fin.cases_succ]
          have hk : (k.val : ℤ) + 1 ≤ p := by exact_mod_cast k.isLt
          omega
      obtain ⟨i, hi⟩ := ha_le
      obtain ⟨j, hj⟩ := hb_ge
      have hst_ij := hst i j
      have hrp_ge : p ≤ r := Nat.le_of_not_lt hrp
      omega
    let reassembleS : (Fin u' → EV1) →
        Fin u → WithLp 1 ((Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) × ℝ) :=
      fun w i ↦ WithLp.toLp 1
        (fun k : Fin p ↦ WithLp.ofLp (w (σS.symm (finProdFinEquiv (i, k.succ)))),
          (WithLp.ofLp (w (σS.symm (finProdFinEquiv (i, 0))))).1)
    let reassembleT : (Fin v' → EV1) →
        Fin v → WithLp 1 ((Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) × ℝ) :=
      fun w j ↦ WithLp.toLp 1
        (fun k : Fin p ↦ WithLp.ofLp (w (σT.symm (finProdFinEquiv (j, k.succ)))),
          (WithLp.ofLp (w (σT.symm (finProdFinEquiv (j, 0))))).1)
    have hdist_reS : ∀ w₁ w₂ : Fin u' → EV1,
        l1TupleDist (reassembleS w₁) (reassembleS w₂) ≤ l1TupleDist w₁ w₂ := by
      intro w₁ w₂
      rw [l1TupleDist_def, l1TupleDist_def]
      have hterm : ∀ i : Fin u, ‖reassembleS w₁ i - reassembleS w₂ i‖ ≤
          ∑ m : Fin (p + 1),
            ‖w₁ (σS.symm (finProdFinEquiv (i, m))) -
              w₂ (σS.symm (finProdFinEquiv (i, m)))‖ := fun i ↦ by
        rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]
        have h1 : ‖(reassembleS w₁ i).fst - (reassembleS w₂ i).fst‖ ≤
            ∑ k : Fin p,
              ‖w₁ (σS.symm (finProdFinEquiv (i, k.succ))) -
                w₂ (σS.symm (finProdFinEquiv (i, k.succ)))‖ := by
          rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
          intro k
          have hk := prod_norm_le_l1
            (w₁ (σS.symm (finProdFinEquiv (i, k.succ))))
            (w₂ (σS.symm (finProdFinEquiv (i, k.succ))))
          exact hk.trans (Finset.single_le_sum
            (f := fun k : Fin p ↦
              ‖w₁ (σS.symm (finProdFinEquiv (i, k.succ))) -
                w₂ (σS.symm (finProdFinEquiv (i, k.succ)))‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k))
        have h2 : ‖(reassembleS w₁ i).snd - (reassembleS w₂ i).snd‖ ≤
            ‖w₁ (σS.symm (finProdFinEquiv (i, 0))) -
              w₂ (σS.symm (finProdFinEquiv (i, 0)))‖ :=
          fst_norm_le_l1 (w₁ (σS.symm (finProdFinEquiv (i, 0))))
            (w₂ (σS.symm (finProdFinEquiv (i, 0))))
        rw [Fin.sum_univ_succ]
        exact (add_le_add h1 h2).trans_eq (add_comm _ _)
      calc ∑ i : Fin u, ‖reassembleS w₁ i - reassembleS w₂ i‖
          ≤ ∑ i : Fin u, ∑ m : Fin (p + 1),
              ‖w₁ (σS.symm (finProdFinEquiv (i, m))) -
                w₂ (σS.symm (finProdFinEquiv (i, m)))‖ :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = ∑ a : Fin u', ‖w₁ a - w₂ a‖ := by
            rw [← Fintype.sum_prod_type']
            refine Fintype.sum_equiv (finProdFinEquiv.trans σS.symm) _ _ fun im ↦ rfl
    have hdist_reT : ∀ w₁ w₂ : Fin v' → EV1,
        l1TupleDist (reassembleT w₁) (reassembleT w₂) ≤ l1TupleDist w₁ w₂ := by
      intro w₁ w₂
      rw [l1TupleDist_def, l1TupleDist_def]
      have hterm : ∀ j : Fin v, ‖reassembleT w₁ j - reassembleT w₂ j‖ ≤
          ∑ m : Fin (p + 1),
            ‖w₁ (σT.symm (finProdFinEquiv (j, m))) -
              w₂ (σT.symm (finProdFinEquiv (j, m)))‖ := fun j ↦ by
        rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]
        have h1 : ‖(reassembleT w₁ j).fst - (reassembleT w₂ j).fst‖ ≤
            ∑ k : Fin p,
              ‖w₁ (σT.symm (finProdFinEquiv (j, k.succ))) -
                w₂ (σT.symm (finProdFinEquiv (j, k.succ)))‖ := by
          rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
          intro k
          have hk := prod_norm_le_l1
            (w₁ (σT.symm (finProdFinEquiv (j, k.succ))))
            (w₂ (σT.symm (finProdFinEquiv (j, k.succ))))
          exact hk.trans (Finset.single_le_sum
            (f := fun k : Fin p ↦
              ‖w₁ (σT.symm (finProdFinEquiv (j, k.succ))) -
                w₂ (σT.symm (finProdFinEquiv (j, k.succ)))‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k))
        have h2 : ‖(reassembleT w₁ j).snd - (reassembleT w₂ j).snd‖ ≤
            ‖w₁ (σT.symm (finProdFinEquiv (j, 0))) -
              w₂ (σT.symm (finProdFinEquiv (j, 0)))‖ :=
          fst_norm_le_l1 (w₁ (σT.symm (finProdFinEquiv (j, 0))))
            (w₂ (σT.symm (finProdFinEquiv (j, 0))))
        rw [Fin.sum_univ_succ]
        exact (add_le_add h1 h2).trans_eq (add_comm _ _)
      calc ∑ j : Fin v, ‖reassembleT w₁ j - reassembleT w₂ j‖
          ≤ ∑ j : Fin v, ∑ m : Fin (p + 1),
              ‖w₁ (σT.symm (finProdFinEquiv (j, m))) -
                w₂ (σT.symm (finProdFinEquiv (j, m)))‖ :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ∑ b : Fin v', ‖w₁ b - w₂ b‖ := by
            rw [← Fintype.sum_prod_type']
            refine Fintype.sum_equiv (finProdFinEquiv.trans σT.symm) _ _ fun jm ↦ rfl
    let g₁' : (Fin u' → EV1) → ℝ := fun w ↦ g₁ (reassembleS w)
    let g₂' : (Fin v' → EV1) → ℝ := fun w ↦ g₂ (reassembleT w)
    have hg₁'_lam : InLambdaOne EV1 g₁' := by
      rw [inLambdaOne_iff]
      refine ⟨⟨1, fun w ↦ hg₁_bdd _⟩, fun w₁ w₂ ↦ ?_⟩
      exact ((inLambdaOne_iff.mp hg₁).2 _ _).trans (hdist_reS w₁ w₂)
    have hg₁'_bdd : ∀ w, |g₁' w| ≤ 1 := fun w ↦ hg₁_bdd _
    have hg₂'_lam : InLambdaOne EV1 g₂' := by
      rw [inLambdaOne_iff]
      obtain ⟨B₂, hB₂⟩ := (inLambdaOne_iff.mp hg₂).1
      refine ⟨⟨B₂, fun w ↦ hB₂ _⟩, fun w₁ w₂ ↦ ?_⟩
      exact ((inLambdaOne_iff.mp hg₂).2 _ _).trans (hdist_reT w₁ w₂)
    have hLip_le : l1TupleLip g₂' ≤ l1TupleLip g₂ := by
      rw [l1TupleLip_def, l1TupleLipAlpha_def]
      refine Real.sSup_le ?_ (l1TupleLip_nonneg g₂)
      rintro q ⟨w₁, w₂, hne, rfl⟩
      have hdpos : 0 < l1TupleDist w₁ w₂ := l1TupleDist_pos_iff.mpr hne
      rw [Real.norm_eq_abs, Real.rpow_one, div_le_iff₀ hdpos]
      exact (abs_sub_le_l1TupleLip_mul_l1TupleDist hg₂ _ _).trans
        (mul_le_mul_of_nonneg_left (hdist_reT w₁ w₂) (l1TupleLip_nonneg g₂))
    have hV_eq1 : ∀ ω, reassembleS (fun a ↦ WithLp.toLp 1 (V (s' a) ω)) =
        fun i ↦ WithLp.toLp 1 (Z (s i) ω) := fun ω ↦ by
      ext i
      apply congrArg (WithLp.toLp 1)
      refine Prod.ext (funext fun k ↦ ?_) ?_
      · dsimp only [reassembleS, s', Function.comp_apply, rawS, Z]
        rw [Equiv.apply_symm_apply σS, Equiv.symm_apply_apply finProdFinEquiv]
        rfl
      · dsimp only [reassembleS, s', Function.comp_apply, rawS, Z]
        rw [Equiv.apply_symm_apply σS, Equiv.symm_apply_apply finProdFinEquiv]
        rfl
    have hV_eq2 : ∀ ω, reassembleT (fun b ↦ WithLp.toLp 1 (V (t' b) ω)) =
        fun j ↦ WithLp.toLp 1 (Z (t j) ω) := fun ω ↦ by
      ext j
      apply congrArg (WithLp.toLp 1)
      refine Prod.ext (funext fun k ↦ ?_) ?_
      · dsimp only [reassembleT, t', Function.comp_apply, rawT, Z]
        rw [Equiv.apply_symm_apply σT, Equiv.symm_apply_apply finProdFinEquiv]
        rfl
      · dsimp only [reassembleT, t', Function.comp_apply, rawT, Z]
        rw [Equiv.apply_symm_apply σT, Equiv.symm_apply_apply finProdFinEquiv]
        rfl
    have hcov_eq : cov[fun ω ↦ g₁ (fun i ↦ WithLp.toLp 1 (Z (s i) ω)),
        fun ω ↦ g₂ (fun j ↦ WithLp.toLp 1 (Z (t j) ω)); P] =
        cov[fun ω ↦ g₁' (fun a ↦ WithLp.toLp 1 (V (s' a) ω)),
          fun ω ↦ g₂' (fun b ↦ WithLp.toLp 1 (V (t' b) ω)); P] := by
      congr 1 <;> ext ω <;> simp [g₁', g₂', hV_eq1, hV_eq2]
    rw [hcov_eq]
    have hbound := hθV u' v' g₁' g₂' hg₁'_lam hg₁'_bdd hg₂'_lam s' t' (r - p)
      hs'_mono ht'_mono hgap'
    refine hbound.trans ?_
    have hnn := hθV_nn (r - p)
    calc (v' : ℝ) * l1TupleLip g₂' * θV (r - p)
        ≤ (v' : ℝ) * l1TupleLip g₂ * θV (r - p) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLip_le (Nat.cast_nonneg _)) hnn
      _ = (v : ℝ) * l1TupleLip g₂ * (((p + 1 : ℕ) : ℝ) * θV (r - p)) := by
          dsimp [v']; push_cast; ring

/-- Lag shifting preserves geometric $\mathcal{O}(\exp(-\kappa \sqrt{j}))$ decay (`L842`). -/
theorem theta_weak_dep_lag_preserves_exp_sqrt {p : ℕ} {θV : ℕ → ℝ} {C₀ C κ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hθV : ∀ j, θV j ≤ C * Real.exp (-κ * √(j : ℝ))) :
    ∃ C' ≥ 0, ∀ j : ℕ,
      (if j < p then C₀ else ((p + 1 : ℕ) : ℝ) * θV (j - p)) ≤
        C' * Real.exp (-κ * √(j : ℝ)) := by
  let C' := max (C₀ * Real.exp (κ * √(p : ℝ))) (((p + 1 : ℕ) : ℝ) * C * Real.exp (κ * √(p : ℝ)))
  refine ⟨C', le_trans (by positivity) (le_max_left _ _), fun j ↦ ?_⟩
  by_cases hj : j < p
  · simp only [hj, ↓reduceIte]
    have hsqrt : √(j : ℝ) ≤ √(p : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hj.le)
    have h1 : 1 ≤ Real.exp (κ * √(p : ℝ) - κ * √(j : ℝ)) := by
      rw [Real.one_le_exp_iff]
      nlinarith
    calc C₀ = C₀ * 1 := (mul_one _).symm
      _ ≤ C₀ * Real.exp (κ * √(p : ℝ) - κ * √(j : ℝ)) := mul_le_mul_of_nonneg_left h1 hC₀
      _ = (C₀ * Real.exp (κ * √(p : ℝ))) * Real.exp (-κ * √(j : ℝ)) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ C' * Real.exp (-κ * √(j : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · simp only [hj, ↓reduceIte]
    have hjp : p ≤ j := Nat.le_of_not_lt hj
    have hsqrt_le : √(j : ℝ) ≤ √((j - p : ℕ) : ℝ) + √(p : ℝ) := by
      have heq : (j : ℝ) = ((j - p : ℕ) : ℝ) + (p : ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel hjp).symm
      rw [heq, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [Real.sqrt_nonneg ((j - p : ℕ) : ℝ), Real.sqrt_nonneg (p : ℝ),
        Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((j - p : ℕ) : ℝ)),
        Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (p : ℝ))]
    have hexp : Real.exp (-κ * √((j - p : ℕ) : ℝ)) ≤
        Real.exp (κ * √(p : ℝ)) * Real.exp (-κ * √(j : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    calc ((p + 1 : ℕ) : ℝ) * θV (j - p)
        ≤ ((p + 1 : ℕ) : ℝ) * (C * Real.exp (-κ * √((j - p : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hθV (j - p)) (by positivity)
      _ ≤ ((p + 1 : ℕ) : ℝ) * (C * (Real.exp (κ * √(p : ℝ)) * Real.exp (-κ * √(j : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hC) (by positivity)
      _ = (((p + 1 : ℕ) : ℝ) * C * Real.exp (κ * √(p : ℝ))) * Real.exp (-κ * √(j : ℝ)) := by
          ring
      _ ≤ C' * Real.exp (-κ * √(j : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Lag shifting preserves Riemannian $\mathcal{O}((\log j / j)^{\gamma - 1})$ decay (`L850`). -/
theorem theta_weak_dep_lag_preserves_riemannian {p : ℕ} {θV : ℕ → ℝ} {C₀ C γ : ℝ}
    (hC : 0 ≤ C) (hγ : 1 < γ)
    (hθV : ∀ j ≥ 2, θV j ≤ C * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1)) :
    ∃ C' ≥ 0, ∀ j ≥ 2,
      (if j < p then C₀ else ((p + 1 : ℕ) : ℝ) * θV (j - p)) ≤
        C' * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) := by
  let θZ : ℕ → ℝ := fun j ↦ if j < p then C₀ else ((p + 1 : ℕ) : ℝ) * θV (j - p)
  let N := 2 * p + 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c₀ : ℝ := (Real.log 2 / (N : ℝ)) ^ (γ - 1)
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (div_pos hlog2 (by positivity)) _
  let S : Finset ℕ := (Finset.range (N + 1)).filter (fun j ↦ 2 ≤ j)
  let M₀ : ℝ := S.sup' ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl⟩⟩ θZ
  let Csmall : ℝ := max M₀ 0 / c₀
  let Cbig : ℝ := ((p + 1 : ℕ) : ℝ) * C * (2 : ℝ) ^ (γ - 1)
  let C' : ℝ := max Csmall Cbig
  refine ⟨C', le_trans (by positivity) (le_max_right _ _), fun j hj ↦ ?_⟩
  by_cases hjN : j ≤ N
  · have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩
    have hle_M : θZ j ≤ max M₀ 0 := (Finset.le_sup' θZ hmem).trans (le_max_left _ _)
    have hlogj : Real.log 2 ≤ Real.log (j : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hj)
    have hratio : Real.log 2 / (N : ℝ) ≤ Real.log (j : ℝ) / (j : ℝ) :=
      div_le_div₀ (hlog2.le.trans hlogj) hlogj (by positivity) (by exact_mod_cast hjN)
    have hpow : c₀ ≤ (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) :=
      Real.rpow_le_rpow (div_nonneg hlog2.le (by positivity)) hratio (sub_pos.mpr hγ).le
    calc θZ j ≤ max M₀ 0 := hle_M
      _ = Csmall * c₀ := by dsimp [Csmall]; rw [div_mul_cancel₀ _ hc₀.ne']
      _ ≤ C' * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) :=
          mul_le_mul (le_max_left _ _) hpow hc₀.le
            (le_trans (by positivity) (le_max_right _ _))
  · have hjp2 : 2 ≤ j - p := by omega
    have hnot : ¬ j < p := by omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hjp_pos : (0 : ℝ) < ((j - p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - p)
    have hhalf : (j : ℝ) / 2 ≤ ((j - p : ℕ) : ℝ) := by
      have : j ≤ 2 * (j - p) := by omega
      have h' : (j : ℝ) ≤ 2 * ((j - p : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hlog_le : Real.log ((j - p : ℕ) : ℝ) ≤ Real.log (j : ℝ) :=
      Real.log_le_log hjp_pos (by exact_mod_cast Nat.sub_le j p)
    have hlog_nn : 0 ≤ Real.log ((j - p : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j - p))
    have hdiv : Real.log ((j - p : ℕ) : ℝ) / ((j - p : ℕ) : ℝ) ≤
        2 * (Real.log (j : ℝ) / (j : ℝ)) := by
      calc Real.log ((j - p : ℕ) : ℝ) / ((j - p : ℕ) : ℝ)
          ≤ Real.log (j : ℝ) / ((j : ℝ) / 2) :=
            div_le_div₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j)))
              hlog_le (by positivity) hhalf
        _ = 2 * (Real.log (j : ℝ) / (j : ℝ)) := by ring
    have hpow := Real.rpow_le_rpow (div_nonneg hlog_nn hjp_pos.le) hdiv (sub_pos.mpr hγ).le
    rw [Real.mul_rpow zero_le_two
      (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j))) hj_pos.le)] at hpow
    calc θZ j = ((p + 1 : ℕ) : ℝ) * θV (j - p) := by simp [θZ, hnot]
      _ ≤ ((p + 1 : ℕ) : ℝ) *
            (C * (Real.log ((j - p : ℕ) : ℝ) / ((j - p : ℕ) : ℝ)) ^ (γ - 1)) :=
          mul_le_mul_of_nonneg_left (hθV (j - p) hjp2) (by positivity)
      _ ≤ ((p + 1 : ℕ) : ℝ) * (C * ((2 : ℝ) ^ (γ - 1) *
            (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC) (by positivity)
      _ = Cbig * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) := by dsimp [Cbig]; ring
      _ ≤ C' * (Real.log (j : ℝ) / (j : ℝ)) ^ (γ - 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (div_nonneg (Real.log_nonneg
              (by exact_mod_cast (by omega : 1 ≤ j))) hj_pos.le) _)

/-- Refutation of the literal "same coefficients $\theta(j)$" claim in Section 4.2 item (iii)
(`L834`): for every lag `p ≥ 1` and covariate dimension `dx`, there is a bounded stationary
ergodic `AC-X(ℳ, f)` / `CovariateARProcess` / `ContractionACX` process `V_t = (Y_t, χ_t)` that is
$\theta$-weakly dependent with `θV r = if r = 0 then 2 else 0` (`0` for all `r ≥ 1`, matching
`\label{tau_coef_ACX}` since `α_k = 0`), yet the lag-$p$ process
`Z_t = ((V_{t-1}, ..., V_{t-p}), Y_t)` fails the $\theta$-weak dependence bound with `θV` at `r = 1`
(requiring the lag-shifted modulus proved in `theta_weak_dep_lag_window_process`). -/
theorem lag_window_same_theta_coeff_false {p : ℕ} (hp : 1 ≤ p) (dx : ℕ) :
    ∃ (P : Measure (ℤ → Bool))
      (ℳ f : (ℕ → ℝ) → (ℕ → EuclideanSpace ℝ (Fin dx)) → ℝ)
      (g : (ℕ → EuclideanSpace ℝ (Fin dx)) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin dx))
      (Y ξ : ℤ → (ℤ → Bool) → ℝ)
      (χ : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin dx))
      (η : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 1))
      (αYf αχf αYM αχM αYH αg θV : ℕ → ℝ),
      IsProbabilityMeasure P ∧
      IsAffineCausalExogModel P ℳ f Y χ ξ 2 ∧
      AssumptionAPsi f αYf αχf ∧
      AssumptionAPsi ℳ αYM αχM ∧
      CovariateARProcess P g χ ξ η αg 2 ∧
      ContractionACX P (ξ 0) 2 αg αYf αYM αYH ∧
      (∀ t ω, ‖WithLp.toLp 1 (Y t ω, χ t ω)‖ ≤ 1) ∧
      IsTwoSidedStationary (fun t ω ↦ (Y t ω, χ t ω)) P ∧
      IsTwoSidedErgodic (fun t ω ↦ (Y t ω, χ t ω)) P ∧
      Antitone θV ∧ (∀ r, 0 ≤ θV r) ∧ Tendsto θV atTop (𝓝 0) ∧
      (∀ (u v : ℕ)
          (g₁ : (Fin u → WithLp 1 (ℝ × EuclideanSpace ℝ (Fin dx))) → ℝ)
          (g₂ : (Fin v → WithLp 1 (ℝ × EuclideanSpace ℝ (Fin dx))) → ℝ),
          InLambdaOne _ g₁ → (∀ x, |g₁ x| ≤ 1) → InLambdaOne _ g₂ →
          ∀ (s : Fin u → ℤ) (t : Fin v → ℤ) (r : ℕ),
            Monotone s → Monotone t → (∀ i j, s i + (r : ℤ) ≤ t j) →
            |cov[fun ω ↦ g₁ (fun i ↦ WithLp.toLp 1 (Y (s i) ω, χ (s i) ω)),
                 fun ω ↦ g₂ (fun j ↦ WithLp.toLp 1 (Y (t j) ω, χ (t j) ω)); P]| ≤
              (v : ℝ) * l1TupleLip g₂ * θV r) ∧
      let Z : ℤ → (ℤ → Bool) → (Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) × ℝ :=
        fun t ω ↦
          (fun k : Fin p ↦ (Y (t - (k.val + 1 : ℤ)) ω, χ (t - (k.val + 1 : ℤ)) ω), Y t ω)
      ¬ (∀ (u v : ℕ)
          (g₁ : (Fin u → WithLp 1 ((Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) × ℝ)) → ℝ)
          (g₂ : (Fin v → WithLp 1 ((Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) × ℝ)) → ℝ),
          InLambdaOne _ g₁ → (∀ x, |g₁ x| ≤ 1) → InLambdaOne _ g₂ →
          ∀ (s : Fin u → ℤ) (t : Fin v → ℤ) (r : ℕ),
            Monotone s → Monotone t → (∀ i j, s i + (r : ℤ) ≤ t j) →
            |cov[fun ω ↦ g₁ (fun i ↦ WithLp.toLp 1 (Z (s i) ω)),
                 fun ω ↦ g₂ (fun j ↦ WithLp.toLp 1 (Z (t j) ω)); P]| ≤
              (v : ℝ) * l1TupleLip g₂ * θV r) := by
  let q : ℝ≥0 := 1 / 2
  have hq : q ≤ 1 := by norm_num [q]
  let P : Measure (ℤ → Bool) := twoSidedBernoulliMeasure q hq
  have hP_eq : P = Measure.infinitePi (fun _ : ℤ ↦ bernoulliBoolMeasure q hq) :=
    twoSidedBernoulliMeasure_def q hq
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ℳ : (ℕ → ℝ) → (ℕ → EuclideanSpace ℝ (Fin dx)) → ℝ := fun _ _ ↦ 1
  let f : (ℕ → ℝ) → (ℕ → EuclideanSpace ℝ (Fin dx)) → ℝ := fun _ _ ↦ 0
  let g : (ℕ → EuclideanSpace ℝ (Fin dx)) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin dx) := fun _ _ ↦ 0
  let ξ : ℤ → (ℤ → Bool) → ℝ := fun t ω ↦ φ (ω t)
  let Y : ℤ → (ℤ → Bool) → ℝ := ξ
  let χ : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin dx) := fun _ _ ↦ 0
  let η : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let θV : ℕ → ℝ := fun r ↦ if r = 0 then 2 else 0
  have hφ_meas : Measurable φ := measurable_of_countable φ
  have hξ_meas : ∀ t, Measurable (ξ t) := fun t ↦ hφ_meas.comp (measurable_pi_apply t)
  have hξ_indep : ProbabilityTheory.iIndepFun ξ P := by
    rw [hP_eq]
    exact (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℤ ↦ bernoulliBoolMeasure q hq)).comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have heval_id : ∀ t, ProbabilityTheory.IdentDistrib (fun ω : ℤ → Bool ↦ ω t)
      (fun ω : ℤ → Bool ↦ ω 0) P P := fun t ↦
    ⟨(measurable_pi_apply t).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [hP_eq, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hξ_id : ∀ t, ProbabilityTheory.IdentDistrib (ξ t) (ξ 0) P P := fun t ↦
    (heval_id t).comp hφ_meas
  have hξ0_bdd : ∀ ω, |ξ 0 ω| ≤ 1 := fun ω ↦ by cases h0 : ω 0 <;> norm_num [ξ, φ, h0]
  have hξ0_mem2 : MemLp (ξ 0) 2 P :=
    MemLp.of_bound (hξ_meas 0).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hξ0_bdd ω)
  have hξ0_mem : MemLp (ξ 0) (ENNReal.ofReal 2) P := by simpa using hξ0_mem2
  have hξ0_sq : ∀ ω, (ξ 0 ω) ^ 2 = 1 := fun ω ↦ by cases h0 : ω 0 <;> norm_num [ξ, φ, h0]
  have hξ0_int : ∫ ω, ξ 0 ω ∂P = 0 := by
    have htrue : MeasurableSet {ω : ℤ → Bool | ω 0 = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply 0)
    have hfalse : MeasurableSet {ω : ℤ → Bool | ω 0 = false} :=
      (measurableSet_singleton false).preimage (measurable_pi_apply 0)
    have hsplit : ∀ ω, ξ 0 ω =
        Set.indicator {ω : ℤ → Bool | ω 0 = true} (fun _ ↦ (1 : ℝ)) ω +
          Set.indicator {ω : ℤ → Bool | ω 0 = false} (fun _ ↦ (-1 : ℝ)) ω := fun ω ↦ by
      cases h0 : ω 0 <;> simp [ξ, φ, h0]
    simp_rw [hsplit]
    rw [integral_add ((integrable_const (1 : ℝ)).indicator htrue)
      ((integrable_const (-1 : ℝ)).indicator hfalse),
      integral_indicator_const _ htrue, integral_indicator_const _ hfalse,
      smul_eq_mul, smul_eq_mul]
    have ht : P.real {ω : ℤ → Bool | ω 0 = true} = (q : ℝ) := by
      simpa using twoSidedBernoulliMeasure_real_forall_true q hq {0}
    have hf : P.real {ω : ℤ → Bool | ω 0 = false} = 1 - (q : ℝ) := by
      simpa using twoSidedBernoulliMeasure_real_forall_false q hq {0}
    rw [ht, hf]
    norm_num [q]
  have hξ0_var : ∫ ω, (ξ 0 ω) ^ 2 ∂P = 1 := by simp [hξ0_sq]
  have hACX : IsAffineCausalExogModel P ℳ f Y χ ξ 2 := by
    rw [isAffineCausalExogModel_def]
    refine ⟨measurable_const, measurable_const, hξ_meas, fun _ ↦ measurable_const, hξ_meas,
      hξ_indep, hξ_id, hξ0_int, le_rfl, hξ0_mem, hξ0_var, fun t ω ↦ by simp [Y, ℳ, f]⟩
  have hAf : AssumptionAPsi f 0 0 := by
    rw [assumptionAPsi_def]
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, summable_zero, summable_zero, fun _ _ _ _ ↦ by simp [f]⟩
  have hAM : AssumptionAPsi ℳ 0 0 := by
    rw [assumptionAPsi_def]
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, summable_zero, summable_zero, fun _ _ _ _ ↦ by simp [ℳ]⟩
  have hCovAR : CovariateARProcess P g χ ξ η 0 2 := by
    rw [covariateARProcess_def]
    let φ₂ : Bool → EuclideanSpace ℝ (Fin 1) × ℝ := fun b ↦ (0, φ b)
    have hφ₂_meas : Measurable φ₂ := measurable_of_countable φ₂
    refine ⟨?_, ?_, by simp [η], by norm_num, MemLp.zero, fun _ ↦ le_rfl, summable_zero,
      by simp, fun _ _ ↦ rfl, fun _ _ ↦ by simp [g]⟩
    · have heq : (fun t ω ↦ (η t ω, ξ t ω)) = fun t ω ↦ φ₂ (ω t) := rfl
      rw [heq, hP_eq]
      exact (TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℤ ↦ bernoulliBoolMeasure q hq)).comp (fun _ ↦ φ₂) (fun _ ↦ hφ₂_meas)
    · exact fun t ↦ (heval_id t).comp hφ₂_meas
  have hCon : ContractionACX P (ξ 0) 2 0 0 0 0 := by
    rw [contractionACX_def]
    have hseq : contractionSeqACX P (ξ 0) 2 0 0 0 0 = 0 := by
      ext k; simp [contractionSeqACX_def]
    rw [hseq]
    exact ⟨by norm_num, summable_zero, by simp⟩
  have hV_bdd : ∀ t ω, ‖WithLp.toLp 1 (Y t ω, χ t ω)‖ ≤ 1 := fun t ω ↦ by
    rw [WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd]
    have h1 : ‖Y t ω‖ ≤ 1 := by rw [Real.norm_eq_abs]; cases h0 : ω t <;> norm_num [Y, ξ, φ, h0]
    simp only [χ, norm_zero, add_zero]
    exact h1
  have hV_erg : IsTwoSidedErgodic (fun t ω ↦ (Y t ω, χ t ω)) P := by
    rw [isTwoSidedErgodic_iff]
    refine ⟨fun t ↦ (hξ_meas t).prodMk measurable_const, ?_⟩
    let Φ : (ℤ → Bool) → (ℤ → ℝ × EuclideanSpace ℝ (Fin dx)) := fun ω t ↦ (Y t ω, χ t ω)
    have hΦ : Measurable Φ := Measurable.of_eval fun t ↦ (hξ_meas t).prodMk measurable_const
    have hmp : MeasurePreserving Φ P (P.map Φ) := ⟨hΦ, rfl⟩
    have herg := ProbabilityTheory.ergodic_intShift_infinitePi_const (bernoulliBoolMeasure q hq)
    rw [← hP_eq] at herg
    refine hmp.ergodic_of_ergodic_semiconj herg ProbabilityTheory.measurable_intShift fun ω ↦ ?_
    ext t <;> simp [Φ, ProbabilityTheory.intShift_apply, Y, ξ, χ]
  have hV_stat : IsTwoSidedStationary (fun t ω ↦ (Y t ω, χ t ω)) P :=
    hV_erg.isTwoSidedStationary
  have hθV_anti : Antitone θV := fun a b hab ↦ by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp only [θV, ha, hb, ↓reduceIte]
    · exact le_rfl
    · norm_num
    · omega
    · exact le_rfl
  have hθV_nn : ∀ r, 0 ≤ θV r := fun r ↦ by dsimp [θV]; split_ifs <;> norm_num
  have hθV_lim : Tendsto θV atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun r hr ↦ by
      have hr0 : r ≠ 0 := by omega
      simp [θV, hr0]⟩)
  have hθV : ∀ (u v : ℕ)
      (g₁ : (Fin u → WithLp 1 (ℝ × EuclideanSpace ℝ (Fin dx))) → ℝ)
      (g₂ : (Fin v → WithLp 1 (ℝ × EuclideanSpace ℝ (Fin dx))) → ℝ),
      InLambdaOne _ g₁ → (∀ x, |g₁ x| ≤ 1) → InLambdaOne _ g₂ →
      ∀ (s : Fin u → ℤ) (t : Fin v → ℤ) (r : ℕ),
        Monotone s → Monotone t → (∀ i j, s i + (r : ℤ) ≤ t j) →
        |cov[fun ω ↦ g₁ (fun i ↦ WithLp.toLp 1 (Y (s i) ω, χ (s i) ω)),
             fun ω ↦ g₂ (fun j ↦ WithLp.toLp 1 (Y (t j) ω, χ (t j) ω)); P]| ≤
          (v : ℝ) * l1TupleLip g₂ * θV r := by
    intro u v g₁ g₂ hg₁ hg₁_bdd hg₂ s t r _ _ hst
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · have hconst : (fun ω ↦ g₁ (fun i ↦ WithLp.toLp 1 (Y (s i) ω, χ (s i) ω))) =
          fun _ ↦ g₁ (fun i ↦ Fin.elim0 i) :=
        funext fun ω ↦ congrArg g₁ (funext fun i ↦ Fin.elim0 i)
      rw [hconst, ProbabilityTheory.covariance_const_left, abs_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (l1TupleLip_nonneg g₂)) (hθV_nn r)
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · have hconst : (fun ω ↦ g₂ (fun j ↦ WithLp.toLp 1 (Y (t j) ω, χ (t j) ω))) =
          fun _ ↦ g₂ (fun j ↦ Fin.elim0 j) :=
        funext fun ω ↦ congrArg g₂ (funext fun j ↦ Fin.elim0 j)
      rw [hconst, ProbabilityTheory.covariance_const_right, abs_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (l1TupleLip_nonneg g₂)) (hθV_nn r)
    by_cases hr0 : r = 0
    · subst hr0
      simp only [θV, ↓reduceIte]
      let X' : (ℤ → Bool) → ℝ := fun ω ↦ g₁ (fun i ↦ WithLp.toLp 1 (Y (s i) ω, χ (s i) ω))
      let Y₀ : (ℤ → Bool) → ℝ := fun ω ↦ g₂ (fun j ↦ WithLp.toLp 1 (Y (t j) ω, χ (t j) ω))
      let Y' : (ℤ → Bool) → ℝ := fun ω ↦ Y₀ ω - g₂ 0
      have hmeas1 : Measurable X' := (cont_of_inLambdaOne hg₁).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ (WithLp.prod_continuous_toLp 1 _ _).measurable.comp
          ((hξ_meas (s i)).prodMk measurable_const))
      have hmeas2 : Measurable Y₀ := (cont_of_inLambdaOne hg₂).measurable.comp
        (measurable_pi_iff.mpr fun j ↦ (WithLp.prod_continuous_toLp 1 _ _).measurable.comp
          ((hξ_meas (t j)).prodMk measurable_const))
      have hX'_mem : MemLp X' 2 P := MemLp.of_bound hmeas1.aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg₁_bdd _)
      obtain ⟨B₂, hB₂⟩ := (inLambdaOne_iff.mp hg₂).1
      have hY₀_mem : MemLp Y₀ 2 P := MemLp.of_bound hmeas2.aestronglyMeasurable B₂
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hB₂ _)
      have hY'_bd : ∀ ω, |Y' ω| ≤ (v : ℝ) * l1TupleLip g₂ := fun ω ↦ by
        refine (abs_sub_le_l1TupleLip_mul_l1TupleDist hg₂ _ 0).trans ?_
        have hl1 : l1TupleDist (fun j ↦ WithLp.toLp 1 (Y (t j) ω, χ (t j) ω)) 0 ≤ v := by
          rw [l1TupleDist_def]
          calc ∑ j : Fin v, ‖WithLp.toLp 1 (Y (t j) ω, χ (t j) ω) - 0‖
              ≤ ∑ _j : Fin v, (1 : ℝ) :=
                Finset.sum_le_sum fun j _ ↦ by simpa using hV_bdd (t j) ω
            _ = v := by simp
        calc l1TupleLip g₂ * l1TupleDist (fun j ↦ WithLp.toLp 1 (Y (t j) ω, χ (t j) ω)) 0
            ≤ l1TupleLip g₂ * v := mul_le_mul_of_nonneg_left hl1 (l1TupleLip_nonneg g₂)
          _ = (v : ℝ) * l1TupleLip g₂ := by ring
      have hY'_mem : MemLp Y' 2 P := MemLp.of_bound
        (hmeas2.sub measurable_const).aestronglyMeasurable ((v : ℝ) * l1TupleLip g₂)
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hY'_bd ω)
      have hcov_shift : cov[X', Y₀; P] = cov[X', Y'; P] := by
        rw [show Y' = Y₀ - fun _ ↦ g₂ 0 from rfl,
          ProbabilityTheory.covariance_sub_right hX'_mem hY₀_mem (memLp_const _),
          ProbabilityTheory.covariance_const_right, sub_zero]
      have h1 : |∫ ω, (X' * Y') ω ∂P| ≤ (v : ℝ) * l1TupleLip g₂ := by
        refine abs_integral_le_integral_abs.trans ?_
        calc ∫ ω, |(X' * Y') ω| ∂P ≤ ∫ _ω, (v : ℝ) * l1TupleLip g₂ ∂P :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (integrable_const _) (Eventually.of_forall fun ω ↦ by
                  dsimp only; rw [Pi.mul_apply, abs_mul]
                  exact (mul_le_mul (hg₁_bdd _) (hY'_bd ω) (abs_nonneg _) zero_le_one).trans_eq
                    (one_mul _))
          _ = (v : ℝ) * l1TupleLip g₂ := by simp
      have h2 : |∫ ω, X' ω ∂P| ≤ 1 := by
        refine abs_integral_le_integral_abs.trans ?_
        calc ∫ ω, |X' ω| ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (integrable_const _) (Eventually.of_forall fun ω ↦ hg₁_bdd _)
          _ = 1 := by simp
      have h3 : |∫ ω, Y' ω ∂P| ≤ (v : ℝ) * l1TupleLip g₂ := by
        refine abs_integral_le_integral_abs.trans ?_
        calc ∫ ω, |Y' ω| ∂P ≤ ∫ _ω, (v : ℝ) * l1TupleLip g₂ ∂P :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (integrable_const _) (Eventually.of_forall fun ω ↦ hY'_bd ω)
          _ = (v : ℝ) * l1TupleLip g₂ := by simp
      rw [hcov_shift, ProbabilityTheory.covariance_eq_sub hX'_mem hY'_mem]
      calc |P[X' * Y'] - P[X'] * P[Y']|
          ≤ |P[X' * Y']| + |P[X'] * P[Y']| := abs_sub _ _
        _ = |P[X' * Y']| + |P[X']| * |P[Y']| := by rw [abs_mul]
        _ ≤ (v : ℝ) * l1TupleLip g₂ + 1 * ((v : ℝ) * l1TupleLip g₂) :=
            add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) zero_le_one)
        _ = (v : ℝ) * l1TupleLip g₂ * 2 := by ring
    · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      let S : Set ℤ := {k : ℤ | ∃ i : Fin u, k = s i}
      let W₁ : (S → Bool) → ℝ := fun f ↦
        g₁ (fun i ↦ WithLp.toLp 1 (φ (f ⟨s i, i, rfl⟩), 0))
      let W₂ : (↥(Sᶜ) → Bool) → ℝ := fun f ↦
        g₂ (fun j ↦ WithLp.toLp 1 (φ (f ⟨t j, by
          rintro ⟨i, hi⟩
          have := hst i j
          omega⟩), 0))
      have hW₁_meas : Measurable W₁ := (cont_of_inLambdaOne hg₁).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ (WithLp.prod_continuous_toLp 1 _ _).measurable.comp
          ((hφ_meas.comp (measurable_pi_apply _)).prodMk measurable_const))
      have hW₂_meas : Measurable W₂ := (cont_of_inLambdaOne hg₂).measurable.comp
        (measurable_pi_iff.mpr fun j ↦ (WithLp.prod_continuous_toLp 1 _ _).measurable.comp
          ((hφ_meas.comp (measurable_pi_apply _)).prodMk measurable_const))
      have hind : ProbabilityTheory.IndepFun (W₁ ∘ S.domRestrict) (W₂ ∘ Sᶜ.domRestrict) P := by
        rw [hP_eq]
        exact (TauCeti.Probability.indepFun_domRestrict_infinitePi
          (fun _ : ℤ ↦ bernoulliBoolMeasure q hq) disjoint_compl_right).comp hW₁_meas hW₂_meas
      have hX'_eq : (fun ω ↦ g₁ (fun i ↦ WithLp.toLp 1 (Y (s i) ω, χ (s i) ω))) =
          W₁ ∘ S.domRestrict := rfl
      have hY'_eq : (fun ω ↦ g₂ (fun j ↦ WithLp.toLp 1 (Y (t j) ω, χ (t j) ω))) =
          W₂ ∘ Sᶜ.domRestrict := rfl
      have hX'_mem : MemLp (W₁ ∘ S.domRestrict) 2 P := by
        refine MemLp.of_bound (hW₁_meas.comp (Set.measurable_restrict S)).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hg₁_bdd _)
      have hY'_mem : MemLp (W₂ ∘ Sᶜ.domRestrict) 2 P := by
        obtain ⟨B₂, hB₂⟩ := (inLambdaOne_iff.mp hg₂).1
        refine MemLp.of_bound (hW₂_meas.comp (Set.measurable_restrict Sᶜ)).aestronglyMeasurable B₂
          (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hB₂ _)
      rw [hX'_eq, hY'_eq, hind.covariance_eq_zero hX'_mem hY'_mem, abs_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (l1TupleLip_nonneg g₂)) (hθV_nn r)
  refine ⟨P, ℳ, f, g, Y, ξ, χ, η, 0, 0, 0, 0, 0, 0, θV, inferInstance, hACX, hAf, hAM,
    hCovAR, hCon, hV_bdd, hV_stat, hV_erg, hθV_anti, hθV_nn, hθV_lim, hθV, fun hFalse ↦ ?_⟩
  let EV := WithLp 1 ((Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) × ℝ)
  let Z : ℤ → (ℤ → Bool) → (Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) × ℝ :=
    fun t ω ↦ (fun k : Fin p ↦ (Y (t - (k.val + 1 : ℤ)) ω, χ (t - (k.val + 1 : ℤ)) ω), Y t ω)
  let g₁ : (Fin 1 → EV) → ℝ := fun w ↦ max (-1 : ℝ) (min 1 (WithLp.ofLp (w 0)).2)
  let g₂ : (Fin 1 → EV) → ℝ := fun w ↦
    max (-1 : ℝ) (min 1 (((WithLp.ofLp (w 0)).1 ⟨0, hp⟩).1))
  have hg₁_lam : InLambdaOne EV g₁ := by
    rw [inLambdaOne_iff]
    refine ⟨⟨1, fun w ↦ clamp_one_abs_le _⟩, fun w₁ w₂ ↦ ?_⟩
    refine (clamp_one_lip _ _).trans ?_
    rw [l1TupleDist_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hprod : ‖w₁ 0 - w₂ 0‖ =
        ‖(WithLp.ofLp (w₁ 0)).1 - (WithLp.ofLp (w₂ 0)).1‖ +
          ‖(WithLp.ofLp (w₁ 0)).2 - (WithLp.ofLp (w₂ 0)).2‖ := by
      rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]; rfl
    rw [hprod, Real.norm_eq_abs]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hg₁_bdd : ∀ w, |g₁ w| ≤ 1 := fun w ↦ clamp_one_abs_le _
  have hg₂_lam : InLambdaOne EV g₂ := by
    rw [inLambdaOne_iff]
    refine ⟨⟨1, fun w ↦ clamp_one_abs_le _⟩, fun w₁ w₂ ↦ ?_⟩
    refine (clamp_one_lip _ _).trans ?_
    rw [l1TupleDist_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have h1 : |((WithLp.ofLp (w₁ 0)).1 ⟨0, hp⟩).1 - ((WithLp.ofLp (w₂ 0)).1 ⟨0, hp⟩).1| ≤
        ‖(WithLp.ofLp (w₁ 0)).1 ⟨0, hp⟩ - (WithLp.ofLp (w₂ 0)).1 ⟨0, hp⟩‖ :=
      le_max_left _ _
    have h2 : ‖(WithLp.ofLp (w₁ 0)).1 ⟨0, hp⟩ - (WithLp.ofLp (w₂ 0)).1 ⟨0, hp⟩‖ ≤
        ‖(WithLp.ofLp (w₁ 0)).1 - (WithLp.ofLp (w₂ 0)).1‖ :=
      norm_le_pi_norm ((WithLp.ofLp (w₁ 0)).1 - (WithLp.ofLp (w₂ 0)).1) ⟨0, hp⟩
    have hprod : ‖w₁ 0 - w₂ 0‖ =
        ‖(WithLp.ofLp (w₁ 0)).1 - (WithLp.ofLp (w₂ 0)).1‖ +
          ‖(WithLp.ofLp (w₁ 0)).2 - (WithLp.ofLp (w₂ 0)).2‖ := by
      rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]; rfl
    exact h1.trans (h2.trans (hprod ▸ le_add_of_nonneg_right (norm_nonneg _)))
  have hbound := hFalse 1 1 g₁ g₂ hg₁_lam hg₁_bdd hg₂_lam (fun _ ↦ 0) (fun _ ↦ 1) 1
    monotone_const monotone_const (fun _ _ ↦ by norm_num)
  have h1_eq : (fun ω ↦ g₁ (fun _ ↦ WithLp.toLp 1 (Z 0 ω))) = ξ 0 := by
    ext ω
    change max (-1 : ℝ) (min 1 (Y 0 ω)) = ξ 0 ω
    cases h0 : ω 0 <;> norm_num [Y, ξ, φ, h0]
  have h2_eq : (fun ω ↦ g₂ (fun _ ↦ WithLp.toLp 1 (Z 1 ω))) = ξ 0 := by
    ext ω
    change max (-1 : ℝ) (min 1 (Y (1 - (0 + 1 : ℤ)) ω)) = ξ 0 ω
    rw [show (1 - (0 + 1 : ℤ) : ℤ) = 0 by ring]
    cases h0 : ω 0 <;> norm_num [Y, ξ, φ, h0]
  have hcov_one : cov[ξ 0, ξ 0; P] = 1 := by
    rw [ProbabilityTheory.covariance_eq_sub hξ0_mem2 hξ0_mem2, hξ0_int]
    simp [← sq, hξ0_var]
  rw [h1_eq, h2_eq, hcov_one] at hbound
  simp [θV] at hbound
  norm_num at hbound

end LagThetaInheritance

end Papers.arxiv_2210_00088
