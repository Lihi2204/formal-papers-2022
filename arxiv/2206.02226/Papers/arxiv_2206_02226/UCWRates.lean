module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurentiu Leustean, Pedro Pinto, "Rates of
   asymptotic regularity for the alternating Halpern-Mann iteration", arXiv:2206.02226,
   https://arxiv.org/abs/2206.02226. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02226.WHyperbolicRates

/-!
# $T$- and $U$-Asymptotic Regularity Rates in $UCW$-Hyperbolic Spaces

This module formalizes the $UCW$-hyperbolic results in Section 3.2 of Leuștean--Pinto
(`arXiv:2206.02226`):

- **Proposition 3.5** (`rate_U_asymptotic_regularity_y`, `rate_dist_x_y_of_rate_U_y`,
  `rate_T_asymptotic_regularity_y_of_rate_dist_x_y`, `rate_U_asymptotic_regularity_x_of_rates`,
  `rate_T_asymptotic_regularity_x_of_rates`, `prop_ucw_rates_of_delta`): $U$- and
  $T$-asymptotic regularity rates $\Gamma_3, \Omega, \Gamma_4, \Gamma_5, \Gamma_6$ in
  $UCW$-hyperbolic spaces given a rate $\Delta$ of asymptotic regularity of $(x_n)$.
- **Corollary 3.6** (`cor_ucw_rates`): full quantitative $T$- and $U$-asymptotic regularity rates
  in $UCW$-hyperbolic spaces under `(Q1)`--`(Q5)` (note that the source text writes `(Q1)-(Q6)`
  in Corollary 3.6 as a harmless typo for `(Q1)-(Q5)`).
- **Remark 3.7** (`rate_U_asymptotic_regularity_y_tilde`): sharpened rate $\widetilde{\Gamma}_3$
  when $\eta(r, \varepsilon) = \varepsilon \cdot \tilde{\eta}(r, \varepsilon)$ with $\tilde{\eta}$
  increasing in $\varepsilon$.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_02226

open Set

section UCWRates

variable {X : Type*} [PseudoMetricSpace X]

private lemma isUCWModulus_subtype {W : Metric.WHyperbolicSpace X} {η : ℝ → ℝ → ℝ}
    (hη : IsUCWModulus W η) {C : Set X} (hC : W.toConicalBicombing.IsConvex C) :
    IsUCWModulus (W.subtype hC) η := by
  obtain ⟨hmod, hmono⟩ := isUCWModulus_iff.mp hη
  rw [isUCWModulus_iff]
  refine ⟨?_, hmono⟩
  rw [Metric.ConicalBicombing.isModulusOfUniformConvexity_iff] at hmod ⊢
  intro r ε hr hε
  obtain ⟨hpos, hle1, hmid⟩ := hmod hr hε
  refine ⟨hpos, hle1, fun a x y hx hy hxy ↦ ?_⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  change dist ((W.subtype hC) x y (1 / 2)) a ≤ (1 - η r ε) * r
  rw [Subtype.dist_eq, W.subtype_coe_apply_mem hC x y hhalf]
  exact hmid hx hy hxy

private lemma rate_U_y_of_step_drop (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) {T : C → C} (U : C → C)
    (hT : LipschitzWith 1 T)
    {α : ℕ → ℝ} (β : ℕ → ℝ) (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    (x₀ u : C) {p : C} (hpT : T p = p)
    {K : ℕ} (hK : 1 ≤ K) (hKM : boundMp x₀ u p ≤ K)
    {Δ σ₁ : ℕ → ℕ}
    (hQ1 : IsRateOfConvergence α 0 σ₁)
    (hΔ : IsRateOfAsymptoticRegularity (altHM_x W hC T U α β x₀ u) Δ)
    (P : ℕ → ℕ) (hP : ∀ k, 1 ≤ P k)
    (hdrop : ∀ k n,
      max (Δ (2 * P k * (k + 1) - 1)) (σ₁ (2 * P k * K * (k + 1) - 1)) ≤ n →
      1 / ((k : ℝ) + 1) < dist (altHM_y W hC T U α β x₀ u n) (U (altHM_y W hC T U α β x₀ u n)) →
      dist (altHM_x W hC T U α β x₀ u (n + 1)) p <
        dist (altHM_y W hC T U α β x₀ u n) p - 1 / ((P k : ℝ) * ((k : ℝ) + 1))) :
    IsRateOfMapAsymptoticRegularity U (altHM_y W hC T U α β x₀ u)
      (fun k ↦ max (Δ (2 * P k * (k + 1) - 1)) (σ₁ (2 * P k * K * (k + 1) - 1))) := by
  rw [isRateOfMapAsymptoticRegularity_iff]
  rw [isRateOfAsymptoticRegularity_iff] at hΔ
  rw [isRateOfConvergence_iff] at hQ1
  intro k n hn
  by_contra hlt
  push Not at hlt
  set x := altHM_x W hC T U α β x₀ u
  set y := altHM_y W hC T U α β x₀ u
  have h1 := hdrop k n hn hlt
  have hTx : dist (T (x n)) p ≤ dist (x n) p := by
    simpa [hpT] using hT.dist_le_mul (x n) p
  have hy_le : dist (y n) p ≤ dist (x n) p + α n * (K : ℝ) := by
    rw [dist_comm]
    dsimp only [y]
    rw [altHM_y_apply]
    have hconv := (W.subtype hC).dist_le_convex_comb (z := p) (x := T (x n)) (y := u) (hα n)
    rw [dist_comm p (T (x n)), dist_comm p u] at hconv
    have hu_le : dist u p ≤ (K : ℝ) := by
      have : dist u p ≤ boundMp x₀ u p := by rw [boundMp_def]; exact le_max_right _ _
      linarith
    have hα0 : 0 ≤ α n := (hα n).1
    have hα1 : 0 ≤ 1 - α n := sub_nonneg.mpr (hα n).2
    have hx_nn : 0 ≤ dist (x n) p := dist_nonneg
    nlinarith
  have htri : dist (x n) p - dist (x (n + 1)) p ≤ dist (x n) (x (n + 1)) := by
    have := dist_triangle (x n) (x (n + 1)) p
    linarith
  have hPpos : (0 : ℝ) < (P k : ℝ) := by exact_mod_cast hP k
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsub1 : 2 * P k * (k + 1) - 1 + 1 = 2 * P k * (k + 1) := by
    have : 1 ≤ 2 * P k * (k + 1) := by nlinarith [hP k]
    omega
  have hsub2 : 2 * P k * K * (k + 1) - 1 + 1 = 2 * P k * K * (k + 1) := by
    have : 1 ≤ 2 * P k * K * (k + 1) := by nlinarith [hP k]
    omega
  have hdx : dist (x n) (x (n + 1)) ≤ 1 / (2 * (P k : ℝ) * ((k : ℝ) + 1)) := by
    have h := hΔ (2 * P k * (k + 1) - 1) n (le_trans (le_max_left _ _) hn)
    have hcast : (((2 * P k * (k + 1) - 1 : ℕ) : ℝ) + 1) =
        2 * (P k : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hsub1
    rwa [hcast] at h
  have hαn : α n * (K : ℝ) ≤ 1 / (2 * (P k : ℝ) * ((k : ℝ) + 1)) := by
    have h := hQ1 (2 * P k * K * (k + 1) - 1) n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hα n).1] at h
    have hcast : (((2 * P k * K * (k + 1) - 1 : ℕ) : ℝ) + 1) =
        2 * (P k : ℝ) * (K : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hsub2
    rw [hcast] at h
    calc α n * (K : ℝ)
        ≤ (1 / (2 * (P k : ℝ) * (K : ℝ) * ((k : ℝ) + 1))) * (K : ℝ) :=
          mul_le_mul_of_nonneg_right h hKpos.le
      _ = 1 / (2 * (P k : ℝ) * ((k : ℝ) + 1)) := by field_simp
  have hsum : 1 / (2 * (P k : ℝ) * ((k : ℝ) + 1)) +
      1 / (2 * (P k : ℝ) * ((k : ℝ) + 1)) = 1 / ((P k : ℝ) * ((k : ℝ) + 1)) := by
    field_simp; ring
  linarith

/-- **Proposition 3.5(i)** (`Delta-As-reg-UCW`, `U-As-reg-yn-UCW`): in a $UCW$-hyperbolic space
$(X, W, \eta)$, under `(Q1)`, `(Q5)`, and a rate $\Delta$ of asymptotic regularity of $(x_n)$,
$(y_n)$ is $U$-asymptotically regular with rate $\Gamma_3$. -/
theorem rate_U_asymptotic_regularity_y (W : Metric.WHyperbolicSpace X) {η : ℝ → ℝ → ℝ}
    (hη : IsUCWModulus W η) {C : Set X} (hC : W.toConicalBicombing.IsConvex C)
    {T U : C → C} (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    {Λ : ℕ} (hΛ : 2 ≤ Λ) (hQ5 : ∀ n, 1 / (Λ : ℝ) ≤ β n ∧ β n ≤ 1 - 1 / (Λ : ℝ))
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p)
    {K : ℕ} (hK : 1 ≤ K) (hKM : boundMp x₀ u p ≤ K)
    {Δ σ₁ : ℕ → ℕ}
    (hQ1 : IsRateOfConvergence α 0 σ₁)
    (hΔ : IsRateOfAsymptoticRegularity (altHM_x W hC T U α β x₀ u) Δ) :
    IsRateOfMapAsymptoticRegularity U (altHM_y W hC T U α β x₀ u)
      (rateGamma3 η K Λ Δ σ₁) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hΛpos : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast (by omega : 0 < Λ)
  have hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1 := fun n ↦ by
    have ⟨h1, h2⟩ := hQ5 n
    have hinv : (0 : ℝ) < 1 / (Λ : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hε_mem : ∀ k : ℕ, 1 / ((K : ℝ) * ((k : ℝ) + 1)) ∈ Ioc (0 : ℝ) 2 := fun k ↦ by
    refine ⟨by positivity, ?_⟩
    have hge1 : (1 : ℝ) ≤ (K : ℝ) * ((k : ℝ) + 1) := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have : 1 / ((K : ℝ) * ((k : ℝ) + 1)) ≤ 1 := (div_le_one (by positivity)).mpr hge1
    linarith
  have hη_pos : ∀ k : ℕ, 0 < η (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))) := fun k ↦
    (Metric.ConicalBicombing.isModulusOfUniformConvexity_iff.mp
      (isUCWModulus_iff.mp hη).1 hKpos (hε_mem k)).1
  have hP_pos : ∀ k : ℕ, 1 ≤ ucwFactor η K Λ k := fun k ↦ by
    rw [ucwFactor_apply]
    have hq : 0 < ((Λ : ℝ) ^ 2) / η (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))) :=
      div_pos (by positivity) (hη_pos k)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq).ne'
  have hmain := rate_U_y_of_step_drop W hC U hT β hα x₀ u hpT hK hKM hQ1 hΔ
    (ucwFactor η K Λ) hP_pos fun k n _ hlt ↦ by
      set y := altHM_y W hC T U α β x₀ u
      have hyK : dist (y n) p ≤ (K : ℝ) :=
        le_trans (dist_y_fixed_le W hC hT hU hα hβ x₀ u hpT hpU n) hKM
      have hUy_p : dist (U (y n)) p ≤ dist (y n) p := by
        simpa [hpU] using hU.dist_le_mul (y n) p
      have h2y : dist (U (y n)) (y n) ≤ 2 * dist (y n) p := by
        have htri := dist_triangle (U (y n)) p (y n)
        rw [dist_comm p (y n)] at htri
        linarith
      have hdyn_gt : 1 / (2 * ((k : ℝ) + 1)) < dist (y n) p := by
        rw [dist_comm] at hlt
        have : 1 / ((k : ℝ) + 1) < 2 * dist (y n) p := lt_of_lt_of_le hlt h2y
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hkpos).mp this
        linarith
      have hrpos : 0 < dist (y n) p := lt_trans (by positivity) hdyn_gt
      have hε_r : (1 / ((K : ℝ) * ((k : ℝ) + 1))) * dist (y n) p ≤ dist (U (y n)) (y n) := by
        rw [dist_comm] at hlt
        calc (1 / ((K : ℝ) * ((k : ℝ) + 1))) * dist (y n) p
            ≤ (1 / ((K : ℝ) * ((k : ℝ) + 1))) * (K : ℝ) :=
              mul_le_mul_of_nonneg_left hyK (by positivity)
          _ = 1 / ((k : ℝ) + 1) := by field_simp
          _ ≤ dist (U (y n)) (y n) := hlt.le
      have hucw := ucw_dist_combo_le (isUCWModulus_subtype hη hC) hrpos hyK (hε_mem k) (hβ n)
        hUy_p le_rfl hε_r
      rw [← altHM_x_succ] at hucw
      have hβ_prod : 1 / ((Λ : ℝ) ^ 2) ≤ β n * (1 - β n) := by
        have ⟨h1, h2⟩ := hQ5 n
        have h3 : 1 / (Λ : ℝ) ≤ 1 - β n := by linarith
        calc 1 / ((Λ : ℝ) ^ 2) = (1 / (Λ : ℝ)) * (1 / (Λ : ℝ)) := by ring
          _ ≤ β n * (1 - β n) := mul_le_mul h1 h3 (by positivity) (hβ n).1
      have hηk := hη_pos k
      have hstep1 : (1 - 2 * β n * (1 - β n) * η (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1)))) *
          dist (y n) p ≤
          dist (y n) p - 2 * dist (y n) p * (1 / ((Λ : ℝ) ^ 2)) *
            η (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))) := by
        have hmul : 2 * dist (y n) p * (1 / ((Λ : ℝ) ^ 2)) *
            η (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))) ≤
            2 * dist (y n) p * (β n * (1 - β n)) *
            η (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))) := by
          gcongr
        linarith
      have hstep2 : 1 / (((k : ℝ) + 1) * (Λ : ℝ) ^ 2) *
          η (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))) <
          2 * dist (y n) p * (1 / ((Λ : ℝ) ^ 2)) *
            η (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))) := by
        have h2y_gt : 1 / ((k : ℝ) + 1) < 2 * dist (y n) p := by
          have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1))).mp hdyn_gt
          rw [div_lt_iff₀ hkpos]
          linarith
        have hscale : 1 / (((k : ℝ) + 1) * (Λ : ℝ) ^ 2) <
            2 * dist (y n) p * (1 / ((Λ : ℝ) ^ 2)) := by
          calc 1 / (((k : ℝ) + 1) * (Λ : ℝ) ^ 2)
              = (1 / ((k : ℝ) + 1)) * (1 / ((Λ : ℝ) ^ 2)) := by field_simp
            _ < (2 * dist (y n) p) * (1 / ((Λ : ℝ) ^ 2)) :=
                mul_lt_mul_of_pos_right h2y_gt (by positivity)
        exact mul_lt_mul_of_pos_right hscale hηk
      have hP_le : 1 / ((ucwFactor η K Λ k : ℝ) * ((k : ℝ) + 1)) ≤
          1 / (((k : ℝ) + 1) * (Λ : ℝ) ^ 2) * η (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))) := by
        have hceil : ((Λ : ℝ) ^ 2) / η (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))) ≤
            (ucwFactor η K Λ k : ℝ) := by
          rw [ucwFactor_apply]; exact Nat.le_ceil _
        have hPpos' : (0 : ℝ) < (ucwFactor η K Λ k : ℝ) := by exact_mod_cast hP_pos k
        have hmul_le : (Λ : ℝ) ^ 2 ≤
            (ucwFactor η K Λ k : ℝ) * η (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))) :=
          (div_le_iff₀ hηk).mp hceil
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have hfun : (fun k ↦ max (Δ (2 * ucwFactor η K Λ k * (k + 1) - 1))
      (σ₁ (2 * ucwFactor η K Λ k * K * (k + 1) - 1))) = rateGamma3 η K Λ Δ σ₁ :=
    funext fun k ↦ (rateGamma3_apply η K Λ Δ σ₁ k).symm
  rwa [hfun] at hmain

/-- **Proposition 3.5(ii)** (parametric in the $U$-asymptotic regularity rate $\Gamma_3$ of
$(y_n)$): $\lim_{n \to \infty} d(x_n, y_n) = 0$ with rate
$\Omega(k) = \max\{\Delta(2k + 1), \Gamma_3(2k + 1)\}$. -/
theorem rate_dist_x_y_of_rate_U_y (W : Metric.WHyperbolicSpace X) {C : Set X}
    (hC : W.toConicalBicombing.IsConvex C) (T U : C → C)
    {α β : ℕ → ℝ} (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1) (x₀ u : C) {Δ Γ₃ : ℕ → ℕ}
    (hΔ : IsRateOfAsymptoticRegularity (altHM_x W hC T U α β x₀ u) Δ)
    (hΓ₃ : IsRateOfMapAsymptoticRegularity U (altHM_y W hC T U α β x₀ u) Γ₃) :
    IsRateOfConvergence
      (fun n ↦ dist (altHM_x W hC T U α β x₀ u n) (altHM_y W hC T U α β x₀ u n))
      0 (rateOmega Δ Γ₃) := by
  rw [isRateOfConvergence_iff]
  rw [isRateOfAsymptoticRegularity_iff] at hΔ
  rw [isRateOfMapAsymptoticRegularity_iff] at hΓ₃
  intro k n hn
  rw [rateOmega_apply] at hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  set x := altHM_x W hC T U α β x₀ u
  set y := altHM_y W hC T U α β x₀ u
  have hxy : dist (x (n + 1)) (y n) = (1 - β n) * dist (U (y n)) (y n) := by
    dsimp only [x]
    rw [altHM_x_succ]
    exact (W.subtype hC).dist_apply_target (U (y n)) (y n) (hβ n)
  have h1_le : (1 - β n) * dist (U (y n)) (y n) ≤ dist (y n) (U (y n)) := by
    rw [dist_comm (U (y n)) (y n)]
    have hβ0 : 0 ≤ β n := (hβ n).1
    nlinarith [dist_nonneg (x := y n) (y := U (y n))]
  have htri : dist (x n) (y n) ≤ dist (x n) (x (n + 1)) + dist (x (n + 1)) (y n) :=
    dist_triangle _ _ _
  have h1 : dist (x n) (x (n + 1)) ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    have h := hΔ (2 * k + 1) n (le_trans (le_max_left _ _) hn)
    have hcast : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
    rwa [hcast] at h
  have h2 : dist (y n) (U (y n)) ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    have h := hΓ₃ (2 * k + 1) n (le_trans (le_max_right _ _) hn)
    have hcast : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
    rwa [hcast] at h
  have hsum : 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
    field_simp; ring
  linarith

/-- **Proposition 3.5(iii)** (parametric in the rate $\Omega$ of $d(x_n, y_n) \to 0$):
$(y_n)$ is $T$-asymptotically regular with rate
$\Gamma_4(k) = \max\{\Omega(2k + 1), \sigma_1(4 K (k + 1) - 1)\}$. -/
theorem rate_T_asymptotic_regularity_y_of_rate_dist_x_y (W : Metric.WHyperbolicSpace X)
    {C : Set X} (hC : W.toConicalBicombing.IsConvex C) {T U : C → C}
    (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1) (hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1)
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p)
    {K : ℕ} (hK : 1 ≤ K) (hKM : boundMp x₀ u p ≤ K)
    {Ω σ₁ : ℕ → ℕ}
    (hQ1 : IsRateOfConvergence α 0 σ₁)
    (hΩ : IsRateOfConvergence
      (fun n ↦ dist (altHM_x W hC T U α β x₀ u n) (altHM_y W hC T U α β x₀ u n)) 0 Ω) :
    IsRateOfMapAsymptoticRegularity T (altHM_y W hC T U α β x₀ u) (rateGamma4 K Ω σ₁) := by
  rw [isRateOfMapAsymptoticRegularity_iff]
  rw [isRateOfConvergence_iff] at hQ1 hΩ
  intro k n hn
  rw [rateGamma4_apply] at hn
  set x := altHM_x W hC T U α β x₀ u
  set y := altHM_y W hC T U α β x₀ u
  have hTy_Tx : dist (T (y n)) (T (x n)) ≤ dist (x n) (y n) := by
    rw [dist_comm (x n) (y n)]
    simpa using hT.dist_le_mul (y n) (x n)
  have hTx_y : dist (T (x n)) (y n) = α n * dist (T (x n)) u := by
    dsimp only [y]
    rw [altHM_y_apply]
    exact (W.subtype hC).dist_source_apply (T (x n)) u (hα n)
  have hTx_u : dist (T (x n)) u ≤ 2 * (K : ℝ) := by
    have h := dist_T_x_u_le_two_mul_boundMp W hC hT hU hα hβ x₀ u hpT hpU n
    linarith
  have htri : dist (y n) (T (y n)) ≤ dist (T (y n)) (T (x n)) + dist (T (x n)) (y n) := by
    rw [dist_comm (y n) (T (y n))]
    exact dist_triangle _ _ _
  have h1 : dist (x n) (y n) ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    have h := hΩ (2 * k + 1) n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h
    have hcast : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
    rwa [hcast] at h
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsub : 4 * K * (k + 1) - 1 + 1 = 4 * K * (k + 1) := by
    have : 1 ≤ 4 * K * (k + 1) := by nlinarith
    omega
  have h2 : α n * (2 * (K : ℝ)) ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    have h := hQ1 (4 * K * (k + 1) - 1) n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hα n).1] at h
    have hcast : (((4 * K * (k + 1) - 1 : ℕ) : ℝ) + 1) =
        4 * (K : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hsub
    rw [hcast] at h
    calc α n * (2 * (K : ℝ))
        ≤ (1 / (4 * (K : ℝ) * ((k : ℝ) + 1))) * (2 * (K : ℝ)) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = 1 / (2 * ((k : ℝ) + 1)) := by field_simp; ring
  have hmul : α n * dist (T (x n)) u ≤ α n * (2 * (K : ℝ)) :=
    mul_le_mul_of_nonneg_left hTx_u (hα n).1
  have hsum : 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
    field_simp; ring
  linarith

/-- **Proposition 3.5(iv)** (parametric in $\Omega$ and $\Gamma_3$): $(x_n)$ is $U$-asymptotically
regular with rate $\Gamma_5(k) = \max\{\Omega(4k + 3), \Gamma_3(2k + 1)\}$. -/
theorem rate_U_asymptotic_regularity_x_of_rates (W : Metric.WHyperbolicSpace X)
    {C : Set X} (hC : W.toConicalBicombing.IsConvex C) (T : C → C) {U : C → C}
    (hU : LipschitzWith 1 U) (α β : ℕ → ℝ) (x₀ u : C) {Ω Γ₃ : ℕ → ℕ}
    (hΩ : IsRateOfConvergence
      (fun n ↦ dist (altHM_x W hC T U α β x₀ u n) (altHM_y W hC T U α β x₀ u n)) 0 Ω)
    (hΓ₃ : IsRateOfMapAsymptoticRegularity U (altHM_y W hC T U α β x₀ u) Γ₃) :
    IsRateOfMapAsymptoticRegularity U (altHM_x W hC T U α β x₀ u) (rateGamma5 Ω Γ₃) := by
  rw [isRateOfMapAsymptoticRegularity_iff] at hΓ₃ ⊢
  rw [isRateOfConvergence_iff] at hΩ
  intro k n hn
  rw [rateGamma5_apply] at hn
  set x := altHM_x W hC T U α β x₀ u
  set y := altHM_y W hC T U α β x₀ u
  have hUx_Uy : dist (U (x n)) (U (y n)) ≤ dist (x n) (y n) := by
    simpa using hU.dist_le_mul (x n) (y n)
  have htri : dist (x n) (U (x n)) ≤
      dist (x n) (y n) + dist (y n) (U (y n)) + dist (U (y n)) (U (x n)) := by
    have h1 := dist_triangle (x n) (y n) (U (x n))
    have h2 := dist_triangle (y n) (U (y n)) (U (x n))
    linarith
  rw [dist_comm (U (y n)) (U (x n))] at htri
  have h1 : dist (x n) (y n) ≤ 1 / (4 * ((k : ℝ) + 1)) := by
    have h := hΩ (4 * k + 3) n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h
    have hcast : ((4 * k + 3 : ℕ) : ℝ) + 1 = 4 * ((k : ℝ) + 1) := by push_cast; ring
    rwa [hcast] at h
  have h2 : dist (y n) (U (y n)) ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    have h := hΓ₃ (2 * k + 1) n (le_trans (le_max_right _ _) hn)
    have hcast : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
    rwa [hcast] at h
  have hsum : 2 * (1 / (4 * ((k : ℝ) + 1))) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
    field_simp; ring
  linarith

/-- **Proposition 3.5(v)** (parametric in $\Omega$ and $\Gamma_4$): $(x_n)$ is $T$-asymptotically
regular with rate $\Gamma_6(k) = \max\{\Omega(4k + 3), \Gamma_4(2k + 1)\}$. -/
theorem rate_T_asymptotic_regularity_x_of_rates (W : Metric.WHyperbolicSpace X)
    {C : Set X} (hC : W.toConicalBicombing.IsConvex C) {T : C → C} (U : C → C)
    (hT : LipschitzWith 1 T) (α β : ℕ → ℝ) (x₀ u : C) {Ω Γ₄ : ℕ → ℕ}
    (hΩ : IsRateOfConvergence
      (fun n ↦ dist (altHM_x W hC T U α β x₀ u n) (altHM_y W hC T U α β x₀ u n)) 0 Ω)
    (hΓ₄ : IsRateOfMapAsymptoticRegularity T (altHM_y W hC T U α β x₀ u) Γ₄) :
    IsRateOfMapAsymptoticRegularity T (altHM_x W hC T U α β x₀ u) (rateGamma6 Ω Γ₄) := by
  rw [isRateOfMapAsymptoticRegularity_iff] at hΓ₄ ⊢
  rw [isRateOfConvergence_iff] at hΩ
  intro k n hn
  rw [rateGamma6_apply] at hn
  set x := altHM_x W hC T U α β x₀ u
  set y := altHM_y W hC T U α β x₀ u
  have hTx_Ty : dist (T (x n)) (T (y n)) ≤ dist (x n) (y n) := by
    simpa using hT.dist_le_mul (x n) (y n)
  have htri : dist (x n) (T (x n)) ≤
      dist (x n) (y n) + dist (y n) (T (y n)) + dist (T (y n)) (T (x n)) := by
    have h1 := dist_triangle (x n) (y n) (T (x n))
    have h2 := dist_triangle (y n) (T (y n)) (T (x n))
    linarith
  rw [dist_comm (T (y n)) (T (x n))] at htri
  have h1 : dist (x n) (y n) ≤ 1 / (4 * ((k : ℝ) + 1)) := by
    have h := hΩ (4 * k + 3) n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h
    have hcast : ((4 * k + 3 : ℕ) : ℝ) + 1 = 4 * ((k : ℝ) + 1) := by push_cast; ring
    rwa [hcast] at h
  have h2 : dist (y n) (T (y n)) ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    have h := hΓ₄ (2 * k + 1) n (le_trans (le_max_right _ _) hn)
    have hcast : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
    rwa [hcast] at h
  have hsum : 2 * (1 / (4 * ((k : ℝ) + 1))) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
    field_simp; ring
  linarith

/-- **Proposition 3.5(i)--(v)** (`Delta-As-reg-UCW`): bundled quantitative $U$- and
$T$-asymptotic regularity rates $\Gamma_3, \Omega, \Gamma_4, \Gamma_5, \Gamma_6$ in a
$UCW$-hyperbolic space given a rate $\Delta$ of asymptotic regularity of $(x_n)$. -/
theorem prop_ucw_rates_of_delta (W : Metric.WHyperbolicSpace X) {η : ℝ → ℝ → ℝ}
    (hη : IsUCWModulus W η) {C : Set X} (hC : W.toConicalBicombing.IsConvex C)
    {T U : C → C} (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    {Λ : ℕ} (hΛ : 2 ≤ Λ) (hQ5 : ∀ n, 1 / (Λ : ℝ) ≤ β n ∧ β n ≤ 1 - 1 / (Λ : ℝ))
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p)
    {K : ℕ} (hK : 1 ≤ K) (hKM : boundMp x₀ u p ≤ K)
    {Δ σ₁ : ℕ → ℕ}
    (hQ1 : IsRateOfConvergence α 0 σ₁)
    (hΔ : IsRateOfAsymptoticRegularity (altHM_x W hC T U α β x₀ u) Δ) :
    let Γ₃ := rateGamma3 η K Λ Δ σ₁
    let Ω := rateOmega Δ Γ₃
    let Γ₄ := rateGamma4 K Ω σ₁
    IsRateOfMapAsymptoticRegularity U (altHM_y W hC T U α β x₀ u) Γ₃ ∧
      IsRateOfConvergence
        (fun n ↦ dist (altHM_x W hC T U α β x₀ u n) (altHM_y W hC T U α β x₀ u n)) 0 Ω ∧
      IsRateOfMapAsymptoticRegularity T (altHM_y W hC T U α β x₀ u) Γ₄ ∧
      IsRateOfMapAsymptoticRegularity U (altHM_x W hC T U α β x₀ u) (rateGamma5 Ω Γ₃) ∧
      IsRateOfMapAsymptoticRegularity T (altHM_x W hC T U α β x₀ u) (rateGamma6 Ω Γ₄) := by
  have hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1 := fun n ↦ by
    have ⟨h1, h2⟩ := hQ5 n
    have hinv : (0 : ℝ) < 1 / (Λ : ℝ) := by
      have : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast (by omega : 0 < Λ)
      positivity
    exact ⟨by linarith, by linarith⟩
  have hΓ₃ := rate_U_asymptotic_regularity_y W hη hC hT hU hα hΛ hQ5 x₀ u hpT hpU hK hKM hQ1 hΔ
  have hΩ := rate_dist_x_y_of_rate_U_y W hC T U hβ x₀ u hΔ hΓ₃
  have hΓ₄ := rate_T_asymptotic_regularity_y_of_rate_dist_x_y W hC hT hU hα hβ x₀ u hpT hpU hK
    hKM hQ1 hΩ
  have hΓ₅ := rate_U_asymptotic_regularity_x_of_rates W hC T hU α β x₀ u hΩ hΓ₃
  have hΓ₆ := rate_T_asymptotic_regularity_x_of_rates W hC U hT α β x₀ u hΩ hΓ₄
  exact ⟨hΓ₃, hΩ, hΓ₄, hΓ₅, hΓ₆⟩

/-- **Corollary 3.6** (`as-reg-UCW`): in a $UCW$-hyperbolic space $(X, W, \eta)$, under
`(Q1)`--`(Q5)`, $(x_n)$ and $(y_n)$ are $U$- and $T$-asymptotically regular (and
$d(x_n, y_n) \to 0$) with the rates of Proposition 3.5 obtained by setting $\Delta = \Gamma_1$. -/
theorem cor_ucw_rates (W : Metric.WHyperbolicSpace X) {η : ℝ → ℝ → ℝ}
    (hη : IsUCWModulus W η) {C : Set X} (hC : W.toConicalBicombing.IsConvex C)
    {T U : C → C} (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    {Λ : ℕ} (hΛ : 2 ≤ Λ) (hQ5 : ∀ n, 1 / (Λ : ℝ) ≤ β n ∧ β n ≤ 1 - 1 / (Λ : ℝ))
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p)
    {K : ℕ} (hK : 1 ≤ K) (hKM : boundMp x₀ u p ≤ K)
    {σ₁ σ₂ σ₃ σ₄ : ℕ → ℕ}
    (hQ1 : IsRateOfConvergence α 0 σ₁)
    (hQ2 : IsRateOfDivergence α σ₂)
    (hQ3 : IsSeriesCauchyModulus (fun n ↦ |α (n + 1) - α n|) σ₃)
    (hQ4 : IsSeriesCauchyModulus (fun n ↦ |β (n + 1) - β n|) σ₄) :
    let Δ := rateGamma1 K σ₂ σ₃ σ₄
    let Γ₃ := rateGamma3 η K Λ Δ σ₁
    let Ω := rateOmega Δ Γ₃
    let Γ₄ := rateGamma4 K Ω σ₁
    IsRateOfMapAsymptoticRegularity U (altHM_y W hC T U α β x₀ u) Γ₃ ∧
      IsRateOfConvergence
        (fun n ↦ dist (altHM_x W hC T U α β x₀ u n) (altHM_y W hC T U α β x₀ u n)) 0 Ω ∧
      IsRateOfMapAsymptoticRegularity T (altHM_y W hC T U α β x₀ u) Γ₄ ∧
      IsRateOfMapAsymptoticRegularity U (altHM_x W hC T U α β x₀ u) (rateGamma5 Ω Γ₃) ∧
      IsRateOfMapAsymptoticRegularity T (altHM_x W hC T U α β x₀ u) (rateGamma6 Ω Γ₄) := by
  have hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1 := fun n ↦ by
    have ⟨h1, h2⟩ := hQ5 n
    have hinv : (0 : ℝ) < 1 / (Λ : ℝ) := by
      have : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast (by omega : 0 < Λ)
      positivity
    exact ⟨by linarith, by linarith⟩
  have hΔ := rate_asymptotic_regularity_x W hC hT hU hα hβ x₀ u hpT hpU hK hKM hQ2 hQ3 hQ4
  exact prop_ucw_rates_of_delta W hη hC hT hU hα hΛ hQ5 x₀ u hpT hpU hK hKM hQ1 hΔ

/-- **Remark 3.7** (`eta-simple`): if
$\eta(r, \varepsilon) = \varepsilon \cdot \tilde{\eta}(r, \varepsilon)$ where
$\tilde{\eta}(r, \cdot)$ is increasing in $\varepsilon \in (0, 2]$ for every fixed $r > 0$,
then Proposition 3.5(i) holds with the sharpened rate $\widetilde{\Gamma}_3$. -/
theorem rate_U_asymptotic_regularity_y_tilde (W : Metric.WHyperbolicSpace X)
    {η ηTilde : ℝ → ℝ → ℝ} (hη : IsUCWModulus W η)
    (hfac : ∀ ⦃r ε : ℝ⦄, 0 < r → ε ∈ Ioc (0 : ℝ) 2 → η r ε = ε * ηTilde r ε)
    (hinc : ∀ ⦃r ε₁ ε₂ : ℝ⦄, 0 < r → ε₁ ∈ Ioc (0 : ℝ) 2 → ε₂ ∈ Ioc (0 : ℝ) 2 →
      ε₁ ≤ ε₂ → ηTilde r ε₁ ≤ ηTilde r ε₂)
    {C : Set X} (hC : W.toConicalBicombing.IsConvex C)
    {T U : C → C} (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    {Λ : ℕ} (hΛ : 2 ≤ Λ) (hQ5 : ∀ n, 1 / (Λ : ℝ) ≤ β n ∧ β n ≤ 1 - 1 / (Λ : ℝ))
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p)
    {K : ℕ} (hK : 1 ≤ K) (hKM : boundMp x₀ u p ≤ K)
    {Δ σ₁ : ℕ → ℕ}
    (hQ1 : IsRateOfConvergence α 0 σ₁)
    (hΔ : IsRateOfAsymptoticRegularity (altHM_x W hC T U α β x₀ u) Δ) :
    IsRateOfMapAsymptoticRegularity U (altHM_y W hC T U α β x₀ u)
      (rateGamma3Tilde ηTilde K Λ Δ σ₁) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hΛpos : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast (by omega : 0 < Λ)
  have hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1 := fun n ↦ by
    have ⟨h1, h2⟩ := hQ5 n
    have hinv : (0 : ℝ) < 1 / (Λ : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hεK_mem : ∀ k : ℕ, 1 / ((K : ℝ) * ((k : ℝ) + 1)) ∈ Ioc (0 : ℝ) 2 := fun k ↦ by
    refine ⟨by positivity, ?_⟩
    have hge1 : (1 : ℝ) ≤ (K : ℝ) * ((k : ℝ) + 1) := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have : 1 / ((K : ℝ) * ((k : ℝ) + 1)) ≤ 1 := (div_le_one (by positivity)).mpr hge1
    linarith
  have hηTilde_pos : ∀ {ε : ℝ}, ε ∈ Ioc (0 : ℝ) 2 → 0 < ηTilde (K : ℝ) ε := fun {ε} hε ↦ by
    have hηp : 0 < η (K : ℝ) ε :=
      (Metric.ConicalBicombing.isModulusOfUniformConvexity_iff.mp
        (isUCWModulus_iff.mp hη).1 hKpos hε).1
    rw [hfac hKpos hε] at hηp
    exact (pos_iff_pos_of_mul_pos hηp).mp hε.1
  have hP_pos : ∀ k : ℕ, 1 ≤ ucwFactorTilde ηTilde K Λ k := fun k ↦ by
    rw [ucwFactorTilde_apply]
    have hq : 0 < ((Λ : ℝ) ^ 2) / ηTilde (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))) :=
      div_pos (by positivity) (hηTilde_pos (hεK_mem k))
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq).ne'
  have hmain := rate_U_y_of_step_drop W hC U hT β hα x₀ u hpT hK hKM hQ1 hΔ
    (ucwFactorTilde ηTilde K Λ) hP_pos fun k n _ hlt ↦ by
      set y := altHM_y W hC T U α β x₀ u
      have hyK : dist (y n) p ≤ (K : ℝ) :=
        le_trans (dist_y_fixed_le W hC hT hU hα hβ x₀ u hpT hpU n) hKM
      have hUy_p : dist (U (y n)) p ≤ dist (y n) p := by
        simpa [hpU] using hU.dist_le_mul (y n) p
      have h2y : dist (U (y n)) (y n) ≤ 2 * dist (y n) p := by
        have htri := dist_triangle (U (y n)) p (y n)
        rw [dist_comm p (y n)] at htri
        linarith
      have hdyn_gt : 1 / (2 * ((k : ℝ) + 1)) < dist (y n) p := by
        rw [dist_comm] at hlt
        have : 1 / ((k : ℝ) + 1) < 2 * dist (y n) p := lt_of_lt_of_le hlt h2y
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hkpos).mp this
        linarith
      have hrpos : 0 < dist (y n) p := lt_trans (by positivity) hdyn_gt
      set ε : ℝ := 1 / (dist (y n) p * ((k : ℝ) + 1))
      have hε_mem : ε ∈ Ioc (0 : ℝ) 2 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1))).mp hdyn_gt
        linarith
      have hε_r : ε * dist (y n) p ≤ dist (U (y n)) (y n) := by
        rw [dist_comm] at hlt
        have heq : ε * dist (y n) p = 1 / ((k : ℝ) + 1) := by
          dsimp only [ε]; field_simp
        rw [heq]
        exact hlt.le
      have hucw := ucw_dist_combo_le (isUCWModulus_subtype hη hC) hrpos hyK hε_mem (hβ n)
        hUy_p le_rfl hε_r
      rw [← altHM_x_succ] at hucw
      have hβ_prod : 1 / ((Λ : ℝ) ^ 2) ≤ β n * (1 - β n) := by
        have ⟨h1, h2⟩ := hQ5 n
        have h3 : 1 / (Λ : ℝ) ≤ 1 - β n := by linarith
        calc 1 / ((Λ : ℝ) ^ 2) = (1 / (Λ : ℝ)) * (1 / (Λ : ℝ)) := by ring
          _ ≤ β n * (1 - β n) := mul_le_mul h1 h3 (by positivity) (hβ n).1
      have hη_eq : η (K : ℝ) ε * dist (y n) p =
          (1 / ((k : ℝ) + 1)) * ηTilde (K : ℝ) ε := by
        rw [hfac hKpos hε_mem]
        dsimp only [ε]
        field_simp
      have hηT_pos : 0 < ηTilde (K : ℝ) ε := hηTilde_pos hε_mem
      have hηT_mono : ηTilde (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))) ≤ ηTilde (K : ℝ) ε := by
        apply hinc hKpos (hεK_mem k) hε_mem
        dsimp only [ε]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_right hyK (by positivity))
      have hstep1 : (1 - 2 * β n * (1 - β n) * η (K : ℝ) ε) * dist (y n) p ≤
          dist (y n) p - 2 / (((k : ℝ) + 1) * (Λ : ℝ) ^ 2) * ηTilde (K : ℝ) ε := by
        have hre : (1 - 2 * β n * (1 - β n) * η (K : ℝ) ε) * dist (y n) p =
            dist (y n) p - 2 * (β n * (1 - β n)) * (η (K : ℝ) ε * dist (y n) p) := by ring
        rw [hre, hη_eq]
        have hmul : 2 * (1 / ((Λ : ℝ) ^ 2)) * ((1 / ((k : ℝ) + 1)) * ηTilde (K : ℝ) ε) ≤
            2 * (β n * (1 - β n)) * ((1 / ((k : ℝ) + 1)) * ηTilde (K : ℝ) ε) := by
          gcongr
        have hrew : 2 / (((k : ℝ) + 1) * (Λ : ℝ) ^ 2) * ηTilde (K : ℝ) ε =
            2 * (1 / ((Λ : ℝ) ^ 2)) * ((1 / ((k : ℝ) + 1)) * ηTilde (K : ℝ) ε) := by
          field_simp
        linarith
      have hstep2 : 1 / (((k : ℝ) + 1) * (Λ : ℝ) ^ 2) * ηTilde (K : ℝ) ε <
          2 / (((k : ℝ) + 1) * (Λ : ℝ) ^ 2) * ηTilde (K : ℝ) ε := by
        have : 1 / (((k : ℝ) + 1) * (Λ : ℝ) ^ 2) < 2 / (((k : ℝ) + 1) * (Λ : ℝ) ^ 2) :=
          div_lt_div_of_pos_right (by norm_num) (by positivity)
        exact mul_lt_mul_of_pos_right this hηT_pos
      have hstep3 : 1 / (((k : ℝ) + 1) * (Λ : ℝ) ^ 2) *
          ηTilde (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))) ≤
          1 / (((k : ℝ) + 1) * (Λ : ℝ) ^ 2) * ηTilde (K : ℝ) ε :=
        mul_le_mul_of_nonneg_left hηT_mono (by positivity)
      have hP_le : 1 / ((ucwFactorTilde ηTilde K Λ k : ℝ) * ((k : ℝ) + 1)) ≤
          1 / (((k : ℝ) + 1) * (Λ : ℝ) ^ 2) *
            ηTilde (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))) := by
        have hηTk := hηTilde_pos (hεK_mem k)
        have hceil : ((Λ : ℝ) ^ 2) / ηTilde (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))) ≤
            (ucwFactorTilde ηTilde K Λ k : ℝ) := by
          rw [ucwFactorTilde_apply]; exact Nat.le_ceil _
        have hPpos' : (0 : ℝ) < (ucwFactorTilde ηTilde K Λ k : ℝ) := by exact_mod_cast hP_pos k
        have hmul_le : (Λ : ℝ) ^ 2 ≤
            (ucwFactorTilde ηTilde K Λ k : ℝ) *
              ηTilde (K : ℝ) (1 / ((K : ℝ) * ((k : ℝ) + 1))) :=
          (div_le_iff₀ hηTk).mp hceil
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have hfun : (fun k ↦ max (Δ (2 * ucwFactorTilde ηTilde K Λ k * (k + 1) - 1))
      (σ₁ (2 * ucwFactorTilde ηTilde K Λ k * K * (k + 1) - 1))) =
      rateGamma3Tilde ηTilde K Λ Δ σ₁ :=
    funext fun k ↦ (rateGamma3Tilde_apply ηTilde K Λ Δ σ₁ k).symm
  rwa [hfun] at hmain

end UCWRates

end Papers.arxiv_2206_02226
