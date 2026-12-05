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

public import Papers.arxiv_2206_02226.UCWRates

/-!
# $\mathrm{CAT}(0)$ Rates, Quadratic Rates, and Non-Vacuity Witnesses

This module formalizes Subsubsection 3.2.1 (Propositions 3.8 and 3.9) of Leuștean--Pinto
(`arXiv:2206.02226`) together with a nontrivial non-vacuity witness on
`EuclideanSpace ℝ (Fin 2)`:

- **Proposition 3.8** (`isUCWModulus_ofCATZeroSpace`, `rate_U_asymptotic_regularity_y_cat0`,
  `cat0_rates_of_delta`): specialized $\mathrm{CAT}(0)$ rate $\Gamma_0$ and all derived rates.
- **Proposition 3.9** (`quadratic_rates_cat0`): quadratic $T$- and $U$-asymptotic regularity rates
  $\Sigma_3, \Theta, \Sigma_4, \Sigma_5$ in $\mathrm{CAT}(0)$ spaces for
  $\alpha_n = 2/(n + 2)$ and $\beta_n = \beta \in (0, 1)$.
- **Non-vacuity witness** (`nonvacuity_euclidean_two`): joint satisfaction of all standing
  hypotheses, `(Q1)`--`(Q5)`, `IsUCWModulus`, and `TauCeti.IsCATZeroSpace` on the closed unit ball
  in `EuclideanSpace ℝ (Fin 2)` with distinct non-identity nonexpansive maps $T$ and $U$.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_02226

open Set

/-! ### 1. $\mathrm{CAT}(0)$ Spaces and Quadratic Rates (Propositions 3.8 and 3.9) -/

section CAT0Rates

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- Every $\mathrm{CAT}(0)$ metric space is a $UCW$-hyperbolic space with monotone modulus
$\eta(r, \varepsilon) = \varepsilon^2 / 8$. -/
theorem isUCWModulus_ofCATZeroSpace :
    IsUCWModulus (Metric.WHyperbolicSpace.ofCATZeroSpace X) (fun _ ε ↦ ε ^ 2 / 8) := by
  rw [isUCWModulus_iff]
  refine ⟨?_, ?_⟩
  · exact Metric.ConicalBicombing.isModulusOfUniformConvexity_ofCATZeroSpace
  · rw [Metric.ConicalBicombing.isMonotoneModulus_iff]
    intro _ _ _ _ _ _
    exact le_rfl

/-- **Proposition 3.8** (`U-as-reg-yn-CAT0`): in a $\mathrm{CAT}(0)$ space, under `(Q1)`, `(Q5)`,
and a rate $\Delta$ of asymptotic regularity of $(x_n)$, $(y_n)$ is $U$-asymptotically regular
with rate $\Gamma_0$. -/
theorem rate_U_asymptotic_regularity_y_cat0 {C : Set X}
    (hC : (Metric.WHyperbolicSpace.ofCATZeroSpace X).toConicalBicombing.IsConvex C)
    {T U : C → C} (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    {Λ : ℕ} (hΛ : 2 ≤ Λ) (hQ5 : ∀ n, 1 / (Λ : ℝ) ≤ β n ∧ β n ≤ 1 - 1 / (Λ : ℝ))
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p)
    {K : ℕ} (hK : 1 ≤ K) (hKM : boundMp x₀ u p ≤ K)
    {Δ σ₁ : ℕ → ℕ}
    (hQ1 : IsRateOfConvergence α 0 σ₁)
    (hΔ : IsRateOfAsymptoticRegularity
      (altHM_x (Metric.WHyperbolicSpace.ofCATZeroSpace X) hC T U α β x₀ u) Δ) :
    IsRateOfMapAsymptoticRegularity U
      (altHM_y (Metric.WHyperbolicSpace.ofCATZeroSpace X) hC T U α β x₀ u)
      (rateGamma0 K Λ Δ σ₁) := by
  have htilde := rate_U_asymptotic_regularity_y_tilde
    (Metric.WHyperbolicSpace.ofCATZeroSpace X)
    (η := fun _ ε ↦ ε ^ 2 / 8) (ηTilde := fun _ ε ↦ ε / 8)
    isUCWModulus_ofCATZeroSpace
    (fun _ _ _ _ ↦ by ring)
    (fun _ _ _ _ _ _ hle ↦ by linarith)
    hC hT hU hα hΛ hQ5 x₀ u hpT hpU hK hKM hQ1 hΔ
  have hfac_eq : ∀ k : ℕ, ucwFactorTilde (fun _ ε ↦ ε / 8) K Λ k = cat0Factor K Λ k := by
    intro k
    rw [ucwFactorTilde_apply, cat0Factor_apply]
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hval : ((Λ : ℝ) ^ 2) / (1 / ((K : ℝ) * ((k : ℝ) + 1)) / 8) =
        ((8 * K * Λ ^ 2 * (k + 1) : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [hval, Nat.ceil_natCast]
  have hrate_eq : rateGamma3Tilde (fun _ ε ↦ ε / 8) K Λ Δ σ₁ = rateGamma0 K Λ Δ σ₁ := by
    funext k
    rw [rateGamma3Tilde_apply, rateGamma0_apply, hfac_eq k]
  rwa [hrate_eq] at htilde

/-- **Proposition 3.8 (full derived rates)**: in a $\mathrm{CAT}(0)$ space, Proposition 3.5(i)--(v)
holds with $\Gamma_3$ replaced by $\Gamma_0$. -/
theorem cat0_rates_of_delta {C : Set X}
    (hC : (Metric.WHyperbolicSpace.ofCATZeroSpace X).toConicalBicombing.IsConvex C)
    {T U : C → C} (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {α β : ℕ → ℝ} (hα : ∀ n, α n ∈ Icc (0 : ℝ) 1)
    {Λ : ℕ} (hΛ : 2 ≤ Λ) (hQ5 : ∀ n, 1 / (Λ : ℝ) ≤ β n ∧ β n ≤ 1 - 1 / (Λ : ℝ))
    (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p)
    {K : ℕ} (hK : 1 ≤ K) (hKM : boundMp x₀ u p ≤ K)
    {Δ σ₁ : ℕ → ℕ}
    (hQ1 : IsRateOfConvergence α 0 σ₁)
    (hΔ : IsRateOfAsymptoticRegularity
      (altHM_x (Metric.WHyperbolicSpace.ofCATZeroSpace X) hC T U α β x₀ u) Δ) :
    let W := Metric.WHyperbolicSpace.ofCATZeroSpace X
    let Γ₀ := rateGamma0 K Λ Δ σ₁
    let Ω := rateOmega Δ Γ₀
    let Γ₄ := rateGamma4 K Ω σ₁
    IsRateOfMapAsymptoticRegularity U (altHM_y W hC T U α β x₀ u) Γ₀ ∧
      IsRateOfConvergence
        (fun n ↦ dist (altHM_x W hC T U α β x₀ u n) (altHM_y W hC T U α β x₀ u n)) 0 Ω ∧
      IsRateOfMapAsymptoticRegularity T (altHM_y W hC T U α β x₀ u) Γ₄ ∧
      IsRateOfMapAsymptoticRegularity U (altHM_x W hC T U α β x₀ u) (rateGamma5 Ω Γ₀) ∧
      IsRateOfMapAsymptoticRegularity T (altHM_x W hC T U α β x₀ u) (rateGamma6 Ω Γ₄) := by
  have hβ : ∀ n, β n ∈ Icc (0 : ℝ) 1 := fun n ↦ by
    have ⟨h1, h2⟩ := hQ5 n
    have hinv : (0 : ℝ) < 1 / (Λ : ℝ) := by
      have : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast (by omega : 0 < Λ)
      positivity
    exact ⟨by linarith, by linarith⟩
  have hΓ₀ := rate_U_asymptotic_regularity_y_cat0 hC hT hU hα hΛ hQ5 x₀ u hpT hpU hK hKM hQ1 hΔ
  have hΩ := rate_dist_x_y_of_rate_U_y (Metric.WHyperbolicSpace.ofCATZeroSpace X) hC T U hβ x₀ u
    hΔ hΓ₀
  have hΓ₄ := rate_T_asymptotic_regularity_y_of_rate_dist_x_y
    (Metric.WHyperbolicSpace.ofCATZeroSpace X) hC hT hU hα hβ x₀ u hpT hpU hK hKM hQ1 hΩ
  have hΓ₅ := rate_U_asymptotic_regularity_x_of_rates
    (Metric.WHyperbolicSpace.ofCATZeroSpace X) hC T hU α β x₀ u hΩ hΓ₀
  have hΓ₆ := rate_T_asymptotic_regularity_x_of_rates
    (Metric.WHyperbolicSpace.ofCATZeroSpace X) hC U hT α β x₀ u hΩ hΓ₄
  exact ⟨hΓ₀, hΩ, hΓ₄, hΓ₅, hΓ₆⟩

private lemma two_le_lambdaOfBeta {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) : 2 ≤ lambdaOfBeta β := by
  rw [lambdaOfBeta_apply]
  have hge : (2 : ℝ) ≤ max (1 / β) (1 / (1 - β)) := by
    rcases le_total β (1 / 2) with hle | hge
    · refine le_trans ?_ (le_max_left _ _)
      rw [le_div_iff₀ hβ.1]
      linarith
    · refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ (sub_pos.mpr hβ.2)]
      linarith
  have : (2 : ℝ) ≤ (Nat.ceil (max (1 / β) (1 / (1 - β))) : ℝ) := le_trans hge (Nat.le_ceil _)
  exact_mod_cast this

private lemma q5_of_lambdaOfBeta {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    1 / (lambdaOfBeta β : ℝ) ≤ β ∧ β ≤ 1 - 1 / (lambdaOfBeta β : ℝ) := by
  have hΛpos : (0 : ℝ) < (lambdaOfBeta β : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) (two_le_lambdaOfBeta hβ))
  have hceil : max (1 / β) (1 / (1 - β)) ≤ (lambdaOfBeta β : ℝ) := by
    rw [lambdaOfBeta_apply]; exact Nat.le_ceil _
  have h1 : 1 / β ≤ (lambdaOfBeta β : ℝ) := le_trans (le_max_left _ _) hceil
  have h2 : 1 / (1 - β) ≤ (lambdaOfBeta β : ℝ) := le_trans (le_max_right _ _) hceil
  constructor
  · rw [div_le_iff₀ hΛpos]
    have := (div_le_iff₀ hβ.1).mp h1
    linarith
  · have h3 : 1 / (lambdaOfBeta β : ℝ) ≤ 1 - β := by
      rw [div_le_iff₀ hΛpos]
      have := (div_le_iff₀ (sub_pos.mpr hβ.2)).mp h2
      linarith
    linarith

private lemma isRateOfConvergence_two_div_add_two :
    IsRateOfConvergence (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 2)) 0 (fun k ↦ 2 * k) := by
  rw [isRateOfConvergence_iff]
  intro k n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hge : 2 * ((k : ℝ) + 1) ≤ (n : ℝ) + 2 := by
    have : 2 * (k + 1) ≤ n + 2 := by omega
    exact_mod_cast this
  calc (2 : ℝ) / ((n : ℝ) + 2)
      ≤ 2 / (2 * ((k : ℝ) + 1)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hge
    _ = 1 / ((k : ℝ) + 1) := by field_simp

/-- **Proposition 3.9**: in a $\mathrm{CAT}(0)$ space with $\alpha_n = 2/(n + 2)$,
$\beta_n = \beta \in (0, 1)$, and $\Lambda = \lceil \max\{1/\beta, 1/(1 - \beta)\} \rceil$:
- (i) $\Sigma_3(k) = 2^6 K^2 \Lambda^2 (k + 1)^2 - 2$ is a rate of $U$-asymptotic regularity of
  $(y_n)$;
- (ii) $d(x_n, y_n) \to 0$ with rate $\Theta(k) = 2^8 K^2 \Lambda^2 (k + 1)^2 - 2$;
- (iii) $\Sigma_4(k) = 2^{10} K^2 \Lambda^2 (k + 1)^2 - 2$ is a rate of $T$-asymptotic regularity of
  $(y_n)$;
- (iv) $\Sigma_5(k) = 2^{12} K^2 \Lambda^2 (k + 1)^2 - 2$ is a rate of $T$- and $U$-asymptotic
  regularity of $(x_n)$. -/
theorem quadratic_rates_cat0 {C : Set X}
    (hC : (Metric.WHyperbolicSpace.ofCATZeroSpace X).toConicalBicombing.IsConvex C)
    {T U : C → C} (hT : LipschitzWith 1 T) (hU : LipschitzWith 1 U)
    {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (x₀ u : C) {p : C} (hpT : T p = p) (hpU : U p = p)
    {K : ℕ} (hK : 1 ≤ K) (hKM : boundMp x₀ u p ≤ K) :
    let W := Metric.WHyperbolicSpace.ofCATZeroSpace X
    let α : ℕ → ℝ := fun n ↦ 2 / ((n : ℝ) + 2)
    let Λ := lambdaOfBeta β
    IsRateOfMapAsymptoticRegularity U (altHM_y W hC T U α (fun _ ↦ β) x₀ u) (rateSigma3 K Λ) ∧
      IsRateOfConvergence
        (fun n ↦ dist (altHM_x W hC T U α (fun _ ↦ β) x₀ u n)
          (altHM_y W hC T U α (fun _ ↦ β) x₀ u n)) 0 (rateTheta K Λ) ∧
      IsRateOfMapAsymptoticRegularity T (altHM_y W hC T U α (fun _ ↦ β) x₀ u) (rateSigma4 K Λ) ∧
      IsRateOfMapAsymptoticRegularity T (altHM_x W hC T U α (fun _ ↦ β) x₀ u) (rateSigma5 K Λ) ∧
      IsRateOfMapAsymptoticRegularity U (altHM_x W hC T U α (fun _ ↦ β) x₀ u) (rateSigma5 K Λ) := by
  set W := Metric.WHyperbolicSpace.ofCATZeroSpace X
  set α : ℕ → ℝ := fun n ↦ 2 / ((n : ℝ) + 2)
  set Λ := lambdaOfBeta β
  have hα : ∀ n, α n ∈ Icc (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hΛ : 2 ≤ Λ := two_le_lambdaOfBeta hβ
  have hQ5 : ∀ _ : ℕ, 1 / (Λ : ℝ) ≤ β ∧ β ≤ 1 - 1 / (Λ : ℝ) := fun _ ↦ q5_of_lambdaOfBeta hβ
  have hQ1 : IsRateOfConvergence α 0 (fun k ↦ 2 * k) := isRateOfConvergence_two_div_add_two
  have hΔ : IsRateOfAsymptoticRegularity (altHM_x W hC T U α (fun _ ↦ β) x₀ u) (rateSigma1 K) :=
    linear_rate_asymptotic_regularity_x W hC hT hU hβ x₀ u hpT hpU hK hKM
  obtain ⟨hΓ₀, hΩ, hΓ₄, hΓ₅, hΓ₆⟩ :=
    cat0_rates_of_delta hC hT hU hα hΛ hQ5 x₀ u hpT hpU hK hKM hQ1 hΔ
  have hΛsq : 1 ≤ Λ ^ 2 := by nlinarith
  have hKsq : K ≤ K ^ 2 := Nat.le_self_pow (by omega) K
  have h1 : rateGamma0 K Λ (rateSigma1 K) (fun k ↦ 2 * k) = rateSigma3 K Λ := by
    funext k
    rw [rateGamma0_apply, cat0Factor_apply, rateSigma1_apply, rateSigma3_apply]
    have hpos1 : 1 ≤ 2 * (8 * K * Λ ^ 2 * (k + 1)) * (k + 1) :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hsub1 : 2 * (8 * K * Λ ^ 2 * (k + 1)) * (k + 1) - 1 + 1 =
        2 * (8 * K * Λ ^ 2 * (k + 1)) * (k + 1) := by omega
    rw [hsub1]
    have hL : 4 * K * (2 * (8 * K * Λ ^ 2 * (k + 1)) * (k + 1)) - 2 =
        2 ^ 6 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 2 := by congr 1; ring
    have hR : 2 * (2 * (8 * K * Λ ^ 2 * (k + 1)) * K * (k + 1) - 1) =
        32 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 2 := by
      rw [Nat.mul_sub]
      congr 1
      ring
    rw [hL, hR]
    have hcmp : 32 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 ≤ 2 ^ 6 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 := by
      gcongr; norm_num
    exact max_eq_left (Nat.sub_le_sub_right hcmp 2)
  have h2 : rateOmega (rateSigma1 K) (rateSigma3 K Λ) = rateTheta K Λ := by
    funext k
    rw [rateOmega_apply, rateSigma1_apply, rateSigma3_apply, rateTheta_apply]
    have hL : 4 * K * (2 * k + 1 + 1) - 2 = 8 * K * (k + 1) - 2 := by congr 1; ring
    have hR : 2 ^ 6 * K ^ 2 * Λ ^ 2 * (2 * k + 1 + 1) ^ 2 - 2 =
        2 ^ 8 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 2 := by congr 1; ring
    rw [hL, hR]
    have hksq : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow (by omega) (k + 1)
    have hle : 8 * K * (k + 1) ≤ 2 ^ 8 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 := by
      calc 8 * K * (k + 1) = 8 * K * 1 * (k + 1) := by ring
        _ ≤ 2 ^ 8 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 := by gcongr; norm_num
    exact max_eq_right (Nat.sub_le_sub_right hle 2)
  have h3 : rateGamma4 K (rateTheta K Λ) (fun k ↦ 2 * k) = rateSigma4 K Λ := by
    funext k
    rw [rateGamma4_apply, rateTheta_apply, rateSigma4_apply]
    have hL : 2 ^ 8 * K ^ 2 * Λ ^ 2 * (2 * k + 1 + 1) ^ 2 - 2 =
        2 ^ 10 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 2 := by congr 1; ring
    have hR : 2 * (4 * K * (k + 1) - 1) = 8 * K * (k + 1) - 2 := by
      rw [Nat.mul_sub]; congr 1; ring
    rw [hL, hR]
    have hksq : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow (by omega) (k + 1)
    have hle : 8 * K * (k + 1) ≤ 2 ^ 10 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 := by
      calc 8 * K * (k + 1) = 8 * K * 1 * (k + 1) := by ring
        _ ≤ 2 ^ 10 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 := by gcongr; norm_num
    exact max_eq_left (Nat.sub_le_sub_right hle 2)
  have h4 : rateGamma5 (rateTheta K Λ) (rateSigma3 K Λ) = rateSigma5 K Λ := by
    funext k
    rw [rateGamma5_apply, rateTheta_apply, rateSigma3_apply, rateSigma5_apply]
    have hL : 2 ^ 8 * K ^ 2 * Λ ^ 2 * (4 * k + 3 + 1) ^ 2 - 2 =
        2 ^ 12 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 2 := by congr 1; ring
    have hR : 2 ^ 6 * K ^ 2 * Λ ^ 2 * (2 * k + 1 + 1) ^ 2 - 2 =
        2 ^ 8 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 2 := by congr 1; ring
    rw [hL, hR]
    have hle : 2 ^ 8 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 ≤
        2 ^ 12 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 := by
      gcongr; norm_num
    exact max_eq_left (Nat.sub_le_sub_right hle 2)
  have h5 : rateGamma6 (rateTheta K Λ) (rateSigma4 K Λ) = rateSigma5 K Λ := by
    funext k
    rw [rateGamma6_apply, rateTheta_apply, rateSigma4_apply, rateSigma5_apply]
    have hL : 2 ^ 8 * K ^ 2 * Λ ^ 2 * (4 * k + 3 + 1) ^ 2 - 2 =
        2 ^ 12 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 2 := by congr 1; ring
    have hR : 2 ^ 10 * K ^ 2 * Λ ^ 2 * (2 * k + 1 + 1) ^ 2 - 2 =
        2 ^ 12 * K ^ 2 * Λ ^ 2 * (k + 1) ^ 2 - 2 := by congr 1; ring
    rw [hL, hR, max_self]
  rw [h1] at hΓ₀ hΩ hΓ₄ hΓ₅ hΓ₆
  rw [h2] at hΩ hΓ₄ hΓ₅ hΓ₆
  rw [h3] at hΓ₄ hΓ₆
  rw [h4] at hΓ₅
  rw [h5] at hΓ₆
  exact ⟨hΓ₀, hΩ, hΓ₄, hΓ₆, hΓ₅⟩

end CAT0Rates

/-! ### 2. Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuity

private lemma isRateOfDivergence_two_div_add_two :
    IsRateOfDivergence (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 2)) (fun n ↦ 4 ^ n - 1) := by
  have hharm := isRateOfDivergence_harmonic_pow_four
  rw [isRateOfDivergence_iff] at hharm ⊢
  intro n
  refine le_trans (hharm n) (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) i]

private lemma isSeriesCauchyModulus_two_div_add_two_diff :
    IsSeriesCauchyModulus
      (fun n : ℕ ↦ |(2 : ℝ) / (((n + 1 : ℕ) : ℝ) + 2) - 2 / ((n : ℝ) + 2)|)
      (fun k ↦ 2 * k) := by
  rw [isSeriesCauchyModulus_iff]
  intro k n p hn
  have hterm : ∀ i : ℕ, |(2 : ℝ) / (((i + 1 : ℕ) : ℝ) + 2) - 2 / ((i : ℝ) + 2)| =
      (2 : ℝ) / ((i : ℝ) + 2) - 2 / (((i + 1 : ℕ) : ℝ) + 2) := fun i ↦ by
    have hle : (2 : ℝ) / (((i + 1 : ℕ) : ℝ) + 2) ≤ 2 / ((i : ℝ) + 2) := by
      gcongr; norm_num
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  simp only [hterm]
  have htel : ∀ m : ℕ, ∑ i ∈ Finset.range m,
      ((2 : ℝ) / ((i : ℝ) + 2) - 2 / (((i + 1 : ℕ) : ℝ) + 2)) =
      1 - 2 / ((m : ℝ) + 2) := fun m ↦ by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [htel (n + p + 1), htel (n + 1)]
  have hsub : (1 - 2 / (((n + p + 1 : ℕ) : ℝ) + 2)) - (1 - 2 / (((n + 1 : ℕ) : ℝ) + 2)) =
      2 / (((n + 1 : ℕ) : ℝ) + 2) - 2 / (((n + p + 1 : ℕ) : ℝ) + 2) := by ring
  rw [hsub]
  have hnn : 0 ≤ 2 / (((n + 1 : ℕ) : ℝ) + 2) - 2 / (((n + p + 1 : ℕ) : ℝ) + 2) := by
    have : 2 / (((n + p + 1 : ℕ) : ℝ) + 2) ≤ 2 / (((n + 1 : ℕ) : ℝ) + 2) := by
      gcongr; omega
    linarith
  rw [abs_of_nonneg hnn]
  have hle1 : 2 / (((n + 1 : ℕ) : ℝ) + 2) - 2 / (((n + p + 1 : ℕ) : ℝ) + 2) ≤
      2 / (((n + 1 : ℕ) : ℝ) + 2) := by
    have : (0 : ℝ) ≤ 2 / (((n + p + 1 : ℕ) : ℝ) + 2) := by positivity
    linarith
  have hge : 2 * ((k : ℝ) + 1) ≤ ((n + 1 : ℕ) : ℝ) + 2 := by
    have : 2 * (k + 1) ≤ n + 1 + 2 := by omega
    exact_mod_cast this
  calc 2 / (((n + 1 : ℕ) : ℝ) + 2) - 2 / (((n + p + 1 : ℕ) : ℝ) + 2)
      ≤ 2 / (((n + 1 : ℕ) : ℝ) + 2) := hle1
    _ ≤ 2 / (2 * ((k : ℝ) + 1)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hge
    _ = 1 / ((k : ℝ) + 1) := by field_simp

/-- Non-vacuity witness on the nontrivial $\mathrm{CAT}(0)$ / $UCW$-hyperbolic space
`EuclideanSpace ℝ (Fin 2)`: on the closed unit ball $C = \overline{B}(0, 1)$, the non-identity
nonexpansive maps $T(v) = \tfrac{1}{2} v$ and $U(v) = -v$ (with distinct initial/anchor points
$x_0 \ne u$ and common fixed point $0$) jointly satisfy all standing hypotheses, `(Q1)`--`(Q5)`,
and the conclusions of Propositions 3.1, 3.4, 3.5, 3.8, 3.9, and Corollary 3.6. -/
theorem nonvacuity_euclidean_two :
    let E := EuclideanSpace ℝ (Fin 2)
    let W := Metric.WHyperbolicSpace.ofCATZeroSpace E
    let C : Set E := Metric.closedBall 0 1
    let α : ℕ → ℝ := fun n ↦ 2 / ((n : ℝ) + 2)
    ∃ (hC : W.toConicalBicombing.IsConvex C) (T U : C → C) (x₀ u p : C),
      T ≠ id ∧ U ≠ id ∧ T ≠ U ∧ x₀ ≠ u ∧
      LipschitzWith 1 T ∧ LipschitzWith 1 U ∧ T p = p ∧ U p = p ∧
      boundMp x₀ u p ≤ (1 : ℕ) ∧
      IsRateOfDivergence α (fun n ↦ 4 ^ n - 1) ∧
      IsSeriesCauchyModulus (fun n ↦ |α (n + 1) - α n|) (fun k ↦ 2 * k) ∧
      IsRateOfAsymptoticRegularity (altHM_x W hC T U α (fun _ ↦ (1 / 2 : ℝ)) x₀ u)
        (rateSigma1 1) ∧
      IsRateOfMapAsymptoticRegularity T (altHM_x W hC T U α (fun _ ↦ (1 / 2 : ℝ)) x₀ u)
        (rateSigma5 1 (lambdaOfBeta (1 / 2))) ∧
      IsRateOfMapAsymptoticRegularity U (altHM_x W hC T U α (fun _ ↦ (1 / 2 : ℝ)) x₀ u)
        (rateSigma5 1 (lambdaOfBeta (1 / 2))) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let W := Metric.WHyperbolicSpace.ofCATZeroSpace E
  let C : Set E := Metric.closedBall 0 1
  have hC : W.toConicalBicombing.IsConvex C := by
    intro a ha b hb t ht
    rw [Metric.mem_closedBall] at ha hb ⊢
    rw [W.toConicalBicombing_apply, dist_comm]
    have hconv := W.dist_le_convex_comb (z := (0 : E)) (x := a) (y := b) ht
    rw [dist_comm (0 : E) a, dist_comm (0 : E) b] at hconv
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    nlinarith
  let T : C → C := fun v ↦ ⟨(1 / 2 : ℝ) • v.1, by
    have hv : ‖v.1‖ ≤ 1 := by
      have hmem : v.1 ∈ Metric.closedBall (0 : E) 1 := v.2
      rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    change (1 / 2 : ℝ) • v.1 ∈ Metric.closedBall (0 : E) 1
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith⟩
  let U : C → C := fun v ↦ ⟨-v.1, by
    have hv : ‖v.1‖ ≤ 1 := by
      have hmem : v.1 ∈ Metric.closedBall (0 : E) 1 := v.2
      rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    change -v.1 ∈ Metric.closedBall (0 : E) 1
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
    exact hv⟩
  let e0 : E := EuclideanSpace.single 0 1
  let e1 : E := EuclideanSpace.single 1 1
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0]
  have he1_norm : ‖e1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e1]
  let x₀ : C := ⟨e0, by simp [C, Metric.mem_closedBall, dist_zero_right, he0_norm]⟩
  let u : C := ⟨e1, by simp [C, Metric.mem_closedBall, dist_zero_right, he1_norm]⟩
  let p : C := ⟨0, by simp [C, Metric.mem_closedBall]⟩
  have hT_lip : LipschitzWith 1 T := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖(1 / 2 : ℝ) • a.1 - (1 / 2 : ℝ) • b.1‖ ≤ ‖a.1 - b.1‖
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_nonneg (a.1 - b.1)]
  have hU_lip : LipschitzWith 1 U := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖-a.1 - -b.1‖ ≤ ‖a.1 - b.1‖
    rw [show -a.1 - -b.1 = -(a.1 - b.1) by abel, norm_neg]
  have hpT : T p = p := Subtype.ext (by simp [T, p])
  have hpU : U p = p := Subtype.ext (by simp [U, p])
  have hKM : boundMp x₀ u p ≤ (1 : ℕ) := by
    rw [boundMp_def, Nat.cast_one]
    refine max_le ?_ ?_
    · rw [Subtype.dist_eq, dist_zero_right]; exact he0_norm.le
    · rw [Subtype.dist_eq, dist_zero_right]; exact he1_norm.le
  have hT_ne_id : T ≠ id := by
    intro h
    have hval := congrArg (fun f ↦ ‖(f x₀).1‖) h
    simp only [T, id_eq, x₀, norm_smul, he0_norm, mul_one] at hval
    norm_num at hval
  have hU_ne_id : U ≠ id := by
    intro h
    have hval : -e0 = e0 := congrArg (fun f ↦ (f x₀).1) h
    have h0 : (2 : ℝ) • e0 = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hval.symm
    have hnorm := congrArg norm h0
    simp only [norm_smul, he0_norm, mul_one, norm_zero] at hnorm
    norm_num at hnorm
  have hT_ne_U : T ≠ U := by
    intro h
    have hval := congrArg (fun f ↦ ‖(f x₀).1‖) h
    simp only [T, U, x₀, norm_smul, norm_neg, he0_norm, mul_one] at hval
    norm_num at hval
  have hx₀_ne_u : x₀ ≠ u := by
    intro h
    have hval := congrArg (fun v : C ↦ v.1.ofLp 0) h
    simp [x₀, u, e0, e1] at hval
  have hβ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlin := linear_rate_asymptotic_regularity_x W hC hT_lip hU_lip hβ x₀ u hpT hpU le_rfl hKM
  obtain ⟨_, _, _, hT_quad, hU_quad⟩ :=
    quadratic_rates_cat0 hC hT_lip hU_lip hβ x₀ u hpT hpU le_rfl hKM
  exact ⟨hC, T, U, x₀, u, p, hT_ne_id, hU_ne_id, hT_ne_U, hx₀_ne_u, hT_lip, hU_lip, hpT, hpU, hKM,
    isRateOfDivergence_two_div_add_two, isSeriesCauchyModulus_two_div_add_two_diff,
    hlin, hT_quad, hU_quad⟩

end NonVacuity

end Papers.arxiv_2206_02226
