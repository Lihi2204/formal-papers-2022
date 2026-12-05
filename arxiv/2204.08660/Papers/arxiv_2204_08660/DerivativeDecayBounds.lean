module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhriti Ranjan Dolai, M. krishna,
   "Smoothness of integrated density of states of the Anderson model on Bethe lattice in high
   disorder", arXiv:2204.08660, https://arxiv.org/abs/2204.08660. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08660.AlphaTermDecayBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Exponential Derivative Decay and Non-Origin Remainder Estimates

Formalization of Proposition 2.6 and the exponential decay estimate for the
non-origin-concentrated derivative sum `nonConstExpectedGreenTerm` (`1 ≤ ℓ ≤ m` under
`AndersonLocalizationHypothesis` alone) for `arXiv:2204.08660` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_08660.norm_iteratedDeriv_expectedFiniteGreen_diff_le_of_lt`,
  `norm_iteratedDeriv_expectedFiniteGreen_diff_le`: Proposition 2.6, exponential decay in `L`
  for finite-volume derivative differences for
  `ℓ < m` under `AndersonLocalizationHypothesis` alone and for `ℓ ≤ m` when `g ∈ C^{m+1}`.
* `Papers.arxiv_2204_08660.norm_nonConstExpectedGreenTerm_diff_le`: exponential decay in `L` for
  the non-origin-concentrated part `nonConstExpectedGreenTerm` for every `ℓ ≤ m` under
  `AndersonLocalizationHypothesis` alone.

## Source correspondence

* Section 2 of `main.tex` (Proposition 2.6 ).

## Formalization Notes

* Proposition 2.6 requires $L \ge 1$ and, for $\ell = m$, additional
  regularity beyond $g \in C^m_c(\mathbb{R})$ at the origin site $0$. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_08660

open MeasureTheory Complex Filter Set Topology
open scoped ENNReal InnerProductSpace Real

section Proposition26

private lemma exists_finset_alpha_sum_diff_le {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1))
    (hconn : G.Connected) (origin : B) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {m p : ℕ} {a b s C_s ξ_s : ℝ}
    (hHyp : AndersonLocalizationHypothesis G hd origin lam μ g m p a b s C_s ξ_s)
    {ℓ k_cap : ℕ} (hℓ_le : ℓ ≤ m) (hk_c1 : ∀ k ≤ k_cap, ContDiff ℝ 1 (iteratedDeriv k g)) :
    ∃ C_ell > 0, ∀ (L : ℕ) (S : Finset (Fin ℓ → ↥(ballVertices G origin (L + 1)))),
      0 < L →
      (∀ α ∈ S, siteDerivCount α ⟨origin, self_mem_ballVertices G origin (L + 1)⟩ ≤ k_cap) →
      ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im →
        ‖((lam : ℂ)⁻¹) ^ ℓ * ∑ α ∈ S,
          ∫ x : ↥(ballVertices G origin (L + 1)) → ℝ,
            (⟪delta B origin, (ballInclusion G origin (L + 1)).toContinuousLinearMap
                (greenOp (finiteAndersonOpOfTuple G hd origin lam (L + 1) x) z
                  (ballRestriction G origin (L + 1) (delta B origin)))⟫_ℂ -
              ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
                (greenOp (finiteAndersonOpOfTuple G hd origin lam L
                  (fun v ↦ x ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩)) z
                  (ballRestriction G origin L (delta B origin)))⟫_ℂ) *
              ∏ v : ↥(ballVertices G origin (L + 1)),
                ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
            ∂(Measure.pi fun _ ↦ volume)‖ ≤
          C_ell * Real.exp (-((L + 1 : ℝ) *
            (ξ_s / 2 - (Real.log ((K : ℝ) + 1) / (L + 1 : ℝ)) *
              ((2 * L + 3 : ℝ) + ((L + 2 : ℝ) * ((ℓ : ℝ) + 1)))))) := by
  have hg_smooth := hHyp.contDiff_density
  have hg_supp := hHyp.compactSupport_density
  have hg_nn := hHyp.nonneg_density
  have hμ := hHyp.mu_eq
  obtain ⟨R₀, hR1, hsupp_g, _⟩ := hHyp.exists_support_bound
  have hR0 : 0 < R₀ := by linarith
  have hk_supp : ∀ k : ℕ, tsupport (iteratedDeriv k g) ⊆ Set.Icc (-R₀) R₀ := fun k ↦
    (tsupport_iteratedDeriv_subset k).trans hsupp_g
  have hk_exists_Xi : ∀ k : {k : ℕ // k ≤ k_cap},
      ∃ Ξ > 0, ∀ (L : ℕ) (ω : B → ℝ) {z : ℂ}, 0 < z.im →
        ‖∫ t : ℝ, (finiteGreen G hd origin lam (L + 1) (Function.update ω origin t) z
            origin origin -
            finiteGreen G hd origin lam L (Function.update ω origin t) z origin origin) *
            ((iteratedDeriv k.1 g t : ℝ) : ℂ)‖ ≤
          Ξ * ∫ t : ℝ,
            ‖finiteGreen G hd origin lam (L + 1) (Function.update ω origin t) z origin origin -
              finiteGreen G hd origin lam L (Function.update ω origin t) z origin origin‖ ^
              (s / 2) * smoothBump R₀ t := fun k ↦
    norm_integral_finiteGreen_diff_mul_le G hd origin hlam hHyp.s_pos
      (by linarith [hHyp.s_lt_one]) hR0 (hk_c1 k.1 k.2)
      (hasCompactSupport_iteratedDeriv hg_supp k.1) (hk_supp k.1)
  choose Ξ_fun hΞ_pos hΞ_bound using hk_exists_Xi
  let Ξ_max : ℝ := 1 + ∑ k ∈ (Finset.range (k_cap + 1)).attach,
    Ξ_fun ⟨k.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2)⟩
  have hΞ_max_pos : 0 < Ξ_max := by
    have hs : 0 ≤ ∑ k ∈ (Finset.range (k_cap + 1)).attach,
        Ξ_fun ⟨k.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2)⟩ :=
      Finset.sum_nonneg fun k _ ↦ (hΞ_pos _).le
    linarith
  have hΞ_max_ge : ∀ k : ℕ, ∀ hk : k ≤ k_cap, Ξ_fun ⟨k, hk⟩ ≤ Ξ_max := fun k hk ↦ by
    have hk_mem : k ∈ Finset.range (k_cap + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hle := Finset.single_le_sum (fun j _ ↦
        (hΞ_pos ⟨j.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)⟩).le)
      (Finset.mem_attach (Finset.range (k_cap + 1)) ⟨k, hk_mem⟩)
    dsimp only [Ξ_max]
    linarith
  let I_bump : ℝ := ∫ t : ℝ, smoothBump R₀ t
  have hI_bump_pos : 0 < I_bump := integral_smoothBump_pos hR0.le
  have hI_bump_int : Integrable (smoothBump R₀) volume :=
    (contDiff_smoothBump R₀).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_smoothBump R₀)
  let C_norm : ℝ := max 1 (max I_bump
    (∑ k ∈ Finset.range (m + 1), ∫ t : ℝ, |iteratedDeriv k g t|))
  have hC_norm_ge_one : 1 ≤ C_norm := le_max_left _ _
  have hC_norm_pos : 0 < C_norm := by linarith
  have hC_norm_bump : I_bump ≤ C_norm := (le_max_left _ _).trans (le_max_right _ _)
  have hC_norm_abs : ∀ k ≤ m, ∫ t : ℝ, |iteratedDeriv k g t| ≤ C_norm := fun k hk ↦ by
    have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hle := Finset.single_le_sum (f := fun j : ℕ ↦ ∫ t : ℝ, |iteratedDeriv j g t|)
      (fun j _ ↦ integral_nonneg fun _ ↦ abs_nonneg (iteratedDeriv j g _)) hmem
    exact (hle.trans (le_max_right _ _)).trans (le_max_right _ _)
  have hg_int_eq_one : ∫ t : ℝ, g t = 1 :=
    integral_densityMeasure_univ_one hg_smooth.continuous hg_nn hμ
  have hg_absv_int : ∀ k ≤ m, Integrable (fun t : ℝ ↦ |iteratedDeriv k g t|) volume := fun k hk ↦
    ((hg_smooth.continuous_iteratedDeriv k
        (by exact_mod_cast hk)).abs).integrable_of_hasCompactSupport
      ((hasCompactSupport_iteratedDeriv hg_supp k).comp_left abs_zero)
  let ρ_bump : ℝ → ℝ := normalizedDensity (smoothBump R₀)
  have hρ_bump_prob : IsProbabilityMeasure (densityMeasure ρ_bump) :=
    isProbabilityMeasure_densityMeasure_normalizedDensity hI_bump_int (smoothBump_nonneg R₀)
      hI_bump_pos
  let C_ell : ℝ := lam⁻¹ ^ ℓ * (Ξ_max * C_norm ^ (ℓ + 1) * (2 ^ (ℓ + 1) * C_s))
  have hC_ell_pos : 0 < C_ell := by
    have hCs := hHyp.Cs_pos
    positivity
  refine ⟨C_ell, hC_ell_pos, fun L S hL hS z hzJ hzim ↦ ?_⟩
  let ιL := ↥(ballVertices G origin L)
  let ιL1 := ↥(ballVertices G origin (L + 1))
  let incl : ιL → ιL1 := fun v ↦ ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩
  let G_L : (ιL → ℝ) → ℂ := fun y ↦
    ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam L y) z
        (ballRestriction G origin L (delta B origin)))⟫_ℂ
  let G_L1 : (ιL1 → ℝ) → ℂ := fun x ↦
    ⟪delta B origin, (ballInclusion G origin (L + 1)).toContinuousLinearMap
      (greenOp (finiteAndersonOpOfTuple G hd origin lam (L + 1) x) z
        (ballRestriction G origin (L + 1) (delta B origin)))⟫_ℂ
  have hterm_le' : ∀ α ∈ S,
      ‖∫ x : ιL1 → ℝ, (G_L1 x - G_L (fun v ↦ x (incl v))) *
          ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
          ∂(Measure.pi fun _ ↦ volume)‖ ≤
        Ξ_max * C_norm ^ (ℓ + 1) * (C_s * Real.exp (-((L + 1 : ℝ) *
          (ξ_s / 2 - ((2 * L + 3 : ℝ) / (L + 1 : ℝ)) * Real.log ((K : ℝ) + 1))))) :=
    fun α hα ↦ by
      refine norm_diff_alpha_integral_le G hd hconn origin hHyp hR1 hsupp_g hΞ_max_pos.le
        hC_norm_ge_one hC_norm_bump hC_norm_abs hg_int_eq_one hg_absv_int hI_bump_int
        hρ_bump_prob hL hℓ_le hzJ hzim α fun ω ↦ ?_
      have hk₀_le := hS α hα
      refine (hΞ_bound ⟨siteDerivCount α _, hk₀_le⟩ L ω hzim).trans ?_
      exact mul_le_mul_of_nonneg_right (hΞ_max_ge _ hk₀_le) (integral_nonneg fun t ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (smoothBump_nonneg R₀ t))
  have hcard_S : (S.card : ℝ) ≤
      (2 : ℝ) ^ (ℓ + 1) * ((K : ℝ) + 1) ^ ((L + 2) * (ℓ + 1)) := by
    have hcard_S_le : (S.card : ℝ) ≤ (Fintype.card ιL1 : ℝ) ^ ℓ := by
      have hnat : S.card ≤ (Finset.univ : Finset (Fin ℓ → ιL1)).card := Finset.card_le_univ S
      simpa [Fintype.card_fun, Fintype.card_fin] using (by exact_mod_cast hnat :
        (S.card : ℝ) ≤ ((Finset.univ : Finset (Fin ℓ → ιL1)).card : ℝ))
    have hcard_le : Fintype.card ιL1 ≤ 2 * (K + 1) ^ (L + 2) := by
      simpa [ιL1, Fintype.card_coe] using card_ballVertices_succ_le_two_mul_pow G hd origin L
    have hpow_le : (Fintype.card ιL1 : ℝ) ^ ℓ ≤ ((2 : ℝ) * ((K : ℝ) + 1) ^ (L + 2)) ^ ℓ :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcard_le) ℓ
    calc (S.card : ℝ) ≤ (Fintype.card ιL1 : ℝ) ^ ℓ := hcard_S_le
      _ ≤ ((2 : ℝ) * ((K : ℝ) + 1) ^ (L + 2)) ^ ℓ := hpow_le
      _ = (2 : ℝ) ^ ℓ * ((K : ℝ) + 1) ^ ((L + 2) * ℓ) := by rw [mul_pow, ← pow_mul]
      _ ≤ (2 : ℝ) ^ (ℓ + 1) * ((K : ℝ) + 1) ^ ((L + 2) * (ℓ + 1)) := by
          refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_succ ℓ))
            (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos K)
              (Nat.mul_le_mul_left _ (Nat.le_succ ℓ)))
            (by positivity) (by positivity)
  have hexp_eq : ((K : ℝ) + 1) ^ ((L + 2) * (ℓ + 1)) *
      Real.exp (-((L + 1 : ℝ) *
        (ξ_s / 2 - ((2 * L + 3 : ℝ) / (L + 1 : ℝ)) * Real.log ((K : ℝ) + 1)))) =
      Real.exp (-((L + 1 : ℝ) *
        (ξ_s / 2 - (Real.log ((K : ℝ) + 1) / (L + 1 : ℝ)) *
          ((2 * L + 3 : ℝ) + ((L + 2 : ℝ) * ((ℓ : ℝ) + 1)))))) := by
    have hKpos : 0 < (K : ℝ) + 1 := by positivity
    have hLpos : (L : ℝ) + 1 ≠ 0 := by positivity
    have hpow : ((K : ℝ) + 1) ^ ((L + 2) * (ℓ + 1)) =
        Real.exp (((L + 2 : ℝ) * ((ℓ : ℝ) + 1)) * Real.log ((K : ℝ) + 1)) := by
      rw [← Real.rpow_natCast ((K : ℝ) + 1) ((L + 2) * (ℓ + 1)), Real.rpow_def_of_pos hKpos,
        mul_comm]
      push_cast; rfl
    rw [hpow, ← Real.exp_add]
    congr 1
    field_simp [hLpos]
    ring
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  calc lam⁻¹ ^ ℓ * ‖∑ α ∈ S,
        ∫ x : ιL1 → ℝ, (G_L1 x - G_L (fun v ↦ x (incl v))) *
          ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
          ∂(Measure.pi fun _ ↦ volume)‖
      ≤ lam⁻¹ ^ ℓ * ∑ α ∈ S,
          ‖∫ x : ιL1 → ℝ, (G_L1 x - G_L (fun v ↦ x (incl v))) *
            ∏ v : ιL1, ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
            ∂(Measure.pi fun _ ↦ volume)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (inv_nonneg.mpr hlam.le) _)
    _ ≤ lam⁻¹ ^ ℓ * ∑ _α ∈ S,
          (Ξ_max * C_norm ^ (ℓ + 1) * (C_s * Real.exp (-((L + 1 : ℝ) *
            (ξ_s / 2 - ((2 * L + 3 : ℝ) / (L + 1 : ℝ)) * Real.log ((K : ℝ) + 1)))))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le')
            (pow_nonneg (inv_nonneg.mpr hlam.le) _)
    _ = lam⁻¹ ^ ℓ * ((S.card : ℝ) *
          (Ξ_max * C_norm ^ (ℓ + 1) * (C_s * Real.exp (-((L + 1 : ℝ) *
            (ξ_s / 2 - ((2 * L + 3 : ℝ) / (L + 1 : ℝ)) * Real.log ((K : ℝ) + 1))))))) := by
          simp [nsmul_eq_mul]
    _ ≤ lam⁻¹ ^ ℓ * (((2 : ℝ) ^ (ℓ + 1) * ((K : ℝ) + 1) ^ ((L + 2) * (ℓ + 1))) *
          (Ξ_max * C_norm ^ (ℓ + 1) * (C_s * Real.exp (-((L + 1 : ℝ) *
            (ξ_s / 2 - ((2 * L + 3 : ℝ) / (L + 1 : ℝ)) * Real.log ((K : ℝ) + 1))))))) := by
          gcongr
          exact mul_nonneg (mul_nonneg hΞ_max_pos.le (pow_nonneg hC_norm_pos.le _))
            (mul_nonneg hHyp.Cs_pos.le (Real.exp_pos _).le)
    _ = C_ell * (((K : ℝ) + 1) ^ ((L + 2) * (ℓ + 1)) *
          Real.exp (-((L + 1 : ℝ) *
            (ξ_s / 2 - ((2 * L + 3 : ℝ) / (L + 1 : ℝ)) * Real.log ((K : ℝ) + 1))))) := by
          dsimp only [C_ell]
          ring
    _ = C_ell * Real.exp (-((L + 1 : ℝ) *
          (ξ_s / 2 - (Real.log ((K : ℝ) + 1) / (L + 1 : ℝ)) *
            ((2 * L + 3 : ℝ) + ((L + 2 : ℝ) * ((ℓ : ℝ) + 1)))))) := by
          rw [hexp_eq]

private lemma norm_iteratedDeriv_expectedFiniteGreen_diff_le_core {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1))
    (hconn : G.Connected) (origin : B) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {m p : ℕ} {a b s C_s ξ_s : ℝ}
    (hHyp : AndersonLocalizationHypothesis G hd origin lam μ g m p a b s C_s ξ_s)
    {ℓ : ℕ} (hℓ_le : ℓ ≤ m) (hk_c1 : ∀ k ≤ ℓ, ContDiff ℝ 1 (iteratedDeriv k g)) :
    ∃ C_ell > 0, ∀ L : ℕ, 0 < L → ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im →
      ‖iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ (L + 1)) z -
          iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ L) z‖ ≤
        C_ell * Real.exp (-((L + 1 : ℝ) *
          (ξ_s / 2 - (Real.log ((K : ℝ) + 1) / (L + 1 : ℝ)) *
            ((2 * L + 3 : ℝ) + ((L + 2 : ℝ) * ((ℓ : ℝ) + 1)))))) := by
  obtain ⟨C_ell, hC_ell, hbound⟩ := exists_finset_alpha_sum_diff_le G hd hconn origin hlam hHyp
    hℓ_le hk_c1 (k_cap := ℓ)
  refine ⟨C_ell, hC_ell, fun L hL z hzJ hzim ↦ ?_⟩
  have hlift := lift_finiteGreen_L_to_succ G hd origin hlam hHyp.contDiff_density
    hHyp.compactSupport_density hHyp.nonneg_density hHyp.mu_eq L hℓ_le
    (fun k hk ↦ hk_c1 k (Nat.le_of_lt hk)) hzim
  have hL1 := iteratedDeriv_expectedFiniteGreen_eq G hd origin hlam hHyp.contDiff_density
    hHyp.compactSupport_density hHyp.nonneg_density hHyp.mu_eq (L + 1) hℓ_le hzim
  have hdiff_eq :
      iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ (L + 1)) z -
          iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ L) z =
        ((lam : ℂ)⁻¹) ^ ℓ * ∑ α ∈ (Finset.univ :
            Finset (Fin ℓ → ↥(ballVertices G origin (L + 1)))),
          ∫ x : ↥(ballVertices G origin (L + 1)) → ℝ,
            (⟪delta B origin, (ballInclusion G origin (L + 1)).toContinuousLinearMap
                (greenOp (finiteAndersonOpOfTuple G hd origin lam (L + 1) x) z
                  (ballRestriction G origin (L + 1) (delta B origin)))⟫_ℂ -
              ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
                (greenOp (finiteAndersonOpOfTuple G hd origin lam L
                  (fun v ↦ x ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩)) z
                  (ballRestriction G origin L (delta B origin)))⟫_ℂ) *
              ∏ v : ↥(ballVertices G origin (L + 1)),
                ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
            ∂(Measure.pi fun _ ↦ volume) := by
    rw [hL1, hlift, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    exact integral_diff_alpha_eq_sub G hd origin lam hHyp.contDiff_density
      hHyp.compactSupport_density L hℓ_le hzim α
  rw [hdiff_eq]
  exact hbound L Finset.univ hL (fun α _ ↦ siteDerivCount_le α _) z hzJ hzim

/-- **Proposition 2.6, strict-order form (`ℓ < m`).**
Under `AndersonLocalizationHypothesis` alone (`g ∈ C^m_c`), every derivative of order `ℓ < m` of
the finite-volume resolvent difference decays exponentially in `L` uniformly on
`{Re z ∈ [a, b], Im z > 0}` for `L ≥ 1`. -/
theorem norm_iteratedDeriv_expectedFiniteGreen_diff_le_of_lt {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1))
    (hconn : G.Connected) (origin : B) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {m p : ℕ} {a b s C_s ξ_s : ℝ}
    (hHyp : AndersonLocalizationHypothesis G hd origin lam μ g m p a b s C_s ξ_s)
    {ℓ : ℕ} (hℓ : ℓ < m) :
    ∃ C_ell > 0, ∀ L : ℕ, 0 < L → ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im →
      ‖iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ (L + 1)) z -
          iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ L) z‖ ≤
        C_ell * Real.exp (-((L + 1 : ℝ) *
          (ξ_s / 2 - (Real.log ((K : ℝ) + 1) / (L + 1 : ℝ)) *
            ((2 * L + 3 : ℝ) + ((L + 2 : ℝ) * ((ℓ : ℝ) + 1)))))) :=
  norm_iteratedDeriv_expectedFiniteGreen_diff_le_core G hd hconn origin hlam hHyp hℓ.le
    fun _ hk ↦ contDiff_one_iteratedDeriv hHyp.contDiff_density (by omega)

/-- **Proposition 2.6, full-order form (`ℓ ≤ m`).**
When `g ∈ C^{m + 1}_c(ℝ)` (or `g` has one additional derivative order above `m`), Proposition 2.6
holds for all `0 ≤ ℓ ≤ m`, including `ℓ = m`. -/
theorem norm_iteratedDeriv_expectedFiniteGreen_diff_le {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1))
    (hconn : G.Connected) (origin : B) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {m p : ℕ} {a b s C_s ξ_s : ℝ}
    (hHyp : AndersonLocalizationHypothesis G hd origin lam μ g m p a b s C_s ξ_s)
    (hg_succ : ContDiff ℝ (m + 1 : ℕ) g) {ℓ : ℕ} (hℓ : ℓ ≤ m) :
    ∃ C_ell > 0, ∀ L : ℕ, 0 < L → ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im →
      ‖iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ (L + 1)) z -
          iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ L) z‖ ≤
        C_ell * Real.exp (-((L + 1 : ℝ) *
          (ξ_s / 2 - (Real.log ((K : ℝ) + 1) / (L + 1 : ℝ)) *
            ((2 * L + 3 : ℝ) + ((L + 2 : ℝ) * ((ℓ : ℝ) + 1)))))) :=
  norm_iteratedDeriv_expectedFiniteGreen_diff_le_core G hd hconn origin hlam hHyp hℓ
    fun _ hk ↦ contDiff_one_iteratedDeriv hg_succ (by omega)

end Proposition26

section NonConstDecay

/-- Exponential decay in `L` for `nonConstExpectedGreenTerm` holds for **every** `ℓ ≤ m`
(including `ℓ = m`) under `AndersonLocalizationHypothesis` alone, without requiring
`g ∈ C^{m+1}`. -/
theorem norm_nonConstExpectedGreenTerm_diff_le {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1))
    (hconn : G.Connected) (origin : B) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {m p : ℕ} {a b s C_s ξ_s : ℝ}
    (hHyp : AndersonLocalizationHypothesis G hd origin lam μ g m p a b s C_s ξ_s)
    {ℓ : ℕ} (hℓ : ℓ ≤ m) :
    ∃ C_ell > 0, ∀ L : ℕ, 0 < L → ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im →
      ‖nonConstExpectedGreenTerm G hd origin lam g (L + 1) ℓ z -
          nonConstExpectedGreenTerm G hd origin lam g L ℓ z‖ ≤
        C_ell * Real.exp (-((L + 1 : ℝ) *
          (ξ_s / 2 - (Real.log ((K : ℝ) + 1) / (L + 1 : ℝ)) *
            ((2 * L + 3 : ℝ) + ((L + 2 : ℝ) * ((ℓ : ℝ) + 1)))))) := by
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    refine ⟨1, one_pos, fun L _ z _ _ ↦ ?_⟩
    have h0 : ∀ M : ℕ, nonConstExpectedGreenTerm G hd origin lam g M 0 z = 0 := fun M ↦ by
      rw [nonConstExpectedGreenTerm_def]
      have hempty : ((Finset.univ : Finset (Fin 0 → ↥(ballVertices G origin M))).erase
          (fun _ ↦ ⟨origin, self_mem_ballVertices G origin M⟩)) = ∅ := by
        ext α
        simp [Subsingleton.elim α (fun _ ↦ ⟨origin, self_mem_ballVertices G origin M⟩)]
      rw [hempty, Finset.sum_empty, mul_zero]
    rw [h0 (L + 1), h0 L, sub_zero, norm_zero]
    positivity
  · have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
    obtain ⟨C_ell, hC_ell, hbound⟩ := exists_finset_alpha_sum_diff_le G hd hconn origin hlam hHyp
      hℓ (fun k hk ↦ contDiff_one_iteratedDeriv hHyp.contDiff_density (by omega)) (k_cap := ℓ - 1)
    refine ⟨C_ell, hC_ell, fun L hL z hzJ hzim ↦ ?_⟩
    let v₀ : ↥(ballVertices G origin (L + 1)) :=
      ⟨origin, self_mem_ballVertices G origin (L + 1)⟩
    let S := (Finset.univ : Finset (Fin ℓ → ↥(ballVertices G origin (L + 1)))).erase (fun _ ↦ v₀)
    have hdiff_eq :
        nonConstExpectedGreenTerm G hd origin lam g (L + 1) ℓ z -
            nonConstExpectedGreenTerm G hd origin lam g L ℓ z =
          ((lam : ℂ)⁻¹) ^ ℓ * ∑ α ∈ S,
            ∫ x : ↥(ballVertices G origin (L + 1)) → ℝ,
              (⟪delta B origin, (ballInclusion G origin (L + 1)).toContinuousLinearMap
                  (greenOp (finiteAndersonOpOfTuple G hd origin lam (L + 1) x) z
                    (ballRestriction G origin (L + 1) (delta B origin)))⟫_ℂ -
                ⟪delta B origin, (ballInclusion G origin L).toContinuousLinearMap
                  (greenOp (finiteAndersonOpOfTuple G hd origin lam L
                    (fun v ↦ x ⟨v.1, ballVertices_mono G origin (Nat.le_succ L) v.2⟩)) z
                    (ballRestriction G origin L (delta B origin)))⟫_ℂ) *
                ∏ v : ↥(ballVertices G origin (L + 1)),
                  ((iteratedDeriv (siteDerivCount α v) g (x v) : ℝ) : ℂ)
              ∂(Measure.pi fun _ ↦ volume) := by
      rw [nonConstExpectedGreenTerm_def,
        lift_nonConstExpectedGreenTerm G hd origin hlam hHyp.contDiff_density
          hHyp.compactSupport_density hHyp.nonneg_density hHyp.mu_eq L hℓ hzim,
        ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      exact integral_diff_alpha_eq_sub G hd origin lam hHyp.contDiff_density
        hHyp.compactSupport_density L hℓ hzim α
    have hcap : ∀ α ∈ S, siteDerivCount α v₀ ≤ ℓ - 1 := fun α hα ↦ by
      have hne : α ≠ fun _ ↦ v₀ := (Finset.mem_erase.mp hα).1
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      have hsub : (Finset.univ.filter fun j : Fin ℓ ↦ α j = v₀) ⊆ Finset.univ.erase i :=
        fun j hj ↦ Finset.mem_erase.mpr
          ⟨fun hji ↦ hi (hji ▸ (Finset.mem_filter.mp hj).2), Finset.mem_univ j⟩
      calc siteDerivCount α v₀
          = (Finset.univ.filter fun j : Fin ℓ ↦ α j = v₀).card := siteDerivCount_def α v₀
        _ ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
        _ = ℓ - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i), Fintype.card_fin]
    rw [hdiff_eq]
    exact hbound L S hL hcap z hzJ hzim

end NonConstDecay

end Papers.arxiv_2204_08660
