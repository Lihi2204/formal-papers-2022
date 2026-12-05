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

public import Papers.arxiv_2204_08660.DerivativeDecayBounds
public import Papers.arxiv_2204_08660.StieltjesRegularity
public import Papers.arxiv_2204_08660.TreeLocalization

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Theorem: Smoothness of the Integrated Density of States (Theorem 1.3)

Formalization of Theorem 1.3 of `arXiv:2204.08660` under standard
Lean axioms:
* `im_iteratedDeriv_expectedGreens_bounded`: uniform imaginary-part bound on all complex
  derivatives of order `0 ≤ ℓ ≤ p` of `expectedGreens` on `{Re z ∈ [a, b], Im z > 0}`, proved
  under `AndersonLocalizationHypothesis` alone (without requiring `g ∈ C^{m+1}`) by combining
  Proposition 2.3 at `M = 1`, the volume-independent origin bound
  `im_constOriginExpectedGreenTerm_le`, exponential telescoping of `nonConstExpectedGreenTerm`, and
  finite-to-infinite volume convergence.
* `contDiffOn_ids`: Theorem 1.3,
  `ContDiffOn ℝ p (ids G hd origin lam μ) (Icc a b)`.
* `contDiffOn_derivWithin_ids_and_dosMeasure_eq`: `C^{p-1}` regularity and local Lebesgue-density
  representation of `dosMeasure` on `[a, b]`.
* `contDiffOn_ids_of_high_disorder` and `exists_regularTree_ids_contDiffOn`: high-disorder
  corollary (combining Remark 1.2 and Theorem 1.3) and concrete joint non-vacuity on
  `SimpleGraph.regularTree (K + 1)`.

## Source correspondence

* Section 1 of `main.tex`, Theorem 1.3.
* Section 2 of `main.tex`, proof of Theorem 1.3.

## Formalization Notes

* The proof of Theorem 1.3 bypasses the `ℓ = m` regularity gap in Proposition 2.6 by splitting
  off `constOriginExpectedGreenTerm`
  (`im_constOriginExpectedGreenTerm_le`) and telescoping only `nonConstExpectedGreenTerm` from
  `L = 1` to `∞`; Theorem 1.3 holds unconditionally under Hypothesis 1.1. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_08660

open MeasureTheory Complex Filter Set Topology
open scoped ENNReal InnerProductSpace Real

section MainTheorem

private lemma iteratedDeriv_eq_of_eqOn_open {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f g : 𝕜 → E} {s : Set 𝕜} (hs : IsOpen s) (hfg : Set.EqOn f g s) :
    ∀ (n : ℕ), ∀ z ∈ s, iteratedDeriv n f z = iteratedDeriv n g z
  | 0, z, hz => by simpa [iteratedDeriv_zero] using hfg hz
  | n + 1, z, hz => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    refine Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hs.mem_nhds hz) ?_)
    exact fun w hw ↦ iteratedDeriv_eq_of_eqOn_open hs hfg n w hw

private lemma im_iteratedDeriv_expectedGreens_bounded_single {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1))
    (hconn : G.Connected) (origin : B) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} {m p : ℕ} {a b s C_s ξ_s : ℝ}
    (hHyp : AndersonLocalizationHypothesis G hd origin lam μ g m p a b s C_s ξ_s)
    {ℓ : ℕ} (hℓ : ℓ ≤ p) :
    ∃ C_ell > 0, ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im →
      |(iteratedDeriv ℓ (expectedGreens G hd origin lam μ) z).im| ≤ C_ell := by
  have hℓ_m : ℓ ≤ m := hℓ.trans hHyp.p_le_m
  obtain ⟨R₀, _, _, hsupp⟩ := hHyp.exists_support_bound
  obtain ⟨C_1, hC_1_pos, hbox_1⟩ := im_iteratedDeriv_expectedFiniteGreen_bounded G hd origin hlam
    hHyp.contDiff_density hHyp.compactSupport_density hHyp.nonneg_density hHyp.mu_eq 1 hHyp.p_le_m
  obtain ⟨C_0, hC_0_pos, hconst_im⟩ := im_constOriginExpectedGreenTerm_le G hd origin hlam
    hHyp.contDiff_density hHyp.compactSupport_density hHyp.nonneg_density hHyp.mu_eq hℓ_m
  obtain ⟨C_diff, hC_diff_pos, hnonconst_diff⟩ := norm_nonConstExpectedGreenTerm_diff_le G hd hconn
    origin hlam hHyp hℓ_m
  let δ : ℝ := ξ_s / 2 - Real.log ((K : ℝ) + 1) * (3 + (p : ℝ))
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith [hHyp.xi_gt]
  let q : ℝ := Real.exp (-δ)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt_one : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
  let C_geom : ℝ := C_diff * ((K : ℝ) + 1) ^ (p + 2)
  let C_tot : ℝ := C_0 + (C_1 + C_0) + C_geom * (1 - q)⁻¹
  have hC_geom_nn : 0 ≤ C_geom := by positivity
  have hC_tot_pos : 0 < C_tot := by positivity
  have hexp_bound : ∀ L : ℕ, 0 < L →
      Real.exp (-((L + 1 : ℝ) *
        (ξ_s / 2 - (Real.log ((K : ℝ) + 1) / (L + 1 : ℝ)) *
          ((2 * L + 3 : ℝ) + ((L + 2 : ℝ) * ((ℓ : ℝ) + 1)))))) ≤
        ((K : ℝ) + 1) ^ (p + 2) * q ^ (L + 1) := fun L _ ↦ by
    have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hlog_nn : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos K)
    have hℓp : (ℓ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hℓ
    have hrewrite :
        -((L + 1 : ℝ) * (ξ_s / 2 - (Real.log ((K : ℝ) + 1) / (L + 1 : ℝ)) *
          ((2 * L + 3 : ℝ) + ((L + 2 : ℝ) * ((ℓ : ℝ) + 1))))) =
          -((L + 1 : ℝ) * (ξ_s / 2 - Real.log ((K : ℝ) + 1) * (3 + (ℓ : ℝ)))) +
            Real.log ((K : ℝ) + 1) * ((ℓ : ℝ) + 2) := by
      field_simp [hL1_pos.ne']
      ring
    have hle_exp :
        -((L + 1 : ℝ) * (ξ_s / 2 - Real.log ((K : ℝ) + 1) * (3 + (ℓ : ℝ)))) +
            Real.log ((K : ℝ) + 1) * ((ℓ : ℝ) + 2) ≤
          -((L + 1 : ℝ) * δ) + Real.log ((K : ℝ) + 1) * ((p : ℝ) + 2) := by
      have h1 : Real.log ((K : ℝ) + 1) * (3 + (ℓ : ℝ)) ≤ Real.log ((K : ℝ) + 1) * (3 + (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hlog_nn
      have h2 : δ ≤ ξ_s / 2 - Real.log ((K : ℝ) + 1) * (3 + (ℓ : ℝ)) := by
        dsimp only [δ]; linarith
      have h3 : (L + 1 : ℝ) * δ ≤
          (L + 1 : ℝ) * (ξ_s / 2 - Real.log ((K : ℝ) + 1) * (3 + (ℓ : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 hL1_pos.le
      have h4 : Real.log ((K : ℝ) + 1) * ((ℓ : ℝ) + 2) ≤ Real.log ((K : ℝ) + 1) * ((p : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hlog_nn
      linarith
    have hq_pow : Real.exp (-((L + 1 : ℝ) * δ)) = q ^ (L + 1) := by
      dsimp only [q]
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    have hK_pow : Real.exp (Real.log ((K : ℝ) + 1) * ((p : ℝ) + 2)) =
        ((K : ℝ) + 1) ^ (p + 2) := by
      rw [mul_comm, show ((p : ℝ) + 2) = (((p + 2 : ℕ) : ℝ)) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log hK_pos]
    calc Real.exp (-((L + 1 : ℝ) * (ξ_s / 2 - (Real.log ((K : ℝ) + 1) / (L + 1 : ℝ)) *
            ((2 * L + 3 : ℝ) + ((L + 2 : ℝ) * ((ℓ : ℝ) + 1))))))
        = Real.exp (-((L + 1 : ℝ) * (ξ_s / 2 - Real.log ((K : ℝ) + 1) * (3 + (ℓ : ℝ)))) +
            Real.log ((K : ℝ) + 1) * ((ℓ : ℝ) + 2)) := by rw [hrewrite]
      _ ≤ Real.exp (-((L + 1 : ℝ) * δ) + Real.log ((K : ℝ) + 1) * ((p : ℝ) + 2)) :=
          Real.exp_le_exp.mpr hle_exp
      _ = Real.exp (-((L + 1 : ℝ) * δ)) *
            Real.exp (Real.log ((K : ℝ) + 1) * ((p : ℝ) + 2)) := Real.exp_add _ _
      _ = ((K : ℝ) + 1) ^ (p + 2) * q ^ (L + 1) := by rw [hq_pow, hK_pow, mul_comm]
  refine ⟨C_tot, hC_tot_pos, fun z hzJ hzim ↦ ?_⟩
  have hstep_q : ∀ L : ℕ, 0 < L →
      ‖nonConstExpectedGreenTerm G hd origin lam g (L + 1) ℓ z -
          nonConstExpectedGreenTerm G hd origin lam g L ℓ z‖ ≤
        C_geom * q ^ (L + 1) := fun L hL ↦ by
    calc ‖nonConstExpectedGreenTerm G hd origin lam g (L + 1) ℓ z -
            nonConstExpectedGreenTerm G hd origin lam g L ℓ z‖
        ≤ C_diff * Real.exp (-((L + 1 : ℝ) * (ξ_s / 2 - (Real.log ((K : ℝ) + 1) / (L + 1 : ℝ)) *
            ((2 * L + 3 : ℝ) + ((L + 2 : ℝ) * ((ℓ : ℝ) + 1)))))) :=
          hnonconst_diff L hL z hzJ hzim
      _ ≤ C_diff * (((K : ℝ) + 1) ^ (p + 2) * q ^ (L + 1)) :=
          mul_le_mul_of_nonneg_left (hexp_bound L hL) hC_diff_pos.le
      _ = C_geom * q ^ (L + 1) := by dsimp only [C_geom]; ring
  have htele : ∀ k : ℕ,
      ‖nonConstExpectedGreenTerm G hd origin lam g (k + 1) ℓ z -
          nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z‖ ≤
        C_geom * ∑ i ∈ Finset.range k, q ^ (i + 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have htri :
          ‖nonConstExpectedGreenTerm G hd origin lam g (k + 2) ℓ z -
              nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z‖ ≤
            ‖nonConstExpectedGreenTerm G hd origin lam g (k + 2) ℓ z -
                nonConstExpectedGreenTerm G hd origin lam g (k + 1) ℓ z‖ +
              ‖nonConstExpectedGreenTerm G hd origin lam g (k + 1) ℓ z -
                  nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z‖ := by
        simpa [sub_eq_add_neg, add_assoc] using norm_add_le
          (nonConstExpectedGreenTerm G hd origin lam g (k + 2) ℓ z -
            nonConstExpectedGreenTerm G hd origin lam g (k + 1) ℓ z)
          (nonConstExpectedGreenTerm G hd origin lam g (k + 1) ℓ z -
            nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z)
      have hstep := hstep_q (k + 1) (Nat.succ_pos k)
      calc ‖nonConstExpectedGreenTerm G hd origin lam g (k + 2) ℓ z -
              nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z‖
          ≤ C_geom * q ^ (k + 2) + C_geom * ∑ i ∈ Finset.range k, q ^ (i + 2) :=
            htri.trans (add_le_add hstep ih)
        _ = C_geom * ∑ i ∈ Finset.range (k + 1), q ^ (i + 2) := by
            rw [Finset.sum_range_succ]; ring
  have hgeom_le : ∀ k : ℕ, ∑ i ∈ Finset.range k, q ^ (i + 2) ≤ (1 - q)⁻¹ := fun k ↦ by
    have hpow_le : ∑ i ∈ Finset.range k, q ^ (i + 2) ≤ ∑ i ∈ Finset.range k, q ^ i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [add_comm i 2, pow_add]
      calc q ^ 2 * q ^ i ≤ 1 * q ^ i := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq_pos.le _)
            have hq2 : q ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hq_pos.le hq_lt_one.le 2
            simpa using hq2
        _ = q ^ i := one_mul _
    have hsum_eq : ∑ i ∈ Finset.range k, q ^ i = (1 - q ^ k) / (1 - q) := by
      rw [geom_sum_eq hq_lt_one.ne k]
      have h1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq_lt_one.ne
      have h2 : 1 - q ≠ 0 := h1mq_pos.ne'
      field_simp [h1, h2]
      ring
    have hdiv_le : (1 - q ^ k) / (1 - q) ≤ 1 / (1 - q) :=
      div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq_pos.le k)) h1mq_pos.le
    calc ∑ i ∈ Finset.range k, q ^ (i + 2)
        ≤ ∑ i ∈ Finset.range k, q ^ i := hpow_le
      _ = (1 - q ^ k) / (1 - q) := hsum_eq
      _ ≤ 1 / (1 - q) := hdiv_le
      _ = (1 - q)⁻¹ := one_div _
  have hnonconst_1 : |(nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z).im| ≤ C_1 + C_0 := by
    have hdec := iteratedDeriv_expectedFiniteGreen_eq_add_nonConst G hd origin hlam
      hHyp.contDiff_density hHyp.compactSupport_density hHyp.nonneg_density hHyp.mu_eq
      1 hℓ_m hzim
    have hnc_eq : nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z =
        iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ 1) z -
          constOriginExpectedGreenTerm G hd origin lam g 1 ℓ z := by
      linear_combination -hdec
    rw [hnc_eq, Complex.sub_im]
    exact (abs_sub _ _).trans (add_le_add (hbox_1 ℓ hℓ z hzim) (hconst_im 1 z hzim))
  have hfinite_bound : ∀ k : ℕ,
      |(iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ (k + 1)) z).im| ≤ C_tot := by
    intro k
    have hdec := iteratedDeriv_expectedFiniteGreen_eq_add_nonConst G hd origin hlam
      hHyp.contDiff_density hHyp.compactSupport_density hHyp.nonneg_density hHyp.mu_eq
      (k + 1) hℓ_m hzim
    have him_eq : (iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ (k + 1)) z).im =
        (constOriginExpectedGreenTerm G hd origin lam g (k + 1) ℓ z).im +
          (nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z).im +
            (nonConstExpectedGreenTerm G hd origin lam g (k + 1) ℓ z -
              nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z).im := by
      rw [hdec, Complex.add_im, Complex.sub_im]
      ring
    have htail_im :
        |(nonConstExpectedGreenTerm G hd origin lam g (k + 1) ℓ z -
            nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z).im| ≤
          C_geom * (1 - q)⁻¹ := by
      calc |(nonConstExpectedGreenTerm G hd origin lam g (k + 1) ℓ z -
              nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z).im|
          ≤ ‖nonConstExpectedGreenTerm G hd origin lam g (k + 1) ℓ z -
              nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z‖ :=
            Complex.abs_im_le_norm _
        _ ≤ C_geom * ∑ i ∈ Finset.range k, q ^ (i + 2) := htele k
        _ ≤ C_geom * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left (hgeom_le k) hC_geom_nn
    rw [him_eq]
    calc |(constOriginExpectedGreenTerm G hd origin lam g (k + 1) ℓ z).im +
            (nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z).im +
              (nonConstExpectedGreenTerm G hd origin lam g (k + 1) ℓ z -
                nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z).im|
        ≤ |(constOriginExpectedGreenTerm G hd origin lam g (k + 1) ℓ z).im +
              (nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z).im| +
            |(nonConstExpectedGreenTerm G hd origin lam g (k + 1) ℓ z -
                nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z).im| := abs_add_le _ _
      _ ≤ (|(constOriginExpectedGreenTerm G hd origin lam g (k + 1) ℓ z).im| +
              |(nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z).im|) +
            |(nonConstExpectedGreenTerm G hd origin lam g (k + 1) ℓ z -
                nonConstExpectedGreenTerm G hd origin lam g 1 ℓ z).im| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (C_0 + (C_1 + C_0)) + C_geom * (1 - q)⁻¹ :=
          add_le_add (add_le_add (hconst_im (k + 1) z hzim) hnonconst_1) htail_im
      _ = C_tot := rfl
  have htend := tendsto_iteratedDeriv_expectedFiniteGreen G hd hconn origin lam hsupp ℓ hzim
  have htend_shift := (htend.comp (tendsto_add_atTop_nat 1))
  have htend_abs :
      Tendsto (fun k : ℕ ↦
        |(iteratedDeriv ℓ (expectedFiniteGreen G hd origin lam μ (k + 1)) z).im|)
        atTop (𝓝 |(iteratedDeriv ℓ (expectedGreens G hd origin lam μ) z).im|) :=
    ((continuous_abs.comp Complex.continuous_im).tendsto _).comp htend_shift
  exact le_of_tendsto htend_abs (Eventually.of_forall hfinite_bound)

/-- Uniform imaginary-part bound on `{Re z ∈ [a, b], Im z > 0}` for all derivatives of order
`0 ≤ ℓ ≤ p` of the infinite-volume expected Green's function `expectedGreens`, under
`AndersonLocalizationHypothesis` alone. -/
theorem im_iteratedDeriv_expectedGreens_bounded {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected)
    (origin : B) {lam : ℝ} (hlam : 0 < lam) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} {m p : ℕ} {a b s C_s ξ_s : ℝ}
    (hHyp : AndersonLocalizationHypothesis G hd origin lam μ g m p a b s C_s ξ_s) :
    ∃ C > 0, ∀ ℓ ≤ p, ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im →
      |(iteratedDeriv ℓ (expectedGreens G hd origin lam μ) z).im| ≤ C := by
  have hsingle : ∀ ℓ : {ℓ : ℕ // ℓ ≤ p},
      ∃ C_ell > 0, ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im →
        |(iteratedDeriv ℓ.1 (expectedGreens G hd origin lam μ) z).im| ≤ C_ell :=
    fun ℓ ↦ im_iteratedDeriv_expectedGreens_bounded_single G hd hconn origin hlam hHyp ℓ.2
  choose C_fun hC_pos hC_bound using hsingle
  let C : ℝ := 1 + ∑ ℓ ∈ (Finset.range (p + 1)).attach,
    C_fun ⟨ℓ.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp ℓ.2)⟩
  have hC_pos_tot : 0 < C := by
    have hs : 0 ≤ ∑ ℓ ∈ (Finset.range (p + 1)).attach,
        C_fun ⟨ℓ.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp ℓ.2)⟩ :=
      Finset.sum_nonneg fun ℓ _ ↦ (hC_pos _).le
    linarith
  refine ⟨C, hC_pos_tot, fun ℓ hℓ z hzJ hzim ↦ ?_⟩
  have hmem : ℓ ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ)
  have hle := Finset.single_le_sum (fun j _ ↦
      (hC_pos ⟨j.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)⟩).le)
    (Finset.mem_attach (Finset.range (p + 1)) ⟨ℓ, hmem⟩)
  refine (hC_bound ⟨ℓ, hℓ⟩ z hzJ hzim).trans ?_
  dsimp only [C]
  linarith

/-- Under `AndersonLocalizationHypothesis`, the integrated density of states
`ids G hd origin lam μ` is `p`-times continuously differentiable on `[a, b]`. -/
theorem contDiffOn_ids {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected) (origin : B)
    {lam : ℝ} (hlam : 0 < lam) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} {m p : ℕ} {a b s C_s ξ_s : ℝ}
    (hHyp : AndersonLocalizationHypothesis G hd origin lam μ g m p a b s C_s ξ_s) :
    ContDiffOn ℝ p (ids G hd origin lam μ) (Set.Icc a b) := by
  have := countable_of_connected_locallyFinite G hconn
  have := isProbabilityMeasure_dosMeasure G hd hconn origin lam μ
  obtain ⟨R₀, _, _, hsupp⟩ := hHyp.exists_support_bound
  obtain ⟨C, _, hC_bound⟩ := im_iteratedDeriv_expectedGreens_bounded G hd hconn origin hlam hHyp
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have heq : Set.EqOn (resolventTransform (dosMeasure G hd origin lam μ))
      (expectedGreens G hd origin lam μ) {z : ℂ | 0 < z.im} := fun z hz ↦
    (expectedGreens_eq_resolventTransform_dosMeasure G hd hconn origin lam hsupp
      (ne_of_gt hz)).symm
  have hrt_bound : ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im →
      |(iteratedDeriv p (resolventTransform (dosMeasure G hd origin lam μ)) z).im| ≤ C :=
    fun z hzJ hzim ↦ by
      rw [iteratedDeriv_eq_of_eqOn_open hopen heq p z hzim]
      exact hC_bound p le_rfl z hzJ hzim
  have hids_eq : ids G hd origin lam μ =
      fun E : ℝ ↦ (dosMeasure G hd origin lam μ).real (Set.Iic E) :=
    funext fun E ↦ ids_def G hd origin lam μ E
  rw [hids_eq]
  exact cdf_contDiffOn_of_im_iteratedDeriv_bounded hHyp.interval_lt hHyp.one_le_p hrt_bound

/-- Density-of-states smoothness corollary: on `[a, b]`, `ρ := derivWithin (ids ...) (Icc a b)`
is `C^{p-1}([a, b])`, nonnegative, and represents `dosMeasure` via
`ν((a, E]) = ∫ t in a..E, ρ(t) dt`. -/
theorem contDiffOn_derivWithin_ids_and_dosMeasure_eq {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected)
    (origin : B) {lam : ℝ} (hlam : 0 < lam) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} {m p : ℕ} {a b s C_s ξ_s : ℝ}
    (hHyp : AndersonLocalizationHypothesis G hd origin lam μ g m p a b s C_s ξ_s) :
    let ρ : ℝ → ℝ := derivWithin (ids G hd origin lam μ) (Set.Icc a b)
    ContDiffOn ℝ (p - 1) ρ (Set.Icc a b) ∧
      (∀ E ∈ Set.Icc a b, 0 ≤ ρ E) ∧
      (∀ E ∈ Set.Icc a b,
        (dosMeasure G hd origin lam μ).real (Set.Ioc a E) = ∫ t in a..E, ρ t) := by
  intro ρ
  have := countable_of_connected_locallyFinite G hconn
  have := isProbabilityMeasure_dosMeasure G hd hconn origin lam μ
  have hcd : ContDiffOn ℝ p (ids G hd origin lam μ) (Set.Icc a b) :=
    contDiffOn_ids G hd hconn origin hlam hHyp
  have huniq : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hHyp.interval_lt
  have hcd_one : ContDiffOn ℝ 1 (ids G hd origin lam μ) (Set.Icc a b) :=
    hcd.of_le (by exact_mod_cast hHyp.one_le_p)
  have hcd_deriv : ContDiffOn ℝ (p - 1) ρ (Set.Icc a b) := by
    have hle : ((p : WithTop ℕ∞) - 1) + 1 ≤ (p : WithTop ℕ∞) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hHyp.one_le_p
      have hsub : (k : WithTop ℕ∞) = ((k + 1 : ℕ) : WithTop ℕ∞) - 1 := by
        have hcoe : ((k : ℕ∞) + 1) - 1 = (k : ℕ∞) := by
          rw [← Nat.cast_one, ← Nat.cast_add]
          exact_mod_cast Nat.add_sub_cancel k 1
        calc (k : WithTop ℕ∞) = ((k : ℕ∞) : WithTop ℕ∞) := rfl
          _ = (((k : ℕ∞) + 1 - 1 : ℕ∞) : WithTop ℕ∞) := by rw [hcoe]
          _ = (((k : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) - ((1 : ℕ∞) : WithTop ℕ∞) :=
              WithTop.coe_sub
          _ = ((k + 1 : ℕ) : WithTop ℕ∞) - 1 := by
              rw [WithTop.coe_add, WithTop.coe_one, WithTop.coe_natCast, Nat.cast_add,
                Nat.cast_one]
      rw [← hsub, Nat.cast_add, Nat.cast_one]
    exact hcd.derivWithin huniq hle
  have hmono : Monotone (ids G hd origin lam μ) := fun x y hxy ↦ by
    rw [ids_def, ids_def]
    exact measureReal_mono (Set.Iic_subset_Iic.mpr hxy)
  have hderiv_nn : ∀ E ∈ Set.Icc a b, 0 ≤ ρ E := fun E _ ↦
    (hmono.monotoneOn (Set.Icc a b)).derivWithin_nonneg
  have hftc : ∀ E ∈ Set.Icc a b,
      (dosMeasure G hd origin lam μ).real (Set.Ioc a E) = ∫ t in a..E, ρ t := fun E hE ↦ by
    have hsub_union : Set.Iic a ∪ Set.Ioc a E = Set.Iic E := Set.Iic_union_Ioc_eq_Iic hE.1
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a E) := Set.Iic_disjoint_Ioc le_rfl
    have hmeas_union : (dosMeasure G hd origin lam μ).real (Set.Iic E) =
        (dosMeasure G hd origin lam μ).real (Set.Iic a) +
          (dosMeasure G hd origin lam μ).real (Set.Ioc a E) := by
      rw [← hsub_union]
      exact measureReal_union hdisj measurableSet_Ioc
    have hioc_eq : (dosMeasure G hd origin lam μ).real (Set.Ioc a E) =
        ids G hd origin lam μ E - ids G hd origin lam μ a := by
      rw [ids_def, ids_def]
      linarith
    have hint_eq : ∫ t in a..E, ρ t = ids G hd origin lam μ E - ids G hd origin lam μ a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hE.1
        (hcd_one.continuousOn.mono (Set.Icc_subset_Icc_right hE.2))
        (fun t ht ↦ ((hcd_one.differentiableOn one_ne_zero t
          ⟨ht.1.le, ht.2.le.trans hE.2⟩).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds ht.1 (ht.2.trans_le hE.2)))
        ((Set.uIcc_of_le hE.1 ▸ hcd_deriv.continuousOn.mono
          (Set.Icc_subset_Icc_right hE.2)).intervalIntegrable)
    rw [hioc_eq, hint_eq]
  exact ⟨hcd_deriv, hderiv_nn, hftc⟩

/-- High-disorder smoothness of the integrated density of states: for any Bethe lattice `G` of
connectivity `K`, any compactly supported nonnegative probability density `g ∈ C^m_c(ℝ)`, any
`1 ≤ p ≤ m`, and any nondegenerate compact interval `[a, b]`, there exists a disorder threshold
`lam₀ > 0` such that `ids` is `C^p` on `[a, b]` for all `lam ≥ lam₀`. -/
theorem contDiffOn_ids_of_high_disorder {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} {origin : B} (hB : IsBetheLattice G K origin)
    {g : ℝ → ℝ} {m p : ℕ} (hg_smooth : ContDiff ℝ m g) (hg_supp : HasCompactSupport g)
    (hg_nonneg : ∀ x : ℝ, 0 ≤ g x) (hg_int : ∫ x : ℝ, g x = 1)
    (hp1 : 1 ≤ p) (hpm : p ≤ m) {a b : ℝ} (hab : a < b) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀,
      let _ : IsProbabilityMeasure (densityMeasure g) :=
        isProbabilityMeasure_densityMeasure
          (hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp) hg_nonneg hg_int
      ContDiffOn ℝ p (ids G hB.isRegular origin lam (densityMeasure g)) (Set.Icc a b) := by
  let ξ_s : ℝ := 2 * Real.log ((K : ℝ) + 1) * (3 + (p : ℝ)) + 1
  have hξ_s : 2 * Real.log ((K : ℝ) + 1) * (3 + (p : ℝ)) < ξ_s := lt_add_one _
  obtain ⟨lam₀, hlam₀, hHyp⟩ := andersonLocalizationHypothesis_of_high_disorder G hB hg_smooth
    hg_supp hg_nonneg hg_int hp1 hpm hab (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hξ_s
  refine ⟨lam₀, hlam₀, fun lam hlam ↦ ?_⟩
  have _ : IsProbabilityMeasure (densityMeasure g) :=
    isProbabilityMeasure_densityMeasure
      (hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp) hg_nonneg hg_int
  exact contDiffOn_ids G hB.isRegular hB.isTree.connected origin (hlam₀.trans_le hlam)
    (hHyp lam hlam)

/-- Joint non-vacuity and non-trivial `C^p` IDS on `SimpleGraph.regularTree (K + 1)`: for every
`K ≥ 1` and `1 ≤ p ≤ m`, there exist concrete `(lam, R, g, μ, s, C_s, ξ_s)` satisfying
`AndersonLocalizationHypothesis` on `[-R, R]` such that `ids` is `C^p` on `[-R, R]` and strictly
increases from `0` at `-R` to `1` at `R`. -/
theorem exists_regularTree_ids_contDiffOn {K m p : ℕ} (hK : 1 ≤ K) (hp1 : 1 ≤ p) (hpm : p ≤ m) :
    ∃ (lam R : ℝ) (g : ℝ → ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (s C_s ξ_s : ℝ),
      0 < lam ∧ 0 < R ∧
      AndersonLocalizationHypothesis (SimpleGraph.regularTree (K + 1))
        (isBetheLattice_regularTree hK).isRegular (SimpleGraph.reducedTreeRoot (K + 1)) lam
        μ g m p (-R) R s C_s ξ_s ∧
      ContDiffOn ℝ p (ids (SimpleGraph.regularTree (K + 1))
        (isBetheLattice_regularTree hK).isRegular (SimpleGraph.reducedTreeRoot (K + 1)) lam μ)
        (Set.Icc (-R) R) ∧
      ids (SimpleGraph.regularTree (K + 1)) (isBetheLattice_regularTree hK).isRegular
        (SimpleGraph.reducedTreeRoot (K + 1)) lam μ (-R) = 0 ∧
      ids (SimpleGraph.regularTree (K + 1)) (isBetheLattice_regularTree hK).isRegular
        (SimpleGraph.reducedTreeRoot (K + 1)) lam μ R = 1 ∧
      ids (SimpleGraph.regularTree (K + 1)) (isBetheLattice_regularTree hK).isRegular
        (SimpleGraph.reducedTreeRoot (K + 1)) lam μ (-R) <
        ids (SimpleGraph.regularTree (K + 1)) (isBetheLattice_regularTree hK).isRegular
          (SimpleGraph.reducedTreeRoot (K + 1)) lam μ R := by
  obtain ⟨lam, R, g, μ, hprob, s, C_s, ξ_s, hlam, hR, hHyp, h0, h1, hlt⟩ :=
    exists_regularTree_nonvacuous hK hp1 hpm
  have hcd : ContDiffOn ℝ p (ids (SimpleGraph.regularTree (K + 1))
      (isBetheLattice_regularTree hK).isRegular (SimpleGraph.reducedTreeRoot (K + 1)) lam μ)
      (Set.Icc (-R) R) :=
    contDiffOn_ids (SimpleGraph.regularTree (K + 1)) (isBetheLattice_regularTree hK).isRegular
      (isBetheLattice_regularTree hK).isTree.connected (SimpleGraph.reducedTreeRoot (K + 1))
      hlam hHyp
  exact ⟨lam, R, g, μ, hprob, s, C_s, ξ_s, hlam, hR, hHyp, hcd, h0, h1, hlt⟩

end MainTheorem

end Papers.arxiv_2204_08660
