module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Manzano, Daniele Musso, Álvaro
   Leitao, "Real Quantum Amplitude Estimation", arXiv:2204.13641,
   https://arxiv.org/abs/2204.13641. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13641.Bounds
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Correctness (Theorem 3.1 Item 5), Unified Theorem 3.1, Appendix C, and Witnesses

This module completes the formalization of Manzano–Musso–Leitao, *Real Quantum Amplitude
Estimation* (`arXiv:2204.13641`):

## Main results

* `Papers.arxiv_2204_13641.bernoulli_empFreq_hoeffding` and
  `Papers.arxiv_2204_13641.firstShot_empDiff_hoeffding`: Hoeffding concentration bounds for
  Bernoulli sampling and paired/simultaneous first-iteration sampling, instantiated directly from
  `Cslib.Probability.PMF` (`CslibFrontier.Probability.Concentration`).
* `Papers.arxiv_2204_13641.rqaePMF_correctness` and
  `Papers.arxiv_2204_13641.rqaePMF_amplitude_error_prob_lt`: Proposition 5 (`eq:master_equation`,
  `eq:initial_problem`, Appendix A.5), proving `ℙ[a ∉ [a_I^min, a_I^max]] < γ` and
  `ℙ[|a - a_I| > ε] < γ` via an adaptive `PMF.bind` union bound.
* `Papers.arxiv_2204_13641.theorem_properties`: unified statement of Theorem 3.1
  (`the:properties`, items 1–6) under standard Lean axioms.
* `Papers.arxiv_2204_13641.prob_bounds_case1`–`prob_bounds_case4` and
  `Papers.arxiv_2204_13641.prob_bounds_of_amplitude_bounds`: Appendix C
  (`sec:probability_vs_amplitude`, `main.tex:1239–1266`).
* `Papers.arxiv_2204_13641.nonvacuity_theorem_properties`: unconditional non-degenerate witness
  instantiating `theorem_properties` on `qubitShiftedOracle (1 / 4)` with benchmark parameters
  `(q, ε, γ) = (2, 1/100, 1/20)`.
* `Papers.arxiv_2204_13641.counterexample_maxIter_lt_one`,
  `Papers.arxiv_2204_13641.counterexample_capped_ratio_lt_q`, and
  `Papers.arxiv_2204_13641.counterexample_open_interval_endpoint`: compiling witnesses for the
  clarified hypotheses documented in `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2204_13641

open Real
open scoped ENNReal

/-! ### Hoeffding Concentration Bounds via `Cslib.Probability.PMF` -/

/-- **Two-sided Hoeffding bound for Bernoulli empirical frequency** (`main.tex:991`), proved via
`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`:
for `N` independent `bernoulliPMF p hp` shots and any `εp ≥ 0`,
`ℙ[|p̂ - p| ≥ εp] ≤ 2 exp (-2 N εp²)`. -/
theorem bernoulli_empFreq_hoeffding {N : ℕ} {p εp : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ εp) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin N => bernoulliPMF p hp)).toOuterMeasure
        {ω | εp ≤ |empFreq ω - p|}).toReal ≤
      2 * Real.exp (-2 * (N : ℝ) * εp ^ 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hle1 : ((Cslib.Probability.PMF.pi (fun _ : Fin 0 => bernoulliPMF p hp)).toOuterMeasure
        {ω | εp ≤ |empFreq ω - p|}).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
    linarith
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hconc := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
      (p := fun _ : Fin N => bernoulliPMF p hp)
      (score := fun _ b => if b then (1 : ℝ) else 0)
      (fun _ b _ => by cases b <;> simp) hε
    simp only [Fintype.card_fin, sum_bernoulliPMF_indicator p hp, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hconc
    have hevent :
        {ω : Fin N → Bool | εp ≤ |empFreq ω - p|} =
          {ω : Fin N → Bool | (N : ℝ) * εp ≤
            |(∑ i : Fin N, if ω i then (1 : ℝ) else 0) - (N : ℝ) * p|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, empFreq_eq]
      have hfactor :
          (∑ i : Fin N, if ω i then (1 : ℝ) else 0) - (N : ℝ) * p =
            (N : ℝ) * ((∑ i : Fin N, if ω i then (1 : ℝ) else 0) / (N : ℝ) - p) := by
        field_simp
      rw [hfactor, abs_mul, abs_of_pos hNpos]
      exact (mul_le_mul_iff_right₀ hNpos).symm
    rw [hevent]
    exact hconc

/-- **Two-sided Hoeffding bound for paired or simultaneous first-iteration measurements**:
for ANY joint single-shot distribution `dist : PMF (Bool × Bool)` whose signed indicator
`s(b₁, b₂) = 1_{b₁} - 1_{b₂} ∈ [-1, 1]` has mean `pSum - pDiff` (covering both independent
measurements `firstShotPMF` and simultaneous Hadamard-test measurements from Appendix B),
`ℙ[|(p̂_sum - p̂_diff) - (p_sum - p_diff)| ≥ 2 εp] ≤ 2 exp (-2 N εp²)`. -/
theorem firstShot_empDiff_hoeffding {N : ℕ} (dist : PMF (Bool × Bool))
    {pSum pDiff εp : ℝ} (hε : 0 ≤ εp)
    (hmean : ∑ x : Bool × Bool, (dist x).toReal *
      ((if x.1 then (1 : ℝ) else 0) - (if x.2 then (1 : ℝ) else 0)) = pSum - pDiff) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin N => dist)).toOuterMeasure
        {ω | 2 * εp ≤ |(empFreq (fun j => (ω j).1) - empFreq (fun j => (ω j).2)) -
          (pSum - pDiff)|}).toReal ≤
      2 * Real.exp (-2 * (N : ℝ) * εp ^ 2) := by
  let s : Bool × Bool → ℝ := fun x => (if x.1 then (1 : ℝ) else 0) - (if x.2 then (1 : ℝ) else 0)
  have hs : ∀ x : Bool × Bool, |s x| ≤ 1 := by
    rintro ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> simp [s]
  have hconc := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le
    (m := N) dist s hs (γ := 2 * εp) (by positivity)
  have hevent :
      {ω : Fin N → Bool × Bool |
          2 * εp ≤ |(empFreq (fun j => (ω j).1) - empFreq (fun j => (ω j).2)) -
            (pSum - pDiff)|} =
        {ω : Fin N → Bool × Bool |
          2 * εp ≤ |(∑ j : Fin N, s (ω j)) / (N : ℝ) -
            ∑ x : Bool × Bool, (dist x).toReal * s x|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hmean, empFreq_eq, s, Finset.sum_sub_distrib, sub_div]
  rw [hevent]
  have hreal := (ENNReal.le_ofReal_iff_toReal_le
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)).mp hconc
  refine hreal.trans_eq ?_
  congr 2
  ring

/-! ### Deterministic Interval Containment Under Sampling Accuracy -/

/-- On the first iteration, if `a ∈ [-1, 1]`, `b₁ > 0`, and
`|(p̂_sum - p̂_diff) - ((a + b₁)² - (a - b₁)²)| ≤ 2 εp`, then
`a ∈ [a₁^min, a₁^max]` (`main.tex:233-249`). -/
theorem firstStep_mem_Icc_of_err_le {a b₁ εp pSum pDiff : ℝ}
    (ha1 : -1 ≤ a) (ha2 : a ≤ 1) (hb : 0 < b₁)
    (herr : |(pSum - pDiff) - ((a + b₁) ^ 2 - (a - b₁) ^ 2)| ≤ 2 * εp) :
    a ∈ Set.Icc (firstStep b₁ εp pSum pDiff).aMin (firstStep b₁ εp pSum pDiff).aMax := by
  have hpol : a = ((a + b₁) ^ 2 - (a - b₁) ^ 2) / (4 * b₁) :=
    sign_amplitude_identity a b₁ (ne_of_gt hb)
  have h4b : 0 < 4 * b₁ := by positivity
  have habs2b : |2 * b₁| = 2 * b₁ := abs_of_pos (by positivity)
  have hdiff : |(pSum - pDiff) / (4 * b₁) - a| ≤ εp / |2 * b₁| := by
    rw [habs2b]
    have hsub : (pSum - pDiff) / (4 * b₁) - a =
        ((pSum - pDiff) - ((a + b₁) ^ 2 - (a - b₁) ^ 2)) / (4 * b₁) := by
      conv_lhs => rw [hpol]
      ring
    rw [hsub, abs_div, abs_of_pos h4b, div_le_div_iff₀ h4b (by positivity)]
    nlinarith
  have ⟨hl, hu⟩ := abs_le.mp hdiff
  rw [Set.mem_Icc, firstStep_aMin, firstStep_aMax]
  exact ⟨max_le (by linarith) ha1, le_min (by linarith) ha2⟩

/-- On any subsequent iteration `i ≥ 2`, if `a ∈ [aMin, aMax]` with `aMax - aMin ≤ 1`,
`(2k + 1) arcsin (aMax - aMin) ≤ π / 2`, and the empirical amplified probability satisfies
`|p̂ - sin²((2k + 1) arcsin (a - aMin))| ≤ εp`, then
`a ∈ [a_new^min, a_new^max]` (`main.tex:364-388, 1127`). -/
theorem followingStep_mem_Icc_of_err_le {a aMin aMax εp pHat : ℝ} {k : ℕ}
    (ha : a ∈ Set.Icc aMin aMax) (hw : aMax - aMin ≤ 1)
    (hquad : (2 * (k : ℝ) + 1) * arcsin (aMax - aMin) ≤ π / 2)
    (herr : |pHat - sin ((2 * (k : ℝ) + 1) * arcsin (a - aMin)) ^ 2| ≤ εp) :
    a ∈ Set.Icc (followingStep (-aMin) k εp pHat).aMin
      (followingStep (-aMin) k εp pHat).aMax := by
  set θ := arcsin (a - aMin)
  set K : ℝ := 2 * (k : ℝ) + 1
  have hKpos : 0 < K := by positivity
  have hshift_nn : 0 ≤ a - aMin := by linarith [ha.1]
  have hshift_le_w : a - aMin ≤ aMax - aMin := by linarith [ha.2]
  have hshift_le1 : a - aMin ≤ 1 := hshift_le_w.trans hw
  have hθ_nn : 0 ≤ θ := arcsin_nonneg.mpr hshift_nn
  have hθ_le : θ ≤ arcsin (aMax - aMin) := arcsin_le_arcsin hshift_le_w
  have hKθ_nn : 0 ≤ K * θ := mul_nonneg (le_of_lt hKpos) hθ_nn
  have hKθ_le : K * θ ≤ π / 2 :=
    (mul_le_mul_of_nonneg_left hθ_le (le_of_lt hKpos)).trans hquad
  have hsin_nn : 0 ≤ sin (K * θ) :=
    sin_nonneg_of_nonneg_of_le_pi hKθ_nn (by linarith [pi_pos])
  have hsin_le1 : sin (K * θ) ≤ 1 := sin_le_one _
  set p := sin (K * θ) ^ 2
  have hp0 : 0 ≤ p := sq_nonneg _
  have hp1 : p ≤ 1 := by nlinarith
  have ⟨hl, hu⟩ := abs_le.mp herr
  have hpMin_le : pMin pHat εp ≤ p := by
    rw [pMin_eq]
    exact max_le (by linarith) hp0
  have hp_le_pMax : p ≤ pMax pHat εp := by
    rw [pMax_eq]
    exact le_min (by linarith) hp1
  have hsqrt_p : Real.sqrt p = sin (K * θ) := Real.sqrt_sq hsin_nn
  have harc_p : arcsin (Real.sqrt p) = K * θ := by
    rw [hsqrt_p, arcsin_sin (by linarith [pi_pos]) hKθ_le]
  have hθMin_le : thetaMin k pHat εp ≤ θ := by
    rw [thetaMin_eq, div_le_iff₀ hKpos, mul_comm, ← harc_p]
    exact arcsin_le_arcsin (Real.sqrt_le_sqrt hpMin_le)
  have hθ_le_θMax : θ ≤ thetaMax k pHat εp := by
    rw [thetaMax_eq, le_div_iff₀ hKpos, mul_comm, ← harc_p]
    exact arcsin_le_arcsin (Real.sqrt_le_sqrt hp_le_pMax)
  have hθMin_nn : 0 ≤ thetaMin k pHat εp := by
    rw [thetaMin_eq]
    exact div_nonneg (arcsin_nonneg.mpr (Real.sqrt_nonneg _)) (le_of_lt hKpos)
  have hθMax_le : thetaMax k pHat εp ≤ π / 2 := by
    rw [thetaMax_eq]
    have hKge1 : (1 : ℝ) ≤ K := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      arcsin (Real.sqrt (pMax pHat εp)) / K
          ≤ (π / 2) / 1 :=
            div_le_div₀ (by linarith [pi_pos]) (arcsin_le_pi_div_two _) zero_lt_one hKge1
      _ = π / 2 := div_one _
  have hsin_θ : sin θ = a - aMin := sin_arcsin (by linarith) hshift_le1
  have hsin_lo : sin (thetaMin k pHat εp) ≤ sin θ :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [arcsin_le_pi_div_two (a - aMin)]) hθMin_le
  have hsin_hi : sin θ ≤ sin (thetaMax k pHat εp) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hθMax_le hθ_le_θMax
  rw [Set.mem_Icc, followingStep_aMin, followingStep_aMax]
  rw [hsin_θ] at hsin_lo hsin_hi
  constructor <;> linarith

/-! ### Adaptive `PMF.bind` Union Bound and Proof of Correctness (`Appendix A.5`) -/

/-- General adaptive union-bound step for `PMF.bind` in `ℝ≥0∞`:
if `μ` leaves the good set `G` with probability at most `c`, and every state `x ∈ μ.support ∩ G`
transitions out of `G` with probability at most `δ`, then `μ.bind step` leaves `G` with
probability at most `c + δ`. -/
private theorem toOuterMeasure_bind_compl_le {α : Type*} (μ : PMF α) (step : α → PMF α)
    (G : Set α) {c δ : ℝ≥0∞}
    (hμ : μ.toOuterMeasure Gᶜ ≤ c)
    (hstep : ∀ x ∈ μ.support, x ∈ G → (step x).toOuterMeasure Gᶜ ≤ δ) :
    (μ.bind step).toOuterMeasure Gᶜ ≤ c + δ := by
  classical
  rw [PMF.toOuterMeasure_bind_apply]
  have hterm : ∀ x : α,
      μ x * (step x).toOuterMeasure Gᶜ ≤
        (if x ∈ G then 0 else μ x) + (if x ∈ G then μ x * δ else 0) := by
    intro x
    by_cases hxG : x ∈ G
    · simp only [hxG, ↓reduceIte, zero_add]
      by_cases hxS : x ∈ μ.support
      · exact mul_le_mul_right (hstep x hxS hxG) (μ x)
      · have h0 : μ x = 0 := by rwa [PMF.mem_support_iff, not_not] at hxS
        simp [h0]
    · simp only [hxG, ↓reduceIte, add_zero]
      calc
        μ x * (step x).toOuterMeasure Gᶜ ≤ μ x * 1 :=
          mul_le_mul_right (Cslib.Probability.PMF.toOuterMeasure_le_one _ _) (μ x)
        _ = μ x := mul_one _
  calc
    ∑' x, μ x * (step x).toOuterMeasure Gᶜ
        ≤ ∑' x, ((if x ∈ G then 0 else μ x) + (if x ∈ G then μ x * δ else 0)) :=
          tsum_le_tsum hterm
    _ = (∑' x, if x ∈ G then 0 else μ x) + (∑' x, if x ∈ G then μ x * δ else 0) :=
          CompleteLattice.summable.tsum_add CompleteLattice.summable
    _ ≤ μ.toOuterMeasure Gᶜ + δ := by
          apply add_le_add
          · rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
            refine tsum_le_tsum fun x => ?_
            by_cases hx : x ∈ G <;> simp [Set.indicator, hx]
          · calc
              (∑' x, if x ∈ G then μ x * δ else 0) ≤ ∑' x, μ x * δ :=
                tsum_le_tsum fun x => by split_ifs <;> simp
              _ = (∑' x, μ x) * δ := ENNReal.tsum_mul_right
              _ = 1 * δ := by rw [μ.tsum_coe]
              _ = δ := one_mul δ
    _ ≤ c + δ := add_le_add hμ le_rfl

/-- Helper: event probability under `PMF.map` equals preimage probability. -/
private theorem toOuterMeasure_map_apply_eq {α β : Type*} (p : PMF α) (f : α → β) (s : Set β) :
    (p.map f).toOuterMeasure s = p.toOuterMeasure (f ⁻¹' s) := by
  classical
  rw [PMF.toOuterMeasure_map_apply]

/-- The good-state invariant for correctness: `ValidTrace q ε s` and `a ∈ [s.aMin, s.aMax]`. -/
private def GoodState (q ε a : ℝ) : Set RQAEState :=
  {s | ValidTrace q ε s ∧ a ∈ Set.Icc s.aMin s.aMax}

/-- First-iteration failure bound: `(firstIterPMF O q ε γ).toOuterMeasure (GoodState q ε a)ᶜ ≤ γ_i`.
-/
private theorem firstIterPMF_bad_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a q ε γ : ℝ} (O : ShiftedOracle H a)
    (hq : 1 < q) (hT : 1 < maxIter q ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ha : |a| + b1 q ≤ 1) :
    (firstIterPMF O q ε γ).toOuterMeasure (GoodState q ε a)ᶜ ≤
      ENNReal.ofReal (gammaStep q ε γ) := by
  have hb0 : 0 < b1 q := (b1_bounds hq).1
  have ha1 : -1 ≤ a := by linarith [(abs_le.mp (show |a| ≤ 1 by linarith)).1]
  have ha2 : a ≤ 1 := by linarith [(abs_le.mp (show |a| ≤ 1 by linarith)).2]
  have hbp : |a + b1 q| ≤ 1 := (abs_add_le a (b1 q)).trans (by rw [abs_of_pos hb0]; exact ha)
  have hbm : |a + (-b1 q)| ≤ 1 := by
    have h1 := abs_add_le a (-b1 q)
    rw [abs_neg, abs_of_pos hb0] at h1
    exact h1.trans ha
  have hpSum : O.successProb (b1 q) 0 = (a + b1 q) ^ 2 := O.successProb_zero_eq hbp
  have hpDiff : O.successProb (-b1 q) 0 = (a - b1 q) ^ 2 := by
    simpa [sub_eq_add_neg] using O.successProb_zero_eq hbm
  set dist := firstShotPMF (O.successProb (b1 q) 0) (O.successProb (-b1 q) 0)
    (O.successProb_mem_Icc (b1 q) 0) (O.successProb_mem_Icc (-b1 q) 0)
  set f : (Fin (numShots q ε γ) → Bool × Bool) → RQAEState := fun ω =>
    { interval := firstStep (b1 q) (epsPStep q ε γ)
        (empFreq (fun j => (ω j).1)) (empFreq (fun j => (ω j).2))
      kHist := [0] }
  have hsub : f ⁻¹' (GoodState q ε a)ᶜ ⊆
      {ω | 2 * epsPStep q ε γ ≤
        |(empFreq (fun j => (ω j).1) - empFreq (fun j => (ω j).2)) -
          (O.successProb (b1 q) 0 - O.successProb (-b1 q) 0)|} := by
    intro ω hω
    by_contra hlt
    have herr : |(empFreq (fun j => (ω j).1) - empFreq (fun j => (ω j).2)) -
        ((a + b1 q) ^ 2 - (a - b1 q) ^ 2)| ≤ 2 * epsPStep q ε γ := by
      rw [← hpSum, ← hpDiff]
      exact le_of_lt (lt_of_not_ge hlt)
    have hmem : a ∈ Set.Icc (f ω).aMin (f ω).aMax := by
      rw [RQAEState.aMin_eq, RQAEState.aMax_eq]
      exact firstStep_mem_Icc_of_err_le ha1 ha2 hb0 herr
    have hεp : epsPStep q ε γ ≤ epsP q := epsPStep_le_epsP hq hT hγ0 hγ1
    have hvt : ValidTrace q ε (f ω) :=
      { kHist_ne_nil := List.cons_ne_nil _ _
        head_eq_zero := rfl
        all_k_le_kMax := fun k hk => by
          simp only [f, List.mem_singleton] at hk; subst hk; exact Nat.zero_le _
        preFinal_ratio_ge := fun idx hidx => by simp [f] at hidx
        active_ratio_ge := fun _ idx hidx => by simp [f] at hidx
        active_angle_le := fun _ => by
          simp only [f, RQAEState.lastK_eq, List.getLastD_cons, List.getLastD_nil, Nat.cast_zero,
            mul_zero, zero_add, one_mul, RQAEState.epsA_eq]
          exact firstStep_arcsin_two_epsA_le hq hεp
        term_penult_lt := fun _ hlen => by simp [f] at hlen }
    exact hω ⟨hvt, hmem⟩
  rw [firstIterPMF_eq, toOuterMeasure_map_apply_eq]
  have hmono :=
    (Cslib.Probability.PMF.pi (fun _ : Fin (numShots q ε γ) => dist)).toOuterMeasure.mono hsub
  refine hmono.trans ?_
  have hmean := sum_firstShotPMF_diff (O.successProb (b1 q) 0) (O.successProb (-b1 q) 0)
    (O.successProb_mem_Icc (b1 q) 0) (O.successProb_mem_Icc (-b1 q) 0)
  have hhoef := firstShot_empDiff_hoeffding (N := numShots q ε γ) dist
    (epsPStep_nonneg q ε γ) hmean
  rw [two_mul_exp_hoeffding_eq_gammaStep hq hT hγ0 hγ1] at hhoef
  exact (ENNReal.le_ofReal_iff_toReal_le
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (le_of_lt (gammaStep_pos hT hγ0))).mpr hhoef

/-- Subsequent-iteration failure bound: from any good state `s ∈ GoodState q ε a`,
`(stepPMF O q ε γ s).toOuterMeasure (GoodState q ε a)ᶜ ≤ ENNReal.ofReal (gammaStep q ε γ)`. -/
private theorem stepPMF_bad_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a q ε γ : ℝ} (O : ShiftedOracle H a)
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {s : RQAEState} (hs : s ∈ GoodState q ε a) :
    (stepPMF O q ε γ s).toOuterMeasure (GoodState q ε a)ᶜ ≤
      ENNReal.ofReal (gammaStep q ε γ) := by
  rcases hs with ⟨hvt, ha_mem⟩
  by_cases hle : s.epsA ≤ ε
  · rw [stepPMF_of_le O q ε γ hle]
    have hzero : (PMF.pure s).toOuterMeasure (GoodState q ε a)ᶜ = 0 := by
      have hmem : s ∈ GoodState q ε a := ⟨hvt, ha_mem⟩
      simp [PMF.toOuterMeasure_pure_apply, hmem]
    rw [hzero]
    exact bot_le
  · have hact : ε < s.epsA := lt_of_not_ge hle
    have hpos : 0 < s.epsA := lt_trans hε0 hact
    have h2eps_le1 : 2 * s.epsA ≤ 1 := by
      have hangle := hvt.active_angle_le hact
      have hKge1 : (1 : ℝ) ≤ 2 * (s.lastK : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) s.lastK]
      have ha_nn : 0 ≤ arcsin (2 * s.epsA) := arcsin_nonneg.mpr (by linarith)
      have harc_le : arcsin (2 * s.epsA) ≤ baseAngle q := by nlinarith
      exact le_of_lt (arcsin_lt_pi_div_two.mp (by linarith [(baseAngle_mem_Ioo hq).2, pi_pos]))
    have hw_eq : s.aMax - s.aMin = 2 * s.epsA := by
      rw [RQAEState.epsA_eq, IntervalState.epsA_eq, RQAEState.aMax_eq, RQAEState.aMin_eq]
      ring
    have hw_le1 : s.aMax - s.aMin ≤ 1 := by linarith
    have hshift_abs : |a + (-s.aMin)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [ha_mem.1, ha_mem.2]
    set k := nextK q ε s.epsA
    have hp_eq : O.successProb (-s.aMin) k =
        sin ((2 * (k : ℝ) + 1) * arcsin (a - s.aMin)) ^ 2 := by
      simpa [sub_eq_add_neg] using O.successProb_eq hshift_abs k
    have hquad : (2 * (k : ℝ) + 1) * arcsin (s.aMax - s.aMin) ≤ π / 2 := by
      rw [hw_eq]
      exact two_mul_nextK_add_one_mul_le hpos
    set dist := Cslib.Probability.PMF.pi (fun _ : Fin (numShots q ε γ) =>
      bernoulliPMF (O.successProb (-s.aMin) k) (O.successProb_mem_Icc (-s.aMin) k))
    set f : (Fin (numShots q ε γ) → Bool) → RQAEState := fun ω =>
      s.advance k (followingStep (-s.aMin) k (epsPStep q ε γ) (empFreq ω))
    have hsub : ∀ ω ∈ dist.support, ω ∈ f ⁻¹' (GoodState q ε a)ᶜ →
        epsPStep q ε γ ≤ |empFreq ω - O.successProb (-s.aMin) k| := by
      intro ω hsupp hω
      by_contra hlt
      have herr : |empFreq ω - sin ((2 * (k : ℝ) + 1) * arcsin (a - s.aMin)) ^ 2| ≤
          epsPStep q ε γ := by
        rw [← hp_eq]
        exact le_of_lt (lt_of_not_ge hlt)
      have hmem_a : a ∈ Set.Icc (f ω).aMin (f ω).aMax := by
        rw [RQAEState.aMin_eq, RQAEState.aMax_eq, show (f ω).interval =
          followingStep (-s.aMin) k (epsPStep q ε γ) (empFreq ω) from
            RQAEState.advance_interval _ _ _]
        exact followingStep_mem_Icc_of_err_le ha_mem hw_le1 hquad herr
      have hf_supp : f ω ∈ (stepPMF O q ε γ s).support := by
        rw [stepPMF_of_gt O q ε γ hact, PMF.mem_support_map_iff]
        exact ⟨ω, hsupp, rfl⟩
      have hvt' : ValidTrace q ε (f ω) :=
        (validTrace_stepPMF O hq hε0 hε1 hT hγ0 hγ1 hvt hf_supp).1
      exact hω ⟨hvt', hmem_a⟩
    rw [stepPMF_of_gt O q ε γ hact, toOuterMeasure_map_apply_eq]
    have hle_event :
        dist.toOuterMeasure (f ⁻¹' (GoodState q ε a)ᶜ) ≤
          dist.toOuterMeasure
            {ω | epsPStep q ε γ ≤ |empFreq ω - O.successProb (-s.aMin) k|} := by
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
        Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_le_tsum fun ω => ?_
      by_cases hsupp : ω ∈ dist.support
      · by_cases hmem : ω ∈ f ⁻¹' (GoodState q ε a)ᶜ
        · have hmem' : ω ∈ {ω | epsPStep q ε γ ≤ |empFreq ω - O.successProb (-s.aMin) k|} :=
            hsub ω hsupp hmem
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
        · rw [Set.indicator_of_notMem hmem, mul_zero]
          exact bot_le
      · have h0 : dist ω = 0 := by rwa [PMF.mem_support_iff, not_not] at hsupp
        simp [h0]
    refine hle_event.trans ?_
    have hhoef := bernoulli_empFreq_hoeffding (N := numShots q ε γ)
      (O.successProb_mem_Icc (-s.aMin) k) (epsPStep_nonneg q ε γ)
    rw [two_mul_exp_hoeffding_eq_gammaStep hq hT hγ0 hγ1] at hhoef
    exact (ENNReal.le_ofReal_iff_toReal_le
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (le_of_lt (gammaStep_pos hT hγ0))).mpr hhoef

/-- Inductive union bound for `r` loop steps of `stepPMF` starting from `firstIterPMF`:
the probability of leaving `GoodState q ε a` is at most `(r + 1) * γ_i`. -/
private theorem iterBind_bad_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a q ε γ : ℝ} (O : ShiftedOracle H a)
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ha : |a| + b1 q ≤ 1) (r : ℕ) :
    (iterBind (stepPMF O q ε γ) r (firstIterPMF O q ε γ)).toOuterMeasure (GoodState q ε a)ᶜ ≤
      ENNReal.ofReal (((r + 1 : ℕ) : ℝ) * gammaStep q ε γ) := by
  have hgs_nn : 0 ≤ gammaStep q ε γ := le_of_lt (gammaStep_pos hT hγ0)
  induction r with
  | zero =>
    rw [iterBind_zero, Nat.cast_one, one_mul]
    exact firstIterPMF_bad_le O hq hT hγ0 hγ1 ha
  | succ r ih =>
    rw [iterBind_succ_right]
    have hbound := toOuterMeasure_bind_compl_le
      (iterBind (stepPMF O q ε γ) r (firstIterPMF O q ε γ))
      (stepPMF O q ε γ) (GoodState q ε a) ih
      (fun s _ hs => stepPMF_bad_le O hq hε0 hε1 hT hγ0 hγ1 hs)
    refine hbound.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hgs_nn]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    ring_nf
    exact le_rfl

/-- **Theorem 3.1, Proposition 5 — Proof of Correctness (`eq:master_equation`,
`main.tex:516, 1126-1133`)**:
under standard standing hypotheses (`1 < q`, `0 < ε ≤ 1/2`, `1 < T(q, ε)`, `0 < γ < 1`,
`|a| + b₁(q) ≤ 1`), the output confidence interval `[a_I^min, a_I^max]` of Algorithm 1 fails to
contain the true amplitude `a` with probability strictly less than `γ`. -/
theorem rqaePMF_correctness {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a q ε γ : ℝ} (O : ShiftedOracle H a)
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ha : |a| + b1 q ≤ 1) :
    ((rqaePMF O q ε γ).toOuterMeasure {s | a ∉ Set.Icc s.aMin s.aMax}).toReal < γ := by
  have hsub : {s : RQAEState | a ∉ Set.Icc s.aMin s.aMax} ⊆ (GoodState q ε a)ᶜ :=
    fun s hs hgood => hs hgood.2
  have hM := maxIterNat_bounds hT
  have hbad := iterBind_bad_le O hq hε0 hε1 hT hγ0 hγ1 ha (maxIterNat q ε - 1)
  have hsub_add : maxIterNat q ε - 1 + 1 = maxIterNat q ε := by omega
  rw [hsub_add, ← rqaePMF_eq] at hbad
  have hle_enn :
      (rqaePMF O q ε γ).toOuterMeasure {s | a ∉ Set.Icc s.aMin s.aMax} ≤
        ENNReal.ofReal ((maxIterNat q ε : ℝ) * gammaStep q ε γ) :=
    ((rqaePMF O q ε γ).toOuterMeasure.mono hsub).trans hbad
  have hgs_pos : 0 < gammaStep q ε γ := gammaStep_pos hT hγ0
  have hle_real :
      ((rqaePMF O q ε γ).toOuterMeasure {s | a ∉ Set.Icc s.aMin s.aMax}).toReal ≤
        (maxIterNat q ε : ℝ) * gammaStep q ε γ :=
    (ENNReal.le_ofReal_iff_toReal_le
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)).mp hle_enn
  have hstrict : (maxIterNat q ε : ℝ) * gammaStep q ε γ < γ := by
    have hTpos : 0 < maxIter q ε := by linarith
    have hmul : (maxIterNat q ε : ℝ) * (γ / maxIter q ε) <
        maxIter q ε * (γ / maxIter q ε) :=
      mul_lt_mul_of_pos_right hM.2 (div_pos hγ0 hTpos)
    have hcancel : maxIter q ε * (γ / maxIter q ε) = γ := by
      have : maxIter q ε ≠ 0 := ne_of_gt hTpos
      field_simp
    rw [gammaStep_eq]
    linarith
  exact lt_of_le_of_lt hle_real hstrict

/-- **Point-estimation accuracy guarantee (`eq:initial_problem`, `main.tex:185`)**:
the midpoint estimate `a_I = (a_I^max + a_I^min) / 2` satisfies `ℙ[|a - a_I| > ε] < γ`. -/
theorem rqaePMF_amplitude_error_prob_lt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a q ε γ : ℝ} (O : ShiftedOracle H a)
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ha : |a| + b1 q ≤ 1) :
    ((rqaePMF O q ε γ).toOuterMeasure {s | ε < |a - s.aEst|}).toReal < γ := by
  have hle_enn :
      (rqaePMF O q ε γ).toOuterMeasure {s | ε < |a - s.aEst|} ≤
        (rqaePMF O q ε γ).toOuterMeasure {s | a ∉ Set.Icc s.aMin s.aMax} := by
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
      Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_le_tsum fun s => ?_
    by_cases hsupp : s ∈ (rqaePMF O q ε γ).support
    · by_cases hgt : s ∈ {s : RQAEState | ε < |a - s.aEst|}
      · have hnotmem : s ∈ {s : RQAEState | a ∉ Set.Icc s.aMin s.aMax} := by
          intro hmem
          have hterm : s.epsA ≤ ε := rqaePMF_terminated O hq hε0 hε1 hT hγ0 hγ1 hsupp
          have herr : |a - s.aEst| ≤ s.epsA := by
            rw [RQAEState.aEst_eq, RQAEState.epsA_eq]
            rw [RQAEState.aMin_eq, RQAEState.aMax_eq] at hmem
            exact IntervalState.abs_sub_aEst_le_epsA hmem
          exact not_le.mpr hgt (herr.trans hterm)
        rw [Set.indicator_of_mem hgt, Set.indicator_of_mem hnotmem]
      · rw [Set.indicator_of_notMem hgt, mul_zero]
        exact bot_le
    · have h0 : rqaePMF O q ε γ s = 0 := by rwa [PMF.mem_support_iff, not_not] at hsupp
      simp [h0]
  have hle_real :
      ((rqaePMF O q ε γ).toOuterMeasure {s | ε < |a - s.aEst|}).toReal ≤
        ((rqaePMF O q ε γ).toOuterMeasure {s | a ∉ Set.Icc s.aMin s.aMax}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle_enn
  exact lt_of_le_of_lt hle_real (rqaePMF_correctness O hq hε0 hε1 hT hγ0 hγ1 ha)

/-! ### Unified Theorem 3.1 (`the:properties`, `main.tex:477–524`) -/

/-- **Theorem 3.1 (`the:properties`, `main.tex:477-524`)**: unified statement of all six properties
of the Real Quantum Amplitude Estimation algorithm (`alg:RQAE`) with the static configuration
`(N_i, γ_i, b₁, ε^p, T)`:
1. Per-iteration statistical error bound `ε^p_i ≤ ε^p(q)` (`eq:precision_bound`);
2. Amplification policy `q_i ≥ q` for all pre-final steps `idx + 2 < I` (and all uncapped steps
   via `ratio_uncapped_ge_q`, `eq:amplification_policy_bound`);
3. Circuit depth bound `k_I ≤ k_I^max` (`eq:depth_bound`);
4. Iteration bound `1 ≤ I < T(q, ε)` and deterministic termination `ε_I^a ≤ ε`
   (`eq:max_iterations_bound`);
5. Correctness `ℙ[a ∉ [a_I^min, a_I^max]] < γ` and `ℙ[|a - a_I| > ε] < γ`
   (`eq:master_equation`, `eq:initial_problem`);
6. Oracle call bounds `N_oracle < oracleBound q ε γ` (`eq:oracle_bound`) and
   `N_oracle^A < oracleABound q ε γ` (Appendix A.6). -/
theorem theorem_properties {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a q ε γ : ℝ} (O : ShiftedOracle H a)
    (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ha : |a| + b1 q ≤ 1) :
    epsPStep q ε γ ≤ epsP q ∧
      (∀ s ∈ (rqaePMF O q ε γ).support, ∀ idx, idx + 2 < s.iter → q ≤ s.ampRatio idx) ∧
      (∀ s ∈ (rqaePMF O q ε γ).support, s.lastK ≤ kMax q ε) ∧
      (∀ s ∈ (rqaePMF O q ε γ).support,
        1 ≤ s.iter ∧ (s.iter : ℝ) < maxIter q ε ∧ s.epsA ≤ ε) ∧
      (((rqaePMF O q ε γ).toOuterMeasure {s | a ∉ Set.Icc s.aMin s.aMax}).toReal < γ ∧
        ((rqaePMF O q ε γ).toOuterMeasure {s | ε < |a - s.aEst|}).toReal < γ) ∧
      (∀ s ∈ (rqaePMF O q ε γ).support,
        (s.groverCalls (numShots q ε γ) : ℝ) < oracleBound q ε γ ∧
          (s.oracleCalls (numShots q ε γ) : ℝ) < oracleABound q ε γ) :=
  ⟨epsPStep_le_epsP hq hT hγ0 hγ1,
    fun _ hs _ hidx => rqaePMF_preFinal_ratio_ge_q O hq hε0 hε1 hT hγ0 hγ1 hs hidx,
    fun _ hs => rqaePMF_lastK_le_kMax O hq hε0 hε1 hT hγ0 hγ1 hs,
    fun _ hs =>
      let ⟨h1, hlt⟩ := rqaePMF_iter_lt_maxIter O hq hε0 hε1 hT hγ0 hγ1 hs
      ⟨h1, hlt, rqaePMF_terminated O hq hε0 hε1 hT hγ0 hγ1 hs⟩,
    ⟨rqaePMF_correctness O hq hε0 hε1 hT hγ0 hγ1 ha,
      rqaePMF_amplitude_error_prob_lt O hq hε0 hε1 hT hγ0 hγ1 ha⟩,
    fun _ hs =>
      ⟨rqaePMF_groverCalls_lt_oracleBound O hq hε0 hε1 hT hγ0 hγ1 hs,
        rqaePMF_oracleCalls_lt_oracleABound O hq hε0 hε1 hT hγ0 hγ1 hs⟩⟩

/-! ### Appendix C: Estimation of the Probability (`sec:probability_vs_amplitude`) -/

/-- **Appendix C, Case 1 (`main.tex:1244-1249`)**:
when `0 < aMin`, `0 < aMax`, `|aMin| ≤ 1/2`, `|aMax| ≤ 1/2`, `a ∈ [aMin, aMax]`, and
`aMax - aMin ≤ 2 ε`, setting `pMin = aMin²`, `pMax = aMax²` gives `a² ∈ [pMin, pMax]` and
`pMax - pMin ≤ 2 ε`. -/
theorem prob_bounds_case1 {a aMin aMax ε : ℝ}
    (hmin0 : 0 < aMin) (hmax0 : 0 < aMax) (ha : a ∈ Set.Icc aMin aMax)
    (hminB : |aMin| ≤ 1 / 2) (hmaxB : |aMax| ≤ 1 / 2) (hw : aMax - aMin ≤ 2 * ε) :
    a ^ 2 ∈ Set.Icc (aMin ^ 2) (aMax ^ 2) ∧ aMax ^ 2 - aMin ^ 2 ≤ 2 * ε := by
  have h1 : aMin ≤ 1 / 2 := (abs_le.mp hminB).2
  have h2 : aMax ≤ 1 / 2 := (abs_le.mp hmaxB).2
  have h3 : aMin ≤ aMax := le_trans ha.1 ha.2
  refine ⟨⟨by nlinarith [ha.1], by nlinarith [ha.1, ha.2]⟩, ?_⟩
  have hfac : aMax ^ 2 - aMin ^ 2 = (aMax + aMin) * (aMax - aMin) := by ring
  nlinarith

/-- **Appendix C, Case 2 (`main.tex:1250-1255`)**:
when `aMin < 0`, `aMax < 0`, `|aMin| ≤ 1/2`, `|aMax| ≤ 1/2`, `a ∈ [aMin, aMax]`, and
`aMax - aMin ≤ 2 ε`, setting `pMin = aMax²`, `pMax = aMin²` gives `a² ∈ [pMin, pMax]` and
`pMax - pMin ≤ 2 ε`. -/
theorem prob_bounds_case2 {a aMin aMax ε : ℝ}
    (hmin0 : aMin < 0) (hmax0 : aMax < 0) (ha : a ∈ Set.Icc aMin aMax)
    (hminB : |aMin| ≤ 1 / 2) (hmaxB : |aMax| ≤ 1 / 2) (hw : aMax - aMin ≤ 2 * ε) :
    a ^ 2 ∈ Set.Icc (aMax ^ 2) (aMin ^ 2) ∧ aMin ^ 2 - aMax ^ 2 ≤ 2 * ε := by
  have h1 : -(1 / 2) ≤ aMin := (abs_le.mp hminB).1
  have h2 : -(1 / 2) ≤ aMax := (abs_le.mp hmaxB).1
  have h3 : aMin ≤ aMax := le_trans ha.1 ha.2
  refine ⟨⟨by nlinarith [ha.2], by nlinarith [ha.1, ha.2]⟩, ?_⟩
  have hfac : aMin ^ 2 - aMax ^ 2 = (-aMax - aMin) * (aMax - aMin) := by ring
  nlinarith

/-- **Appendix C, Case 3 (`main.tex:1256-1260`)**:
when `aMin < 0`, `0 < aMax`, `|aMin| < |aMax|`, `|aMax| ≤ 1`, `a ∈ [aMin, aMax]`, and
`aMax - aMin ≤ 2 ε`, setting `pMin = 0`, `pMax = aMax²` gives `a² ∈ [0, aMax²]` and
`aMax² - 0 ≤ 2 ε`. -/
theorem prob_bounds_case3 {a aMin aMax ε : ℝ}
    (hmin0 : aMin < 0) (hmax0 : 0 < aMax) (hcmp : |aMin| < |aMax|)
    (ha : a ∈ Set.Icc aMin aMax) (hmaxB : |aMax| ≤ 1) (hw : aMax - aMin ≤ 2 * ε) :
    a ^ 2 ∈ Set.Icc (0 : ℝ) (aMax ^ 2) ∧ aMax ^ 2 - 0 ≤ 2 * ε := by
  have habs_min : |aMin| = -aMin := abs_of_neg hmin0
  have habs_max : |aMax| = aMax := abs_of_pos hmax0
  have hmax1 : aMax ≤ 1 := by linarith
  have hlt : -aMin < aMax := by linarith
  refine ⟨⟨sq_nonneg a, by nlinarith [ha.1, ha.2]⟩, ?_⟩
  nlinarith

/-- **Appendix C, Case 4 (`main.tex:1261-1265`)**:
when `aMin < 0`, `0 < aMax`, `|aMax| < |aMin|`, `|aMin| ≤ 1`, `a ∈ [aMin, aMax]`, and
`aMax - aMin ≤ 2 ε`, setting `pMin = 0`, `pMax = aMin²` gives `a² ∈ [0, aMin²]` and
`aMin² - 0 ≤ 2 ε`. -/
theorem prob_bounds_case4 {a aMin aMax ε : ℝ}
    (hmin0 : aMin < 0) (hmax0 : 0 < aMax) (hcmp : |aMax| < |aMin|)
    (ha : a ∈ Set.Icc aMin aMax) (hminB : |aMin| ≤ 1) (hw : aMax - aMin ≤ 2 * ε) :
    a ^ 2 ∈ Set.Icc (0 : ℝ) (aMin ^ 2) ∧ aMin ^ 2 - 0 ≤ 2 * ε := by
  have habs_min : |aMin| = -aMin := abs_of_neg hmin0
  have habs_max : |aMax| = aMax := abs_of_pos hmax0
  have hmin1 : -aMin ≤ 1 := by linarith
  have hlt : aMax < -aMin := by linarith
  refine ⟨⟨sq_nonneg a, by nlinarith [ha.1, ha.2]⟩, ?_⟩
  nlinarith

/-- **Unified Appendix C theorem (`sec:probability_vs_amplitude`, `main.tex:1242-1266`)**:
for ALL `aMin ≤ a ≤ aMax` with `|aMin| ≤ 1/2`, `|aMax| ≤ 1/2`, and `aMax - aMin ≤ 2 ε`
(including boundary cases `aMin = 0`, `aMax = 0`, and `|aMin| = |aMax|`), there exist explicit
probability bounds `pMin, pMax ∈ [0, 1]` containing `a²` with `pMax - pMin ≤ 2 ε`. -/
theorem prob_bounds_of_amplitude_bounds {a aMin aMax ε : ℝ}
    (ha : a ∈ Set.Icc aMin aMax)
    (hminB : |aMin| ≤ 1 / 2) (hmaxB : |aMax| ≤ 1 / 2) (hw : aMax - aMin ≤ 2 * ε) :
    ∃ pMin pMax : ℝ, 0 ≤ pMin ∧ pMax ≤ 1 ∧ a ^ 2 ∈ Set.Icc pMin pMax ∧ pMax - pMin ≤ 2 * ε := by
  have ⟨hmin_lo, hmin_hi⟩ := abs_le.mp hminB
  have ⟨hmax_lo, hmax_hi⟩ := abs_le.mp hmaxB
  by_cases h1 : 0 ≤ aMin
  · refine ⟨aMin ^ 2, aMax ^ 2, sq_nonneg _, by nlinarith,
      ⟨by nlinarith [ha.1], by nlinarith [ha.1, ha.2]⟩, ?_⟩
    have hfac : aMax ^ 2 - aMin ^ 2 = (aMax + aMin) * (aMax - aMin) := by ring
    nlinarith [ha.1, ha.2]
  · by_cases h2 : aMax ≤ 0
    · refine ⟨aMax ^ 2, aMin ^ 2, sq_nonneg _, by nlinarith,
        ⟨by nlinarith [ha.2], by nlinarith [ha.1, ha.2]⟩, ?_⟩
      have hfac : aMin ^ 2 - aMax ^ 2 = (-aMax - aMin) * (aMax - aMin) := by ring
      nlinarith [ha.1, ha.2]
    · push Not at h1 h2
      refine ⟨0, max (aMin ^ 2) (aMax ^ 2), le_rfl, max_le (by nlinarith) (by nlinarith),
        ⟨sq_nonneg a, ?_⟩, ?_⟩
      · by_cases hcmp : aMax ≤ -aMin
        · exact le_max_of_le_left (by nlinarith [ha.1, ha.2])
        · exact le_max_of_le_right (by nlinarith [ha.1, ha.2])
      · rw [sub_zero]
        exact max_le (by nlinarith) (by nlinarith)

/-! ### Non-Vacuity Witness and Formalization-Notes Counterexamples -/

/-- **Unconditional non-degenerate joint-hypothesis witness** for `theorem_properties`:
instantiates `qubitShiftedOracle (1 / 4)` on `EuclideanSpace ℂ (Fin 2)` with the paper's benchmark
parameters `q = 2`, `ε = 1 / 100`, `γ = 1 / 20` (Figure 4, `main.tex:579–602`), proving all
hypotheses hold simultaneously and yielding all six conclusions of Theorem 3.1. -/
theorem nonvacuity_theorem_properties :
    let q : ℝ := 2
    let ε : ℝ := 1 / 100
    let γ : ℝ := 1 / 20
    let a : ℝ := 1 / 4
    let O := qubitShiftedOracle a
    1 < q ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ 1 < maxIter q ε ∧ 0 < γ ∧ γ < 1 ∧ |a| + b1 q ≤ 1 ∧
      ((rqaePMF O q ε γ).toOuterMeasure {s | a ∉ Set.Icc s.aMin s.aMax}).toReal < γ := by
  have hq : (1 : ℝ) < 2 := by norm_num
  have hε0 : (0 : ℝ) < 1 / 100 := by norm_num
  have hε1 : (1 / 100 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ0 : (0 : ℝ) < 1 / 20 := by norm_num
  have hγ1 : (1 / 20 : ℝ) < 1 := by norm_num
  have hT : 1 < maxIter 2 (1 / 100) := by
    rw [maxIter_gt_one_iff hq hε0 hε1]
    have hba : (2 : ℝ) * baseAngle 2 = π / 4 := by
      have h := pi_div_two_mul_baseAngle hq
      have hba0 : 0 < baseAngle 2 := (baseAngle_mem_Ioo hq).1
      have hpi0 : π ≠ 0 := ne_of_gt pi_pos
      field_simp at h
      linarith
    rw [hba, arcsin_lt_iff_lt_sin (by norm_num) (by constructor <;> linarith [pi_pos])]
    rw [sin_pi_div_four]
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have ha : |(1 / 4 : ℝ)| + b1 2 ≤ 1 := by
    have hb := (b1_bounds hq).2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  exact ⟨hq, hε0, hε1, hT, hγ0, hγ1, ha,
    rqaePMF_correctness (qubitShiftedOracle (1 / 4)) hq hε0 hε1 hT hγ0 hγ1 ha⟩

/-- **Formalization-Note Counterexample 1 (`main.tex:494, 512`)**:
without the domain condition `arcsin (2 ε) < q * π / (2 (q + 2))` (equivalently `1 < T(q, ε)`),
`T(q, ε) > I` fails even for `q = 2` and `ε = √3 / 4 ∈ (0, 1/2)`: indeed `T(2, √3 / 4) < 1`,
whereas Algorithm 1 always performs at least `I ≥ 1` iteration. -/
theorem counterexample_maxIter_lt_one :
    let q : ℝ := 2
    let ε : ℝ := Real.sqrt 3 / 4
    1 < q ∧ 0 < ε ∧ ε < 1 / 2 ∧ maxIter q ε < 1 := by
  have hq : (1 : ℝ) < 2 := by norm_num
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_lt2 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hε0 : 0 < Real.sqrt 3 / 4 := by positivity
  have hε1 : Real.sqrt 3 / 4 < 1 / 2 := by linarith
  have harc : arcsin (2 * (Real.sqrt 3 / 4)) = π / 3 := by
    have h : 2 * (Real.sqrt 3 / 4) = sin (π / 3) := by rw [sin_pi_div_three]; ring
    rw [h, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  have hba : baseAngle 2 = π / 8 := by
    have h := pi_div_two_mul_baseAngle hq
    have hba0 : 0 < baseAngle 2 := (baseAngle_mem_Ioo hq).1
    field_simp at h
    linarith
  have hT : maxIter 2 (Real.sqrt 3 / 4) < 1 := by
    rw [maxIter_eq_two_add hq hε0 (le_of_lt hε1), hba, harc]
    have hdiv : (π / 8) / (π / 3) = 3 / 8 := by
      have hpi : π ≠ 0 := ne_of_gt pi_pos
      field_simp
    rw [hdiv]
    have hlt : logb 2 (3 / 8) < -1 := by
      rw [logb_lt_iff_lt_rpow hq (by norm_num)]
      rw [rpow_neg (by norm_num), rpow_one]
      norm_num
    linarith
  exact ⟨hq, hε0, hε1, hT⟩

/-- **Formalization-Note Counterexample 2 (`main.tex:456-458, 504, 947-952`)**:
for `q = 20` and `ε = sin (π / 220) / 2`, all standing hypotheses (`1 < q`, `0 < ε ≤ 1/2`,
`1 < T(q, ε)`) hold, yet `k_I^max = 2`, so any capped step `k₂ = nextK q ε epsA` from `k₁ = 0`
satisfies `(2 k₂ + 1) / (2 k₁ + 1) ≤ 5 < 20 = q`. -/
theorem counterexample_capped_ratio_lt_q :
    let q : ℝ := 20
    let ε : ℝ := sin (π / 220) / 2
    1 < q ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ 1 < maxIter q ε ∧ kMax q ε = 2 ∧
      ∀ epsA : ℝ, (2 * (nextK q ε epsA : ℝ) + 1) / (2 * (0 : ℕ) + 1) < q := by
  have hq : (1 : ℝ) < 20 := by norm_num
  have hsin_pos : 0 < sin (π / 220) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hsin_le1 : sin (π / 220) ≤ 1 := sin_le_one _
  have hε0 : 0 < sin (π / 220) / 2 := by linarith
  have hε1 : sin (π / 220) / 2 ≤ 1 / 2 := by linarith
  have harc : arcsin (2 * (sin (π / 220) / 2)) = π / 220 := by
    have h : 2 * (sin (π / 220) / 2) = sin (π / 220) := by ring
    rw [h, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  have hba : baseAngle 20 = π / 44 := by
    have h := pi_div_two_mul_baseAngle hq
    have hba0 : 0 < baseAngle 20 := (baseAngle_mem_Ioo hq).1
    field_simp at h
    linarith
  have hT : 1 < maxIter 20 (sin (π / 220) / 2) := by
    rw [maxIter_gt_one_iff hq hε0 hε1, harc, hba]
    linarith [pi_pos]
  have hkMax : kMax 20 (sin (π / 220) / 2) = 2 := by
    have hge := ratio_le_KMax 20 (sin (π / 220) / 2)
    have hlt := KMax_lt hq hε0 hε1
    rw [arcsin_sqrt_two_epsP hq, hba, harc] at hge
    rw [harc] at hlt
    have hpi : π ≠ 0 := ne_of_gt pi_pos
    have h5 : (π / 44) / (π / 220) = 5 := by field_simp; ring
    have h5' : π / (2 * (20 + 2) * (π / 220)) = 5 := by field_simp; ring
    rw [h5, KMax_eq] at hge
    rw [h5', KMax_eq] at hlt
    have hgeN : 5 ≤ 2 * kMax 20 (sin (π / 220) / 2) + 1 := by exact_mod_cast hge
    have hltN : 2 * kMax 20 (sin (π / 220) / 2) + 1 < 7 := by exact_mod_cast hlt
    omega
  refine ⟨hq, hε0, hε1, hT, hkMax, fun epsA => ?_⟩
  have hle : nextK 20 (sin (π / 220) / 2) epsA ≤ 2 := by
    rw [nextK_eq, hkMax]
    exact Nat.min_le_right _ _
  have hleR : (nextK 20 (sin (π / 220) / 2) epsA : ℝ) ≤ 2 := by exact_mod_cast hle
  norm_num
  linarith

/-- **Formalization-Note Counterexample 3 (`main.tex:516` vs `main.tex:1127`)**:
when the true amplitude `a` coincides with the shifted lower bound `aMin` (so the shifted
probability is `p = 0`) and sampling returns the exact empirical probability `p̂ = 0`, the updated
interval satisfies `a ∈ [a_new^min, a_new^max]` (closed, matching Appendix A.5) while
`a ∉ (a_new^min, a_new^max)` (open). -/
theorem counterexample_open_interval_endpoint :
    let iv := followingStep (0 : ℝ) 1 (1 / 10) 0
    (0 : ℝ) ∈ Set.Icc iv.aMin iv.aMax ∧ (0 : ℝ) ∉ Set.Ioo iv.aMin iv.aMax := by
  have hpMin : pMin 0 (1 / 10) = 0 := by
    rw [pMin_eq]
    norm_num
  have hθMin : thetaMin 1 0 (1 / 10) = 0 := by
    rw [thetaMin_eq, hpMin, Real.sqrt_zero, arcsin_zero, zero_div]
  have haMin : (followingStep (0 : ℝ) 1 (1 / 10) 0).aMin = 0 := by
    rw [followingStep_aMin, hθMin, sin_zero, sub_zero]
  have haMax : 0 ≤ (followingStep (0 : ℝ) 1 (1 / 10) 0).aMax := by
    rw [followingStep_aMax, sub_zero, thetaMax_eq]
    have hnn : 0 ≤ arcsin (Real.sqrt (pMax 0 (1 / 10))) / (2 * (1 : ℕ) + 1) :=
      div_nonneg (arcsin_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)
    have hle : arcsin (Real.sqrt (pMax 0 (1 / 10))) / (2 * (1 : ℕ) + 1) ≤ π := by
      have h1 : arcsin (Real.sqrt (pMax 0 (1 / 10))) ≤ π / 2 := arcsin_le_pi_div_two _
      have h2 : (1 : ℝ) ≤ 2 * (1 : ℕ) + 1 := by norm_num
      have h3 : arcsin (Real.sqrt (pMax 0 (1 / 10))) / (2 * (1 : ℕ) + 1) ≤ (π / 2) / 1 :=
        div_le_div₀ (by linarith [pi_pos]) h1 zero_lt_one h2
      linarith [pi_pos]
    exact sin_nonneg_of_nonneg_of_le_pi hnn hle
  refine ⟨⟨by linarith, haMax⟩, fun h => ?_⟩
  linarith [h.1]

end Papers.arxiv_2204_13641
