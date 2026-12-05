module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zamparo, Massimiliano Semeraro,
   "Large deviations for quadratic functionals of stable Gauss–Markov chains and entropy
   production", arXiv:2204.08059, https://arxiv.org/abs/2204.08059, DOI:
   https://doi.org/10.1063/5.0096315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08059.CumulantDomain

import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2204_08059.SmallBall
import TauCeti.Data.EReal.Operations

/-!
# Large Deviation Principle for Quadratic Functionals of Stable Gauss–Markov Chains

This module establishes the full large deviation principle (`Theorem 1.1`, ) for
quasi-Toeplitz quadratic functionals `W_N / N` of centered stable Gauss–Markov chains under
standard Lean axioms:
- measurability of `quadraticFunctional`, identification of the exponentially tilted CGF
  `tiltedLimsupCGF`, the tilted upper LDP and concentration lemma (`lem_get`), and the global
  upper LDP (`prop_upper_ldp`);
- the lower LDP bound on `overline{(d_-, d_+)}` (`lem_lower_diff`,
  `lower_bound_of_mem_closure_slope`);
- the steepness-breakdown lower LDP bound and affine-stretch rate formula for `w > d_+` via
  time-dependent exponential tilting and the Bryc–Dembo small-ball inequality
  (`rateFunction_of_slopePlus_lt`, `lower_bound_of_slopePlus_lt`);
- parameter-negation symmetries `(L, U, R, V) ↦ (-L, -U, -R, -V)` yielding the dual affine
  stretch and lower LDP bound for `w < d_-` (`rateFunction_of_lt_slopeMinus`,
  `lower_bound_of_lt_slopeMinus`);
- the main large deviation principle (`thm_main`) and interior/closure bounds
  (`thm_main_borel_bounds`).

## Main declarations

- `Papers.arxiv_2204_08059.measurable_quadraticFunctional`
- `Papers.arxiv_2204_08059.tiltedLimsupCGF_eq_sub`, `Papers.arxiv_2204_08059.lem_get`,
  `Papers.arxiv_2204_08059.isGoodRateFunction_rateFunction`,
  `Papers.arxiv_2204_08059.convexOn_rateFunction`, `Papers.arxiv_2204_08059.prop_upper_ldp`
- `Papers.arxiv_2204_08059.lem_lower_diff`,
  `Papers.arxiv_2204_08059.lower_bound_of_mem_closure_slope`
- `Papers.arxiv_2204_08059.xiPlus_pos_and_lambdaPlus_toReal_eq`,
  `Papers.arxiv_2204_08059.rateFunction_of_slopePlus_lt`,
  `Papers.arxiv_2204_08059.lower_bound_of_slopePlus_lt`
- `Papers.arxiv_2204_08059.rateFunction_of_lt_slopeMinus`,
  `Papers.arxiv_2204_08059.lower_bound_of_lt_slopeMinus`
- `Papers.arxiv_2204_08059.rateFunction_of_deriv_eq`, `Papers.arxiv_2204_08059.thm_main`,
  `Papers.arxiv_2204_08059.thm_main_borel_bounds`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`):
  - Section 1.1 (, lines 411–454): `thm_main`, `thm_main_borel_bounds`,
    `rateFunction_of_slopePlus_lt`, `rateFunction_of_lt_slopeMinus`.
  - Section 2.3 (, , lines 1408–1535): `tiltedLimsupCGF_eq_sub`,
    `lem_get`, `prop_upper_ldp`.
  - Section 2.4 (, , ,
    , , ,
    , lines 1541–1874): `lem_lower_diff`,
    `lower_bound_of_mem_closure_slope`, `xiPlus_pos_and_lambdaPlus_toReal_eq`,
    `lower_bound_of_slopePlus_lt`, `lower_bound_of_lt_slopeMinus`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Measurability and Exponentially Tilted Upper LDP -/

section TiltedUpperBound

private lemma measurable_inner_toEuclideanLin {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Matrix (Fin d) (Fin d) ℝ) {Y Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hY : Measurable Y) (hZ : Measurable Z) :
    Measurable fun ω ↦ inner ℝ (Y ω) (M.toEuclideanLin (Z ω)) :=
  continuous_inner.measurable.comp
    (hY.prodMk ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.measurable.comp hZ))

/-- Measurability of `quadraticFunctional L U R V X N` when each coordinate `X n` is
measurable. -/
theorem measurable_quadraticFunctional {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (L U R V : Matrix (Fin d) (Fin d) ℝ) {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n : ℕ, Measurable (X n)) (N : ℕ) :
    Measurable (quadraticFunctional L U R V X N) := by
  rw [quadraticFunctional_def]
  refine (((measurable_const.mul (measurable_inner_toEuclideanLin L (hX 0) (hX 0))).add
    (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      measurable_inner_toEuclideanLin U (hX (k.1 + 1)) (hX (k.1 + 1))))).add
    (measurable_const.mul (measurable_inner_toEuclideanLin R (hX (N - 1)) (hX (N - 1))))).add
    (Finset.measurable_sum _ fun k _ ↦
      measurable_inner_toEuclideanLin V (hX (k.1 + 1)) (hX k.1))

private lemma isOpen_openEffectiveDomain {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) :
    IsOpen (openEffectiveDomain S S₀ L U R V) := by
  have heq : openEffectiveDomain S S₀ L U R V =
      ((↑) : ℝ → EReal) ⁻¹' Set.Ioo (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V) := by
    ext lam; exact mem_openEffectiveDomain_iff S S₀ L U R V lam
  rw [heq]
  exact isOpen_Ioo.preimage continuous_coe_real_ereal

private lemma integral_exp_mul_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hint : Integrable (fun ω ↦ Real.exp (f ω)) P) :
    0 < ∫ ω, Real.exp (f ω) ∂P :=
  (integral_pos_iff_support_of_nonneg (fun ω ↦ (Real.exp_pos _).le) hint).2 <| by
    rw [show Function.support (fun ω ↦ Real.exp (f ω)) = Set.univ from
      Set.eq_univ_of_forall fun ω ↦ (Real.exp_pos _).ne']
    simp

/-- Tilted cumulant generating function identity: for `η ∈ (λ_-, λ_+)` and `λ + η ∈ (λ_-, λ_+)`,
`tiltedLimsupCGF P W η λ = φ(λ + η) - φ(η)`. -/
theorem tiltedLimsupCGF_eq_sub {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {η lam : ℝ}
    (hη : η ∈ openEffectiveDomain S S₀ L U R V)
    (hlam : lam + η ∈ openEffectiveDomain S S₀ L U R V) :
    tiltedLimsupCGF P (quadraticFunctional L U R V X) η lam =
      ((asymptoticCGF S U V (lam + η) - asymptoticCGF S U V η : ℝ) : EReal) := by
  let W := quadraticFunctional L U R V X
  have hsub := openEffectiveDomain_subset_effectiveDomainSet (V := V) hS hS₀ hL hU hR
  have hint_η := integrable_exp_quadraticFunctional_of_mem_effectiveDomain
    hchain hS₀ hL hU hR (hsub hη)
  have hint_sum := integrable_exp_quadraticFunctional_of_mem_effectiveDomain
    hchain hS₀ hL hU hR (hsub hlam)
  have hcgf_η := prop_cgf hchain hS hS₀ hL hU hR hη
  have hcgf_sum := prop_cgf hchain hS hS₀ hL hU hR hlam
  have htend : Tendsto
      (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * W N ω)) ∂tiltedProb P W η N))
      atTop (𝓝 ((asymptoticCGF S U V (lam + η) - asymptoticCGF S U V η : ℝ) : EReal)) := by
    have hdiff := EReal.tendsto_coe.2 (hcgf_sum.sub hcgf_η)
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hint_η, hint_sum] with N _ hNη hNsum
    have hmul_int : Integrable (fun ω ↦ Real.exp (η * W N ω) * Real.exp (lam * W N ω)) P := by
      refine hNsum.congr (.of_forall fun ω ↦ ?_)
      dsimp only [W]
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have htilt_int : Integrable (fun ω ↦ Real.exp (lam * W N ω)) (tiltedProb P W η N) := by
      rw [tiltedProb_def]
      exact (integrable_tilted_iff hNη _).2 hmul_int
    have hsum_eq : (fun ω ↦ Real.exp ((η * W N ω) + (lam * W N ω))) =
        fun ω ↦ Real.exp ((lam + η) * W N ω) := by
      ext ω; congr 1; ring
    have hpos_η : 0 < ∫ ω, Real.exp (η * W N ω) ∂P := integral_exp_mul_pos hNη
    have hpos_sum : 0 < ∫ ω, Real.exp ((lam + η) * W N ω) ∂P := integral_exp_mul_pos hNsum
    have hint_tilt : ∫ ω, Real.exp (lam * W N ω) ∂tiltedProb P W η N =
        (∫ ω, Real.exp ((lam + η) * W N ω) ∂P) / (∫ ω, Real.exp (η * W N ω) ∂P) := by
      rw [tiltedProb_def, integral_exp_tilted]
      simp only [Pi.add_def, hsum_eq]
    have hpos_tilt : 0 < ∫ ω, Real.exp (lam * W N ω) ∂tiltedProb P W η N := by
      rw [hint_tilt]; exact div_pos hpos_sum hpos_η
    rw [← ofReal_integral_eq_lintegral_ofReal htilt_int (.of_forall fun _ ↦ (Real.exp_pos _).le),
      ENNReal.log_ofReal_of_pos hpos_tilt, hint_tilt,
      Real.log_div hpos_sum.ne' hpos_η.ne', ← EReal.coe_mul]
    congr 1; ring
  rw [tiltedLimsupCGF_def]
  exact htend.limsup_eq

/-- Tilted Gärtner–Ellis theorem: for every `η ∈ (λ_-, λ_+)`, the tilted rate function
`tiltedRate P W η` is good, the tilted empirical law satisfies the closed upper LDP bound, and
`W_N / N` concentrates exponentially around `φ'(η)` under `tiltedProb`. -/
theorem lem_get {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {η : ℝ}
    (hη : η ∈ openEffectiveDomain S S₀ L U R V) :
    IsGoodRateFunction (tiltedRate P (quadraticFunctional L U R V X) η) ∧
      (∀ F : Set ℝ, IsClosed F →
        limsup (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log ((tiltedProb P (quadraticFunctional L U R V X) η N).map
            (fun ω ↦ quadraticFunctional L U R V X N ω / (N : ℝ)) F)) atTop ≤
          -((⨅ w ∈ F, tiltedRate P (quadraticFunctional L U R V X) η w : ℝ≥0∞) : EReal)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ (N : ℕ) in atTop,
        tiltedProb P (quadraticFunctional L U R V X) η N
          {ω | ε ≤ |quadraticFunctional L U R V X N ω / (N : ℝ) -
            deriv (asymptoticCGF S U V) η|} ≤
          ENNReal.ofReal (Real.exp (-κ * (N : ℝ)))) := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1
    ((isOpen_openEffectiveDomain S S₀ L U R V).mem_nhds hη)
  have hint := integrable_exp_quadraticFunctional_of_mem_effectiveDomain hchain hS₀ hL hU hR
    (openEffectiveDomain_subset_effectiveDomainSet hS hS₀ hL hU hR hη)
  refine tilted_get_general (fun N ↦ measurable_quadraticFunctional L U R V hchain.measurable_X N)
    hδ₀ (differentiableAt_asymptoticCGF_of_mem_openEffectiveDomain hS hS₀ hL hU hR hη) hint ?_
  intro lam hlam
  have hmem : lam + η ∈ openEffectiveDomain S S₀ L U R V := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right]; exact hlam
  exact tiltedLimsupCGF_eq_sub hchain hS hS₀ hL hU hR hη hmem

/-- Goodness of the rate function `rateFunction S S₀ L U R V`. -/
theorem isGoodRateFunction_rateFunction {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    IsGoodRateFunction (rateFunction S S₀ L U R V) := by
  rw [rateFunction_eq_intervalLegendre]
  exact isGoodRateFunction_intervalLegendre
    (lambdaMinus_lt_zero hS hS₀ hL hU hR) (zero_lt_lambdaPlus hS hS₀ hL hU hR) _

/-- Convexity of the rate function `rateFunction S S₀ L U R V`. -/
theorem convexOn_rateFunction {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) :
    ConvexOn ℝ≥0 Set.univ (rateFunction S S₀ L U R V) := by
  rw [rateFunction_eq_intervalLegendre]
  exact convexOn_intervalLegendre _ _ _

/-- Global upper large deviation bound: `rateFunction S S₀ L U R V` is a good rate function
and `W_N / N` satisfies the closed-set upper large deviation bound. -/
theorem prop_upper_ldp {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    IsGoodRateFunction (rateFunction S S₀ L U R V) ∧
      ∀ F : Set ℝ, IsClosed F →
        limsup (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log ((P.map (fun ω ↦ quadraticFunctional L U R V X N ω / (N : ℝ))) F))
            atTop ≤
          -((⨅ w ∈ F, rateFunction S S₀ L U R V w : ℝ≥0∞) : EReal) := by
  let W := quadraticFunctional L U R V X
  have h0 := zero_mem_openEffectiveDomain (V := V) hS hS₀ hL hU hR
  obtain ⟨_, hup, _⟩ := lem_get hchain hS hS₀ hL hU hR h0
  have htilt0 : ∀ N : ℕ, tiltedProb P (quadraticFunctional L U R V X) 0 N = P := fun N ↦ by
    rw [tiltedProb_def]
    exact (tilted_congr (.of_forall fun ω ↦ zero_mul (W N ω))).trans (tilted_zero P)
  have hrate_le : ∀ w : ℝ, rateFunction S S₀ L U R V w ≤ tiltedRate P W 0 w := fun w ↦ by
    rw [rateFunction_def, tiltedRate_def]
    refine sSup_le fun _ ⟨lam, hlam, h⟩ ↦ ?_
    subst h
    have hcgf0 : tiltedLimsupCGF P W 0 lam = (asymptoticCGF S U V lam : EReal) := by
      have hlam0 : lam + 0 ∈ openEffectiveDomain S S₀ L U R V := by simpa using hlam
      have h := tiltedLimsupCGF_eq_sub hchain hS hS₀ hL hU hR h0 hlam0
      simpa [asymptoticCGF_zero hS] using h
    refine le_trans ?_
      (le_iSup (fun t ↦ (((w * t : ℝ) : EReal) - tiltedLimsupCGF P W 0 t).toENNReal) lam)
    rw [hcgf0, ← EReal.coe_sub]
    rfl
  refine ⟨isGoodRateFunction_rateFunction hS hS₀ hL hU hR, fun F hF ↦ ?_⟩
  have hF0 := hup F hF
  simp_rw [htilt0] at hF0
  refine hF0.trans (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_))
  exact iInf_mono fun w ↦ iInf_mono fun _ ↦ hrate_le w

end TiltedUpperBound

/-! ### 2. Lower Bound on the Closure of Derivative Slopes -/

section ClosureSlopeLowerBound

private lemma ereal_neg_ofReal_le (x : ℝ) :
    -(ENNReal.ofReal x : EReal) ≤ ((-x : ℝ) : EReal) := by
  rw [EReal.coe_ennreal_ofReal, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  linarith [le_max_left x 0]

private lemma ereal_coe_le_of_forall_lt {a : ℝ} {y : EReal}
    (h : ∀ z : ℝ, z < a → (z : EReal) ≤ y) : (a : EReal) ≤ y := by
  by_contra hlt
  obtain ⟨z, hz1, hz2⟩ := EReal.exists_between_coe_real (not_le.1 hlt)
  exact (not_lt_of_ge (h z (EReal.coe_lt_coe_iff.1 hz2))) hz1

private lemma tilde_lower_from_tilted_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} (hW : ∀ N, Measurable (W N))
    (η w ε δ p : ℝ) (hp : 0 < p) (hεδ : ε < δ) (N : ℕ) (hN : 1 ≤ N)
    (hint : Integrable (fun ω ↦ Real.exp (η * W N ω)) P)
    (hprob : ENNReal.ofReal p ≤
      tiltedProb P W η N {ω | |W N ω / (N : ℝ) - w| < ε}) :
    (((((N : ℝ)⁻¹ : ℝ) * Real.log p +
        (N : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (η * W N ω) ∂P) -
        (w * η + ε * |η|) : ℝ) : EReal)) ≤
      (((N : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P.map (fun ω ↦ W N ω / (N : ℝ)) (Set.Ioo (w - δ) (w + δ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  let E : Set Ω := {ω | |W N ω / (N : ℝ) - w| < ε}
  have hE_meas : MeasurableSet E :=
    isOpen_Iio.measurableSet.preimage
      (continuous_abs.measurable.comp (((hW N).div_const (N : ℝ)).sub measurable_const))
  have hE_sub : E ⊆ (fun ω ↦ W N ω / (N : ℝ)) ⁻¹' Set.Ioo (w - δ) (w + δ) := fun ω hω ↦ by
    have hlt : |W N ω / (N : ℝ) - w| < ε := hω
    rw [abs_lt] at hlt
    exact ⟨by linarith, by linarith⟩
  let C : ℝ := ∫ ω, Real.exp (η * W N ω) ∂P
  have hC_pos : 0 < C := integral_exp_mul_pos hint
  let M : ℝ := (N : ℝ) * (w * η + ε * |η|)
  have htilt_le : tiltedProb P W η N E ≤ ENNReal.ofReal (Real.exp M / C) * P E := by
    rw [tiltedProb_def, tilted_apply' _ _ hE_meas]
    calc ∫⁻ ω in E, ENNReal.ofReal (Real.exp (η * W N ω) / C) ∂P
        ≤ ∫⁻ _ in E, ENNReal.ofReal (Real.exp M / C) ∂P := by
          refine setLIntegral_mono' hE_meas fun ω hω ↦ ENNReal.ofReal_le_ofReal ?_
          refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hC_pos.le
          have hmul : η * (W N ω / (N : ℝ) - w) ≤ ε * |η| := by
            have h1 : |η * (W N ω / (N : ℝ) - w)| ≤ |η| * ε := by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (le_of_lt hω) (abs_nonneg η)
            linarith [le_abs_self (η * (W N ω / (N : ℝ) - w))]
          have h1 := mul_le_mul_of_nonneg_left hmul hN_pos.le
          have heq : (N : ℝ) * (η * (W N ω / (N : ℝ) - w)) = η * W N ω - (N : ℝ) * (w * η) := by
            field_simp [hN_pos.ne']
          dsimp [M]; linarith
      _ = ENNReal.ofReal (Real.exp M / C) * P E := by rw [setLIntegral_const, mul_comm]
  have hP_ge : ENNReal.ofReal (p * (C * Real.exp (-M))) ≤
      P.map (fun ω ↦ W N ω / (N : ℝ)) (Set.Ioo (w - δ) (w + δ)) := by
    rw [Measure.map_apply ((hW N).div_const (N : ℝ)) isOpen_Ioo.measurableSet]
    refine le_trans ?_ (measure_mono hE_sub)
    have hmul := mul_le_mul_of_nonneg_left (hprob.trans htilt_le)
      (zero_le : 0 ≤ ENNReal.ofReal (C * Real.exp (-M)))
    have hinv : ENNReal.ofReal (C * Real.exp (-M)) * ENNReal.ofReal (Real.exp M / C) = 1 := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hC_pos.le (Real.exp_pos _).le)]
      have h1 : C * Real.exp (-M) * (Real.exp M / C) = 1 := by
        rw [Real.exp_neg]; field_simp [hC_pos.ne']
      rw [h1, ENNReal.ofReal_one]
    have hcomm : ENNReal.ofReal (C * Real.exp (-M)) *
        (ENNReal.ofReal (Real.exp M / C) * P E) = P E := by
      rw [← mul_assoc, hinv, one_mul]
    rw [hcomm, ← ENNReal.ofReal_mul (by positivity), mul_comm (C * Real.exp (-M)) p] at hmul
    exact hmul
  have hlog := ENNReal.log_monotone hP_ge
  rw [ENNReal.log_ofReal_of_pos (by positivity)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog
    (EReal.coe_nonneg.2 (inv_nonneg.2 hN_pos.le))
  refine le_trans (le_of_eq ?_) hmul
  rw [← EReal.coe_mul, EReal.coe_eq_coe_iff]
  rw [Real.log_mul hp.ne' (mul_pos hC_pos (Real.exp_pos _)).ne',
    Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  dsimp [M, C]
  field_simp [hN_pos.ne']
  ring

/-- Interior slope lower large deviation bound: if `η ∈ (λ_-, λ_+)` satisfies `w = φ'(η)`, then
for every `δ > 0`, `φ(η) - w η ≤ liminf_{N → ∞} (1/N) ln P[W_N / N ∈ (w - δ, w + δ)]`. -/
theorem lem_lower_diff {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {η w : ℝ}
    (hη : η ∈ openEffectiveDomain S S₀ L U R V) (hw : w = deriv (asymptoticCGF S U V) η)
    {δ : ℝ} (hδ : 0 < δ) :
    ((asymptoticCGF S U V η - w * η : ℝ) : EReal) ≤
      liminf (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P.map (fun ω ↦ quadraticFunctional L U R V X N ω / (N : ℝ))
          (Set.Ioo (w - δ) (w + δ)))) atTop := by
  let W := quadraticFunctional L U R V X
  have hW : ∀ N, Measurable (W N) := fun N ↦
    measurable_quadraticFunctional L U R V hchain.measurable_X N
  have hint_ev := integrable_exp_quadraticFunctional_of_mem_effectiveDomain
    hchain hS₀ hL hU hR (openEffectiveDomain_subset_effectiveDomainSet hS hS₀ hL hU hR hη)
  have hcgf := prop_cgf hchain hS hS₀ hL hU hR hη
  have hconc := (lem_get hchain hS hS₀ hL hU hR hη).2.2
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < δ →
      ((asymptoticCGF S U V η - w * η - ε * |η| : ℝ) : EReal) ≤
        liminf (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P.map (fun ω ↦ W N ω / (N : ℝ)) (Set.Ioo (w - δ) (w + δ)))) atTop := by
    intro ε hε hεδ
    obtain ⟨κ, hκ, hκ_ev⟩ := hconc ε hε
    have hexp_half : ∀ᶠ N : ℕ in atTop, ENNReal.ofReal (Real.exp (-κ * (N : ℝ))) ≤ 1 / 2 := by
      have hbot : Tendsto (fun N : ℕ ↦ -κ * (N : ℝ)) atTop atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hκ)
      have hev := (Real.tendsto_exp_atBot.comp hbot).eventually
        (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
      refine hev.mono fun N hN ↦ ?_
      have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [h12]; exact ENNReal.ofReal_le_ofReal hN
    have hprob_ev : ∀ᶠ N : ℕ in atTop,
        ENNReal.ofReal (1 / 2 : ℝ) ≤ tiltedProb P W η N {ω | |W N ω / (N : ℝ) - w| < ε} := by
      filter_upwards [hint_ev, hκ_ev, hexp_half] with N hNint hNκ hNhalf
      have : IsProbabilityMeasure (tiltedProb P W η N) := by
        rw [tiltedProb_def]; exact isProbabilityMeasure_tilted hNint
      have hbad_meas : MeasurableSet {ω | ε ≤ |W N ω / (N : ℝ) - w|} :=
        isClosed_Ici.measurableSet.preimage
          (continuous_abs.measurable.comp (((hW N).div_const (N : ℝ)).sub measurable_const))
      have hcompl : {ω | ε ≤ |W N ω / (N : ℝ) - w|}ᶜ = {ω | |W N ω / (N : ℝ) - w| < ε} := by
        ext ω; simp [not_le]
      have hbad_le : tiltedProb P W η N {ω | ε ≤ |W N ω / (N : ℝ) - w|} ≤ 1 / 2 := by
        rw [hw]; exact hNκ.trans hNhalf
      have hpc := prob_compl_eq_one_sub (μ := tiltedProb P W η N) hbad_meas
      rw [hcompl] at hpc
      have h12 : ENNReal.ofReal (1 / 2 : ℝ) = (1 : ℝ≥0∞) - 1 / 2 := by
        rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
        norm_num
      rw [h12, hpc]
      exact tsub_le_tsub_left hbad_le 1
    have hlim_lhs : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (1 / 2 : ℝ) +
          (N : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (η * W N ω) ∂P) - (w * η + ε * |η|))
        atTop (𝓝 (0 + asymptoticCGF S U V η - (w * η + ε * |η|))) := by
      have ht0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (1 / 2 : ℝ)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
          (Real.log (1 / 2 : ℝ))
      exact ((ht0.add hcgf).sub tendsto_const_nhds)
    have hlim_eq : 0 + asymptoticCGF S U V η - (w * η + ε * |η|) =
        asymptoticCGF S U V η - w * η - ε * |η| := by ring
    rw [hlim_eq] at hlim_lhs
    have hlim_ereal := EReal.tendsto_coe.2 hlim_lhs
    rw [← hlim_ereal.liminf_eq]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop 1, hint_ev, hprob_ev] with N hN hNint hNprob
    exact tilde_lower_from_tilted_event hW η w ε δ (1 / 2) (by norm_num) hεδ N hN hNint hNprob
  refine ereal_coe_le_of_forall_lt fun z hz_lt ↦ ?_
  let ε : ℝ := min (δ / 2) ((asymptoticCGF S U V η - w * η - z) / (2 * (|η| + 1)))
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (sub_pos.2 hz_lt |> fun h ↦ by positivity)
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hmul : ε * |η| < asymptoticCGF S U V η - w * η - z := by
    have h1 : ε ≤ (asymptoticCGF S U V η - w * η - z) / (2 * (|η| + 1)) := min_le_right _ _
    have h2 : ε * (2 * (|η| + 1)) ≤ asymptoticCGF S U V η - w * η - z :=
      (le_div_iff₀ (by positivity)).1 h1
    nlinarith [abs_nonneg η, hε_pos]
  have hz_le : (z : EReal) ≤ ((asymptoticCGF S U V η - w * η - ε * |η| : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 (by linarith)
  exact hz_le.trans (h_eps ε hε_pos hε_lt_δ)

private lemma convexOn_asymptoticCGF_Ioo {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    ConvexOn ℝ {lam : ℝ | lambdaMinus S S₀ L U R V < (lam : EReal) ∧
        (lam : EReal) < lambdaPlus S S₀ L U R V} (asymptoticCGF S U V) := by
  have heq : {lam : ℝ | lambdaMinus S S₀ L U R V < (lam : EReal) ∧
      (lam : EReal) < lambdaPlus S S₀ L U R V} = openEffectiveDomain S S₀ L U R V := by
    ext lam; exact (mem_openEffectiveDomain_iff S S₀ L U R V lam).symm
  rw [heq]
  exact convexOn_asymptoticCGF hS hS₀ hL hU hR

private lemma differentiableAt_asymptoticCGF_Ioo {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    ∀ x ∈ {lam : ℝ | lambdaMinus S S₀ L U R V < (lam : EReal) ∧
        (lam : EReal) < lambdaPlus S S₀ L U R V},
      DifferentiableAt ℝ (asymptoticCGF S U V) x := fun _ hx ↦
  differentiableAt_asymptoticCGF_of_mem_openEffectiveDomain hS hS₀ hL hU hR
    ((mem_openEffectiveDomain_iff S S₀ L U R V _).2 hx)

private lemma lower_bound_of_deriv_eq_subset {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {η v w ε δ : ℝ}
    (hη : η ∈ openEffectiveDomain S S₀ L U R V) (hv : v = deriv (asymptoticCGF S U V) η)
    (hε : 0 < ε) (hsub : Set.Ioo (v - ε) (v + ε) ⊆ Set.Ioo (w - δ) (w + δ)) :
    -(rateFunction S S₀ L U R V v : EReal) ≤
      liminf (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P.map (fun ω ↦ quadraticFunctional L U R V X N ω / (N : ℝ))
          (Set.Ioo (w - δ) (w + δ)))) atTop := by
  have hη_Ioo : η ∈ {lam : ℝ | lambdaMinus S S₀ L U R V < (lam : EReal) ∧
      (lam : EReal) < lambdaPlus S S₀ L U R V} :=
    (mem_openEffectiveDomain_iff S S₀ L U R V η).1 hη
  have hrate : rateFunction S S₀ L U R V v =
      ENNReal.ofReal (v * η - asymptoticCGF S U V η) := by
    rw [rateFunction_eq_intervalLegendre]
    exact intervalLegendre_eq_of_deriv_eq (convexOn_asymptoticCGF_Ioo hS hS₀ hL hU hR)
      hη_Ioo (differentiableAt_asymptoticCGF_of_mem_openEffectiveDomain hS hS₀ hL hU hR hη) hv
  have hneg : -(rateFunction S S₀ L U R V v : EReal) ≤
      ((asymptoticCGF S U V η - v * η : ℝ) : EReal) := by
    rw [hrate, show asymptoticCGF S U V η - v * η = -(v * η - asymptoticCGF S U V η) by ring]
    exact ereal_neg_ofReal_le _
  have hlow := lem_lower_diff hchain hS hS₀ hL hU hR hη hv hε
  refine (hneg.trans hlow).trans (liminf_le_liminf (Eventually.of_forall fun N ↦ ?_))
  exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
    (EReal.coe_nonneg.2 (inv_nonneg.2 (Nat.cast_nonneg N)))

/-- Lower large deviation bound on `overline{(d_-, d_+)}`. -/
theorem lower_bound_of_mem_closure_slope {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {w : ℝ}
    (hlo : slopeMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V) ≤ (w : EReal))
    (hhi : (w : EReal) ≤ slopePlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V))
    {δ : ℝ} (hδ : 0 < δ) :
    -(rateFunction S S₀ L U R V w : EReal) ≤
      liminf (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P.map (fun ω ↦ quadraticFunctional L U R V X N ω / (N : ℝ))
          (Set.Ioo (w - δ) (w + δ)))) atTop := by
  let a := lambdaMinus S S₀ L U R V
  let b := lambdaPlus S S₀ L U R V
  let φ := asymptoticCGF S U V
  have ha0 : a < 0 := lambdaMinus_lt_zero hS hS₀ hL hU hR
  have hb0 : 0 < b := zero_lt_lambdaPlus hS hS₀ hL hU hR
  have hconv := convexOn_asymptoticCGF_Ioo (V := V) hS hS₀ hL hU hR
  have hdiff := differentiableAt_asymptoticCGF_Ioo (V := V) hS hS₀ hL hU hR
  have h0_mem : (0 : ℝ) ∈ openEffectiveDomain S S₀ L U R V :=
    zero_mem_openEffectiveDomain hS hS₀ hL hU hR
  have h0_Ioo : (0 : ℝ) ∈ {lam : ℝ | a < (lam : EReal) ∧ (lam : EReal) < b} :=
    (mem_openEffectiveDomain_iff S S₀ L U R V 0).1 h0_mem
  have h0_lo : slopeMinus a b φ ≤ ((deriv φ 0 : ℝ) : EReal) := by
    rw [slopeMinus_def]; exact sInf_le ⟨deriv φ 0, ⟨0, h0_Ioo, rfl⟩, rfl⟩
  have h0_hi : ((deriv φ 0 : ℝ) : EReal) ≤ slopePlus a b φ := by
    rw [slopePlus_def]; exact le_sSup ⟨deriv φ 0, ⟨0, h0_Ioo, rfl⟩, rfl⟩
  have hd_le_d : slopeMinus a b φ ≤ slopePlus a b φ := h0_lo.trans h0_hi
  rcases eq_or_lt_of_le hd_le_d with hd_eq | hd_lt
  · have hw_eq : w = deriv φ 0 := EReal.coe_eq_coe_iff.1 <|
      le_antisymm (hhi.trans (hd_eq ▸ h0_lo)) (h0_hi.trans (hd_eq ▸ hlo))
    exact lower_bound_of_deriv_eq_subset hchain hS hS₀ hL hU hR h0_mem hw_eq hδ Set.Subset.rfl
  · rcases lt_or_eq_of_le hlo with hlt_lo | heq_lo
    · rcases lt_or_eq_of_le hhi with hlt_hi | heq_hi
      · obtain ⟨η, hη_Ioo, hη_eq⟩ := exists_deriv_eq_of_mem_Ioo_slope hconv hdiff hlt_lo hlt_hi
        have hη := (mem_openEffectiveDomain_iff S S₀ L U R V η).2 hη_Ioo
        exact lower_bound_of_deriv_eq_subset hchain hS hS₀ hL hU hR hη hη_eq.symm hδ
          Set.Subset.rfl
      · have htop : slopePlus a b φ < ⊤ := heq_hi ▸ EReal.coe_lt_top w
        have hw_toReal : (slopePlus a b φ).toReal = w := by rw [← heq_hi, EReal.toReal_coe]
        have ht := tendsto_intervalLegendre_nhdsLT_slopePlus ha0 hb0 hconv hdiff hd_lt htop
        rw [hw_toReal, ← rateFunction_eq_intervalLegendre] at ht
        have ht_neg : Tendsto (fun v ↦ -(rateFunction S S₀ L U R V v : EReal)) (𝓝[<] w)
            (𝓝 (-(rateFunction S S₀ L U R V w : EReal))) :=
          (continuous_neg.comp continuous_coe_ennreal_ereal).tendsto _ |>.comp ht
        obtain ⟨v₀, hv₀_lo, hv₀_hi⟩ := EReal.exists_between_coe_real hlt_lo
        have hv₀_lt : v₀ < w := EReal.coe_lt_coe_iff.1 hv₀_hi
        let v_lo : ℝ := max v₀ (w - δ / 2)
        have hv_lo_lt : v_lo < w := max_lt hv₀_lt (by linarith)
        refine le_of_tendsto ht_neg ?_
        filter_upwards [Ioo_mem_nhdsLT hv_lo_lt] with v hv
        have hv_lo' : slopeMinus a b φ < (v : EReal) :=
          hv₀_lo.trans_le (EReal.coe_le_coe_iff.2 ((le_max_left _ _).trans hv.1.le))
        have hv_hi' : (v : EReal) < slopePlus a b φ :=
          heq_hi ▸ EReal.coe_lt_coe_iff.2 hv.2
        obtain ⟨η, hη_Ioo, hη_eq⟩ := exists_deriv_eq_of_mem_Ioo_slope hconv hdiff hv_lo' hv_hi'
        have hη := (mem_openEffectiveDomain_iff S S₀ L U R V η).2 hη_Ioo
        have hsub : Set.Ioo (v - δ / 2) (v + δ / 2) ⊆ Set.Ioo (w - δ) (w + δ) := fun x hx ↦ by
          have hv1 : w - δ / 2 < v := (le_max_right _ _).trans_lt hv.1
          have hv2 : v < w := hv.2
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact lower_bound_of_deriv_eq_subset hchain hS hS₀ hL hU hR hη hη_eq.symm
          (half_pos hδ) hsub
    · have hbot : ⊥ < slopeMinus a b φ := heq_lo ▸ EReal.bot_lt_coe w
      have hw_toReal : (slopeMinus a b φ).toReal = w := by
        dsimp only [a, b, φ]
        rw [heq_lo, EReal.toReal_coe]
      have ht := tendsto_intervalLegendre_nhdsGT_slopeMinus ha0 hb0 hconv hdiff hbot hd_lt
      rw [hw_toReal, ← rateFunction_eq_intervalLegendre] at ht
      have ht_neg : Tendsto (fun v ↦ -(rateFunction S S₀ L U R V v : EReal)) (𝓝[>] w)
          (𝓝 (-(rateFunction S S₀ L U R V w : EReal))) :=
        (continuous_neg.comp continuous_coe_ennreal_ereal).tendsto _ |>.comp ht
      have hlt_hi : (w : EReal) < slopePlus a b φ := heq_lo ▸ hd_lt
      obtain ⟨v₀, hv₀_lo, hv₀_hi⟩ := EReal.exists_between_coe_real hlt_hi
      have hw_lt_v₀ : w < v₀ := EReal.coe_lt_coe_iff.1 hv₀_lo
      let v_hi : ℝ := min v₀ (w + δ / 2)
      have hw_lt_v_hi : w < v_hi := lt_min hw_lt_v₀ (by linarith)
      refine le_of_tendsto ht_neg ?_
      filter_upwards [Ioo_mem_nhdsGT hw_lt_v_hi] with v hv
      have hv_lo' : slopeMinus a b φ < (v : EReal) :=
        heq_lo ▸ EReal.coe_lt_coe_iff.2 hv.1
      have hv_hi' : (v : EReal) < slopePlus a b φ :=
        (EReal.coe_le_coe_iff.2 (hv.2.le.trans (min_le_left _ _))).trans_lt hv₀_hi
      obtain ⟨η, hη_Ioo, hη_eq⟩ := exists_deriv_eq_of_mem_Ioo_slope hconv hdiff hv_lo' hv_hi'
      have hη := (mem_openEffectiveDomain_iff S S₀ L U R V η).2 hη_Ioo
      have hsub : Set.Ioo (v - δ / 2) (v + δ / 2) ⊆ Set.Ioo (w - δ) (w + δ) := fun x hx ↦ by
        have hv1 : w < v := hv.1
        have hv2 : v < w + δ / 2 := hv.2.trans_le (min_le_right _ _)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact lower_bound_of_deriv_eq_subset hchain hS hS₀ hL hU hR hη hη_eq.symm
        (half_pos hδ) hsub

end ClosureSlopeLowerBound

/-! ### 3. Steepness Breakdown `w > d_+` and Endpoint Formula -/

section SteepnessBreakdown

/-- Whenever `λ_+ < +∞`, the upper generalized Rayleigh extremum `ξ_+` is strictly positive and
`λ_+.toReal = ξ_+⁻¹`. -/
theorem xiPlus_pos_and_lambdaPlus_toReal_eq {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    (hb : lambdaPlus S S₀ L U R V < ⊤) :
    0 < xiPlus S S₀ L U R V ∧ (lambdaPlus S S₀ L U R V).toReal = (xiPlus S S₀ L U R V)⁻¹ := by
  let b := lambdaPlus S S₀ L U R V
  let ξp := xiPlus S S₀ L U R V
  let ξm := xiMinus S S₀ L U R V
  have hb_pos : 0 < b := zero_lt_lambdaPlus hS hS₀ hL hU hR
  have hb_coe : (b.toReal : EReal) = b :=
    EReal.coe_toReal hb.ne ((EReal.bot_lt_coe 0).trans hb_pos).ne'
  have hξ_le : ξm ≤ ξp := xiMinus_le_xiPlus hS hS₀ hL hU hR
  have hξp_pos : 0 < ξp := by
    by_contra hle
    have hξp_nonpos : ξp ≤ 0 := not_lt.1 hle
    let t : ℝ := max 1 (b.toReal + 1)
    have ht_pos : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
    have ht_mem : t ∈ openEffectiveDomain S S₀ L U R V := by
      rw [openEffectiveDomain_eq_strict_xi hS hS₀ hL hU hR]
      have htp : t * ξp ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hξp_nonpos
      exact ⟨((mul_le_mul_of_nonneg_left hξ_le ht_pos.le).trans htp).trans_lt zero_lt_one,
        htp.trans_lt zero_lt_one⟩
    have hlt_b : (t : EReal) < b := (mem_openEffectiveDomain_iff S S₀ L U R V t).1 ht_mem |>.2
    rw [← hb_coe, EReal.coe_lt_coe_iff] at hlt_b
    linarith [le_max_right 1 (b.toReal + 1)]
  have hb_toReal_pos : 0 < b.toReal := EReal.coe_pos.1 (hb_coe.symm ▸ hb_pos)
  refine ⟨hξp_pos, le_antisymm ?_ ?_⟩
  · by_contra hlt
    have hgt : ξp⁻¹ < b.toReal := lt_of_not_ge hlt
    let t : ℝ := (ξp⁻¹ + b.toReal) / 2
    have ht_pos : 0 < t := by positivity
    have ht_mem : t ∈ openEffectiveDomain S S₀ L U R V := by
      rw [mem_openEffectiveDomain_iff]
      refine ⟨(lambdaMinus_lt_zero hS hS₀ hL hU hR).trans (EReal.coe_pos.2 ht_pos), ?_⟩
      change (t : EReal) < b
      rw [← hb_coe, EReal.coe_lt_coe_iff]
      dsimp [t]; linarith
    rw [openEffectiveDomain_eq_strict_xi hS hS₀ hL hU hR] at ht_mem
    have h1 : t < ξp⁻¹ := by rw [← one_div, lt_div_iff₀ hξp_pos]; exact ht_mem.2
    dsimp [t] at h1; linarith
  · by_contra hlt
    have hlt' : b.toReal < ξp⁻¹ := lt_of_not_ge hlt
    let t : ℝ := (b.toReal + ξp⁻¹) / 2
    have ht_pos : 0 < t := by positivity
    have ht_lt_inv : t < ξp⁻¹ := by dsimp [t]; linarith
    have ht_mul : t * ξp < 1 := by
      rw [← one_div, lt_div_iff₀ hξp_pos] at ht_lt_inv; exact ht_lt_inv
    have ht_mem : t ∈ openEffectiveDomain S S₀ L U R V := by
      rw [openEffectiveDomain_eq_strict_xi hS hS₀ hL hU hR]
      exact ⟨(mul_le_mul_of_nonneg_left hξ_le ht_pos.le).trans_lt ht_mul, ht_mul⟩
    have hlt_b : (t : EReal) < b := (mem_openEffectiveDomain_iff S S₀ L U R V t).1 ht_mem |>.2
    rw [← hb_coe, EReal.coe_lt_coe_iff] at hlt_b
    dsimp [t] at hlt_b; linarith

/-- Right affine stretch of `rateFunction` when `d_+ < w`: if `λ_+ = +∞`, then `I(w) = +∞`; if
`λ_+ < +∞`, then `φ_+` is finite and `I(w) = w λ_+ - φ_+`. -/
theorem rateFunction_of_slopePlus_lt {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    {w : ℝ}
    (hw : slopePlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V) < (w : EReal)) :
    (lambdaPlus S S₀ L U R V = ⊤ → rateFunction S S₀ L U R V w = ⊤) ∧
      (lambdaPlus S S₀ L U R V < ⊤ →
        ⊥ < cgfPlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V) (asymptoticCGF S U V) ∧
        cgfPlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V) (asymptoticCGF S U V) < ⊤ ∧
        rateFunction S S₀ L U R V w =
          ENNReal.ofReal (w * (lambdaPlus S S₀ L U R V).toReal -
            (cgfPlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
              (asymptoticCGF S U V)).toReal)) := by
  rw [rateFunction_eq_intervalLegendre]
  exact intervalLegendre_of_slopePlus_lt (lambdaMinus_lt_zero hS hS₀ hL hU hR)
    (zero_lt_lambdaPlus hS hS₀ hL hU hR) (convexOn_asymptoticCGF_Ioo hS hS₀ hL hU hR)
    (differentiableAt_asymptoticCGF_Ioo hS hS₀ hL hU hR) (asymptoticCGF_zero hS) hw

private lemma neg_log_one_sub_mul_ge {lam η m ν : ℝ} (hlam : 0 ≤ lam) (hle : lam ≤ η)
    (hν : ν ≤ m) (hpos_lam : 0 < 1 - lam * m) (hpos_η : 0 < 1 - η * m) :
    -Real.log (1 - lam * m) + (η - lam) * min 0 ν ≤ -Real.log (1 - η * m) := by
  by_cases hm : 0 ≤ m
  · have h1 : 1 - η * m ≤ 1 - lam * m := by nlinarith
    have hlog : Real.log (1 - η * m) ≤ Real.log (1 - lam * m) :=
      Real.log_le_log hpos_η h1
    have hmin : (η - lam) * min 0 ν ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hle) (min_le_left _ _)
    linarith
  · have hm_lt : m < 0 := not_le.1 hm
    have hden_ge : 1 ≤ 1 - lam * m := by nlinarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos_η hpos_lam)
    rw [Real.log_div hpos_η.ne' hpos_lam.ne'] at hlog
    have hnum_nonneg : 0 ≤ -(η - lam) * m := by nlinarith
    have hfrac : (1 - η * m) / (1 - lam * m) - 1 = (-(η - lam) * m) / (1 - lam * m) := by
      rw [div_sub_one hpos_lam.ne']; ring
    rw [hfrac] at hlog
    have hdiv_le : (-(η - lam) * m) / (1 - lam * m) ≤ -(η - lam) * m :=
      div_le_self hnum_nonneg hden_ge
    have hmin_le : min 0 ν ≤ m := (min_le_right 0 ν).trans hν
    have hmin_mul : (η - lam) * min 0 ν ≤ (η - lam) * m :=
      mul_le_mul_of_nonneg_left hmin_le (sub_nonneg.2 hle)
    linarith

private lemma abs_div_one_sub_mul_le {η m ν : ℝ} (hη : 0 ≤ η) (hν : ν ≤ m) :
    |m| / (1 - η * m) ≤ m / (1 - η * m) - 2 * min 0 ν := by
  by_cases hm : 0 ≤ m
  · rw [abs_of_nonneg hm]
    linarith [min_le_left (0 : ℝ) ν]
  · have hm_lt : m < 0 := not_le.1 hm
    rw [abs_of_neg hm_lt]
    have hden_ge : 1 ≤ 1 - η * m := by nlinarith
    have hdiff : (-m) / (1 - η * m) - m / (1 - η * m) = (-2 * m) / (1 - η * m) := by ring
    have hdiv_le : (-2 * m) / (1 - η * m) ≤ -2 * m :=
      div_le_self (by linarith) hden_ge
    have hmin_le : min 0 ν ≤ m := (min_le_right 0 ν).trans hν
    linarith

private lemma card_fin_prod (N d : ℕ) :
    ((Finset.univ : Finset (Fin (N + 2) × Fin d)).card : ℝ) = (N + 2 : ℝ) * (d : ℝ) := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast; ring

private lemma tilted_log_lower_of_tendsto_lambdaPlus {d : ℕ} [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    (hb_lt_top : lambdaPlus S S₀ L U R V < ⊤)
    (hcgf_bot : ⊥ < cgfPlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V))
    (hcgf_top : cgfPlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V) < ⊤)
    {η : ℕ → ℝ}
    (hη_inv : ∀ᶠ N : ℕ in atTop,
      η N < (Finset.univ.sup' Finset.univ_nonempty
        (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues)⁻¹)
    (hη_lim : Tendsto η atTop (𝓝 (lambdaPlus S S₀ L U R V).toReal))
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∀ᶠ N : ℕ in atTop,
      (cgfPlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
          (asymptoticCGF S U V)).toReal - ε₁ <
        (N + 2 : ℝ)⁻¹ * Real.log
          (∫ ω, Real.exp (η N * quadraticFunctional L U R V X (N + 2) ω) ∂P) := by
  let W := quadraticFunctional L U R V X
  let a := lambdaMinus S S₀ L U R V
  let b := lambdaPlus S S₀ L U R V
  let φ := asymptoticCGF S U V
  have ha0 : a < 0 := lambdaMinus_lt_zero hS hS₀ hL hU hR
  have hb_pos : 0 < b := zero_lt_lambdaPlus hS hS₀ hL hU hR
  have hb_coe : (b.toReal : EReal) = b :=
    EReal.coe_toReal hb_lt_top.ne ((EReal.bot_lt_coe 0).trans hb_pos).ne'
  have hb_toReal_pos : 0 < b.toReal := EReal.coe_pos.1 (hb_coe.symm ▸ hb_pos)
  let φ_plus := (cgfPlus a b φ).toReal
  have hφ_coe : (φ_plus : EReal) = cgfPlus a b φ :=
    EReal.coe_toReal hcgf_top.ne hcgf_bot.ne'
  obtain ⟨hξp_pos, _⟩ := xiPlus_pos_and_lambdaPlus_toReal_eq hS hS₀ hL hU hR hb_lt_top
  let m : ∀ N : ℕ, (Fin (N + 2) × Fin d) → ℝ := fun N ↦
    (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues
  let ξ_N : ℕ → ℝ := fun N ↦ Finset.univ.sup' Finset.univ_nonempty (m N)
  let ν_N : ℕ → ℝ := fun N ↦ Finset.univ.inf' Finset.univ_nonempty (m N)
  obtain ⟨ht_inf, ht_sup, _⟩ := lem_lambdaset (V := V) hS hS₀ hL hU hR
  have hξ_lim : Tendsto ξ_N atTop (𝓝 (xiPlus S S₀ L U R V)) :=
    ht_sup.congr fun N ↦ sSup_genRayleigh_eq_sup'_eigenvalues hS₀ hL hU hR N
  have hν_lim : Tendsto ν_N atTop (𝓝 (xiMinus S S₀ L U R V)) :=
    ht_inf.congr fun N ↦ sInf_genRayleigh_eq_inf'_eigenvalues hS₀ hL hU hR N
  have hcgf_lt : Tendsto φ (𝓝[<] b.toReal) (𝓝 φ_plus) := by
    have ht := tendsto_cgfPlus_asymptoticCGF (V := V) hS hS₀ hL hU hR
    rw [← hφ_coe] at ht
    have hcomap : Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a b] b) = 𝓝[<] b.toReal := by
      rw [show 𝓝[Set.Ioo a b] b = 𝓝[<] (b.toReal : EReal) by
        rw [← hb_coe]
        exact nhdsWithin_Ioo_eq_nhdsLT (lt_of_lt_of_eq (ha0.trans hb_pos) hb_coe.symm),
        nhdsWithin, EReal.nhds_coe, Filter.comap_inf, Filter.comap_map EReal.coe_injective,
        Filter.comap_principal, show ((↑) : ℝ → EReal) ⁻¹' Set.Iio (b.toReal : EReal) =
          Set.Iio b.toReal by ext x; simp, ← nhdsWithin]
    rw [hcomap] at ht
    exact EReal.tendsto_coe.1 ht
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (NeZero.pos d)
  let c_neg : ℝ := (d : ℝ) * (|xiMinus S S₀ L U R V| + 1)
  have hc_neg_pos : 0 < c_neg := mul_pos hd_pos (by positivity)
  have hlam_mem := Filter.Eventually.and (Ioo_mem_nhdsLT hb_toReal_pos)
    ((hcgf_lt.eventually (Ioi_mem_nhds (by linarith : φ_plus - ε₁ / 2 < φ_plus))).and
      (Ioo_mem_nhdsLT (by linarith [div_pos hε₁ (mul_pos (by norm_num : (0 : ℝ) < 4)
        hc_neg_pos)] : b.toReal - ε₁ / (4 * c_neg) < b.toReal)))
  obtain ⟨lam, hlam_Ioo, hφ_lam, hlam_close⟩ := hlam_mem.exists
  have hlam_mem_dom : lam ∈ openEffectiveDomain S S₀ L U R V := by
    rw [mem_openEffectiveDomain_iff]
    refine ⟨ha0.trans (EReal.coe_pos.2 hlam_Ioo.1), ?_⟩
    change (lam : EReal) < b
    rw [← hb_coe, EReal.coe_lt_coe_iff]; exact hlam_Ioo.2
  have hcgf_N : Tendsto (fun N : ℕ ↦ (N + 2 : ℝ)⁻¹ *
        Real.log (∫ ω, Real.exp (lam * W (N + 2) ω) ∂P))
      atTop (𝓝 (φ lam)) := by
    dsimp only [W, φ]
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (prop_cgf hchain hS hS₀ hL hU hR hlam_mem_dom).comp (tendsto_add_atTop_nat 2)
  have hstep : b.toReal < lam + ε₁ / (2 * c_neg) := by
    have hle4 : ε₁ / (4 * c_neg) < ε₁ / (2 * c_neg) :=
      div_lt_div_of_pos_left hε₁ (by positivity) (by linarith)
    linarith [hlam_close.1]
  have hlam_ev : ∀ᶠ N : ℕ in atTop,
      lam < η N ∧ 0 < ξ_N N ∧ η N < (ξ_N N)⁻¹ ∧
        -(|xiMinus S S₀ L U R V| + 1) ≤ ν_N N ∧ η N - lam < ε₁ / (2 * c_neg) ∧
        φ_plus - ε₁ / 2 < (N + 2 : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (lam * W (N + 2) ω) ∂P) :=
    (hη_lim.eventually (Ioi_mem_nhds hlam_Ioo.2)).and <|
      (hξ_lim.eventually (Ioi_mem_nhds hξp_pos)).and <|
      hη_inv.and <|
      ((hν_lim.eventually (Ioi_mem_nhds
        (by linarith [neg_abs_le (xiMinus S S₀ L U R V)] :
          -(|xiMinus S S₀ L U R V| + 1) < xiMinus S S₀ L U R V))).mono fun _ h ↦ h.le).and <|
      ((hη_lim.eventually (Iio_mem_nhds hstep)).mono fun _ h ↦ by linarith).and <|
      (hcgf_N.eventually (Ioi_mem_nhds hφ_lam))
  filter_upwards [hlam_ev] with N ⟨hlam_η, hξ_pos, hη_invN, hν_ge, hdiff_η, hcgf_lo⟩
  have hpos_lam := posDef_invTrajectoryCov_sub_smul_of_mem_Ico hS₀ hL hU hR N hξ_pos
    ⟨hlam_Ioo.1.le, hlam_η.trans hη_invN⟩
  have hpos_η := posDef_invTrajectoryCov_sub_smul_of_mem_Ico hS₀ hL hU hR N hξ_pos
    ⟨(hlam_Ioo.1.trans hlam_η).le, hη_invN⟩
  have heig_lam := (posDef_invTrajectoryCov_sub_smul_iff_eigenvalues hS₀ hL hU hR N lam).1 hpos_lam
  have heig_η := (posDef_invTrajectoryCov_sub_smul_iff_eigenvalues hS₀ hL hU hR N (η N)).1 hpos_η
  have hlog_lam := log_integral_exp_quadraticFunctional_eq_sum_eigenvalues
    hchain hS₀ hL hU hR N lam hpos_lam
  have hlog_η := log_integral_exp_quadraticFunctional_eq_sum_eigenvalues
    hchain hS₀ hL hU hR N (η N) hpos_η
  have hsum_le : ∑ i : Fin (N + 2) × Fin d,
        (-Real.log (1 - lam * m N i) + (η N - lam) * min 0 (ν_N N)) ≤
      ∑ i : Fin (N + 2) × Fin d, -Real.log (1 - η N * m N i) :=
    Finset.sum_le_sum fun i _ ↦
      neg_log_one_sub_mul_ge hlam_Ioo.1.le hlam_η.le
        (Finset.inf'_le _ (Finset.mem_univ i)) (sub_pos.2 (heig_lam i)) (sub_pos.2 (heig_η i))
  have hsum_lhs : ∑ i : Fin (N + 2) × Fin d,
        (-Real.log (1 - lam * m N i) + (η N - lam) * min 0 (ν_N N)) =
      (∑ i : Fin (N + 2) × Fin d, -Real.log (1 - lam * m N i)) +
        ((N + 2 : ℝ) * (d : ℝ)) * ((η N - lam) * min 0 (ν_N N)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_fin_prod]
  have hscaled := mul_le_mul_of_nonneg_left (hsum_lhs ▸ hsum_le)
    (by positivity : 0 ≤ (2 * (N + 2 : ℝ))⁻¹)
  have hlam_eq : (2 * (N + 2 : ℝ))⁻¹ *
        ∑ i : Fin (N + 2) × Fin d, -Real.log (1 - lam * m N i) =
      (N + 2 : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (lam * W (N + 2) ω) ∂P) := by
    rw [hlog_lam]; simp only [Finset.sum_neg_distrib, m]; rw [mul_inv]; ring
  have hη_eq : (2 * (N + 2 : ℝ))⁻¹ *
        ∑ i : Fin (N + 2) × Fin d, -Real.log (1 - η N * m N i) =
      (N + 2 : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (η N * W (N + 2) ω) ∂P) := by
    rw [hlog_η]; simp only [Finset.sum_neg_distrib, m]; rw [mul_inv]; ring
  have herr_ge : -(ε₁ / 2) <
      (2 * (N + 2 : ℝ))⁻¹ * (((N + 2 : ℝ) * (d : ℝ)) * ((η N - lam) * min 0 (ν_N N))) := by
    have hmin_ge : -c_neg ≤ (d : ℝ) * min 0 (ν_N N) := by
      have h1 : -(|xiMinus S S₀ L U R V| + 1) ≤ min 0 (ν_N N) :=
        le_min (by linarith [abs_nonneg (xiMinus S S₀ L U R V)]) hν_ge
      dsimp [c_neg]; nlinarith [show (0 : ℝ) ≤ d by positivity]
    have hmul : -(ε₁ / 2) < (η N - lam) * ((d : ℝ) * min 0 (ν_N N)) := by
      have h1 := mul_le_mul_of_nonneg_left hmin_ge (sub_nonneg.2 hlam_η.le)
      have h2 : -((ε₁ / (2 * c_neg)) * c_neg) < (η N - lam) * (-c_neg) := by nlinarith
      have h3 : -((ε₁ / (2 * c_neg)) * c_neg) = -(ε₁ / 2) := by field_simp [hc_neg_pos.ne']
      linarith
    have hsimp : (2 * (N + 2 : ℝ))⁻¹ * (((N + 2 : ℝ) * (d : ℝ)) *
        ((η N - lam) * min 0 (ν_N N))) =
        (1 / 2 : ℝ) * ((η N - lam) * ((d : ℝ) * min 0 (ν_N N))) := by
      field_simp [show (N + 2 : ℝ) ≠ 0 by positivity]
    rw [hsimp]; linarith
  rw [mul_add, hlam_eq, hη_eq] at hscaled
  dsimp only [φ_plus, a, b, φ] at hcgf_lo
  dsimp only [W] at hscaled
  linarith

private lemma tilted_smallBall_of_eta {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {w : ℝ} {η : ℕ → ℝ}
    (hν_lim : Tendsto (fun N ↦ Finset.univ.inf' Finset.univ_nonempty
        (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues)
      atTop (𝓝 (xiMinus S S₀ L U R V)))
    (hξ_pos : ∀ᶠ N : ℕ in atTop,
      0 < Finset.univ.sup' Finset.univ_nonempty
        (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues)
    (hη_spec : ∀ᶠ N : ℕ in atTop,
      η N ∈ Set.Ioo 0 (Finset.univ.sup' Finset.univ_nonempty
        (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues)⁻¹ ∧
      (2 * (N + 2 : ℝ))⁻¹ * ∑ i : Fin (N + 2) × Fin d,
        (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i /
          (1 - η N * (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues i) = w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal p ≤ tiltedProb P (quadraticFunctional L U R V X) (η N) (N + 2)
        {ω | |quadraticFunctional L U R V X (N + 2) ω / (N + 2 : ℝ) - w| < ε} := by
  let W := quadraticFunctional L U R V X
  let m : ∀ N : ℕ, (Fin (N + 2) × Fin d) → ℝ := fun N ↦
    (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues
  let ξ_N : ℕ → ℝ := fun N ↦ Finset.univ.sup' Finset.univ_nonempty (m N)
  let ν_N : ℕ → ℝ := fun N ↦ Finset.univ.inf' Finset.univ_nonempty (m N)
  let D : ℝ := 1 + |w| + 3 * (d : ℝ) * |xiMinus S S₀ L U R V|
  have hD_pos : 0 < D := by positivity
  obtain ⟨p, hp_pos, hp⟩ := lem_dembo_stdGaussian_sq_sub_one (div_pos hε hD_pos)
  refine ⟨p, hp_pos, ?_⟩
  have hν_bound : ∀ᶠ N : ℕ in atTop, (d : ℝ) * |min 0 (ν_N N)| ≤
      3 * (d : ℝ) * |xiMinus S S₀ L U R V| + 1 := by
    have hlim : Tendsto (fun N ↦ (d : ℝ) * |min 0 (ν_N N)|) atTop
        (𝓝 ((d : ℝ) * |min 0 (xiMinus S S₀ L U R V)|)) :=
      (continuous_const.mul
        (continuous_abs.comp (continuous_const.min continuous_id))).tendsto _ |>.comp hν_lim
    refine (hlim.eventually (Iio_mem_nhds ?_)).mono fun _ h ↦ h.le
    have hle1 : |min 0 (xiMinus S S₀ L U R V)| ≤ |xiMinus S S₀ L U R V| := by
      rcases le_total (xiMinus S S₀ L U R V) 0 with h0 | h0
      · rw [min_eq_right h0]
      · rw [min_eq_left h0, abs_zero]; exact abs_nonneg _
    have hle_d := mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg d)
    linarith [mul_nonneg (Nat.cast_nonneg d) (abs_nonneg (xiMinus S S₀ L U R V))]
  filter_upwards [hξ_pos, hη_spec, hν_bound] with N hξN hηN hνb
  have hη_Ico : η N ∈ Set.Ico 0 (ξ_N N)⁻¹ := ⟨hηN.1.1.le, hηN.1.2⟩
  have hpos := posDef_invTrajectoryCov_sub_smul_of_mem_Ico hS₀ hL hU hR N hξN hη_Ico
  have heig := (posDef_invTrajectoryCov_sub_smul_iff_eigenvalues hS₀ hL hU hR N (η N)).1 hpos
  obtain ⟨Y, _, hY_indep, hY_law, hW_eq⟩ :=
    exists_tilted_whitened_gaussian hchain hS₀ hL hU hR N (η N) hpos
  have hint_tilt : Integrable (fun ω ↦ Real.exp (η N * W (N + 2) ω)) P :=
    (integrable_exp_quadraticFunctional_iff hchain hS₀ hL hU hR N (η N)).2 hpos
  have : IsProbabilityMeasure (tiltedProb P W (η N) (N + 2)) := by
    rw [tiltedProb_def]; exact isProbabilityMeasure_tilted hint_tilt
  let a_N : (Fin (N + 2) × Fin d) → ℝ := fun i ↦
    (2 * (N + 2 : ℝ) * D)⁻¹ * (m N i / (1 - η N * m N i))
  have ha_norm_le : ∑ i : Fin (N + 2) × Fin d, |a_N i| ≤ 1 := by
    have hfac_pos : 0 < 2 * (N + 2 : ℝ) * D := by positivity
    have hterm : ∀ i : Fin (N + 2) × Fin d, |a_N i| =
        (2 * (N + 2 : ℝ) * D)⁻¹ * (|m N i| / (1 - η N * m N i)) := fun i ↦ by
      dsimp [a_N]
      rw [abs_mul, abs_of_pos (inv_pos.2 hfac_pos), abs_div, abs_of_pos (sub_pos.2 (heig i))]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_le : ∑ i : Fin (N + 2) × Fin d, |m N i| / (1 - η N * m N i) ≤
        ∑ i : Fin (N + 2) × Fin d, (m N i / (1 - η N * m N i) - 2 * min 0 (ν_N N)) :=
      Finset.sum_le_sum fun i _ ↦
        abs_div_one_sub_mul_le hηN.1.1.le (Finset.inf'_le _ (Finset.mem_univ i))
    have hsum_rhs :
        ∑ i : Fin (N + 2) × Fin d, (m N i / (1 - η N * m N i) - 2 * min 0 (ν_N N)) =
          2 * (N + 2 : ℝ) * w - ((N + 2 : ℝ) * (d : ℝ)) * (2 * min 0 (ν_N N)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_fin_prod]
      have hw_eq : ∑ i : Fin (N + 2) × Fin d, m N i / (1 - η N * m N i) =
          2 * (N + 2 : ℝ) * w := by
        rw [← hηN.2, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      rw [hw_eq]
    have hbound_num : (2 * (N + 2 : ℝ) * D)⁻¹ *
        (∑ i : Fin (N + 2) × Fin d, |m N i| / (1 - η N * m N i)) ≤
        D⁻¹ * (w - (d : ℝ) * min 0 (ν_N N)) :=
      (mul_le_mul_of_nonneg_left (hsum_le.trans_eq hsum_rhs) (by positivity)).trans_eq
        (by field_simp [hD_pos.ne', show (N + 2 : ℝ) ≠ 0 by positivity])
    have hD_le : w - (d : ℝ) * min 0 (ν_N N) ≤ D := by
      rw [sub_eq_add_neg, ← mul_neg, ← abs_of_nonpos (min_le_left (0 : ℝ) (ν_N N))]
      linarith [le_abs_self w]
    exact hbound_num.trans
      ((mul_le_mul_of_nonneg_left hD_le (inv_nonneg.2 hD_pos.le)).trans_eq
        (inv_mul_cancel₀ hD_pos.ne'))
  have hevent : {ω | |∑ i : Fin (N + 2) × Fin d, a_N i * ((Y i ω) ^ 2 - 1)| < ε / D} =
      {ω | |W (N + 2) ω / (N + 2 : ℝ) - w| < ε} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    have hsum_ω : ∑ i : Fin (N + 2) × Fin d, a_N i * ((Y i ω) ^ 2 - 1) =
        (W (N + 2) ω / (N + 2 : ℝ) - w) / D := by
      have hw_eq : (2 * (N + 2 : ℝ))⁻¹ *
          ∑ i : Fin (N + 2) × Fin d, m N i / (1 - η N * m N i) = w := hηN.2
      have hW_ω : W (N + 2) ω / (N + 2 : ℝ) = (2 * (N + 2 : ℝ))⁻¹ *
          ∑ i : Fin (N + 2) × Fin d, (m N i / (1 - η N * m N i)) * (Y i ω) ^ 2 := by
        have h1 := hW_eq ω; change W (N + 2) ω = _ at h1; rw [h1]; dsimp only [m]
        have halg : ∀ s : ℝ, (1 / 2 : ℝ) * s / (N + 2 : ℝ) =
            (2 * (N + 2 : ℝ))⁻¹ * s := fun s ↦ by rw [mul_inv]; ring
        exact halg _
      have hfac : ∀ i, a_N i * ((Y i ω) ^ 2 - 1) = D⁻¹ * ((2 * (N + 2 : ℝ))⁻¹ *
          ((m N i / (1 - η N * m N i)) * (Y i ω) ^ 2 - m N i / (1 - η N * m N i))) := fun i ↦ by
        dsimp [a_N]; rw [mul_inv, mul_inv]; ring
      simp_rw [hfac, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
      rw [← hW_ω, hw_eq]; ring
    rw [hsum_ω, abs_div, abs_of_pos hD_pos, div_lt_div_iff_of_pos_right hD_pos]
  simpa only [hevent] using hp hY_indep hY_law a_N ha_norm_le

/-- Lower large deviation bound when `w > d_+` via time-dependent exponential tilting and the
Bryc–Dembo small-ball inequality. -/
theorem lower_bound_of_slopePlus_lt {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {w : ℝ}
    (hw : slopePlus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V) < (w : EReal))
    {δ : ℝ} (hδ : 0 < δ) :
    -(rateFunction S S₀ L U R V w : EReal) ≤
      liminf (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P.map (fun ω ↦ quadraticFunctional L U R V X N ω / (N : ℝ))
          (Set.Ioo (w - δ) (w + δ)))) atTop := by
  let W := quadraticFunctional L U R V X
  have hW : ∀ N, Measurable (W N) := fun N ↦
    measurable_quadraticFunctional L U R V hchain.measurable_X N
  let a := lambdaMinus S S₀ L U R V
  let b := lambdaPlus S S₀ L U R V
  let φ := asymptoticCGF S U V
  have ha0 : a < 0 := lambdaMinus_lt_zero hS hS₀ hL hU hR
  obtain ⟨hb_top, hb_lt⟩ := rateFunction_of_slopePlus_lt hS hS₀ hL hU hR hw
  rcases eq_or_lt_of_le (le_top : b ≤ ⊤) with hb_eq_top | hb_lt_top
  · rw [hb_top hb_eq_top]
    exact bot_le
  · obtain ⟨hξp_pos, hb_toReal_eq⟩ :=
      xiPlus_pos_and_lambdaPlus_toReal_eq hS hS₀ hL hU hR hb_lt_top
    obtain ⟨hcgf_bot, hcgf_top, hrate⟩ := hb_lt hb_lt_top
    have hb_pos : 0 < b := zero_lt_lambdaPlus hS hS₀ hL hU hR
    have hb_coe : (b.toReal : EReal) = b :=
      EReal.coe_toReal hb_lt_top.ne ((EReal.bot_lt_coe 0).trans hb_pos).ne'
    have hb_toReal_pos : 0 < b.toReal := EReal.coe_pos.1 (hb_coe.symm ▸ hb_pos)
    let φ_plus := (cgfPlus a b φ).toReal
    have hneg_rate :
        -(rateFunction S S₀ L U R V w : EReal) ≤ ((φ_plus - w * b.toReal : ℝ) : EReal) := by
      rw [hrate, show φ_plus - w * b.toReal = -(w * b.toReal - φ_plus) by ring]
      exact ereal_neg_ofReal_le _
    let m : ∀ N : ℕ, (Fin (N + 2) × Fin d) → ℝ := fun N ↦
      (isHermitian_whitenedQuadMatrix hL hU hR S S₀ V N).eigenvalues
    let ξ_N : ℕ → ℝ := fun N ↦ Finset.univ.sup' Finset.univ_nonempty (m N)
    let ν_N : ℕ → ℝ := fun N ↦ Finset.univ.inf' Finset.univ_nonempty (m N)
    let g : ℕ → ℝ → ℝ := fun N t ↦
      (2 * (N + 2 : ℝ))⁻¹ * ∑ i : Fin (N + 2) × Fin d, m N i / (1 - t * m N i)
    obtain ⟨ht_inf, ht_sup, _⟩ := lem_lambdaset (V := V) hS hS₀ hL hU hR
    have hξ_lim : Tendsto ξ_N atTop (𝓝 (xiPlus S S₀ L U R V)) :=
      ht_sup.congr fun N ↦ sSup_genRayleigh_eq_sup'_eigenvalues hS₀ hL hU hR N
    have hν_lim : Tendsto ν_N atTop (𝓝 (xiMinus S S₀ L U R V)) :=
      ht_inf.congr fun N ↦ sInf_genRayleigh_eq_inf'_eigenvalues hS₀ hL hU hR N
    have hξ_inv_lim : Tendsto (fun N ↦ (ξ_N N)⁻¹) atTop (𝓝 b.toReal) := by
      rw [hb_toReal_eq]; exact hξ_lim.inv₀ hξp_pos.ne'
    have h0_mem : (0 : ℝ) ∈ openEffectiveDomain S S₀ L U R V :=
      zero_mem_openEffectiveDomain hS hS₀ hL hU hR
    have hderiv_lt : ∀ t ∈ openEffectiveDomain S S₀ L U R V, deriv φ t < w := fun t ht ↦ by
      have hle : ((deriv φ t : ℝ) : EReal) ≤ slopePlus a b φ := by
        rw [slopePlus_def]
        exact le_sSup
          ⟨deriv φ t, ⟨t, (mem_openEffectiveDomain_iff S S₀ L U R V t).1 ht, rfl⟩, rfl⟩
      exact EReal.coe_lt_coe_iff.1 (hle.trans_lt hw)
    have hg0_lim : Tendsto (fun N ↦ g N 0) atTop (𝓝 (deriv φ 0)) := by
      have hdt := (tendsto_deriv_cgf hchain hS hS₀ hL hU hR h0_mem).comp (tendsto_add_atTop_nat 2)
      refine hdt.congr fun N ↦ ?_
      have hpos0 : (invTrajectoryCov S S₀ N - (0 : ℝ) • quadMatrix L U R V N).PosDef := by
        rw [posDef_invTrajectoryCov_sub_smul_iff_eigenvalues hS₀ hL hU hR N 0]
        intro _; norm_num
      simpa [g, m, W, Nat.cast_add, Nat.cast_ofNat] using
        deriv_finiteCGF hchain hS₀ hL hU hR N hpos0
    have hev_cond : ∀ᶠ N : ℕ in atTop, 0 < ξ_N N ∧ g N 0 < w :=
      (hξ_lim.eventually (Ioi_mem_nhds hξp_pos)).and
        (hg0_lim.eventually (Iio_mem_nhds (hderiv_lt 0 h0_mem)))
    have hex_η : ∀ N : ℕ, 0 < ξ_N N → g N 0 < w →
        ∃ t ∈ Set.Ioo 0 (ξ_N N)⁻¹, g N t = w := by
      intro N hξ hg0
      have h_top := tendsto_whitenedCGFDeriv_nhdsLT hL hU hR S S₀ V N hξ
      have h_mem := Filter.Eventually.and (Ioo_mem_nhdsLT (inv_pos.2 hξ))
        (h_top.eventually_gt_atTop w)
      obtain ⟨t₁, ht₁_Ioo, ht₁_gt⟩ := h_mem.exists
      have hIcc_sub : Set.Icc 0 t₁ ⊆ Set.Ico 0 (ξ_N N)⁻¹ := fun t ht ↦
        ⟨ht.1, ht.2.trans_lt ht₁_Ioo.2⟩
      have hcont := (continuousOn_whitenedCGFDeriv hL hU hR S S₀ V N hξ).mono hIcc_sub
      obtain ⟨η₀, hη₀_Icc, hη₀_eq⟩ := intermediate_value_Icc ht₁_Ioo.1.le hcont
        ⟨hg0.le, ht₁_gt.le⟩
      have hη₀_ne : η₀ ≠ 0 := by rintro rfl; exact hg0.ne hη₀_eq
      exact ⟨η₀, ⟨lt_of_le_of_ne hη₀_Icc.1 hη₀_ne.symm, hη₀_Icc.2.trans_lt ht₁_Ioo.2⟩, hη₀_eq⟩
    classical
    let η : ℕ → ℝ := fun N ↦
      if h : 0 < ξ_N N ∧ g N 0 < w then (hex_η N h.1 h.2).choose else 0
    have hη_spec : ∀ᶠ N : ℕ in atTop, η N ∈ Set.Ioo 0 (ξ_N N)⁻¹ ∧ g N (η N) = w := by
      filter_upwards [hev_cond] with N hN
      have hspec := (hex_η N hN.1 hN.2).choose_spec
      simpa [η, hN] using hspec
    have hη_lim : Tendsto η atTop (𝓝 b.toReal) := by
      refine Metric.tendsto_nhds.2 fun r hr ↦ ?_
      have h_hi : ∀ᶠ N : ℕ in atTop, η N < b.toReal + r := by
        filter_upwards [hη_spec,
          hξ_inv_lim.eventually (Iio_mem_nhds (show b.toReal < b.toReal + r by linarith))] with
          N hN hξN
        exact hN.1.2.trans hξN
      let t₀ : ℝ := max 0 (b.toReal - r / 2)
      have ht₀_lt : t₀ < b.toReal := max_lt hb_toReal_pos (by linarith)
      have ht₀_mem : t₀ ∈ openEffectiveDomain S S₀ L U R V := by
        rw [mem_openEffectiveDomain_iff]
        refine ⟨ha0.trans_le (EReal.coe_nonneg.2 (le_max_left _ _)), ?_⟩
        change (t₀ : EReal) < b
        rw [← hb_coe, EReal.coe_lt_coe_iff]; exact ht₀_lt
      have hgt₀_lim : Tendsto (fun N ↦ g N t₀) atTop (𝓝 (deriv φ t₀)) := by
        have hdt := (tendsto_deriv_cgf hchain hS hS₀ hL hU hR ht₀_mem).comp
          (tendsto_add_atTop_nat 2)
        have ht₀_ev : ∀ᶠ N : ℕ in atTop, 0 < ξ_N N ∧ t₀ ∈ Set.Ico 0 (ξ_N N)⁻¹ :=
          (hξ_lim.eventually (Ioi_mem_nhds hξp_pos)).and
            ((hξ_inv_lim.eventually (Ioi_mem_nhds ht₀_lt)).mono fun N hN ↦
              ⟨le_max_left _ _, hN⟩)
        refine hdt.congr' ?_
        filter_upwards [ht₀_ev] with N ⟨hξ, ht₀_Ico⟩
        have hpos := posDef_invTrajectoryCov_sub_smul_of_mem_Ico hS₀ hL hU hR N hξ ht₀_Ico
        simpa [g, m, W, Nat.cast_add, Nat.cast_ofNat] using
          deriv_finiteCGF hchain hS₀ hL hU hR N hpos
      have h_lo : ∀ᶠ N : ℕ in atTop, b.toReal - r < η N := by
        have ht₀_gt : b.toReal - r < t₀ :=
          (by linarith : b.toReal - r < b.toReal - r / 2).trans_le (le_max_right _ _)
        filter_upwards [hev_cond, hη_spec, hξ_inv_lim.eventually (Ioi_mem_nhds ht₀_lt),
          hgt₀_lim.eventually (Iio_mem_nhds (hderiv_lt t₀ ht₀_mem))] with N hN hηN hξt hgt₀
        have hmono := monotoneOn_whitenedCGFDeriv hL hU hR S S₀ V N hN.1
        have hlt_η : t₀ < η N := by
          by_contra hle
          have h1 := hmono ⟨hηN.1.1.le, hηN.1.2⟩ ⟨le_max_left _ _, hξt⟩ (not_lt.1 hle)
          change g N (η N) ≤ g N t₀ at h1
          rw [hηN.2] at h1
          linarith
        exact ht₀_gt.trans hlt_η
      filter_upwards [h_hi, h_lo] with N h1 h2
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    refine hneg_rate.trans (ereal_coe_le_of_forall_lt fun z hz_lt ↦ ?_)
    let gap : ℝ := φ_plus - w * b.toReal - z
    have hgap : 0 < gap := sub_pos.2 hz_lt
    let ε : ℝ := min (δ / 2) (gap / (4 * (b.toReal + 1)))
    have hε_pos : 0 < ε := lt_min (half_pos hδ) (by positivity)
    have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    let ε₁ : ℝ := gap / 8
    have hε₁_pos : 0 < ε₁ := by positivity
    obtain ⟨p, hp_pos, hp_ev⟩ := tilted_smallBall_of_eta hchain hS₀ hL hU hR hν_lim
      (hev_cond.mono fun _ h ↦ h.1) hη_spec hε_pos
    have hlog_ev := tilted_log_lower_of_tendsto_lambdaPlus hchain hS hS₀ hL hU hR hb_lt_top
      hcgf_bot hcgf_top (hη_spec.mono fun _ h ↦ h.1.2) hη_lim hε₁_pos
    have hp_lim : Tendsto (fun N : ℕ ↦ ((N + 2 : ℝ)⁻¹) * Real.log p) atTop (𝓝 0) := by
      have h1 := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa using h1.mul_const (Real.log p)
    have hev_z : ∀ᶠ N : ℕ in atTop, (z : EReal) ≤ (((N + 2 : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P.map (fun ω ↦ W (N + 2) ω / (N + 2 : ℝ)) (Set.Ioo (w - δ) (w + δ))) := by
      have hη_close := hη_lim.eventually (Metric.ball_mem_nhds b.toReal
        (by positivity : 0 < min 1 (ε₁ / (|w| + 1))))
      filter_upwards [hev_cond, hη_spec, hη_close,
        hp_lim.eventually (Ioi_mem_nhds (neg_lt_zero.2 hε₁_pos)),
        hlog_ev, hp_ev] with N hN hηN hη_ball hlogp hlog_N hprob_N
      have hpos := posDef_invTrajectoryCov_sub_smul_of_mem_Ico hS₀ hL hU hR N hN.1
        ⟨hηN.1.1.le, hηN.1.2⟩
      have hint_N : Integrable (fun ω ↦ Real.exp (η N * W (N + 2) ω)) P :=
        (integrable_exp_quadraticFunctional_iff hchain hS₀ hL hU hR N (η N)).2 hpos
      have hbound := tilde_lower_from_tilted_event hW (η N) w ε δ p hp_pos hε_lt_δ (N + 2)
        (by omega) hint_N (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hprob_N)
      have hdist : |η N - b.toReal| < min 1 (ε₁ / (|w| + 1)) := by
        simpa [Real.dist_eq] using hη_ball
      have hη_abs : |η N| < b.toReal + 1 := by
        rw [abs_of_pos hηN.1.1]; linarith [(abs_lt.1 (hdist.trans_le (min_le_left _ _))).2]
      have hw_diff : |w * η N - w * b.toReal| < ε₁ := by
        rw [← mul_sub, abs_mul]
        have h1 : |w| * |η N - b.toReal| ≤ |w| * (ε₁ / (|w| + 1)) :=
          mul_le_mul_of_nonneg_left (hdist.le.trans (min_le_right _ _)) (abs_nonneg w)
        have h2 : |w| * (ε₁ / (|w| + 1)) < ε₁ := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
        exact h1.trans_lt h2
      have hε_bound : ε * |η N| ≤ gap / 4 := (le_div_iff₀ (by norm_num)).2 <|
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_abs.le hε_pos.le)
          (by norm_num)).trans ((le_of_eq (by ring)).trans
            ((le_div_iff₀ (by positivity)).1 (min_le_right _ _)))
      have hz_real : z ≤ (N + 2 : ℝ)⁻¹ * Real.log p +
          (N + 2 : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (η N * W (N + 2) ω) ∂P) -
          (w * η N + ε * |η N|) := by
        have h1 : w * η N - w * b.toReal < ε₁ := (abs_lt.1 hw_diff).2
        have hgap_eq : z = φ_plus - w * b.toReal - gap := by dsimp [gap]; ring
        have hε₁_eq : ε₁ = gap / 8 := rfl
        have hlog_N' : φ_plus - ε₁ <
            (N + 2 : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (η N * W (N + 2) ω) ∂P) := hlog_N
        linarith
      refine (EReal.coe_le_coe_iff.2 hz_real).trans ?_
      simpa only [Nat.cast_add, Nat.cast_ofNat] using hbound
    have hshift : liminf (fun N : ℕ ↦ (((N + 2 : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P.map (fun ω ↦ W (N + 2) ω / (N + 2 : ℝ)) (Set.Ioo (w - δ) (w + δ))))
        atTop =
        liminf (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P.map (fun ω ↦ quadraticFunctional L U R V X N ω / (N : ℝ))
            (Set.Ioo (w - δ) (w + δ)))) atTop := by
      dsimp only [W]
      simpa only [Nat.cast_add, Nat.cast_ofNat] using Filter.liminf_nat_add
        (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P.map (fun ω ↦ quadraticFunctional L U R V X N ω / (N : ℝ))
            (Set.Ioo (w - δ) (w + δ)))) 2
    exact (Filter.le_liminf_of_le (by isBoundedDefault) hev_z).trans_eq hshift

end SteepnessBreakdown

/-! ### 4. Parameter-Negation Symmetries and Left Steepness Breakdown (`w < d_-`) -/

section NegationSymmetry

/-- Negating `(L, U, R, V)` negates `quadraticFunctional`. -/
theorem quadraticFunctional_neg {d : ℕ} {Ω : Type*} (L U R V : Matrix (Fin d) (Fin d) ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (N : ℕ) (ω : Ω) :
    quadraticFunctional (-L) (-U) (-R) (-V) X N ω = -quadraticFunctional L U R V X N ω := by
  simp only [quadraticFunctional_apply, map_neg, LinearMap.neg_apply, inner_neg_right,
    Finset.sum_neg_distrib, mul_neg]
  ring

/-- Negating `(U, V, λ)` leaves `symbolMatrix` invariant. -/
theorem symbolMatrix_neg {d : ℕ} (S U V : Matrix (Fin d) (Fin d) ℝ) (lam θ : ℝ) :
    symbolMatrix S (-U) (-V) (-lam) θ = symbolMatrix S U V lam θ := by
  simp only [symbolMatrix_def, toComplexMatrix_def]
  have hU : (-U).map Complex.ofRealHom = -(U.map Complex.ofRealHom) :=
    Matrix.map_neg Complex.ofRealHom (map_neg Complex.ofRealHom) U
  have hV : (-V).map Complex.ofRealHom = -(V.map Complex.ofRealHom) :=
    Matrix.map_neg Complex.ofRealHom (map_neg Complex.ofRealHom) V
  rw [hU, hV, Matrix.conjTranspose_neg]
  have hcomb : -(U.map Complex.ofRealHom) +
      Complex.exp (-Complex.I * (θ : ℂ)) • -(V.map Complex.ofRealHom) +
      Complex.exp (Complex.I * (θ : ℂ)) • -((V.map Complex.ofRealHom)ᴴ) =
      -(U.map Complex.ofRealHom +
        Complex.exp (-Complex.I * (θ : ℂ)) • V.map Complex.ofRealHom +
        Complex.exp (Complex.I * (θ : ℂ)) • (V.map Complex.ofRealHom)ᴴ) := by
    simp only [smul_neg]; abel
  rw [hcomb, Complex.ofReal_neg, neg_smul_neg]

/-- Negating `(U, V, λ)` leaves `asymptoticCGF` invariant. -/
theorem asymptoticCGF_neg {d : ℕ} (S U V : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    asymptoticCGF S (-U) (-V) (-lam) = asymptoticCGF S U V lam := by
  simp only [asymptoticCGF_def, symbolMatrix_neg]

/-- Membership in `effectiveDomainSet` under `(L, U, R, V) ↦ (-L, -U, -R, -V)` corresponds to
negating `λ`. -/
theorem mem_effectiveDomainSet_neg_iff {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ)
    (lam : ℝ) :
    -lam ∈ effectiveDomainSet S S₀ (-L) (-U) (-R) (-V) ↔
      lam ∈ effectiveDomainSet S S₀ L U R V := by
  have hinf : symbolInf S (-U) (-V) (-lam) = symbolInf S U V lam := by
    simp only [symbolInf_def, symbolMatrix_neg]
  have hinv : ∀ n : ℤ, invSymbolFourier S (-U) (-V) (-lam) n = invSymbolFourier S U V lam n := by
    intro n; simp only [invSymbolFourier_def, symbolMatrix_neg]
  have hsmul_V : (-lam) • (-V) = lam • V := neg_smul_neg lam V
  have hsmul_L : (-lam) • (-L) = lam • L := neg_smul_neg lam L
  have hsmul_R : (-lam) • (-R) = lam • R := neg_smul_neg lam R
  have hH : techH S (-U) (-V) (-lam) = techH S U V lam := by
    simp only [techH_def, hsmul_V, hinv]
  have hK : techK S (-U) (-V) (-lam) = techK S U V lam := by
    simp only [techK_def, hsmul_V, hinv]
  have hbl : boundaryLeft S S₀ (-L) (-U) (-V) (-lam) = boundaryLeft S S₀ L U V lam := by
    simp only [boundaryLeft_def, hsmul_L, hsmul_V, hinv, hH]
  have hbr : boundaryRight S (-U) (-R) (-V) (-lam) = boundaryRight S U R V lam := by
    simp only [boundaryRight_def, hsmul_R, hsmul_V, hinv, hK]
  simp only [mem_effectiveDomainSet_iff, hinf, hbl, hbr]

/-- Lower endpoint under negation: `λ_-(-L, -U, -R, -V) = -λ_+(L, U, R, V)`. -/
theorem lambdaMinus_neg {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) :
    lambdaMinus S S₀ (-L) (-U) (-R) (-V) = -lambdaPlus S S₀ L U R V := by
  rw [lambdaMinus_def, lambdaPlus_def]
  refine le_antisymm ?_ ?_
  · rw [EReal.le_neg]
    refine sSup_le fun _ ⟨lam, hlam, h⟩ ↦ ?_
    subst h; rw [EReal.le_neg]
    exact sInf_le
      ⟨-lam, (mem_effectiveDomainSet_neg_iff S S₀ L U R V lam).2 hlam, EReal.coe_neg _⟩
  · refine le_sInf fun _ ⟨lam, hlam, h⟩ ↦ ?_
    subst h; rw [EReal.neg_le]
    refine le_sSup ⟨-lam, ?_, EReal.coe_neg _⟩
    have hmem : -(-lam) ∈ effectiveDomainSet S S₀ (-L) (-U) (-R) (-V) := by simpa using hlam
    exact (mem_effectiveDomainSet_neg_iff S S₀ L U R V (-lam)).1 hmem

/-- Upper endpoint under negation: `λ_+(-L, -U, -R, -V) = -λ_-(L, U, R, V)`. -/
theorem lambdaPlus_neg {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) :
    lambdaPlus S S₀ (-L) (-U) (-R) (-V) = -lambdaMinus S S₀ L U R V := by
  have h := lambdaMinus_neg S S₀ (-L) (-U) (-R) (-V)
  simp only [neg_neg] at h
  exact neg_eq_iff_eq_neg.1 h.symm

private lemma mem_openEffectiveDomain_neg_iff {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ)
    (lam : ℝ) :
    -lam ∈ openEffectiveDomain S S₀ (-L) (-U) (-R) (-V) ↔
      lam ∈ openEffectiveDomain S S₀ L U R V := by
  rw [mem_openEffectiveDomain_iff, mem_openEffectiveDomain_iff, lambdaMinus_neg, lambdaPlus_neg,
    EReal.coe_neg, EReal.neg_lt_neg_iff, EReal.neg_lt_neg_iff, and_comm]

/-- Right slope limit under negation:
`slopePlus (-L, -U, -R, -V) = -slopeMinus (L, U, R, V)`. -/
theorem slopePlus_asymptoticCGF_neg {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    slopePlus (lambdaMinus S S₀ (-L) (-U) (-R) (-V)) (lambdaPlus S S₀ (-L) (-U) (-R) (-V))
        (asymptoticCGF S (-U) (-V)) =
      -slopeMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
        (asymptoticCGF S U V) := by
  have hφ_neg : asymptoticCGF S (-U) (-V) = fun t ↦ asymptoticCGF S U V (-t) :=
    funext fun t ↦ by simpa using asymptoticCGF_neg S U V (-t)
  rw [slopePlus_def, slopeMinus_def]
  refine le_antisymm ?_ ?_
  · refine sSup_le fun _ ⟨v, ⟨t, ht, hv⟩, h⟩ ↦ ?_
    subst h; subst hv
    have ht_dom : -t ∈ openEffectiveDomain S S₀ L U R V := by
      have ht_neg_neg : -(-t) ∈ openEffectiveDomain S S₀ (-L) (-U) (-R) (-V) := by
        simpa using (mem_openEffectiveDomain_iff S S₀ (-L) (-U) (-R) (-V) t).2 ht
      exact (mem_openEffectiveDomain_neg_iff S S₀ L U R V (-t)).1 ht_neg_neg
    have hdiff := differentiableAt_asymptoticCGF_of_mem_openEffectiveDomain hS hS₀ hL hU hR ht_dom
    have hderiv : deriv (asymptoticCGF S (-U) (-V)) t = -deriv (asymptoticCGF S U V) (-t) := by
      rw [hφ_neg]
      simpa [Function.comp_def] using (hdiff.hasDerivAt.comp t (hasDerivAt_neg t)).deriv
    rw [hderiv, EReal.coe_neg, EReal.neg_le_neg_iff]
    exact sInf_le ⟨deriv (asymptoticCGF S U V) (-t),
      ⟨-t, (mem_openEffectiveDomain_iff S S₀ L U R V (-t)).1 ht_dom, rfl⟩, rfl⟩
  · rw [EReal.neg_le]
    refine le_sInf fun _ ⟨v, ⟨t, ht, hv⟩, h⟩ ↦ ?_
    subst h; subst hv
    have ht_dom : t ∈ openEffectiveDomain S S₀ L U R V :=
      (mem_openEffectiveDomain_iff S S₀ L U R V t).2 ht
    have hneg_dom := (mem_openEffectiveDomain_neg_iff S S₀ L U R V t).2 ht_dom
    have hdiff := differentiableAt_asymptoticCGF_of_mem_openEffectiveDomain hS hS₀ hL hU hR ht_dom
    have hderiv : deriv (asymptoticCGF S (-U) (-V)) (-t) = -deriv (asymptoticCGF S U V) t := by
      rw [hφ_neg]
      have hd : HasDerivAt (asymptoticCGF S U V) (deriv (asymptoticCGF S U V) t) (-(-t)) := by
        simpa using hdiff.hasDerivAt
      simpa [Function.comp_def] using (hd.comp (-t) (hasDerivAt_neg (-t))).deriv
    rw [EReal.neg_le]
    refine le_sSup ⟨deriv (asymptoticCGF S (-U) (-V)) (-t),
      ⟨-t, (mem_openEffectiveDomain_iff S S₀ (-L) (-U) (-R) (-V) (-t)).1 hneg_dom, rfl⟩, ?_⟩
    rw [hderiv, EReal.coe_neg]

private lemma filter_map_neg_comap_nhdsWithin_Ioo_left {a b : EReal} (hab : a < b) :
    Filter.map Neg.neg (Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo a b] a)) =
      Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo (-b) (-a)] (-a)) := by
  have hright : ∀ {c : EReal} {r : ℝ}, c < (r : EReal) →
      Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo c (r : EReal)] (r : EReal)) = 𝓝[<] r := by
    intro c r hcr
    have heq : 𝓝[Set.Ioo c (r : EReal)] (r : EReal) = 𝓝[<] (r : EReal) := by
      rw [show Set.Ioo c (r : EReal) = Set.Iio (r : EReal) ∩ Set.Ioi c by ext x; simp [and_comm]]
      exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hcr))
    rw [heq, nhdsWithin, EReal.nhds_coe, Filter.comap_inf,
      Filter.comap_map EReal.coe_injective, Filter.comap_principal,
      show ((↑) : ℝ → EReal) ⁻¹' Set.Iio (r : EReal) = Set.Iio r by ext x; simp, ← nhdsWithin]
  have hleft : ∀ {c : EReal} {r : ℝ}, (r : EReal) < c →
      Filter.comap ((↑) : ℝ → EReal) (𝓝[Set.Ioo (r : EReal) c] (r : EReal)) = 𝓝[>] r := by
    intro c r hrc
    have heq : 𝓝[Set.Ioo (r : EReal) c] (r : EReal) = 𝓝[>] (r : EReal) := by
      rw [show Set.Ioo (r : EReal) c = Set.Ioi (r : EReal) ∩ Set.Iio c by ext x; simp]
      exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hrc))
    rw [heq, nhdsWithin, EReal.nhds_coe, Filter.comap_inf,
      Filter.comap_map EReal.coe_injective, Filter.comap_principal,
      show ((↑) : ℝ → EReal) ⁻¹' Set.Ioi (r : EReal) = Set.Ioi r by ext x; simp, ← nhdsWithin]
  induction a using EReal.rec with
  | top => exact absurd hab (not_lt_of_ge le_top)
  | bot =>
    have heq_bot : 𝓝[Set.Ioo (⊥ : EReal) b] (⊥ : EReal) = 𝓝[≠] (⊥ : EReal) := by
      rw [show Set.Ioo (⊥ : EReal) b = {(⊥ : EReal)}ᶜ ∩ Set.Iio b by
        ext x; simp [bot_lt_iff_ne_bot]]
      exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hab))
    have heq_top : 𝓝[Set.Ioo (-b) (⊤ : EReal)] (⊤ : EReal) = 𝓝[≠] (⊤ : EReal) := by
      rw [show Set.Ioo (-b) (⊤ : EReal) = {(⊤ : EReal)}ᶜ ∩ Set.Ioi (-b) by
        ext x; simp [lt_top_iff_ne_top, and_comm]]
      exact nhdsWithin_inter_of_mem'
        (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by simpa using EReal.neg_lt_neg_iff.2 hab)))
    rw [heq_bot, EReal.nhdsWithin_bot, Filter.comap_map EReal.coe_injective,
      show (-⊥ : EReal) = ⊤ by simp, heq_top, EReal.nhdsWithin_top,
      Filter.comap_map EReal.coe_injective, Filter.map_neg_atBot]
  | coe r =>
    rw [hleft hab, show (-(r : EReal)) = ((-r : ℝ) : EReal) from (EReal.coe_neg r).symm,
      hright (by simpa [EReal.coe_neg] using EReal.neg_lt_neg_iff.2 hab)]
    simp

/-- Right endpoint CGF limit under negation:
`cgfPlus (-L, -U, -R, -V) = cgfMinus (L, U, R, V)`. -/
theorem cgfPlus_asymptoticCGF_neg {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    cgfPlus (lambdaMinus S S₀ (-L) (-U) (-R) (-V)) (lambdaPlus S S₀ (-L) (-U) (-R) (-V))
        (asymptoticCGF S (-U) (-V)) =
      cgfMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
        (asymptoticCGF S U V) := by
  have hab : lambdaMinus S S₀ L U R V < lambdaPlus S S₀ L U R V :=
    (lambdaMinus_lt_zero hS hS₀ hL hU hR).trans (zero_lt_lambdaPlus hS hS₀ hL hU hR)
  rw [cgfPlus_def, cgfMinus_def, lambdaMinus_neg, lambdaPlus_neg,
    ← filter_map_neg_comap_nhdsWithin_Ioo_left hab]
  simp only [Filter.limsup_eq, Filter.eventually_map, asymptoticCGF_neg]

/-- Symmetry of the rate function under parameter negation: `I_{-L, -U, -R, -V}(-w) = I(w)`. -/
theorem rateFunction_neg {d : ℕ} (S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ) (w : ℝ) :
    rateFunction S S₀ (-L) (-U) (-R) (-V) (-w) = rateFunction S S₀ L U R V w := by
  simp only [rateFunction_def]
  congr 1; ext y; simp only [Set.mem_image]; constructor
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨-lam, (mem_openEffectiveDomain_neg_iff S S₀ L U R V (-lam)).1
      (by simpa using hlam), ?_⟩
    have hcgf := asymptoticCGF_neg S U V (-lam)
    rw [neg_neg] at hcgf
    rw [hcgf]; ring_nf
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨-lam, (mem_openEffectiveDomain_neg_iff S S₀ L U R V lam).2 hlam, ?_⟩
    rw [asymptoticCGF_neg S U V lam]; ring_nf

/-- Left affine stretch of `rateFunction` when `w < d_-`: if `λ_- = -∞`, then `I(w) = +∞`; if
`-∞ < λ_-`, then `φ_-` is finite and `I(w) = w λ_- - φ_-`. -/
theorem rateFunction_of_lt_slopeMinus {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    {w : ℝ}
    (hw : (w : EReal) < slopeMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V)) :
    (lambdaMinus S S₀ L U R V = ⊥ → rateFunction S S₀ L U R V w = ⊤) ∧
      (⊥ < lambdaMinus S S₀ L U R V →
        ⊥ < cgfMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V) (asymptoticCGF S U V) ∧
        cgfMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V) (asymptoticCGF S U V) < ⊤ ∧
        rateFunction S S₀ L U R V w =
          ENNReal.ofReal (w * (lambdaMinus S S₀ L U R V).toReal -
            (cgfMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
              (asymptoticCGF S U V)).toReal)) := by
  have hw_neg : slopePlus (lambdaMinus S S₀ (-L) (-U) (-R) (-V))
      (lambdaPlus S S₀ (-L) (-U) (-R) (-V)) (asymptoticCGF S (-U) (-V)) < ((-w : ℝ) : EReal) := by
    rw [slopePlus_asymptoticCGF_neg hS hS₀ hL hU hR, EReal.coe_neg]
    exact EReal.neg_lt_neg_iff.2 hw
  obtain ⟨h1, h2⟩ := rateFunction_of_slopePlus_lt hS hS₀ hL.neg hU.neg hR.neg hw_neg
  rw [rateFunction_neg, lambdaPlus_neg] at h1
  rw [cgfPlus_asymptoticCGF_neg hS hS₀ hL hU hR, rateFunction_neg, lambdaPlus_neg] at h2
  refine ⟨fun ha ↦ h1 (by simp [ha]), fun ha ↦ ?_⟩
  obtain ⟨hb1, hb2, heq⟩ := h2 (by simpa using EReal.neg_lt_neg_iff.2 ha)
  have hto : (-lambdaMinus S S₀ L U R V).toReal = -(lambdaMinus S S₀ L U R V).toReal := by
    induction lambdaMinus S S₀ L U R V using EReal.rec <;> simp
  rw [hto, neg_mul_neg] at heq
  exact ⟨hb1, hb2, heq⟩

/-- Lower large deviation bound when `w < d_-`, obtained by parameter negation
`(L, U, R, V) ↦ (-L, -U, -R, -V)` from `lower_bound_of_slopePlus_lt`. -/
theorem lower_bound_of_lt_slopeMinus {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {w : ℝ}
    (hw : (w : EReal) < slopeMinus (lambdaMinus S S₀ L U R V) (lambdaPlus S S₀ L U R V)
      (asymptoticCGF S U V))
    {δ : ℝ} (hδ : 0 < δ) :
    -(rateFunction S S₀ L U R V w : EReal) ≤
      liminf (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P.map (fun ω ↦ quadraticFunctional L U R V X N ω / (N : ℝ))
          (Set.Ioo (w - δ) (w + δ)))) atTop := by
  have hw_neg : slopePlus (lambdaMinus S S₀ (-L) (-U) (-R) (-V))
      (lambdaPlus S S₀ (-L) (-U) (-R) (-V)) (asymptoticCGF S (-U) (-V)) < ((-w : ℝ) : EReal) := by
    rw [slopePlus_asymptoticCGF_neg hS hS₀ hL hU hR, EReal.coe_neg]
    exact EReal.neg_lt_neg_iff.2 hw
  have hlow := lower_bound_of_slopePlus_lt hchain hS hS₀ hL.neg hU.neg hR.neg hw_neg hδ
  rw [rateFunction_neg] at hlow
  refine hlow.trans_eq (congrArg (fun f ↦ liminf f atTop) (funext fun N ↦ ?_))
  congr 2
  rw [Measure.map_apply ((measurable_quadraticFunctional (-L) (-U) (-R) (-V)
        hchain.measurable_X N).div_const (N : ℝ)) isOpen_Ioo.measurableSet,
    Measure.map_apply ((measurable_quadraticFunctional L U R V
        hchain.measurable_X N).div_const (N : ℝ)) isOpen_Ioo.measurableSet]
  congr 1; ext ω
  simp only [Set.mem_preimage, Set.mem_Ioo, quadraticFunctional_neg, neg_div]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

end NegationSymmetry

/-! ### 5. Main Large Deviation Principle -/

section MainTheorem

/-- Rate function identity at exposed points: if `η ∈ (λ_-, λ_+)` satisfies `w = φ'(η)`, then
`I(w) = ENNReal.ofReal (w * η - φ(η))`. -/
theorem rateFunction_of_deriv_eq {d : ℕ} [NeZero d]
    {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsStableDrift S) (hS₀ : S₀.PosDef) (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm)
    {η w : ℝ} (hη : η ∈ openEffectiveDomain S S₀ L U R V)
    (hw : w = deriv (asymptoticCGF S U V) η) :
    rateFunction S S₀ L U R V w = ENNReal.ofReal (w * η - asymptoticCGF S U V η) := by
  rw [rateFunction_eq_intervalLegendre]
  exact intervalLegendre_eq_of_deriv_eq (convexOn_asymptoticCGF_Ioo hS hS₀ hL hU hR)
    ((mem_openEffectiveDomain_iff S S₀ L U R V η).1 hη)
    (differentiableAt_asymptoticCGF_of_mem_openEffectiveDomain hS hS₀ hL hU hR hη) hw

/-- Main large deviation principle for quadratic functionals: for a centered stable Gauss–Markov
chain, `λ_- < 0 < λ_+`, the rate function `rateFunction S S₀ L U R V` is convex and good, and the
empirical quadratic functionals `W_N / N` satisfy the full large deviation principle with speed
`N⁻¹` and rate function `rateFunction S S₀ L U R V`. -/
theorem thm_main {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) :
    lambdaMinus S S₀ L U R V < 0 ∧
      0 < lambdaPlus S S₀ L U R V ∧
      ConvexOn ℝ≥0 Set.univ (rateFunction S S₀ L U R V) ∧
      IsGoodRateFunction (rateFunction S S₀ L U R V) ∧
      HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
        (fun N : ℕ ↦ P.map (fun ω ↦ quadraticFunctional L U R V X N ω / (N : ℝ)))
        (rateFunction S S₀ L U R V) := by
  obtain ⟨hgood, hup⟩ := prop_upper_ldp hchain hS hS₀ hL hU hR
  have hlow_Ioo : ∀ (w : ℝ) {δ : ℝ}, 0 < δ →
      -(rateFunction S S₀ L U R V w : EReal) ≤
        liminf (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P.map (fun ω ↦ quadraticFunctional L U R V X N ω / (N : ℝ))
            (Set.Ioo (w - δ) (w + δ)))) atTop := by
    intro w δ hδ
    let a := lambdaMinus S S₀ L U R V
    let b := lambdaPlus S S₀ L U R V
    let φ := asymptoticCGF S U V
    rcases lt_or_ge (w : EReal) (slopeMinus a b φ) with hlt_lo | hge_lo
    · exact lower_bound_of_lt_slopeMinus hchain hS hS₀ hL hU hR hlt_lo hδ
    · rcases le_or_gt (w : EReal) (slopePlus a b φ) with hle_hi | hgt_hi
      · exact lower_bound_of_mem_closure_slope hchain hS hS₀ hL hU hR hge_lo hle_hi hδ
      · exact lower_bound_of_slopePlus_lt hchain hS hS₀ hL hU hR hgt_hi hδ
  have hlow := (lower_bound_open_iff_Ioo
    (fun N : ℕ ↦ P.map (fun ω ↦ quadraticFunctional L U R V X N ω / (N : ℝ)))
    (rateFunction S S₀ L U R V)).2 hlow_Ioo
  refine ⟨lambdaMinus_lt_zero hS hS₀ hL hU hR, zero_lt_lambdaPlus hS hS₀ hL hU hR,
    convexOn_rateFunction S S₀ L U R V, hgood, ?_⟩
  refine ⟨hgood.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · simpa [NNReal.coe_inv, NNReal.coe_natCast] using hlow G hG
  · simpa [NNReal.coe_inv, NNReal.coe_natCast] using hup F hF

/-- Interior/closure large deviation bounds for `W_N / N` implied by `thm_main` for arbitrary
subsets `B ⊆ ℝ`. -/
theorem thm_main_borel_bounds {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S S₀ L U R V : Matrix (Fin d) (Fin d) ℝ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hchain : IsCenteredGaussMarkovChain P S S₀ X) (hS : IsStableDrift S) (hS₀ : S₀.PosDef)
    (hL : L.IsSymm) (hU : U.IsSymm) (hR : R.IsSymm) {B : Set ℝ} :
    -((⨅ w ∈ interior B, rateFunction S S₀ L U R V w : ℝ≥0∞) : EReal) ≤
      liminf (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((P.map (fun ω ↦ quadraticFunctional L U R V X N ω / (N : ℝ))) B))
        atTop ∧
    limsup (fun N : ℕ ↦ (((N : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log ((P.map (fun ω ↦ quadraticFunctional L U R V X N ω / (N : ℝ))) B))
        atTop ≤
      -((⨅ w ∈ closure B, rateFunction S S₀ L U R V w : ℝ≥0∞) : EReal) :=
  hasLDP_borel_bounds (thm_main hchain hS hS₀ hL hU hR).2.2.2.2

end MainTheorem

end Papers.arxiv_2204_08059

