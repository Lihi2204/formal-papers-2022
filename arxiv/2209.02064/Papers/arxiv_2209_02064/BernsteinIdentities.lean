module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Mohammad Mehrabi, "GRASP: A
   Goodness-of-Fit Test for Classification Learning", arXiv:2209.02064 (v1),
   https://arxiv.org/abs/2209.02064. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02064.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Bernstein Polynomial and Beta Variance Identities for GRASP (`arXiv:2209.02064v1`)

This module formalizes the Bernstein polynomial, Beta distribution mean absolute deviation, and
Riemann-average approximation results used in Appendices A.4, A.6, and A.8 of Javanmard and
Mehrabi, *GRASP: A Goodness-of-Fit Test for Classification Learning* (`arXiv:2209.02064v1`), under
standard Lean axioms:

* Partition of unity, nonnegativity, integrals, and derivatives of `bernsteinPoly` and
  `bernsteinBlock`.
* The integer-parameter Beta mean absolute deviation bound `beta_mad_le_inv_two_sqrt`.
* The Bernstein-block antiderivative approximation bound
  `abs_omega_diff_sub_bernsteinBlock_integral_le` (Equations (24) and (36), with sharp boundary
  bin handling for `ℓ = 0` and `ℓ = L - 1`).
* The shared `K → ∞` and `L → ∞` asymptotic limit lemmas (`tendsto_bernsteinBlock_fDiv_K`,
  `tendsto_riemannAvg_f_comp`) and Lipschitz continuous extension on `[0, 1]`.
-/

namespace Papers.arxiv_2209_02064

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

public section

/-! ### Bernstein Basis and Block Polynomial Identities -/

/-- Each Bernstein basis polynomial `bernsteinPoly M j u` is nonnegative on `[0, 1]`. -/
theorem bernsteinPoly_nonneg (M j : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ bernsteinPoly M j u := by
  rw [bernsteinPoly_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu.1 j))
    (pow_nonneg (sub_nonneg.mpr hu.2) (M - j))

/-- Partition of unity for Bernstein basis polynomials of degree `M`:
`∑_{j = 0}^{M} b_j(M, u) = 1`. -/
theorem sum_bernsteinPoly_eq_one (M : ℕ) (u : ℝ) :
    ∑ j ∈ Finset.range (M + 1), bernsteinPoly M j u = 1 := by
  have h := add_pow u (1 - u) M
  simp only [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bernsteinPoly_def]; ring

/-- Each Bernstein basis polynomial is bounded above by `1` on `[0, 1]`. -/
theorem bernsteinPoly_le_one (M j : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    bernsteinPoly M j u ≤ 1 := by
  by_cases hj : j ≤ M
  · rw [← sum_bernsteinPoly_eq_one M u]
    exact Finset.single_le_sum (fun k _ => bernsteinPoly_nonneg M k hu)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · rw [bernsteinPoly_def, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]; simp

/-- Each Bernstein block polynomial `bernsteinBlock K L ℓ u` is nonnegative on `[0, 1]`. -/
theorem bernsteinBlock_nonneg (K L : ℕ) (ℓ : Fin L) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ bernsteinBlock K L ℓ u := by
  rw [bernsteinBlock_def]
  exact Finset.sum_nonneg fun j _ => bernsteinPoly_nonneg (K * L - 1) j hu

/-- Partition of unity for Bernstein block polynomials:
`∑ ℓ : Fin L, bernsteinBlock K L ℓ u = 1` for `0 < K` and `0 < L`. -/
theorem sum_bernsteinBlock_eq_one {K L : ℕ} (hK : 0 < K) (hL : 0 < L) (u : ℝ) :
    ∑ ℓ : Fin L, bernsteinBlock K L ℓ u = 1 := by
  have hM : K * L - 1 + 1 = K * L := Nat.sub_add_cancel (Nat.mul_pos hK hL)
  simp_rw [bernsteinBlock_def]
  rw [← Finset.sum_biUnion]
  · have hEq : (Finset.univ : Finset (Fin L)).biUnion
        (fun ℓ : Fin L => Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1))) =
        Finset.range (K * L - 1 + 1) := by
      rw [hM]; ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ico, Finset.mem_range]
      constructor
      · rintro ⟨ℓ, _, h2⟩; exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left K ℓ.isLt)
      · intro hj
        exact ⟨⟨j / K, (Nat.div_lt_iff_lt_mul hK).mpr (by rwa [mul_comm])⟩,
          Nat.mul_div_le j K, Nat.lt_mul_div_succ j hK⟩
    rw [hEq, sum_bernsteinPoly_eq_one]
  · intro ℓ₁ _ ℓ₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_Ico] at hj₁ hj₂
    apply hne; ext
    rcases lt_trichotomy ℓ₁.val ℓ₂.val with hlt | heq | hgt
    · have : K * (ℓ₁.val + 1) ≤ K * ℓ₂.val := Nat.mul_le_mul_left K hlt; omega
    · exact heq
    · have : K * (ℓ₂.val + 1) ≤ K * ℓ₁.val := Nat.mul_le_mul_left K hgt; omega

/-- Each Bernstein block polynomial is bounded above by `1` on `[0, 1]`. -/
theorem bernsteinBlock_le_one {K L : ℕ} (hK : 0 < K) (hL : 0 < L) (ℓ : Fin L) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : bernsteinBlock K L ℓ u ≤ 1 := by
  rw [← sum_bernsteinBlock_eq_one hK hL u]
  exact Finset.single_le_sum (fun m _ => bernsteinBlock_nonneg K L m hu) (Finset.mem_univ ℓ)

/-- Continuity of each Bernstein basis polynomial. -/
theorem continuous_bernsteinPoly (M j : ℕ) : Continuous (bernsteinPoly M j) := by
  have h : bernsteinPoly M j = fun u => (Nat.choose M j : ℝ) * u ^ j * (1 - u) ^ (M - j) := by
    ext u; exact bernsteinPoly_def M j u
  rw [h]; fun_prop

/-- Continuity of each Bernstein block polynomial. -/
theorem continuous_bernsteinBlock (K L : ℕ) (ℓ : Fin L) :
    Continuous (bernsteinBlock K L ℓ) := by
  have h : bernsteinBlock K L ℓ = fun u =>
      ∑ j ∈ Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)), bernsteinPoly (K * L - 1) j u := by
    ext u; exact bernsteinBlock_def K L ℓ u
  rw [h]
  classical
  induction Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)) using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  | insert j s hjs ih =>
    simp_rw [Finset.sum_insert hjs]
    exact (continuous_bernsteinPoly _ j).add ih

/-- Linearity of interval integrals over finite sums. -/
theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    {g : ι → ℝ → ℝ} {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    ∫ u in a..b, ∑ i ∈ s, g i u = ∑ i ∈ s, ∫ u in a..b, g i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    have hi : IntervalIntegrable (g i) volume a b := hg i (Finset.mem_insert_self i t)
    have ht : ∀ j ∈ t, IntervalIntegrable (g j) volume a b :=
      fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have htsum : IntervalIntegrable (fun u => ∑ j ∈ t, g j u) volume a b := by
      clear ih hi hg hit
      induction t using Finset.induction_on with
      | empty => simp
      | insert k r hkr ihr =>
        simp_rw [Finset.sum_insert hkr]
        exact (ht k (Finset.mem_insert_self k r)).add
          (ihr fun j hj => ht j (Finset.mem_insert_of_mem hj))
    simp_rw [Finset.sum_insert hit]
    rw [intervalIntegral.integral_add hi htsum, ih ht]

/-- Linearity of Bochner integrals over finite sums. -/
theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    have hi := hg i (Finset.mem_insert_self i t)
    have ht : ∀ j ∈ t, Integrable (g j) μ := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have htsum : Integrable (fun x => ∑ j ∈ t, g j x) μ := by
      clear ih hi hg hit
      induction t using Finset.induction_on with
      | empty => simp
      | insert k r hkr ihr =>
        simp_rw [Finset.sum_insert hkr]
        exact (ht k (Finset.mem_insert_self k r)).add
          (ihr fun j hj => ht j (Finset.mem_insert_of_mem hj))
    simp_rw [Finset.sum_insert hit]
    rw [integral_add hi htsum, ih ht]

private lemma tendsto_finset_sum_aux {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℝ} {l : ι → ℝ}
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 (l i))) :
    Tendsto (fun n => ∑ i ∈ s, g i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hg i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

/-- Partition of `∫_0^1 g(u) du` across the `L` uniform subintervals `[ℓ / L, (ℓ + 1) / L]`. -/
theorem intervalIntegral_bin_partition {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) {L : ℕ} (hL : 0 < L) :
    ∫ u in (0 : ℝ)..1, g u =
      ∑ ℓ : Fin L, ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), g u := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hsum : ∀ m ≤ L, ∫ u in (0 : ℝ)..((m : ℝ) / (L : ℝ)), g u =
      ∑ k ∈ Finset.range m, ∫ u in ((k : ℝ) / (L : ℝ))..(((k : ℝ) + 1) / (L : ℝ)), g u := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
      have hk1 : (k : ℝ) / (L : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hLpos).mpr (Nat.cast_le.mpr (Nat.le_of_succ_le hm))⟩
      have hk2 : ((k + 1 : ℕ) : ℝ) / (L : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hLpos).mpr (Nat.cast_le.mpr hm)⟩
      have hi1 : IntervalIntegrable g volume 0 ((k : ℝ) / (L : ℝ)) :=
        hg.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le (by norm_num)]))
      have hi2 : IntervalIntegrable g volume ((k : ℝ) / (L : ℝ)) (((k + 1 : ℕ) : ℝ) / (L : ℝ)) :=
        hg.mono_set (Set.uIcc_subset_uIcc (by rwa [Set.uIcc_of_le (by norm_num)])
          (by rwa [Set.uIcc_of_le (by norm_num)]))
      simpa [Nat.cast_add, Nat.cast_one] using
        (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hfull := hsum L le_rfl
  rw [div_self hLpos.ne', ← Fin.sum_univ_eq_sum_range] at hfull
  exact hfull

/-! ### Integrals, Derivatives, and Beta Mean Absolute Deviation -/

private lemma beta_nat_eq_inv_choose (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ProbabilityTheory.beta (a : ℝ) (b : ℝ) =
      1 / (((a + b - 1 : ℕ) : ℝ) * (Nat.choose (a + b - 2) (a - 1) : ℝ)) := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose (a + b - 2) (a - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsum_pos : (0 : ℝ) < ((a + b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact : ∀ n : ℕ, 1 ≤ n → Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    intro n hn; cases n with | zero => omega | succ k =>
      simpa [Nat.succ_sub_one] using Real.Gamma_nat_eq_factorial k
  rw [ProbabilityTheory.beta, hfact a ha, hfact b hb, ← Nat.cast_add, hfact (a + b) (by omega)]
  have hEq : (a + b - 1).factorial =
      (a + b - 1) * ((a - 1).factorial * (b - 1).factorial * Nat.choose (a + b - 2) (a - 1)) := by
    have h1 : a + b - 1 = (a + b - 2) + 1 := by omega
    have h2 : a + b - 2 - (a - 1) = b - 1 := by omega
    have hc := Nat.choose_mul_factorial_mul_factorial (show a - 1 ≤ a + b - 2 by omega)
    rw [h2] at hc; rw [h1, Nat.factorial_succ]
    have hc' : (a - 1).factorial * (b - 1).factorial * Nat.choose (a + b - 2) (a - 1) =
        (a + b - 2).factorial := by linarith
    rw [hc']
  have hEqR : ((a + b - 1).factorial : ℝ) = ((a + b - 1 : ℕ) : ℝ) *
      (((a - 1).factorial : ℝ) * ((b - 1).factorial : ℝ) *
        (Nat.choose (a + b - 2) (a - 1) : ℝ)) := by exact_mod_cast hEq
  rw [hEqR]
  have hf1 : ((a - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((b - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hf1, hf2, hchoose_pos.ne', hsum_pos.ne']

/-- Integral of the `j`-th Bernstein basis polynomial of degree `M` over `[0, 1]` equals
`1 / (M + 1)` (Appendix A.4 / A.8 of `arXiv:2209.02064v1`). -/
theorem integral_bernsteinPoly {M j : ℕ} (hj : j ≤ M) :
    ∫ u in (0 : ℝ)..1, bernsteinPoly M j u = 1 / ((M : ℝ) + 1) := by
  have ha : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  have hb : (0 : ℝ) < ((M - j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos (M - j))
  have hint_eq : ∫ u in (0 : ℝ)..1, u ^ j * (1 - u) ^ (M - j) =
      ProbabilityTheory.beta ((j + 1 : ℕ) : ℝ) ((M - j + 1 : ℕ) : ℝ) := by
    rw [← TauCeti.integral_rpow_mul_one_sub_rpow ha hb]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by
      have : {u : ℝ | ¬ (u ≠ 0 ∧ u ≠ 1)} = ({0, 1} : Set ℝ) := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [this]; exact (Set.toFinite _).measure_zero volume)] with u _ _
    have h1 : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
    have h2 : ((M - j + 1 : ℕ) : ℝ) - 1 = ((M - j : ℕ) : ℝ) := by push_cast; ring
    rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast]
  have hbern : (fun u => bernsteinPoly M j u) =
      fun u => (Nat.choose M j : ℝ) * (u ^ j * (1 - u) ^ (M - j)) := by
    ext u; rw [bernsteinPoly_def]; ring
  rw [hbern, intervalIntegral.integral_const_mul, hint_eq,
    beta_nat_eq_inv_choose (j + 1) (M - j + 1) (by omega) (by omega)]
  rw [show j + 1 + (M - j + 1) - 1 = M + 1 by omega,
    show j + 1 + (M - j + 1) - 2 = M by omega, show j + 1 - 1 = j by omega]
  have hc : (Nat.choose M j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  have hM : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
  rw [hM]; have hMp : (M : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hc, hMp]

/-- Integral of each Bernstein block polynomial `bernsteinBlock K L ℓ` over `[0, 1]` equals `1 / L`
(Equation (16) / (28) of `arXiv:2209.02064v1`). -/
theorem integral_bernsteinBlock {K L : ℕ} (hK : 0 < K) (hL : 0 < L) (ℓ : Fin L) :
    ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u = 1 / (L : ℝ) := by
  simp_rw [bernsteinBlock_def]
  rw [intervalIntegral_finset_sum]
  · have hterm : ∀ j ∈ Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)),
        ∫ u in (0 : ℝ)..1, bernsteinPoly (K * L - 1) j u = 1 / ((K : ℝ) * (L : ℝ)) := by
      intro j hj; rw [Finset.mem_Ico] at hj
      have hjM : j ≤ K * L - 1 := by
        have h1 : K * (ℓ.val + 1) ≤ K * L := Nat.mul_le_mul_left K ℓ.isLt; omega
      rw [integral_bernsteinPoly hjM]
      have hcast : ((K * L - 1 : ℕ) : ℝ) + 1 = (K : ℝ) * (L : ℝ) := by
        have : (K * L - 1 : ℕ) + 1 = K * L := Nat.sub_add_cancel (Nat.mul_pos hK hL)
        exact_mod_cast this
      rw [hcast]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
      show K * (ℓ.val + 1) - K * ℓ.val = K by rw [mul_add, mul_one]; omega, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr hK.ne', Nat.cast_ne_zero.mpr hL.ne']
  · intro j _; exact (continuous_bernsteinPoly (K * L - 1) j).intervalIntegrable 0 1

/-- The rescaled Bernstein block measure `L * β_ℓ(u) du` on `(0, 1]` is a probability measure. -/
theorem bernsteinBlockMeasure_isProb {K L : ℕ} (hK : 0 < K) (hL : 0 < L) (ℓ : Fin L) :
    IsProbabilityMeasure ((volume.restrict (Ioc (0 : ℝ) 1)).withDensity
      fun u => ENNReal.ofReal ((L : ℝ) * bernsteinBlock K L ℓ u)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnonneg : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1),
      0 ≤ (L : ℝ) * bernsteinBlock K L ℓ u :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
      mul_nonneg (Nat.cast_nonneg L) (bernsteinBlock_nonneg K L ℓ ⟨hu.1.le, hu.2⟩)
  have hint : IntegrableOn (fun u => (L : ℝ) * bernsteinBlock K L ℓ u) (Ioc (0 : ℝ) 1) volume :=
    (continuous_const.mul (continuous_bernsteinBlock K L ℓ)).integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul, integral_bernsteinBlock hK hL ℓ,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hL.ne'), ENNReal.ofReal_one]

private lemma choose_mul_eq_mul_choose_pred {M j : ℕ} (hM : 1 ≤ M) (hj0 : 0 < j) (hj : j ≤ M) :
    M.choose j * j = M * (M - 1).choose (j - 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hj
  have h2 := Nat.choose_mul_factorial_mul_factorial (show j - 1 ≤ M - 1 by omega)
  rw [show M - 1 - (j - 1) = M - j by omega] at h2
  have hMf : M.factorial = M * (M - 1).factorial := by
    cases M with | zero => omega | succ m => simpa [Nat.succ_sub_one] using Nat.factorial_succ m
  have hjf : j.factorial = j * (j - 1).factorial := by
    cases j with | zero => omega | succ k => simpa [Nat.succ_sub_one] using Nat.factorial_succ k
  have hpos : 0 < (j - 1).factorial * (M - j).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc M.choose j * j * ((j - 1).factorial * (M - j).factorial)
      = M.choose j * (j * (j - 1).factorial) * (M - j).factorial := by ring
    _ = M.factorial := by rw [← hjf]; exact h1
    _ = M * ((M - 1).choose (j - 1) * (j - 1).factorial * (M - j).factorial) := by rw [hMf, ← h2]
    _ = M * (M - 1).choose (j - 1) * ((j - 1).factorial * (M - j).factorial) := by ring

/-- Derivative identity for Bernstein basis polynomials (Equation (21) / (33)):
`d/du b_j(M, u) = M * (b_{j-1}(M - 1, u) - b_j(M - 1, u))` with boundary terms zeroed. -/
theorem hasDerivAt_bernsteinPoly {M j : ℕ} (hM : 1 ≤ M) (hj : j ≤ M) (u : ℝ) :
    HasDerivAt (bernsteinPoly M j)
      ((M : ℝ) * ((if 0 < j then bernsteinPoly (M - 1) (j - 1) u else 0) -
        (if j < M then bernsteinPoly (M - 1) j u else 0))) u := by
  have hfun : bernsteinPoly M j = fun x =>
      (Nat.choose M j : ℝ) * x ^ j * (1 - x) ^ (M - j) := by
    ext x; exact bernsteinPoly_def M j x
  rw [hfun]
  have hd1 : HasDerivAt (fun x : ℝ => (Nat.choose M j : ℝ) * x ^ j)
      ((Nat.choose M j : ℝ) * ((j : ℝ) * u ^ (j - 1))) u :=
    (hasDerivAt_pow j u).const_mul _
  have hd2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (M - j))
      (-(((M - j : ℕ) : ℝ) * (1 - u) ^ (M - j - 1))) u := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1 : ℝ) u :=
      (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    convert hsub.fun_pow (M - j) using 1; ring
  convert hd1.mul hd2 using 1
  have hleft : (Nat.choose M j : ℝ) * ((j : ℝ) * u ^ (j - 1)) * (1 - u) ^ (M - j) =
      (M : ℝ) * (if 0 < j then bernsteinPoly (M - 1) (j - 1) u else 0) := by
    by_cases hj0 : 0 < j
    · simp only [hj0, ↓reduceIte, bernsteinPoly_def, show M - 1 - (j - 1) = M - j by omega]
      have hchooseR : (M.choose j : ℝ) * (j : ℝ) = (M : ℝ) * ((M - 1).choose (j - 1) : ℝ) := by
        exact_mod_cast choose_mul_eq_mul_choose_pred hM hj0 hj
      linear_combination (u ^ (j - 1) * (1 - u) ^ (M - j)) * hchooseR
    · simp [show j = 0 by omega]
  have hright : (Nat.choose M j : ℝ) * u ^ j *
      (-(((M - j : ℕ) : ℝ) * (1 - u) ^ (M - j - 1))) =
      -((M : ℝ) * (if j < M then bernsteinPoly (M - 1) j u else 0)) := by
    by_cases hjM : j < M
    · simp only [hjM, ↓reduceIte, bernsteinPoly_def, show M - 1 - j = M - j - 1 by omega]
      have hchoose : M.choose j * (M - j) = M * (M - 1).choose j := by
        rw [← Nat.choose_symm hj, ← Nat.choose_symm (show j ≤ M - 1 by omega),
          show M - 1 - j = M - j - 1 by omega]
        exact choose_mul_eq_mul_choose_pred hM (by omega) (by omega)
      have hchooseR : (M.choose j : ℝ) * ((M - j : ℕ) : ℝ) =
          (M : ℝ) * ((M - 1).choose j : ℝ) := by exact_mod_cast hchoose
      linear_combination -(u ^ j * (1 - u) ^ (M - j - 1)) * hchooseR
    · simp [show j = M by omega]
  linarith

/-- Mean absolute deviation bound for integer-parameter Beta distributions expressed in terms of
Bernstein basis polynomials (Equations (24)–(25) / (36)–(37) of `arXiv:2209.02064v1`):
`(a + b - 1) * ∫_0^1 |u - a / (a + b)| * b_{a-1}(a + b - 2, u) du ≤ 1 / (2 * √(a + b))`. -/
theorem beta_mad_le_inv_two_sqrt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((a + b - 1 : ℕ) : ℝ) *
        ∫ u in (0 : ℝ)..1,
          |u - (a : ℝ) / ((a + b : ℕ) : ℝ)| * bernsteinPoly (a + b - 2) (a - 1) u ≤
      1 / (2 * Real.sqrt ((a + b : ℕ) : ℝ)) := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure (a : ℝ) (b : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasureBeta ha0 hb0
  set μ : Measure ℝ := ProbabilityTheory.betaMeasure (a : ℝ) (b : ℝ)
  set m : ℝ := (a : ℝ) / ((a + b : ℕ) : ℝ)
  have hmean : ∫ u, u ∂μ = m := by
    simpa [μ, m, Nat.cast_add] using TauCeti.Probability.integral_id_betaMeasure ha0 hb0
  have hint_eq : ((a + b - 1 : ℕ) : ℝ) *
        ∫ u in (0 : ℝ)..1, |u - m| * bernsteinPoly (a + b - 2) (a - 1) u =
      ∫ u, |u - m| ∂μ := by
    rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha0 hb0,
      beta_nat_eq_inv_choose a b ha hb, one_div_one_div, smul_eq_mul,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    rw [bernsteinPoly_def, smul_eq_mul,
      show (a : ℝ) - 1 = ((a - 1 : ℕ) : ℝ) by rw [Nat.cast_sub ha]; simp,
      show (b : ℝ) - 1 = ((b - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hb]; simp,
      show a + b - 2 - (a - 1) = b - 1 by omega, Real.rpow_natCast, Real.rpow_natCast]
    ring
  rw [hint_eq]
  have hint_id : Integrable (fun u : ℝ => u) μ := by
    simpa using TauCeti.Probability.integrable_pow_betaMeasure ha0 hb0 1
  have hint_sq : Integrable (fun u : ℝ => u ^ 2) μ :=
    TauCeti.Probability.integrable_pow_betaMeasure ha0 hb0 2
  have hint_abs : Integrable (fun u : ℝ => |u - m|) μ := (hint_id.sub (integrable_const m)).abs
  have hint_abs_sq : Integrable (fun u : ℝ => |u - m| ^ 2) μ := by
    have hEq : (fun u : ℝ => |u - m| ^ 2) = fun u => u ^ 2 - (2 * m) * u + m ^ 2 := by
      ext u; rw [sq_abs]; ring
    rw [hEq]
    exact (hint_sq.sub (hint_id.const_mul (2 * m))).add (integrable_const (m ^ 2))
  have hjensen : (∫ u, |u - m| ∂μ) ^ 2 ≤ ∫ u, |u - m| ^ 2 ∂μ :=
    (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun u => abs_nonneg (u - m)) hint_abs hint_abs_sq
  have hvar : ∫ u, |u - m| ^ 2 ∂μ =
      (a : ℝ) * (b : ℝ) / (((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1)) := by
    have h1 : (fun u : ℝ => |u - m| ^ 2) = fun u => (id u - ∫ x, id x ∂μ) ^ 2 := by
      ext u; simp only [id_eq, hmean, sq_abs]
    rw [h1, ← ProbabilityTheory.variance_eq_integral (measurable_id.aemeasurable)]
    exact TauCeti.Probability.variance_id_betaMeasure ha0 hb0
  have hvar_le :
      (a : ℝ) * (b : ℝ) / (((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1)) ≤
        1 / (4 * ((a + b : ℕ) : ℝ)) := by
    rw [Nat.cast_add]; have hsum : 0 < (a : ℝ) + (b : ℝ) := add_pos ha0 hb0
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (∫ u, |u - m| ∂μ) ^ 2
      ≤ ∫ u, |u - m| ^ 2 ∂μ := hjensen
    _ = (a : ℝ) * (b : ℝ) / (((a : ℝ) + (b : ℝ)) ^ 2 * ((a : ℝ) + (b : ℝ) + 1)) := hvar
    _ ≤ 1 / (4 * ((a + b : ℕ) : ℝ)) := hvar_le
    _ = (1 / (2 * Real.sqrt ((a + b : ℕ) : ℝ))) ^ 2 := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num

private lemma lipschitz_of_integral_bound {ω ψ : ℝ → ℝ} {C : ℝ}
    (hψ_int : IntervalIntegrable ψ volume 0 1)
    (hψ_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |ψ u| ≤ C)
    (hω : ∀ u ∈ Icc (0 : ℝ) 1, ω u - ω 0 = ∫ s in (0 : ℝ)..u, ψ s)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |ω x - ω y| ≤ C * |x - y| := by
  have hsub : ω x - ω y = ∫ s in y..x, ψ s := by
    have h0y : IntervalIntegrable ψ volume 0 y :=
      hψ_int.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le (by norm_num)]))
    have hyx : IntervalIntegrable ψ volume y x :=
      hψ_int.mono_set (Set.uIcc_subset_uIcc (by rwa [Set.uIcc_of_le (by norm_num)])
        (by rwa [Set.uIcc_of_le (by norm_num)]))
    linarith [hω x hx, hω y hy, intervalIntegral.integral_add_adjacent_intervals h0y hyx]
  rw [hsub]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (f := ψ)
    (C := C) fun s hs => by
      rw [Set.uIoc_eq_union] at hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨le_trans hy.1 h1.le, le_trans h2 hx.2⟩
        · exact ⟨le_trans hx.1 h1.le, le_trans h2 hy.2⟩
      simpa [Real.norm_eq_abs] using hψ_bdd s hs'
  simpa [Real.norm_eq_abs, mul_comm, abs_sub_comm] using hbound

/-- Bernstein-block approximation bound for Lipschitz antiderivatives (Equations (24) and (36) of
`arXiv:2209.02064v1`, including sharp handling of boundary bins `ℓ = 0` and `ℓ = L - 1`):
if `ω u - ω 0 = ∫_0^u ψ(s) ds` on `[0, 1]` with `ψ` continuous and bounded by `C ≥ 0` on `[0, 1]`,
then for `0 < K`, `0 < L`, `ℓ : Fin L`,
`|ω ((ℓ + 1) / L) - ω (ℓ / L) - ∫_0^1 β_ℓ(u) ψ(u) du| ≤ C / √(K * L)`. -/
theorem abs_omega_diff_sub_bernsteinBlock_integral_le {K L : ℕ} (hK : 0 < K) (hL : 0 < L)
    (ℓ : Fin L) {ω ψ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1))
    (hψ_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |ψ u| ≤ C)
    (hω : ∀ u ∈ Icc (0 : ℝ) 1, ω u - ω 0 = ∫ s in (0 : ℝ)..u, ψ s) :
    |ω (((ℓ.val : ℝ) + 1) / (L : ℝ)) - ω ((ℓ.val : ℝ) / (L : ℝ)) -
        ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * ψ u| ≤
      C / Real.sqrt ((K : ℝ) * (L : ℝ)) := by
  have hψ_int : IntervalIntegrable ψ volume 0 1 := hψ_cont.intervalIntegrable_of_Icc (by norm_num)
  by_cases hL1 : L = 1
  · subst hL1
    have hblock : ∀ u, bernsteinBlock K 1 ℓ u = 1 := fun u => by
      simpa [Fin.sum_univ_one, Fin.eq_zero ℓ] using sum_bernsteinBlock_eq_one hK Nat.zero_lt_one u
    simp only [show ℓ.val = 0 by omega, Nat.cast_zero, zero_add, Nat.cast_one, div_one, hblock,
      one_mul]
    rw [hω 1 ⟨by norm_num, le_rfl⟩, sub_self, abs_zero]; positivity
  · set M : ℕ := K * L - 1
    have hM1 : 1 ≤ M := by
      have hL2 : 2 ≤ L := by omega
      have hKL2 : 2 ≤ K * L := by nlinarith
      omega
    let clamp : ℝ → ℝ := fun u => max 0 (min 1 u)
    let ψExt : ℝ → ℝ := fun u => ψ (clamp u)
    let ωExt : ℝ → ℝ := fun u => ω 0 + ∫ s in (0 : ℝ)..u, ψExt s
    have hclamp_mem : ∀ u, clamp u ∈ Icc (0 : ℝ) 1 := fun u =>
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hclamp_eq : ∀ u ∈ Icc (0 : ℝ) 1, clamp u = u := fun u hu => by
      simp [clamp, min_eq_right hu.2, max_eq_right hu.1]
    have hψExt_cont : Continuous ψExt :=
      hψ_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
    have hωExt_deriv : ∀ u : ℝ, HasDerivAt ωExt (ψExt u) u := fun u => by
      simpa [ωExt] using (intervalIntegral.integral_hasDerivAt_right
        (hψExt_cont.intervalIntegrable 0 u) (hψExt_cont.stronglyMeasurableAtFilter volume (𝓝 u))
        hψExt_cont.continuousAt).const_add (ω 0)
    have hωExt_eq : ∀ u ∈ Icc (0 : ℝ) 1, ωExt u = ω u := fun u hu => by
      have hint : ∫ s in (0 : ℝ)..u, ψExt s = ∫ s in (0 : ℝ)..u, ψ s :=
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le hu.1] at hs
          exact congrArg ψ (hclamp_eq s ⟨hs.1, le_trans hs.2 hu.2⟩)
      dsimp only [ωExt]; linarith [hω u hu]
    have hω_cont : ContinuousOn ω (Icc (0 : ℝ) 1) :=
      (continuous_iff_continuousAt.mpr fun u => (hωExt_deriv u).continuousAt).continuousOn.congr
        fun u hu => (hωExt_eq u hu).symm
    let g : ℕ → ℝ → ℝ := fun k u =>
      if 0 < k ∧ k ≤ M then bernsteinPoly (M - 1) (k - 1) u else 0
    have hg_cont : ∀ k, Continuous (g k) := fun k => by
      dsimp only [g]; split_ifs
      · exact continuous_bernsteinPoly (M - 1) (k - 1)
      · exact continuous_const
    have hibp : ∀ j ∈ Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)),
        ∫ u in (0 : ℝ)..1, bernsteinPoly M j u * ψ u =
          (bernsteinPoly M j 1 * ω 1 - bernsteinPoly M j 0 * ω 0) +
            (M : ℝ) * ∫ u in (0 : ℝ)..1, (g (j + 1) u - g j u) * ω u := by
      intro j hj; rw [Finset.mem_Ico] at hj
      have hjM : j ≤ M := by
        have : K * (ℓ.val + 1) ≤ K * L := Nat.mul_le_mul_left K ℓ.isLt; omega
      have hderiv : ∀ u, HasDerivAt (bernsteinPoly M j) ((M : ℝ) * (g j u - g (j + 1) u)) u := by
        intro u; convert hasDerivAt_bernsteinPoly hM1 hjM u using 1
        dsimp only [g]; congr 1
        simp only [show (0 < j ∧ j ≤ M) ↔ 0 < j from ⟨And.left, fun h => ⟨h, hjM⟩⟩,
          show (0 < j + 1 ∧ j + 1 ≤ M) ↔ j < M by omega, Nat.add_sub_cancel]
      have hEq1 : ∫ u in (0 : ℝ)..1, bernsteinPoly M j u * ψ u =
          ∫ u in (0 : ℝ)..1, bernsteinPoly M j u * ψExt u :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
          rw [show ψExt u = ψ u from congrArg ψ (hclamp_eq u hu)]
      have hibp' := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
        (fun u _ => hderiv u) (fun u _ => hωExt_deriv u)
        ((continuous_const.mul ((hg_cont j).sub (hg_cont (j + 1)))).intervalIntegrable 0 1)
        (hψExt_cont.intervalIntegrable 0 1)
      rw [hEq1, hibp', hωExt_eq 1 ⟨by norm_num, le_rfl⟩, hωExt_eq 0 ⟨le_rfl, by norm_num⟩]
      have hEq2 : ∫ u in (0 : ℝ)..1, (M : ℝ) * (g j u - g (j + 1) u) * ωExt u =
          -((M : ℝ) * ∫ u in (0 : ℝ)..1, (g (j + 1) u - g j u) * ω u) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu; rw [hωExt_eq u hu]; ring
      rw [hEq2]; ring
    let E : ℕ → ℝ := fun k =>
      if k = 0 then ω 0 else if k = L then ω 1
      else (M : ℝ) * ∫ u in (0 : ℝ)..1, g (K * k) u * ω u
    have hE_diff : ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * ψ u = E (ℓ.val + 1) - E ℓ.val := by
      have hsum_fn : (fun u => bernsteinBlock K L ℓ u * ψ u) =
          fun u => ∑ j ∈ Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)),
            bernsteinPoly M j u * ψ u := by ext u; rw [bernsteinBlock_def, Finset.sum_mul]
      rw [hsum_fn, intervalIntegral_finset_sum (g := fun j u => bernsteinPoly M j u * ψ u) _
        (fun j _ =>
          ((continuous_bernsteinPoly M j).continuousOn.mul hψ_cont).intervalIntegrable_of_Icc
            (by norm_num)),
        Finset.sum_congr rfl hibp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hbd1 : ∑ j ∈ Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)),
          bernsteinPoly M j 1 * ω 1 = if ℓ.val + 1 = L then ω 1 else 0 := by
        have hval : ∀ j ∈ Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)),
            bernsteinPoly M j 1 * ω 1 = if j = M then ω 1 else 0 := fun j hj => by
          rw [Finset.mem_Ico] at hj
          have hjM : j ≤ M := by
            have := Nat.mul_le_mul_left K (show ℓ.val + 1 ≤ L by omega); omega
          rw [bernsteinPoly_def, sub_self, one_pow, mul_one]
          by_cases h : j = M
          · subst h; simp
          · simp [zero_pow (show M - j ≠ 0 by omega), h]
        rw [Finset.sum_congr rfl hval, Finset.sum_ite_eq']
        have hmem : M ∈ Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)) ↔ ℓ.val + 1 = L := by
          rw [Finset.mem_Ico]; constructor
          · rintro ⟨_, h2⟩
            have := Nat.le_of_mul_le_mul_left (show K * L ≤ K * (ℓ.val + 1) by omega) hK; omega
          · intro heq; have := Nat.mul_lt_mul_of_pos_left ℓ.isLt hK; rw [heq]; omega
        simp only [hmem]
      have hbd0 : ∑ j ∈ Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)),
          bernsteinPoly M j 0 * ω 0 = if ℓ.val = 0 then ω 0 else 0 := by
        have hval : ∀ j ∈ Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)),
            bernsteinPoly M j 0 * ω 0 = if j = 0 then ω 0 else 0 := fun j _ => by
          rw [bernsteinPoly_def, sub_zero, one_pow, mul_one]
          by_cases h : j = 0
          · subst h; simp
          · simp [zero_pow h, h]
        rw [Finset.sum_congr rfl hval, Finset.sum_ite_eq']
        have hmem : 0 ∈ Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)) ↔ ℓ.val = 0 := by
          rw [Finset.mem_Ico]; constructor
          · rintro ⟨h1, _⟩; exact (mul_eq_zero.mp (Nat.eq_zero_of_le_zero h1)).resolve_left hK.ne'
          · intro h; rw [h, mul_zero, zero_add, mul_one]; exact ⟨le_rfl, hK⟩
        simp only [hmem]
      have htele : ∑ j ∈ Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)),
          ∫ u in (0 : ℝ)..1, (g (j + 1) u - g j u) * ω u =
          (∫ u in (0 : ℝ)..1, g (K * (ℓ.val + 1)) u * ω u) -
            ∫ u in (0 : ℝ)..1, g (K * ℓ.val) u * ω u := by
        rw [← intervalIntegral_finset_sum (g := fun j u => (g (j + 1) u - g j u) * ω u) _
          (fun j _ =>
            (((hg_cont (j + 1)).sub (hg_cont j)).continuousOn.mul hω_cont).intervalIntegrable_of_Icc
              (by norm_num))]
        have hcongr : ∫ u in (0 : ℝ)..1, ∑ j ∈ Finset.Ico (K * ℓ.val) (K * (ℓ.val + 1)),
            (g (j + 1) u - g j u) * ω u =
            ∫ u in (0 : ℝ)..1, (g (K * (ℓ.val + 1)) u * ω u - g (K * ℓ.val) u * ω u) :=
          intervalIntegral.integral_congr fun u _ => by
            rw [← Finset.sum_mul,
              Finset.sum_Ico_sub (f := fun k => g k u) (Nat.mul_le_mul_left K (Nat.le_succ _)),
              sub_mul]
        rw [hcongr]
        exact intervalIntegral.integral_sub
          (f := fun u => g (K * (ℓ.val + 1)) u * ω u) (g := fun u => g (K * ℓ.val) u * ω u)
          (((hg_cont _).continuousOn.mul hω_cont).intervalIntegrable_of_Icc (by norm_num))
          (((hg_cont _).continuousOn.mul hω_cont).intervalIntegrable_of_Icc (by norm_num))
      rw [hbd1, hbd0, htele, mul_sub]
      have hg0 : g 0 = 0 := by ext u; simp [g]
      have hgKL : g (K * L) = 0 := by ext u; simp [g, show ¬ (K * L ≤ M) by omega]
      have hup : (if ℓ.val + 1 = L then ω 1 else 0) +
          (M : ℝ) * ∫ u in (0 : ℝ)..1, g (K * (ℓ.val + 1)) u * ω u = E (ℓ.val + 1) := by
        dsimp only [E]; simp only [Nat.succ_ne_zero, ↓reduceIte]
        by_cases htop : ℓ.val + 1 = L <;> simp [htop, hgKL]
      have hlo : (if ℓ.val = 0 then ω 0 else 0) +
          (M : ℝ) * ∫ u in (0 : ℝ)..1, g (K * ℓ.val) u * ω u = E ℓ.val := by
        dsimp only [E]
        by_cases hbot : ℓ.val = 0 <;> simp [hbot, hg0, ne_of_lt ℓ.isLt]
      linarith
    have hE_bound : ∀ k ≤ L, |ω ((k : ℝ) / (L : ℝ)) - E k| ≤
        C / (2 * Real.sqrt ((K : ℝ) * (L : ℝ))) := by
      intro k hkL; dsimp only [E]
      by_cases hk0 : k = 0
      · subst hk0; simp only [Nat.cast_zero, zero_div, ↓reduceIte, sub_self, abs_zero]; positivity
      · simp only [hk0, ↓reduceIte]
        by_cases hkL' : k = L
        · rw [hkL', div_self (Nat.cast_ne_zero.mpr hL.ne')]
          simp only [↓reduceIte, sub_self, abs_zero]; positivity
        · simp only [hkL', ↓reduceIte]
          set a : ℕ := K * k; set b : ℕ := K * (L - k)
          have ha1 : 1 ≤ a := Nat.mul_pos hK (Nat.pos_of_ne_zero hk0)
          have hb1 : 1 ≤ b := Nat.mul_pos hK (by omega)
          have hab : a + b = K * L := by
            dsimp only [a, b]; rw [← mul_add, Nat.add_sub_of_le hkL]
          have hM_ab : M = a + b - 1 := by omega
          have hg_eq : ∀ u, g (K * k) u = bernsteinPoly (a + b - 2) (a - 1) u := fun u => by
            dsimp only [g]
            have hcond : 0 < K * k ∧ K * k ≤ M := ⟨ha1, by omega⟩
            simp only [hcond, and_self, ↓reduceIte, show M - 1 = a + b - 2 by omega]; rfl
          have hkL_eq : (k : ℝ) / (L : ℝ) = (a : ℝ) / ((a + b : ℕ) : ℝ) := by
            rw [hab]; dsimp only [a]; push_cast
            field_simp [Nat.cast_ne_zero.mpr hK.ne']
          have hmass : (M : ℝ) * ∫ u in (0 : ℝ)..1, bernsteinPoly (a + b - 2) (a - 1) u = 1 := by
            rw [integral_bernsteinPoly (by omega),
              show ((a + b - 2 : ℕ) : ℝ) + 1 = (M : ℝ) by
                exact_mod_cast (show a + b - 2 + 1 = M by omega)]
            field_simp [Nat.cast_ne_zero.mpr (show M ≠ 0 by omega)]
          have hb_cont : Continuous (bernsteinPoly (a + b - 2) (a - 1)) :=
            continuous_bernsteinPoly _ _
          have hdiff_eq : ω ((k : ℝ) / (L : ℝ)) - (M : ℝ) * ∫ u in (0 : ℝ)..1, g (K * k) u * ω u =
              (M : ℝ) * ∫ u in (0 : ℝ)..1,
                (ω ((k : ℝ) / (L : ℝ)) - ω u) * bernsteinPoly (a + b - 2) (a - 1) u := by
            simp_rw [hg_eq, sub_mul]
            have hi1 : IntervalIntegrable
                (fun u => ω ((k : ℝ) / (L : ℝ)) * bernsteinPoly (a + b - 2) (a - 1) u)
                volume 0 1 := (continuous_const.mul hb_cont).intervalIntegrable 0 1
            have hi2 : IntervalIntegrable
                (fun u => ω u * bernsteinPoly (a + b - 2) (a - 1) u) volume 0 1 :=
              (hω_cont.mul hb_cont.continuousOn).intervalIntegrable_of_Icc (by norm_num)
            rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, mul_sub]
            have h1 : (M : ℝ) * (ω ((k : ℝ) / (L : ℝ)) *
                ∫ u in (0 : ℝ)..1, bernsteinPoly (a + b - 2) (a - 1) u) =
                ω ((k : ℝ) / (L : ℝ)) := by
              linear_combination ω ((k : ℝ) / (L : ℝ)) * hmass
            rw [h1]; congr 2; exact intervalIntegral.integral_congr fun u _ => mul_comm _ _
          rw [hdiff_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
          have hk_mem : (k : ℝ) / (L : ℝ) ∈ Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hL)).mpr (Nat.cast_le.mpr hkL)⟩
          have hint_le : |∫ u in (0 : ℝ)..1,
              (ω ((k : ℝ) / (L : ℝ)) - ω u) * bernsteinPoly (a + b - 2) (a - 1) u| ≤
              C * ∫ u in (0 : ℝ)..1,
                |u - (a : ℝ) / ((a + b : ℕ) : ℝ)| * bernsteinPoly (a + b - 2) (a - 1) u := by
            calc |∫ u in (0 : ℝ)..1,
                    (ω ((k : ℝ) / (L : ℝ)) - ω u) * bernsteinPoly (a + b - 2) (a - 1) u|
                ≤ ∫ u in (0 : ℝ)..1,
                    |(ω ((k : ℝ) / (L : ℝ)) - ω u) * bernsteinPoly (a + b - 2) (a - 1) u| :=
                  intervalIntegral.abs_integral_le_integral_abs (by norm_num)
              _ ≤ ∫ u in (0 : ℝ)..1, C * (|u - (a : ℝ) / ((a + b : ℕ) : ℝ)| *
                    bernsteinPoly (a + b - 2) (a - 1) u) := by
                  refine intervalIntegral.integral_mono_on (by norm_num)
                    ((((continuousOn_const.sub hω_cont).mul
                      hb_cont.continuousOn).abs).intervalIntegrable_of_Icc (by norm_num))
                    ((continuousOn_const.mul (((continuous_id.sub continuous_const).abs.mul
                      hb_cont).continuousOn)).intervalIntegrable_of_Icc (by norm_num))
                    fun u hu => ?_
                  rw [abs_mul, abs_of_nonneg (bernsteinPoly_nonneg _ _ hu), ← mul_assoc]
                  refine mul_le_mul_of_nonneg_right ?_ (bernsteinPoly_nonneg _ _ hu)
                  rw [← hkL_eq, abs_sub_comm u]
                  exact lipschitz_of_integral_bound hψ_int hψ_bdd hω hk_mem hu
              _ = C * ∫ u in (0 : ℝ)..1,
                    |u - (a : ℝ) / ((a + b : ℕ) : ℝ)| * bernsteinPoly (a + b - 2) (a - 1) u :=
                  intervalIntegral.integral_const_mul _ _
          have hmad := beta_mad_le_inv_two_sqrt ha1 hb1; rw [← hM_ab] at hmad
          calc (M : ℝ) * |∫ u in (0 : ℝ)..1,
                  (ω ((k : ℝ) / (L : ℝ)) - ω u) * bernsteinPoly (a + b - 2) (a - 1) u|
              ≤ C * ((M : ℝ) * ∫ u in (0 : ℝ)..1,
                  |u - (a : ℝ) / ((a + b : ℕ) : ℝ)| * bernsteinPoly (a + b - 2) (a - 1) u) := by
                have := mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg M); linarith
            _ ≤ C * (1 / (2 * Real.sqrt ((a + b : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left hmad hC
            _ = C / (2 * Real.sqrt ((K : ℝ) * (L : ℝ))) := by rw [hab, Nat.cast_mul]; ring
    rw [hE_diff, show ω (((ℓ.val : ℝ) + 1) / (L : ℝ)) - ω ((ℓ.val : ℝ) / (L : ℝ)) -
        (E (ℓ.val + 1) - E ℓ.val) =
      (ω (((ℓ.val + 1 : ℕ) : ℝ) / (L : ℝ)) - E (ℓ.val + 1)) -
        (ω ((ℓ.val : ℝ) / (L : ℝ)) - E ℓ.val) by push_cast; ring]
    calc |(ω (((ℓ.val + 1 : ℕ) : ℝ) / (L : ℝ)) - E (ℓ.val + 1)) -
            (ω ((ℓ.val : ℝ) / (L : ℝ)) - E ℓ.val)|
        ≤ |ω (((ℓ.val + 1 : ℕ) : ℝ) / (L : ℝ)) - E (ℓ.val + 1)| +
            |ω ((ℓ.val : ℝ) / (L : ℝ)) - E ℓ.val| := abs_sub _ _
      _ ≤ C / (2 * Real.sqrt ((K : ℝ) * (L : ℝ))) + C / (2 * Real.sqrt ((K : ℝ) * (L : ℝ))) :=
          add_le_add (hE_bound (ℓ.val + 1) ℓ.isLt) (hE_bound ℓ.val (le_of_lt ℓ.isLt))
      _ = C / Real.sqrt ((K : ℝ) * (L : ℝ)) := by ring

/-! ### Asymptotic `K → ∞` and `L → ∞` Limit Lemmas and Continuous Extension -/

/-- For continuous `f : ℝ → ℝ` and `g` continuous on `[0, 1]`, the discrete $f$-divergence using
Bernstein blocks converges as `K → ∞` (for fixed `L ≥ 1`) to the uniform-bin average of `g`. -/
theorem tendsto_bernsteinBlock_fDiv_K {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hg_cont : ContinuousOn g (Icc (0 : ℝ) 1)) {L : ℕ} (hL : 0 < L) :
    Tendsto
      (fun K : ℕ => (L : ℝ)⁻¹ * ∑ ℓ : Fin L,
        f ((L : ℝ) * ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * g u))
      atTop
      (𝓝 ((L : ℝ)⁻¹ * ∑ ℓ : Fin L,
        f ((L : ℝ) * ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), g u))) := by
  obtain ⟨C, hC_bdd⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hC_bdd 0 ⟨le_rfl, by norm_num⟩)
  have hg_int : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable_of_Icc (by norm_num)
  let ω : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, g s
  have hterm : ∀ ℓ : Fin L,
      Tendsto (fun K : ℕ => f ((L : ℝ) * ∫ u in (0 : ℝ)..1, bernsteinBlock K L ℓ u * g u))
        atTop
        (𝓝 (f ((L : ℝ) * ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), g u))) := by
    intro ℓ; refine (hf_cont.tendsto _).comp ?_; rw [Metric.tendsto_atTop]; intro ε hε
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hdiff : ω (((ℓ.val : ℝ) + 1) / (L : ℝ)) - ω ((ℓ.val : ℝ) / (L : ℝ)) =
        ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), g u := by
      have ha_mem : (ℓ.val : ℝ) / (L : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hLpos).mpr (Nat.cast_le.mpr (le_of_lt ℓ.isLt))⟩
      have hb_mem : ((ℓ.val : ℝ) + 1) / (L : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hLpos).mpr (by exact_mod_cast ℓ.isLt)⟩
      have h1 : IntervalIntegrable g volume 0 ((ℓ.val : ℝ) / (L : ℝ)) :=
        hg_int.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le (by norm_num)]))
      have h2 : IntervalIntegrable g volume ((ℓ.val : ℝ) / (L : ℝ)) (((ℓ.val : ℝ) + 1) / (L : ℝ)) :=
        hg_int.mono_set (Set.uIcc_subset_uIcc (by rwa [Set.uIcc_of_le (by norm_num)])
          (by rwa [Set.uIcc_of_le (by norm_num)]))
      dsimp only [ω]; linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    obtain ⟨N, hN⟩ := exists_nat_gt (((L : ℝ) * C / ε) ^ 2 / (L : ℝ))
    refine ⟨max N 1, fun K hK => ?_⟩
    have hKpos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hK)
    have hKN : ((L : ℝ) * C / ε) ^ 2 / (L : ℝ) < (K : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left _ _) hK))
    have hbound := abs_omega_diff_sub_bernsteinBlock_integral_le (ω := ω) hKpos hL ℓ hC hg_cont
      (fun u hu => by simpa [Real.norm_eq_abs] using hC_bdd u hu)
      (fun u _ => by dsimp only [ω]; rw [intervalIntegral.integral_same, sub_zero])
    rw [hdiff] at hbound
    rw [Real.dist_eq, abs_sub_comm, ← mul_sub, abs_mul, abs_of_nonneg hLpos.le]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbound hLpos.le) ?_
    have hsqrt_pos : 0 < Real.sqrt ((K : ℝ) * (L : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hKpos) hLpos)
    rw [mul_div_assoc', div_lt_iff₀ hsqrt_pos]
    have hlt : (L : ℝ) * C / ε < Real.sqrt ((K : ℝ) * (L : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (L : ℝ) * C / ε)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) ((div_lt_iff₀ hLpos).mp hKN)
    linarith [(div_lt_iff₀ hε).mp hlt]
  exact (tendsto_finset_sum_aux Finset.univ fun ℓ _ => hterm ℓ).const_mul (L : ℝ)⁻¹

/-- For continuous `f : ℝ → ℝ` and `g` continuous on `[0, 1]`, the uniform-bin Riemann average
`(1 / L) * ∑_ℓ f(L * ∫_{ℓ/L}^{(ℓ+1)/L} g(u) du)` converges as `L → ∞` to `∫_0^1 f(g(u)) du`. -/
theorem tendsto_riemannAvg_f_comp {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hg_cont : ContinuousOn g (Icc (0 : ℝ) 1)) :
    Tendsto
      (fun L : ℕ => (L : ℝ)⁻¹ * ∑ ℓ : Fin L,
        f ((L : ℝ) * ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), g u))
      atTop (𝓝 (∫ u in (0 : ℝ)..1, f (g u))) := by
  have hg_int : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable_of_Icc (by norm_num)
  have hfg_cont : ContinuousOn (fun u => f (g u)) (Icc (0 : ℝ) 1) :=
    hf_cont.comp_continuousOn hg_cont
  have hfg_int : IntervalIntegrable (fun u => f (g u)) volume 0 1 :=
    hfg_cont.intervalIntegrable_of_Icc (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hf_uc :=
    isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-M) M) hf_cont.continuousOn
  have hg_uc := isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
  have hfg_uc := isCompact_Icc.uniformContinuousOn_of_continuous hfg_cont
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ₁, hδ₁, hf_close⟩ := Metric.uniformContinuousOn_iff.mp hf_uc (ε / 4) (by linarith)
  obtain ⟨δ₂, hδ₂, hg_close⟩ := Metric.uniformContinuousOn_iff.mp hg_uc (δ₁ / 2) (by linarith)
  obtain ⟨δ₃, hδ₃, hfg_close⟩ := Metric.uniformContinuousOn_iff.mp hfg_uc (ε / 4) (by linarith)
  set δ : ℝ := min δ₂ δ₃; have hδ : 0 < δ := lt_min hδ₂ hδ₃
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨max N 1, fun L hL => ?_⟩
  have hLpos_nat : 0 < L := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hL)
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos_nat
  have hinvL_lt : 1 / (L : ℝ) < δ := by
    have hLN : 1 / δ < (L : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left _ _) hL))
    rw [div_lt_iff₀ hLpos]; rwa [div_lt_iff₀ hδ, mul_comm] at hLN
  rw [Real.dist_eq, intervalIntegral_bin_partition hfg_int hLpos_nat]
  have hrew : (L : ℝ)⁻¹ * ∑ ℓ : Fin L,
        f ((L : ℝ) * ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), g u) -
      ∑ ℓ : Fin L, ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), f (g u) =
      (L : ℝ)⁻¹ * ∑ ℓ : Fin L,
        (f ((L : ℝ) * ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), g u) -
          (L : ℝ) * ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), f (g u)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hLpos.ne', one_mul]
  rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.mpr hLpos.le)]
  have hterm_le : ∀ ℓ : Fin L,
      |f ((L : ℝ) * ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), g u) -
          (L : ℝ) * ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), f (g u)| ≤
        ε / 2 := by
    intro ℓ
    set a : ℝ := (ℓ.val : ℝ) / (L : ℝ); set b : ℝ := ((ℓ.val : ℝ) + 1) / (L : ℝ)
    have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hLpos.le
    have hba : b - a = 1 / (L : ℝ) := by dsimp only [a, b]; ring
    have ha_mem : a ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hLpos).mpr (Nat.cast_le.mpr (le_of_lt ℓ.isLt))⟩
    have hb_mem : b ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hLpos).mpr (by exact_mod_cast ℓ.isLt)⟩
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun u hu => ⟨ha_mem.1.trans hu.1, hu.2.trans hb_mem.2⟩
    set y : ℝ := (L : ℝ) * ∫ u in a..b, g u
    have hy_mem : y ∈ Icc (-M) M := by
      refine abs_le.mp ?_; dsimp only [y]; rw [abs_mul, abs_of_nonneg hLpos.le]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := g)
        (C := M) fun u hu => by rw [Set.uIoc_of_le hab] at hu; exact hM u (hsub ⟨hu.1.le, hu.2⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), hba] at hbd
      calc (L : ℝ) * |∫ u in a..b, g u| ≤ (L : ℝ) * (M * (1 / (L : ℝ))) :=
            mul_le_mul_of_nonneg_left hbd hLpos.le
        _ = M := by field_simp [hLpos.ne']
    have hga_mem : g a ∈ Icc (-M) M := abs_le.mp (by simpa [Real.norm_eq_abs] using hM a ha_mem)
    have hy_close : |y - g a| < δ₁ := by
      have hg_ab : IntervalIntegrable g volume a b :=
        hg_int.mono_set (Set.uIcc_subset_uIcc (by rwa [Set.uIcc_of_le (by norm_num)])
          (by rwa [Set.uIcc_of_le (by norm_num)]))
      have hsub_eq : y - g a = (L : ℝ) * ∫ u in a..b, (g u - g a) := by
        rw [intervalIntegral.integral_sub hg_ab intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, hba, mul_sub]
        dsimp only [y]; field_simp [hLpos.ne']
      rw [hsub_eq, abs_mul, abs_of_nonneg hLpos.le]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (f := fun u => g u - g a) (C := δ₁ / 2) fun u hu => by
          rw [Set.uIoc_of_le hab] at hu
          have hdu : dist u a < δ₂ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
            exact lt_of_le_of_lt (by linarith [hu.2, hba])
              (lt_of_lt_of_le hinvL_lt (min_le_left _ _))
          exact (hg_close u (hsub ⟨hu.1.le, hu.2⟩) a ha_mem hdu).le
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), hba] at hbd
      calc (L : ℝ) * |∫ u in a..b, (g u - g a)|
          ≤ (L : ℝ) * (δ₁ / 2 * (1 / (L : ℝ))) := mul_le_mul_of_nonneg_left hbd hLpos.le
        _ = δ₁ / 2 := by field_simp [hLpos.ne']
        _ < δ₁ := by linarith
    have h1 : |f y - f (g a)| ≤ ε / 4 :=
      (hf_close y hy_mem (g a) hga_mem (by rwa [Real.dist_eq])).le
    have h2 : |f (g a) - (L : ℝ) * ∫ u in a..b, f (g u)| ≤ ε / 4 := by
      have hfg_ab : IntervalIntegrable (fun u => f (g u)) volume a b :=
        hfg_int.mono_set (Set.uIcc_subset_uIcc (by rwa [Set.uIcc_of_le (by norm_num)])
          (by rwa [Set.uIcc_of_le (by norm_num)]))
      have hsub_eq : f (g a) - (L : ℝ) * ∫ u in a..b, f (g u) =
          (L : ℝ) * ∫ u in a..b, (f (g a) - f (g u)) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hfg_ab,
          intervalIntegral.integral_const, smul_eq_mul, hba, mul_sub]; field_simp [hLpos.ne']
      rw [hsub_eq, abs_mul, abs_of_nonneg hLpos.le]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (f := fun u => f (g a) - f (g u)) (C := ε / 4) fun u hu => by
          rw [Set.uIoc_of_le hab] at hu
          have hdu : dist a u < δ₃ := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
            exact lt_of_le_of_lt (by linarith [hu.2, hba])
              (lt_of_lt_of_le hinvL_lt (min_le_right _ _))
          exact (hfg_close a ha_mem u (hsub ⟨hu.1.le, hu.2⟩) hdu).le
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), hba] at hbd
      calc (L : ℝ) * |∫ u in a..b, (f (g a) - f (g u))|
          ≤ (L : ℝ) * (ε / 4 * (1 / (L : ℝ))) := mul_le_mul_of_nonneg_left hbd hLpos.le
        _ = ε / 4 := by field_simp [hLpos.ne']
    calc |f y - (L : ℝ) * ∫ u in a..b, f (g u)|
        = |(f y - f (g a)) + (f (g a) - (L : ℝ) * ∫ u in a..b, f (g u))| := by ring_nf
      _ ≤ |f y - f (g a)| + |f (g a) - (L : ℝ) * ∫ u in a..b, f (g u)| := abs_add_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add h1 h2
      _ = ε / 2 := by ring
  calc (L : ℝ)⁻¹ * |∑ ℓ : Fin L,
          (f ((L : ℝ) * ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), g u) -
            (L : ℝ) * ∫ u in ((ℓ.val : ℝ) / (L : ℝ))..(((ℓ.val : ℝ) + 1) / (L : ℝ)), f (g u))|
      ≤ (L : ℝ)⁻¹ * ∑ _ℓ : Fin L, (ε / 2) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun ℓ _ => hterm_le ℓ)) (inv_nonneg.mpr hLpos.le)
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hLpos.ne', one_mul]
    _ < ε := by linarith

/-- Any `B`-Lipschitz function on `(0, 1)` extends to a `B`-Lipschitz (hence continuous) function on
`[0, 1]` agreeing with it on `(0, 1)`. -/
theorem exists_continuousOn_ext_of_lipschitz_Ioo {σ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hlip : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, |σ u - σ v| ≤ B * |u - v|) :
    ∃ σExt : ℝ → ℝ, ContinuousOn σExt (Icc (0 : ℝ) 1) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, σExt u = σ u := by
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let b : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have ha_mem : ∀ n, a n ∈ Ioo (0 : ℝ) 1 := fun n => by
    dsimp only [a]; refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]; linarith
  have hb_mem : ∀ n, b n ∈ Ioo (0 : ℝ) 1 := fun n => by
    dsimp only [b]; refine ⟨?_, ?_⟩
    · have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
  have ha_lim : Tendsto a atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>
      fun h => h.congr fun n => by dsimp only [a, Function.comp_def]; push_cast; ring_nf
  have hb_lim : Tendsto b atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ha_lim
  have hcauchy_of : ∀ (seq : ℕ → ℝ) (l : ℝ), (∀ n, seq n ∈ Ioo (0 : ℝ) 1) →
      Tendsto seq atTop (𝓝 l) → ∃ y : ℝ, Tendsto (fun n => σ (seq n)) atTop (𝓝 y) := by
    intro seq l hmem hlim
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / (B + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    calc |σ (seq m) - σ (seq n)| ≤ B * |seq m - seq n| := hlip _ (hmem m) _ (hmem n)
      _ ≤ (B + 1) * dist (seq m) (seq n) := by
          rw [Real.dist_eq]; exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  obtain ⟨l₀, hl₀⟩ := hcauchy_of a 0 ha_mem ha_lim
  obtain ⟨l₁, hl₁⟩ := hcauchy_of b 1 hb_mem hb_lim
  let σExt : ℝ → ℝ := fun u => if u ≤ 0 then l₀ else if 1 ≤ u then l₁ else σ u
  have hlip_ext : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |σExt u - σExt v| ≤ B * |u - v| := by
    have hlim_seq : ∀ u ∈ Icc (0 : ℝ) 1, ∃ seq : ℕ → ℝ,
        (∀ n, seq n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto seq atTop (𝓝 u) ∧
          Tendsto (fun n => σ (seq n)) atTop (𝓝 (σExt u)) := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · exact ⟨a, ha_mem, ha_lim, by simpa [σExt] using hl₀⟩
      · rcases eq_or_lt_of_le hu.2 with rfl | hu1
        · exact ⟨b, hb_mem, hb_lim, by simpa [σExt, show ¬ ((1 : ℝ) ≤ 0) by norm_num] using hl₁⟩
        · refine ⟨fun _ => u, fun _ => ⟨hu0, hu1⟩, tendsto_const_nhds, ?_⟩
          have heq : σExt u = σ u := by
            dsimp only [σExt]; simp [not_le.mpr hu0, not_le.mpr hu1]
          rw [heq]; exact tendsto_const_nhds
    intro u hu v hv
    obtain ⟨su, hsu_m, hsu_l, hsu_σ⟩ := hlim_seq u hu
    obtain ⟨sv, hsv_m, hsv_l, hsv_σ⟩ := hlim_seq v hv
    exact le_of_tendsto_of_tendsto (hsu_σ.sub hsv_σ).abs
      (tendsto_const_nhds.mul (hsu_l.sub hsv_l).abs)
      (Filter.Eventually.of_forall fun n => hlip _ (hsu_m n) _ (hsv_m n))
  refine ⟨σExt, ?_, fun u hu => by dsimp only [σExt]; simp [not_le.mpr hu.1, not_le.mpr hu.2]⟩
  intro u hu
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / (B + 1), by positivity, fun v hv hduv => ?_⟩
  rw [Real.dist_eq] at hduv ⊢
  calc |σExt v - σExt u| ≤ B * |v - u| := hlip_ext v hv u hu
    _ ≤ (B + 1) * |v - u| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_left hduv (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

end

end Papers.arxiv_2209_02064
