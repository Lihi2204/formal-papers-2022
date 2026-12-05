module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilin Abrahamsen, Lin Lin, "Efficient
   anti-symmetrization of a neural network layer by taming the sign problem", arXiv:2205.12250
   (v1), https://arxiv.org/abs/2205.12250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12250.ActivationExamples
public import Papers.arxiv_2205_12250.RoughLowerBound
public import Papers.arxiv_2205_12250.SmoothDecayMain

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian High-Pass Comparison and Cross-Term Lower Lemma (`lem:lowerlemma`)

Formalizes the Gaussian Fourier tail bound `tailSup_gaussEnv_le`, the high-pass antisymmetrization
error estimate (`\eqref{A_or_not_gaussian_case}`), and the cross-term lower bound
(`lem:lowerlemma`) for activations with upper tail decay and vanishing pointwise-to-tail ratio and
arbitrary bias `b : ℝ` in Lean with standard axioms.

## Main declarations

* Gaussian high-pass comparison (`\eqref{A_or_not_gaussian_case}`): `tailSup_gaussEnv_le`,
  `rhoNormSq_antisym_highPass_gaussEnv_sub_single_le`,
  `rhoNormSq_antisym_highPass_gaussEnv_sub_single_threshold_le`.
* Cross-term lower lemma (`lem:lowerlemma`): `lowerlemma_bound`.

## Source correspondence

* Section 6 (`lem:highpass_A_or_not`, `\eqref{A_or_not_gaussian_case}`) and Section 8
  (`lem:lowerlemma`) of `arXiv:2205.12250v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_12250

open MeasureTheory ProbabilityTheory Filter
open scoped ComplexConjugate InnerProductSpace Topology NNReal ENNReal BigOperators

/-! ### 1. Gaussian High-Pass Antisymmetrization Error (`\eqref{A_or_not_gaussian_case}`) -/
section HighPassComparison

private lemma nat_factorial_le_pow (n : ℕ) : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
      have hk : (k : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) k
      exact mul_le_mul_of_nonneg_left (ih.trans hk) (Nat.cast_nonneg (k + 1))

private lemma integral_Ioi_mul_exp_neg_mul_sq_aux {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-c * t ^ 2)) (Set.Ioi a) ∧
      (∫ t in Set.Ioi a, t * Real.exp (-c * t ^ 2)) = Real.exp (-c * a ^ 2) / (2 * c) := by
  let g : ℝ → ℝ := fun t ↦ -(Real.exp (-c * t ^ 2) / (2 * c))
  have hderiv : ∀ t ∈ Set.Ioi a, HasDerivAt g (t * Real.exp (-c * t ^ 2)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -c * s ^ 2) (-c * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (-c))
    convert (h1.exp.div_const (2 * c)).neg using 1
    field_simp [hc.ne']
  have hnonneg : ∀ t ∈ Set.Ioi a, 0 ≤ t * Real.exp (-c * t ^ 2) := fun t ht ↦
    mul_nonneg (le_trans ha (le_of_lt ht)) (Real.exp_pos _).le
  have htend_exp : Tendsto (fun t : ℝ ↦ -c * t ^ 2) atTop atBot := by
    have hmul := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hc
    exact (tendsto_neg_atTop_atBot.comp hmul).congr fun t ↦ by simp [neg_mul]
  have htend : Tendsto g atTop (𝓝 0) := by
    change Tendsto (fun t : ℝ ↦ -(Real.exp (-c * t ^ 2) / (2 * c))) atTop (𝓝 0)
    simpa using ((Real.tendsto_exp_atBot.comp htend_exp).div_const (2 * c)).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg (by fun_prop) hderiv hnonneg htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (by fun_prop) hderiv hnonneg htend]
  simp [g]

/-- Gaussian Fourier tail supremum bound `ε_𝒩(θ) ≤ exp(-θ^2 / 2)` for `0 ≤ θ`. -/
theorem tailSup_gaussEnv_le {d : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) :
    tailSup (gaussEnv d) θ ≤ Real.exp (-(θ ^ 2) / 2) := by
  rw [tailSup_def]
  refine Real.sSup_le ?_ (Real.exp_pos _).le
  rintro r ⟨y, hy, rfl⟩
  have hcast : -((‖y‖ : ℂ) ^ 2) / 2 = ((-(‖y‖ ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [singleFourier_gaussEnv, hcast, Complex.norm_exp_ofReal]
  exact Real.exp_le_exp.mpr (by have hsq := pow_le_pow_left₀ hθ hy 2; linarith)

/-- Gaussian specialization of `abs_rhoNormSq_antisym_highPass_sub_le`
(`\eqref{A_or_not_gaussian_case}`):
`|‖𝒜(τ^{HP(T)})_{w,b}‖_𝒩^2 - ‖(τ^{HP(T)})_{w,b}‖_𝒩^2| ≤`
`(4/π) M^2 n! δ_w^{-2} e^{-δ_w^2 T^2 / 2}`. -/
theorem rhoNormSq_antisym_highPass_gaussEnv_sub_single_le {n d : ℕ} (hn : 2 ≤ n)
    (τhat : ℝ → ℂ) (w : Config n d) (b T M : ℝ) (hw : 0 < weightSep w) (hT : 0 < T)
    (hint : IntegrableOn τhat {θ : ℝ | T < |θ|}) (hbd : ∀ θ : ℝ, T < |θ| → ‖τhat θ‖ ≤ M) :
    |rhoNormSq (gaussEnv d) (antisym (singleNeuron (highPass τhat T) w b)) -
        rhoNormSq (gaussEnv d) (singleNeuron (highPass τhat T) w b)| ≤
      (4 / Real.pi) * M ^ 2 * (Nat.factorial n : ℝ) * (weightSep w)⁻¹ ^ 2 *
        Real.exp (-((weightSep w * T) ^ 2 / 2)) := by
  have ha : 0 ≤ weightSep w * T := mul_nonneg hw.le hT.le
  obtain ⟨hint_exp, hint_eq⟩ :=
    integral_Ioi_mul_exp_neg_mul_sq_aux (by positivity : (0 : ℝ) < 1 / 2) ha
  have htail_m : Measurable (fun t : ℝ ↦ tailSup (gaussEnv d) t) :=
    Antitone.measurable fun _ _ h ↦ tailSup_anti (gaussEnv d) h
  have htail_int : IntegrableOn (fun t : ℝ ↦ tailSup (gaussEnv d) t * t)
      (Set.Ioi (weightSep w * T)) := by
    refine hint_exp.mono' (htail_m.mul measurable_id).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht_nn : 0 ≤ t := le_trans ha (le_of_lt ht)
    have hpt := mul_le_mul_of_nonneg_right (tailSup_gaussEnv_le (d := d) ht_nn) ht_nn
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tailSup_nonneg (gaussEnv d) t) ht_nn)]
    refine hpt.trans_eq ?_
    ring
  have hbase := abs_rhoNormSq_antisym_highPass_sub_le (gaussEnv d) hn τhat w b T M hw hT hint hbd
    htail_int
  have hint_le : (∫ t in Set.Ioi (weightSep w * T), tailSup (gaussEnv d) t * t) ≤
      Real.exp (-((weightSep w * T) ^ 2 / 2)) := by
    calc (∫ t in Set.Ioi (weightSep w * T), tailSup (gaussEnv d) t * t)
        ≤ ∫ t in Set.Ioi (weightSep w * T), t * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
          refine setIntegral_mono_on htail_int hint_exp measurableSet_Ioi fun t ht ↦ ?_
          have ht_nn : 0 ≤ t := le_trans ha (le_of_lt ht)
          refine (mul_le_mul_of_nonneg_right (tailSup_gaussEnv_le (d := d) ht_nn) ht_nn).trans_eq
            ?_
          ring
      _ = Real.exp (-(1 / 2 : ℝ) * (weightSep w * T) ^ 2) / (2 * (1 / 2 : ℝ)) := hint_eq
      _ = Real.exp (-((weightSep w * T) ^ 2 / 2)) := by ring
  have hM_nn : 0 ≤ M ^ 2 := sq_nonneg M
  refine hbase.trans ?_
  gcongr

/-- Threshold specialization of `rhoNormSq_antisym_highPass_gaussEnv_sub_single_le`:
when `T ≥ (2 / δ_w) √(n log n + log(1 / δ_w))`, the high-pass antisymmetrization error is at most
`(4 / π) M^2 exp(-n log n)`. -/
theorem rhoNormSq_antisym_highPass_gaussEnv_sub_single_threshold_le {n d : ℕ} (hn : 2 ≤ n)
    (τhat : ℝ → ℂ) (w : Config n d) (b T M : ℝ) (hw : 0 < weightSep w) (hT : 0 < T)
    (hint : IntegrableOn τhat {θ : ℝ | T < |θ|}) (hbd : ∀ θ : ℝ, T < |θ| → ‖τhat θ‖ ≤ M)
    (hlog : 0 ≤ (n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹)
    (hthresh : (2 / weightSep w) *
      Real.sqrt ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹) ≤ T) :
    |rhoNormSq (gaussEnv d) (antisym (singleNeuron (highPass τhat T) w b)) -
        rhoNormSq (gaussEnv d) (singleNeuron (highPass τhat T) w b)| ≤
      (4 / Real.pi) * M ^ 2 * Real.exp (-((n : ℝ) * Real.log (n : ℝ))) := by
  have hbase := rhoNormSq_antisym_highPass_gaussEnv_sub_single_le hn τhat w b T M hw hT hint hbd
  have hwT_lb : 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹) ≤
      weightSep w * T := by
    have hmul := mul_le_mul_of_nonneg_left hthresh hw.le
    calc 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹)
        = weightSep w * ((2 / weightSep w) *
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹)) := by
          field_simp [hw.ne']
      _ ≤ weightSep w * T := hmul
  have hwT_sq : 4 * ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹) ≤
      (weightSep w * T) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hwT_lb 2
    rw [mul_pow, Real.sq_sqrt hlog] at hsq
    linarith
  have hexp_le : Real.exp (-((weightSep w * T) ^ 2 / 2)) ≤
      Real.exp (-(2 * ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hfact_le : (Nat.factorial n : ℝ) ≤ Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
    refine (nat_factorial_le_pow n).trans_eq ?_
    rw [← Real.rpow_natCast (n : ℝ) n, Real.rpow_def_of_pos hn_pos, mul_comm]
  have hw_inv_pos : 0 < (weightSep w)⁻¹ := inv_pos.mpr hw
  have hlog_inv_sq : Real.exp (-(2 * Real.log (weightSep w)⁻¹)) = ((weightSep w)⁻¹ ^ 2)⁻¹ := by
    rw [show -(2 * Real.log (weightSep w)⁻¹) = -Real.log ((weightSep w)⁻¹ ^ 2) by
      rw [Real.log_pow]; norm_num, Real.exp_neg, Real.exp_log (sq_pos_of_pos hw_inv_pos)]
  have hexp_prod : Real.exp ((n : ℝ) * Real.log (n : ℝ)) * (weightSep w)⁻¹ ^ 2 *
      Real.exp (-(2 * ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹))) =
      Real.exp (-((n : ℝ) * Real.log (n : ℝ))) := by
    rw [show -(2 * ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹)) =
        -((n : ℝ) * Real.log (n : ℝ)) + (-((n : ℝ) * Real.log (n : ℝ)) +
          -(2 * Real.log (weightSep w)⁻¹)) by ring,
      Real.exp_add, Real.exp_add, hlog_inv_sq]
    have h1 : Real.exp ((n : ℝ) * Real.log (n : ℝ)) * Real.exp (-((n : ℝ) * Real.log (n : ℝ))) =
        1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : (weightSep w)⁻¹ ^ 2 * ((weightSep w)⁻¹ ^ 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (sq_pos_of_pos hw_inv_pos).ne'
    calc Real.exp ((n : ℝ) * Real.log (n : ℝ)) * (weightSep w)⁻¹ ^ 2 *
          (Real.exp (-((n : ℝ) * Real.log (n : ℝ))) *
            (Real.exp (-((n : ℝ) * Real.log (n : ℝ))) * ((weightSep w)⁻¹ ^ 2)⁻¹))
        = (Real.exp ((n : ℝ) * Real.log (n : ℝ)) * Real.exp (-((n : ℝ) * Real.log (n : ℝ)))) *
            ((weightSep w)⁻¹ ^ 2 * ((weightSep w)⁻¹ ^ 2)⁻¹) *
            Real.exp (-((n : ℝ) * Real.log (n : ℝ))) := by ring
      _ = Real.exp (-((n : ℝ) * Real.log (n : ℝ))) := by rw [h1, h2, one_mul, one_mul]
  refine hbase.trans ?_
  calc (4 / Real.pi) * M ^ 2 * (Nat.factorial n : ℝ) * (weightSep w)⁻¹ ^ 2 *
        Real.exp (-((weightSep w * T) ^ 2 / 2))
      ≤ (4 / Real.pi) * M ^ 2 * (Real.exp ((n : ℝ) * Real.log (n : ℝ)) * (weightSep w)⁻¹ ^ 2 *
          Real.exp (-(2 * ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹)))) := by
        rw [mul_assoc ((4 / Real.pi) * M ^ 2), mul_assoc ((4 / Real.pi) * M ^ 2)]
        gcongr
    _ = (4 / Real.pi) * M ^ 2 * Real.exp (-((n : ℝ) * Real.log (n : ℝ))) := by rw [hexp_prod]

end HighPassComparison

/-! ### 2. Lower Bound Lemma (`lem:lowerlemma`) -/
section LowerLemma

private lemma mul_sq_weightSep_le_configNormSq {n d : ℕ} (hn : 2 ≤ n) (w : Config n d) :
    (n : ℝ) * (weightSep w) ^ 2 ≤ configNormSq w := by
  let e : Fin (n / 2) ↪ Fin n :=
    ⟨fun k ↦ ⟨2 * k.1, by omega⟩,
     fun k₁ k₂ h ↦ Fin.ext (by simp only [Fin.mk.injEq] at h; omega)⟩
  let o : Fin (n / 2) ↪ Fin n :=
    ⟨fun k ↦ ⟨2 * k.1 + 1, by omega⟩,
     fun k₁ k₂ h ↦ Fin.ext (by simp only [Fin.mk.injEq] at h; omega)⟩
  have hpair_le : ∀ k : Fin (n / 2),
      4 * (weightSep w) ^ 2 ≤ ‖w (e k)‖ ^ 2 + ‖w (o k)‖ ^ 2 := fun k ↦ by
    have hij : e k ≠ o k := fun h ↦ by
      have h1 : 2 * k.1 = 2 * k.1 + 1 := congrArg Fin.val h
      omega
    have hsub : 2 * weightSep w ≤ ‖w (e k) - w (o k)‖ := two_mul_weightSep_le_norm_sub w hij
    have hadd : 2 * weightSep w ≤ ‖w (e k) + w (o k)‖ := two_mul_weightSep_le_norm_add w hij
    have hsub_sq : 4 * (weightSep w) ^ 2 ≤ ‖w (e k) - w (o k)‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg zero_le_two (weightSep_nonneg w)) hsub 2
      linarith
    have hadd_sq : 4 * (weightSep w) ^ 2 ≤ ‖w (e k) + w (o k)‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg zero_le_two (weightSep_nonneg w)) hadd 2
      linarith
    have hpar : ‖w (e k) + w (o k)‖ ^ 2 + ‖w (e k) - w (o k)‖ ^ 2 =
        2 * (‖w (e k)‖ ^ 2 + ‖w (o k)‖ ^ 2) := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    linarith
  let sEven : Finset (Fin n) := Finset.univ.map e
  let sOdd : Finset (Fin n) := Finset.univ.map o
  have hdisj : Disjoint sEven sOdd := by
    rw [Finset.disjoint_left]
    rintro x hx hy
    rcases Finset.mem_map.mp hx with ⟨k₁, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨k₂, _, hk⟩
    have hval : 2 * k₁.1 = 2 * k₂.1 + 1 := (congrArg Fin.val hk).symm
    omega
  have hsum_pairs : (∑ _k : Fin (n / 2), (4 * (weightSep w) ^ 2)) ≤ configNormSq w := by
    calc (∑ _k : Fin (n / 2), (4 * (weightSep w) ^ 2))
        ≤ ∑ k : Fin (n / 2), (‖w (e k)‖ ^ 2 + ‖w (o k)‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hpair_le k
      _ = (∑ k : Fin (n / 2), ‖w (e k)‖ ^ 2) + ∑ k : Fin (n / 2), ‖w (o k)‖ ^ 2 :=
          Finset.sum_add_distrib
      _ = (∑ i ∈ sEven, ‖w i‖ ^ 2) + ∑ j ∈ sOdd, ‖w j‖ ^ 2 := by
          rw [← Finset.sum_map Finset.univ e fun i ↦ ‖w i‖ ^ 2,
            ← Finset.sum_map Finset.univ o fun i ↦ ‖w i‖ ^ 2]
      _ = ∑ i ∈ sEven ∪ sOdd, ‖w i‖ ^ 2 := (Finset.sum_union hdisj).symm
      _ ≤ ∑ i : Fin n, ‖w i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ = configNormSq w := (configNormSq_def w).symm
  have hn_le : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 4 * (n / 2))
  calc (n : ℝ) * (weightSep w) ^ 2
      ≤ (4 * ((n / 2 : ℕ) : ℝ)) * (weightSep w) ^ 2 :=
        mul_le_mul_of_nonneg_right hn_le (sq_nonneg _)
    _ = ∑ _k : Fin (n / 2), (4 * (weightSep w) ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ configNormSq w := hsum_pairs

private lemma cocompact_eventually_abs_ge {p : ℝ → Prop}
    (hp : ∀ᶠ θ : ℝ in cocompact ℝ, p θ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ θ : ℝ, R ≤ |θ| → p θ := by
  obtain ⟨K_bd, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp hp
  refine ⟨max (sSup ((fun θ : ℝ ↦ |θ|) '' K_bd) + 1) 1, le_max_right _ _, fun θ hθ ↦ ?_⟩
  apply hK_sub
  intro hmem
  have hle : |θ| ≤ sSup ((fun θ : ℝ ↦ |θ|) '' K_bd) :=
    le_csSup (hK_comp.image continuous_abs).bddAbove ⟨θ, hmem, rfl⟩
  linarith [le_max_left (sSup ((fun θ : ℝ ↦ |θ|) '' K_bd) + 1) 1]

private lemma freqTail_step_le_two_mul {τhat : ℝ → ℂ} {R_max ε' s : ℝ}
    (hR : 0 < R_max) (hs : R_max ≤ s) (hε : ε' ≤ 1 / 4)
    (hint : ∀ t > 0, IntegrableOn (fun θ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t ≤ |θ|})
    (hpt : ∀ θ : ℝ, R_max ≤ |θ| → ‖τhat θ‖ ^ 2 ≤ ε' * freqTail τhat |θ|) :
    freqTail τhat s ≤ 2 * freqTail τhat (s + 1) := by
  have hs_pos : 0 < s := lt_of_lt_of_le hR hs
  let S_band : Set ℝ := {θ : ℝ | s ≤ |θ| ∧ |θ| < s + 1}
  let S_hi : Set ℝ := {θ : ℝ | s + 1 ≤ |θ|}
  have hband_eq : S_band = Set.Ioc (-(s + 1)) (-s) ∪ Set.Ico s (s + 1) := by
    ext θ
    simp only [S_band, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioc, Set.mem_Ico]
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0]
      constructor
      · intro h; exact Or.inr h
      · rintro (⟨_, h2⟩ | h)
        · linarith
        · exact h
    · rw [abs_of_nonpos h0]
      constructor
      · intro h; exact Or.inl ⟨by linarith, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact ⟨by linarith, by linarith⟩
        · linarith
  have hband_meas : MeasurableSet S_band := by
    rw [hband_eq]; exact measurableSet_Ioc.union measurableSet_Ico
  have hhi_meas : MeasurableSet S_hi := measurableSet_le measurable_const continuous_abs.measurable
  have hunion : {θ : ℝ | s ≤ |θ|} = S_band ∪ S_hi := by
    ext θ; simp only [Set.mem_ofPred_eq, Set.mem_union, S_band, S_hi]
    constructor
    · intro h
      rcases lt_or_ge |θ| (s + 1) with hlt | hge
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr hge
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact le_trans (by linarith) h
  have hdisj : Disjoint S_band S_hi := Set.disjoint_left.mpr fun θ h1 h2 ↦ not_lt.mpr h2 h1.2
  have hint_s := hint s hs_pos
  have hint_band : IntegrableOn (fun θ ↦ ‖τhat θ‖ ^ 2) S_band :=
    hint_s.mono_set (hunion ▸ Set.subset_union_left)
  have hint_hi : IntegrableOn (fun θ ↦ ‖τhat θ‖ ^ 2) S_hi :=
    hint_s.mono_set (hunion ▸ Set.subset_union_right)
  have hsplit : freqTail τhat s = (∫ θ in S_band, ‖τhat θ‖ ^ 2) + freqTail τhat (s + 1) := by
    rw [freqTail_def, freqTail_def, hunion, setIntegral_union hdisj hhi_meas hint_band hint_hi]
  have hvol_band : volume.real S_band ≤ 2 := by
    rw [hband_eq, Measure.real]
    have hmu : volume (Set.Ioc (-(s + 1)) (-s) ∪ Set.Ico s (s + 1)) ≤
        volume (Set.Ioc (-(s + 1)) (-s)) + volume (Set.Ico s (s + 1)) := measure_union_le _ _
    rw [Real.volume_Ioc, Real.volume_Ico, show (-s - -(s + 1) : ℝ) = 1 by ring,
      show (s + 1 - s : ℝ) = 1 by ring, ENNReal.ofReal_one, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
      at hmu
    exact (ENNReal.toReal_mono (by simp) hmu).trans_eq (by simp)
  have hband_le : (∫ θ in S_band, ‖τhat θ‖ ^ 2) ≤ (1 / 2 : ℝ) * freqTail τhat s := by
    have hc_int : IntegrableOn (fun _ : ℝ ↦ (1 / 4 : ℝ) * freqTail τhat s) S_band := by
      refine integrableOn_const (hs := ?_)
      rw [hband_eq]
      exact (measure_union_lt_top measure_Ioc_lt_top measure_Ico_lt_top).ne
    calc ∫ θ in S_band, ‖τhat θ‖ ^ 2
        ≤ ∫ _θ in S_band, (1 / 4 : ℝ) * freqTail τhat s := by
          refine setIntegral_mono_on hint_band hc_int hband_meas fun θ hθ ↦ ?_
          have h1 := hpt θ (le_trans hs hθ.1)
          have h2 : ε' * freqTail τhat |θ| ≤ (1 / 4 : ℝ) * freqTail τhat s := by
            have hanti := freqTail_anti_of_integrableOn hθ.1 hint_s
            exact mul_le_mul hε hanti (freqTail_nonneg _ _) (by norm_num)
          exact h1.trans h2
      _ = volume.real S_band * ((1 / 4 : ℝ) * freqTail τhat s) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 2 * ((1 / 4 : ℝ) * freqTail τhat s) :=
          mul_le_mul_of_nonneg_right hvol_band (mul_nonneg (by norm_num) (freqTail_nonneg _ _))
      _ = (1 / 2 : ℝ) * freqTail τhat s := by ring
  linarith

private lemma freqTail_le_two_exp_mul_of_le {τhat : ℝ → ℂ} {R_max ε' r T : ℝ}
    (hR : 0 < R_max) (hr : R_max ≤ r) (hrT : r ≤ T) (hε : ε' ≤ 1 / 4)
    (hint : ∀ t > 0, IntegrableOn (fun θ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t ≤ |θ|})
    (hpt : ∀ θ : ℝ, R_max ≤ |θ| → ‖τhat θ‖ ^ 2 ≤ ε' * freqTail τhat |θ|) :
    freqTail τhat r ≤ 2 * Real.exp (Real.log 2 * (T - r)) * freqTail τhat T := by
  have hstep : ∀ k : ℕ, freqTail τhat r ≤ (2 : ℝ) ^ k * freqTail τhat (r + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hrk : R_max ≤ r + k := by linarith
        have h1 := freqTail_step_le_two_mul hR hrk hε hint hpt
        calc freqTail τhat r ≤ (2 : ℝ) ^ k * freqTail τhat (r + k) := ih
          _ ≤ (2 : ℝ) ^ k * (2 * freqTail τhat (r + k + 1)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (2 : ℝ) ^ (k + 1) * freqTail τhat (r + ((k + 1 : ℕ) : ℝ)) := by
              push_cast; rw [pow_succ']; ring
  let k : ℕ := Nat.floor (T - r) + 1
  have hT_le : T ≤ r + k := by
    have hk_lt : T - r < (k : ℝ) := by
      change T - r < ((Nat.floor (T - r) + 1 : ℕ) : ℝ)
      push_cast
      exact Nat.lt_floor_add_one (T - r)
    linarith
  have hk_le : (k : ℝ) ≤ T - r + 1 := by
    have hk := Nat.floor_le (sub_nonneg.mpr hrT)
    change (Nat.floor (T - r) : ℝ) ≤ T - r at hk
    push_cast [k]; linarith
  have hanti : freqTail τhat (r + k) ≤ freqTail τhat T :=
    freqTail_anti_of_integrableOn hT_le (hint T (by linarith))
  have hpow_le : (2 : ℝ) ^ k ≤ 2 * Real.exp (Real.log 2 * (T - r)) := by
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (T - r + 1) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hk_le
      _ = 2 * Real.exp (Real.log 2 * (T - r)) := by
          rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_def_of_pos two_pos, mul_comm]
  calc freqTail τhat r ≤ (2 : ℝ) ^ k * freqTail τhat (r + k) := hstep k
    _ ≤ (2 * Real.exp (Real.log 2 * (T - r))) * freqTail τhat T :=
        mul_le_mul hpow_le hanti (freqTail_nonneg _ _) (by positivity)

private lemma integrableOn_exp_linear_sub_sq_univ {a b : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ ↦ Real.exp (b * u - a * u ^ 2)) ∧
      (∫ u : ℝ, Real.exp (b * u - a * u ^ 2)) =
        Real.exp (b ^ 2 / (4 * a)) * Real.sqrt (Real.pi / a) := by
  have hrew : (fun u : ℝ ↦ Real.exp (b * u - a * u ^ 2)) =
      fun u ↦ Real.exp (b ^ 2 / (4 * a)) * Real.exp (-a * (u - b / (2 * a)) ^ 2) := by
    ext u
    rw [← Real.exp_add]
    congr 1
    field_simp [ha.ne']
    ring
  have hshift : Integrable (fun u : ℝ ↦ Real.exp (-a * (u - b / (2 * a)) ^ 2)) := by
    have hbase : Integrable (fun u : ℝ ↦ Real.exp (-a * u ^ 2)) := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq ha
    exact hbase.comp_sub_right (b / (2 * a))
  refine ⟨by rw [hrew]; exact hshift.const_mul _, ?_⟩
  rw [hrew, integral_const_mul, integral_sub_right_eq_self
    (fun u : ℝ ↦ Real.exp (-a * u ^ 2)) (b / (2 * a))]
  have hg : (∫ u : ℝ, Real.exp (-a * u ^ 2)) = Real.sqrt (Real.pi / a) := by
    simpa [neg_mul] using integral_gaussian a
  rw [hg]

private lemma integral_Icc_exp_linear_sub_sq_le {a b T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    IntegrableOn (fun θ : ℝ ↦ Real.exp (b * (T - |θ|) - a * (T - |θ|) ^ 2)) (Set.Icc (-T) T) ∧
      (∫ θ in Set.Icc (-T) T, Real.exp (b * (T - |θ|) - a * (T - |θ|) ^ 2)) ≤
        2 * Real.exp (b ^ 2 / (4 * a)) * Real.sqrt (Real.pi / a) := by
  let g : ℝ → ℝ := fun θ ↦ Real.exp (b * (T - |θ|) - a * (T - |θ|) ^ 2)
  have hg_cont : Continuous g := by fun_prop
  have hg_int : IntegrableOn g (Set.Icc (-T) T) := hg_cont.continuousOn.integrableOn_Icc
  refine ⟨hg_int, ?_⟩
  have hsplit : Set.Icc (-T) T = Set.Ico (-T) 0 ∪ Set.Icc 0 T :=
    (Set.Ico_union_Icc_eq_Icc (by linarith) hT).symm
  have hdisj : Disjoint (Set.Ico (-T) 0) (Set.Icc 0 T) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have h1_int : IntegrableOn g (Set.Ico (-T) 0) :=
    hg_int.mono_set (hsplit ▸ Set.subset_union_left)
  have h2_int : IntegrableOn g (Set.Icc 0 T) :=
    hg_int.mono_set (hsplit ▸ Set.subset_union_right)
  have hneg_eq : (∫ θ in Set.Ico (-T) 0, g θ) = ∫ θ in Set.Ioc 0 T, g θ := by
    have hpre : Neg.neg ⁻¹' Set.Ico (-T) 0 = Set.Ioc 0 T := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g (Set.Ico (-T) 0)
    rw [hpre] at hmp
    refine hmp.symm.trans (setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_)
    simp [g, abs_neg]
  have hpos_le : (∫ θ in Set.Icc 0 T, g θ) ≤
      Real.exp (b ^ 2 / (4 * a)) * Real.sqrt (Real.pi / a) := by
    obtain ⟨hu_int, hu_val⟩ := integrableOn_exp_linear_sub_sq_univ (a := a) (b := b) ha
    have hpre : (fun θ : ℝ ↦ T - θ) ⁻¹' Set.Icc 0 T = Set.Icc 0 T := by
      ext u; simp only [Set.mem_preimage, Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) T).setIntegral_preimage_emb
      (Homeomorph.subLeft T).measurableEmbedding (fun u : ℝ ↦ Real.exp (b * u - a * u ^ 2))
      (Set.Icc 0 T)
    rw [hpre] at hmp
    calc ∫ θ in Set.Icc 0 T, g θ
        = ∫ θ in Set.Icc 0 T, Real.exp (b * (T - θ) - a * (T - θ) ^ 2) :=
          setIntegral_congr_fun measurableSet_Icc fun θ hθ ↦ by
            simp [g, abs_of_nonneg hθ.1]
      _ = ∫ u in Set.Icc 0 T, Real.exp (b * u - a * u ^ 2) := hmp
      _ ≤ ∫ u : ℝ, Real.exp (b * u - a * u ^ 2) :=
          setIntegral_le_integral hu_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      _ = Real.exp (b ^ 2 / (4 * a)) * Real.sqrt (Real.pi / a) := hu_val
  have h1_le : (∫ θ in Set.Ioc 0 T, g θ) ≤ ∫ θ in Set.Icc 0 T, g θ :=
    setIntegral_mono_set h2_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall Set.Ioc_subset_Icc_self)
  rw [hsplit, setIntegral_union hdisj measurableSet_Icc h1_int h2_int, hneg_eq]
  linarith

private lemma integral_abs_gt_exp_neg_sub_sq {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    IntegrableOn (fun θ' : ℝ ↦ Real.exp (-a * (|θ'| - T) ^ 2)) {θ' : ℝ | T < |θ'|} ∧
      (∫ θ' in {θ' : ℝ | T < |θ'|}, Real.exp (-a * (|θ'| - T) ^ 2)) =
        Real.sqrt (Real.pi / a) := by
  let g : ℝ → ℝ := fun θ' ↦ Real.exp (-a * (|θ'| - T) ^ 2)
  have hint_all : Integrable (fun v : ℝ ↦ Real.exp (-a * v ^ 2)) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq ha
  have hIoi_int : IntegrableOn g (Set.Ioi T) := by
    have heq : Set.EqOn g (fun θ' ↦ Real.exp (-a * (θ' - T) ^ 2)) (Set.Ioi T) := fun θ' hθ' ↦ by
      simp [g, abs_of_pos (lt_of_le_of_lt hT hθ')]
    exact ((hint_all.comp_sub_right T).integrableOn).congr_fun heq.symm measurableSet_Ioi
  have hIio_int : IntegrableOn g (Set.Iio (-T)) := by
    have hpre : Neg.neg ⁻¹' Set.Iio (-T) = Set.Ioi T := by ext x; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := g) (s := Set.Iio (-T))
    rw [hpre] at hmp
    exact hmp.symm.mpr (hIoi_int.congr_fun (fun x _ ↦ by simp [g]) measurableSet_Ioi)
  have hset : {θ' : ℝ | T < |θ'|} = Set.Iio (-T) ∪ Set.Ioi T := by
    ext θ; simp [lt_abs, lt_neg, or_comm]
  have hdisj : Disjoint (Set.Iio (-T)) (Set.Ioi T) :=
    Set.disjoint_left.mpr fun θ h1 h2 ↦ by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  have hIio_eq : (∫ θ' in Set.Iio (-T), g θ') = ∫ θ' in Set.Ioi T, g θ' := by
    have hpre : Neg.neg ⁻¹' Set.Iio (-T) = Set.Ioi T := by ext x; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g (Set.Iio (-T))
    rw [hpre] at hmp
    refine hmp.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun θ' _ ↦ by simp [g])
  have hIoi_val : (∫ θ' in Set.Ioi T, g θ') = Real.sqrt (Real.pi / a) / 2 := by
    have h1 : (∫ θ' in Set.Ioi T, g θ') = ∫ θ' in Set.Ioi T, Real.exp (-a * (θ' - T) ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun θ' hθ' ↦ by
        simp [g, abs_of_pos (lt_of_le_of_lt hT hθ')]
    have hpre : (fun v : ℝ ↦ T + v) ⁻¹' Set.Ioi T = Set.Ioi (0 : ℝ) := by ext v; simp
    have hmp := (measurePreserving_add_left (volume : Measure ℝ) T).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft T).measurableEmbedding (fun θ' ↦ Real.exp (-a * (θ' - T) ^ 2))
      (Set.Ioi T)
    rw [hpre] at hmp
    have hshift : (∫ θ' in Set.Ioi T, Real.exp (-a * (θ' - T) ^ 2)) =
        ∫ v in Set.Ioi (0 : ℝ), Real.exp (-a * v ^ 2) := by
      rw [← hmp]; exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by simp
    have heven : (∫ v in Set.Iic (0 : ℝ), Real.exp (-a * v ^ 2)) =
        ∫ v in Set.Ioi (0 : ℝ), Real.exp (-a * v ^ 2) := by
      have hpre' : Neg.neg ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by ext x; simp
      have hmp' := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun v : ℝ ↦ Real.exp (-a * v ^ 2))
        (Set.Iic (0 : ℝ))
      rw [hpre'] at hmp'
      simpa [neg_sq, setIntegral_congr_set Ioi_ae_eq_Ici] using hmp'.symm
    have hsplit : (∫ v : ℝ, Real.exp (-a * v ^ 2)) =
        (∫ v in Set.Iic (0 : ℝ), Real.exp (-a * v ^ 2)) +
          ∫ v in Set.Ioi (0 : ℝ), Real.exp (-a * v ^ 2) := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint_all.integrableOn hint_all.integrableOn]
    have hgauss : (∫ v : ℝ, Real.exp (-a * v ^ 2)) = Real.sqrt (Real.pi / a) := by
      simpa [neg_mul] using integral_gaussian a
    linarith
  refine ⟨by rw [hset]; exact hIio_int.union hIoi_int, ?_⟩
  rw [hset, setIntegral_union hdisj measurableSet_Ioi hIio_int hIoi_int, hIio_eq, hIoi_val]
  ring

private lemma lowerlemma_pieceB_bound {n d : ℕ} {τhat : ℝ → ℂ} {w : Config n d}
    {b T t_w ctilde : ℝ} (_ht_w : 0 < t_w) (hT_pos : 0 < T) (hw_ct : ctilde / 2 ≤ configNormSq w)
    (hct : 0 < ctilde) (hint_w : IntegrableOn τhat {θ | t_w < |θ|})
    (hint_T : IntegrableOn τhat {θ | T < |θ|})
    (hbd_w : ∀ θ : ℝ, t_w < |θ| → ‖τhat θ‖ ≤ 1)
    (hbd_T : ∀ θ' : ℝ, T < |θ'| → ‖τhat θ'‖ ≤ 1) :
    ‖rhoInner (gaussEnv d)
        (antisym (singleNeuron (highPassOn τhat {θ | t_w < |θ| ∧ |θ| ≤ T / 2}) w b))
        (antisym (singleNeuron (highPass τhat T) w b))‖ ≤
      (4 / (Real.pi * ctilde)) * Real.exp (-(configNormSq w * T ^ 2 / 8)) := by
  let S₁ : Set ℝ := {θ : ℝ | t_w < |θ| ∧ |θ| ≤ T / 2}
  let S_T : Set ℝ := {θ' : ℝ | T < |θ'|}
  have hS₁ : MeasurableSet S₁ :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hS_T : MeasurableSet S_T := measurableSet_lt measurable_const continuous_abs.measurable
  have hint_S₁ : IntegrableOn τhat S₁ := hint_w.mono_set fun _ h ↦ h.1
  have hhp_eq : singleNeuron (highPass τhat T) w b = singleNeuron (highPassOn τhat S_T) w b := by
    ext x; simp only [singleNeuron_apply, highPass_eq_highPassOn, S_T]
  rw [hhp_eq, rhoInner_antisym_singleNeuron_highPassOn (gaussEnv d) hS₁ hS_T hint_S₁ hint_T w w b b,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  let F : ℝ × ℝ → ℂ := fun p ↦
    starRingEnd ℂ (shiftedHat τhat b p.1) * shiftedHat τhat b p.2 *
      overlapLine (gaussEnv d) w p.1 p.2
  have hF_norm : ∀ p : ℝ × ℝ, ‖F p‖ = ‖τhat p.1‖ * ‖τhat p.2‖ *
      ‖overlapLine (gaussEnv d) w p.1 p.2‖ := fun p ↦ by
    simp only [F, norm_mul, Complex.norm_conj, norm_shiftedHat]
  have hw_sq_pos : 0 < configNormSq w := lt_of_lt_of_le (by positivity) hw_ct
  let c : ℝ := configNormSq w / 2
  have hc_pos : 0 < c := by positivity
  obtain ⟨hint_tail, hval_tail⟩ := integral_Ioi_mul_exp_neg_mul_sq_aux hc_pos
    (by positivity : 0 ≤ T / 2)
  let g₁ : ℝ → ℝ := fun _ ↦ 1
  let g₂ : ℝ → ℝ := fun θ' ↦
    (2 / T) * max (|θ'| - T / 2) 0 * Real.exp (-c * (|θ'| - T / 2) ^ 2)
  have hg₁_int : IntegrableOn g₁ (Set.Icc (-T / 2) (T / 2)) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hg₂_eq_Ioi : Set.EqOn g₂
      (fun θ' ↦ (2 / T) * (θ' - T / 2) * Real.exp (-c * (θ' - T / 2) ^ 2)) (Set.Ioi T) := by
    intro θ' hθ'
    have hpos : 0 < θ' := lt_trans hT_pos hθ'
    have hge : 0 ≤ θ' - T / 2 := by linarith [Set.mem_Ioi.mp hθ']
    simp [g₂, abs_of_pos hpos, max_eq_left hge]
  have hg₂_Ioi_int : IntegrableOn g₂ (Set.Ioi T) := by
    have hpre : (fun s : ℝ ↦ T / 2 + s) ⁻¹' Set.Ioi T = Set.Ioi (T / 2) := by
      ext s; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
    have hmp := (measurePreserving_add_left (volume : Measure ℝ)
      (T / 2)).integrableOn_comp_preimage (MeasurableEquiv.addLeft (T / 2)).measurableEmbedding
      (f := fun θ' ↦ (2 / T) * (θ' - T / 2) * Real.exp (-c * (θ' - T / 2) ^ 2))
      (s := Set.Ioi T)
    rw [hpre] at hmp
    have hint_shift : IntegrableOn (fun θ' ↦ (2 / T) * (θ' - T / 2) *
        Real.exp (-c * (θ' - T / 2) ^ 2)) (Set.Ioi T) :=
      hmp.symm.mpr (IntegrableOn.congr_fun (hint_tail.const_mul (2 / T))
        (fun s _ ↦ by simp only [Function.comp_def]; ring) measurableSet_Ioi)
    exact hint_shift.congr_fun hg₂_eq_Ioi.symm measurableSet_Ioi
  have hg₂_Iio_int : IntegrableOn g₂ (Set.Iio (-T)) := by
    have hpre : Neg.neg ⁻¹' Set.Iio (-T) = Set.Ioi T := by ext x; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := g₂) (s := Set.Iio (-T))
    rw [hpre] at hmp
    exact hmp.symm.mpr (hg₂_Ioi_int.congr_fun (fun x _ ↦ by simp [g₂]) measurableSet_Ioi)
  have hS_T_eq : S_T = Set.Iio (-T) ∪ Set.Ioi T := by ext θ; simp [S_T, lt_abs, lt_neg, or_comm]
  have hS_T_disj : Disjoint (Set.Iio (-T)) (Set.Ioi T) :=
    Set.disjoint_left.mpr fun θ h1 h2 ↦ by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  have hg₂_int : IntegrableOn g₂ S_T := by rw [hS_T_eq]; exact hg₂_Iio_int.union hg₂_Ioi_int
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2)
      (Set.Icc (-T / 2) (T / 2) ×ˢ S_T) := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact hg₁_int.mul_prod hg₂_int
  have hF_norm_int : IntegrableOn (fun p : ℝ × ℝ ↦ ‖F p‖) (S₁ ×ˢ S_T) := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    refine (hint_S₁.norm.mul_prod hint_T.norm).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have hK := continuous_overlapKernel_smul (gaussEnv d) w w
      have hce : Continuous (fun p : ℝ × ℝ ↦
          starRingEnd ℂ (Complex.exp (Complex.I * (b : ℂ) * (p.1 : ℂ))) *
            Complex.exp (Complex.I * (b : ℂ) * (p.2 : ℂ))) := by fun_prop
      have h12 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ starRingEnd ℂ (τhat p.1) * τhat p.2)
          ((volume.restrict S₁).prod (volume.restrict S_T)) :=
        (hint_S₁.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).star.mul
          (hint_T.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)
      have hm : AEStronglyMeasurable F ((volume.restrict S₁).prod (volume.restrict S_T)) :=
        ((h12.mul hce.aestronglyMeasurable).mul hK.aestronglyMeasurable).congr
          (ae_of_all _ fun p ↦ by
            simp only [F, shiftedHat_def, overlapLine_def, Pi.mul_apply, map_mul]; ring)
      exact hm.norm
    · rw [Real.norm_eq_abs, abs_norm, hF_norm p]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_overlapLine_le_one (gaussEnv d) w p.1 p.2)
  have hg₁_val : (∫ θ in Set.Icc (-T / 2) (T / 2), g₁ θ) = T := by
    simp only [g₁, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc]
    rw [ENNReal.toReal_ofReal (by linarith)]; ring
  have hg₂_Iio_val : (∫ θ' in Set.Iio (-T), g₂ θ') = ∫ θ' in Set.Ioi T, g₂ θ' := by
    have hpre : Neg.neg ⁻¹' Set.Iio (-T) = Set.Ioi T := by ext x; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g₂ (Set.Iio (-T))
    rw [hpre] at hmp
    exact hmp.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun θ' _ ↦ by simp [g₂])
  have hg₂_Ioi_val : (∫ θ' in Set.Ioi T, g₂ θ') =
      (2 / T) * (Real.exp (-c * (T / 2) ^ 2) / (2 * c)) := by
    have hpre : (fun s : ℝ ↦ T / 2 + s) ⁻¹' Set.Ioi T = Set.Ioi (T / 2) := by
      ext s; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
    have hmp := (measurePreserving_add_left (volume : Measure ℝ)
      (T / 2)).setIntegral_preimage_emb (MeasurableEquiv.addLeft (T / 2)).measurableEmbedding
      (fun θ' ↦ (2 / T) * (θ' - T / 2) * Real.exp (-c * (θ' - T / 2) ^ 2)) (Set.Ioi T)
    rw [hpre] at hmp
    calc (∫ θ' in Set.Ioi T, g₂ θ')
        = ∫ θ' in Set.Ioi T, (2 / T) * (θ' - T / 2) * Real.exp (-c * (θ' - T / 2) ^ 2) :=
          setIntegral_congr_fun measurableSet_Ioi hg₂_eq_Ioi
      _ = ∫ s in Set.Ioi (T / 2), (2 / T) * (s * Real.exp (-c * s ^ 2)) := by
          rw [← hmp]; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_; ring
      _ = (2 / T) * (Real.exp (-c * (T / 2) ^ 2) / (2 * c)) := by
          rw [integral_const_mul, hval_tail]
  have hg₂_val : (∫ θ' in S_T, g₂ θ') = (4 / T / configNormSq w) * Real.exp (-c * (T / 2) ^ 2) := by
    rw [hS_T_eq, setIntegral_union hS_T_disj measurableSet_Ioi hg₂_Iio_int hg₂_Ioi_int,
      hg₂_Iio_val, hg₂_Ioi_val]
    have hc2 : 2 * c = configNormSq w := by dsimp [c]; ring
    rw [hc2]; ring
  have hsub_prod : S₁ ×ˢ S_T ⊆ Set.Icc (-T / 2) (T / 2) ×ˢ S_T := by
    intro p hp
    have h1 := abs_le.mp hp.1.2
    exact ⟨Set.mem_Icc.mpr ⟨by linarith, by linarith⟩, hp.2⟩
  have hpt_le : ∀ p ∈ S₁ ×ˢ S_T, ‖F p‖ ≤ g₁ p.1 * g₂ p.2 := fun p hp ↦ by
    have hτ1 : ‖τhat p.1‖ ≤ 1 := hbd_w p.1 hp.1.1
    have hτ2 : ‖τhat p.2‖ ≤ 1 := hbd_T p.2 hp.2
    have hpos_gap : T / 2 < |p.2| - T / 2 := by linarith [show T < |p.2| from hp.2]
    have hnn_gap : 0 ≤ |p.2| - T / 2 := by linarith
    have hsq_gap : (|p.2| - T / 2) ^ 2 ≤ (|p.1| - |p.2|) ^ 2 := by
      have hneg : (|p.2| - T / 2) ^ 2 ≤ (|p.2| - |p.1|) ^ 2 :=
        pow_le_pow_left₀ hnn_gap (by linarith [hp.1.2]) 2
      exact hneg.trans_eq (by ring)
    have hlin_gap : 1 ≤ (2 / T) * (|p.2| - T / 2) := by
      have h1 : T / 2 ≤ |p.2| - T / 2 := hpos_gap.le
      calc (1 : ℝ) = (2 / T) * (T / 2) := by field_simp [hT_pos.ne']
        _ ≤ (2 / T) * (|p.2| - T / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hexp_le : Real.exp (-(configNormSq w / 2) * (|p.1| - |p.2|) ^ 2) ≤
        Real.exp (-c * (|p.2| - T / 2) ^ 2) :=
      Real.exp_le_exp.mpr (by dsimp [c]; nlinarith [hc_pos])
    rw [hF_norm]
    calc ‖τhat p.1‖ * ‖τhat p.2‖ * ‖overlapLine (gaussEnv d) w p.1 p.2‖
        ≤ 1 * 1 * Real.exp (-(configNormSq w / 2) * (|p.1| - |p.2|) ^ 2) :=
          mul_le_mul (mul_le_mul hτ1 hτ2 (norm_nonneg _) (by positivity))
            (norm_overlapLine_gaussEnv_le w p.1 p.2) (norm_nonneg _) (by positivity)
      _ ≤ 1 * ((2 / T) * max (|p.2| - T / 2) 0 * Real.exp (-c * (|p.2| - T / 2) ^ 2)) := by
          rw [one_mul, one_mul, one_mul, max_eq_left hnn_gap]
          calc Real.exp (-(configNormSq w / 2) * (|p.1| - |p.2|) ^ 2)
              ≤ Real.exp (-c * (|p.2| - T / 2) ^ 2) := hexp_le
            _ ≤ ((2 / T) * (|p.2| - T / 2)) * Real.exp (-c * (|p.2| - T / 2) ^ 2) :=
                le_mul_of_one_le_left (Real.exp_pos _).le hlin_gap
            _ = (2 / T) * (|p.2| - T / 2) * Real.exp (-c * (|p.2| - T / 2) ^ 2) := by ring
  calc (1 / (2 * Real.pi)) * ‖∫ p in S₁ ×ˢ S_T, F p‖
      ≤ (1 / (2 * Real.pi)) * ∫ p in S₁ ×ˢ S_T, ‖F p‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * ∫ p in S₁ ×ˢ S_T, g₁ p.1 * g₂ p.2 :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on hF_norm_int
          (hprod_int.mono_set hsub_prod) (hS₁.prod hS_T) hpt_le) (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * ∫ p in Set.Icc (-T / 2) (T / 2) ×ˢ S_T, g₁ p.1 * g₂ p.2 :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hprod_int
          (Eventually.of_forall fun p ↦ by dsimp [g₁, g₂]; positivity)
          (Eventually.of_forall hsub_prod)) (by positivity)
    _ = (1 / (2 * Real.pi)) * ((∫ θ in Set.Icc (-T / 2) (T / 2), g₁ θ) *
          (∫ θ' in S_T, g₂ θ')) := by
        rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, integral_prod_mul g₁ g₂]
    _ = (2 / (Real.pi * configNormSq w)) * Real.exp (-(configNormSq w * T ^ 2 / 8)) := by
        rw [hg₁_val, hg₂_val, show -c * (T / 2) ^ 2 = -(configNormSq w * T ^ 2 / 8) by
          dsimp [c]; ring]
        field_simp [hT_pos.ne', Real.pi_ne_zero, hw_sq_pos.ne']
        ring
    _ ≤ (4 / (Real.pi * ctilde)) * Real.exp (-(configNormSq w * T ^ 2 / 8)) := by
        have hle : 2 / (Real.pi * configNormSq w) ≤ 4 / (Real.pi * ctilde) := by
          rw [div_le_div_iff₀ (mul_pos Real.pi_pos hw_sq_pos) (mul_pos Real.pi_pos hct)]
          nlinarith [Real.pi_pos]
        exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

private lemma lowerlemma_pieceC_bound {n d : ℕ} {τhat : ℝ → ℂ} {w : Config n d}
    {b T R_max ε' ctilde : ℝ} (hR : 1 ≤ R_max) (hR_T : R_max ≤ T / 2)
    (hw_ct : ctilde / 2 ≤ configNormSq w) (hct : 0 < ctilde) (hε_pos : 0 < ε') (hε_le : ε' ≤ 1 / 4)
    (hint_sq : ∀ t > 0, IntegrableOn (fun θ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t ≤ |θ|})
    (hint_T2 : IntegrableOn τhat {θ | T / 2 < |θ|})
    (hint_T : IntegrableOn τhat {θ | T < |θ|})
    (hpt : ∀ θ : ℝ, R_max ≤ |θ| → ‖τhat θ‖ ^ 2 ≤ ε' * freqTail τhat |θ|) :
    ‖rhoInner (gaussEnv d)
        (antisym (singleNeuron (highPassOn τhat {θ | T / 2 < |θ| ∧ |θ| ≤ T}) w b))
        (antisym (singleNeuron (highPass τhat T) w b))‖ ≤
      ((6 * Real.exp ((Real.log 2) ^ 2 / ctilde) / ctilde) * ε') * freqTail τhat T := by
  have hT_pos : 0 < T := by linarith
  let S₂ : Set ℝ := {θ : ℝ | T / 2 < |θ| ∧ |θ| ≤ T}
  let S_T : Set ℝ := {θ' : ℝ | T < |θ'|}
  have hS₂ : MeasurableSet S₂ :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hS_T : MeasurableSet S_T := measurableSet_lt measurable_const continuous_abs.measurable
  have hint_S₂ : IntegrableOn τhat S₂ := hint_T2.mono_set fun _ h ↦ h.1
  have hhp_eq : singleNeuron (highPass τhat T) w b = singleNeuron (highPassOn τhat S_T) w b := by
    ext x; simp only [singleNeuron_apply, highPass_eq_highPassOn, S_T]
  rw [hhp_eq, rhoInner_antisym_singleNeuron_highPassOn (gaussEnv d) hS₂ hS_T hint_S₂ hint_T w w b b,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  let F : ℝ × ℝ → ℂ := fun p ↦
    starRingEnd ℂ (shiftedHat τhat b p.1) * shiftedHat τhat b p.2 *
      overlapLine (gaussEnv d) w p.1 p.2
  have hF_norm : ∀ p : ℝ × ℝ, ‖F p‖ = ‖τhat p.1‖ * ‖τhat p.2‖ *
      ‖overlapLine (gaussEnv d) w p.1 p.2‖ := fun p ↦ by
    simp only [F, norm_mul, Complex.norm_conj, norm_shiftedHat]
  have hw_sq_pos : 0 < configNormSq w := lt_of_lt_of_le (by positivity) hw_ct
  let c : ℝ := configNormSq w / 2
  have hc_pos : 0 < c := by positivity
  obtain ⟨h1_int, h1_val⟩ :=
    integral_Icc_exp_linear_sub_sq_le (a := c) (b := Real.log 2) (T := T) hc_pos hT_pos.le
  obtain ⟨h2_int, h2_val⟩ := integral_abs_gt_exp_neg_sub_sq (a := c) (T := T) hc_pos hT_pos.le
  let g₁ : ℝ → ℝ := fun θ ↦ Real.exp (Real.log 2 * (T - |θ|) - c * (T - |θ|) ^ 2)
  let g₂ : ℝ → ℝ := fun θ' ↦ Real.exp (-c * (|θ'| - T) ^ 2)
  let K_pref : ℝ := (3 / 2 : ℝ) * ε' * freqTail τhat T
  have hK_nn : 0 ≤ K_pref := mul_nonneg (by positivity) (freqTail_nonneg τhat T)
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2) (Set.Icc (-T) T ×ˢ S_T) := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact h1_int.mul_prod h2_int
  have hF_norm_int : IntegrableOn (fun p : ℝ × ℝ ↦ ‖F p‖) (S₂ ×ˢ S_T) := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    refine (hint_S₂.norm.mul_prod hint_T.norm).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have hK := continuous_overlapKernel_smul (gaussEnv d) w w
      have hce : Continuous (fun p : ℝ × ℝ ↦
          starRingEnd ℂ (Complex.exp (Complex.I * (p.1 : ℂ) * (b : ℂ))) *
            Complex.exp (Complex.I * (p.2 : ℂ) * (b : ℂ))) := by fun_prop
      have h12 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ starRingEnd ℂ (τhat p.1) * τhat p.2)
          ((volume.restrict S₂).prod (volume.restrict S_T)) :=
        (hint_S₂.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).star.mul
          (hint_T.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)
      have hm : AEStronglyMeasurable F ((volume.restrict S₂).prod (volume.restrict S_T)) :=
        ((h12.mul hce.aestronglyMeasurable).mul hK.aestronglyMeasurable).congr
          (ae_of_all _ fun p ↦ by
            simp only [F, shiftedHat_def, overlapLine_def, Pi.mul_apply, map_mul]; ring)
      exact hm.norm
    · rw [Real.norm_eq_abs, abs_norm, hF_norm p]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_overlapLine_le_one (gaussEnv d) w p.1 p.2)
  have hsub_prod : S₂ ×ˢ S_T ⊆ Set.Icc (-T) T ×ˢ S_T := fun p hp ↦ ⟨abs_le.mp hp.1.2, hp.2⟩
  have hpt_le : ∀ p ∈ S₂ ×ˢ S_T, ‖F p‖ ≤ K_pref * (g₁ p.1 * g₂ p.2) := fun p hp ↦ by
    have hp1_lo : R_max ≤ |p.1| := le_trans hR_T hp.1.1.le
    have hp1_hi : |p.1| ≤ T := hp.1.2
    have hp2_lo : R_max ≤ |p.2| := le_trans hR_T (by linarith [show T < |p.2| from hp.2])
    have hsq1 : ‖τhat p.1‖ ^ 2 ≤ 2 * ε' * Real.exp (Real.log 2 * (T - |p.1|)) *
        freqTail τhat T := by
      have h1 := hpt p.1 hp1_lo
      have h2 := freqTail_le_two_exp_mul_of_le (by positivity) hp1_lo hp1_hi hε_le hint_sq hpt
      calc ‖τhat p.1‖ ^ 2 ≤ ε' * freqTail τhat |p.1| := h1
        _ ≤ ε' * (2 * Real.exp (Real.log 2 * (T - |p.1|)) * freqTail τhat T) :=
            mul_le_mul_of_nonneg_left h2 hε_pos.le
        _ = 2 * ε' * Real.exp (Real.log 2 * (T - |p.1|)) * freqTail τhat T := by ring
    have hsq2 : ‖τhat p.2‖ ^ 2 ≤ ε' * freqTail τhat T := by
      have h1 := hpt p.2 hp2_lo
      have h2 := freqTail_anti_of_integrableOn (show T ≤ |p.2| from hp.2.le) (hint_sq T hT_pos)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hε_pos.le)
    have hmul_ab : ‖τhat p.1‖ * ‖τhat p.2‖ ≤ (1 / 2 : ℝ) * (‖τhat p.1‖ ^ 2 + ‖τhat p.2‖ ^ 2) := by
      linarith [sq_nonneg (‖τhat p.1‖ - ‖τhat p.2‖)]
    have hexp1_ge : 1 ≤ Real.exp (Real.log 2 * (T - |p.1|)) :=
      Real.one_le_exp (mul_nonneg (Real.log_nonneg one_le_two) (sub_nonneg.mpr hp1_hi))
    have hamp : ‖τhat p.1‖ * ‖τhat p.2‖ ≤ K_pref * Real.exp (Real.log 2 * (T - |p.1|)) := by
      calc ‖τhat p.1‖ * ‖τhat p.2‖
          ≤ (1 / 2 : ℝ) * (2 * ε' * Real.exp (Real.log 2 * (T - |p.1|)) * freqTail τhat T +
              ε' * freqTail τhat T) := by linarith
        _ ≤ (1 / 2 : ℝ) * (2 * ε' * Real.exp (Real.log 2 * (T - |p.1|)) * freqTail τhat T +
              ε' * Real.exp (Real.log 2 * (T - |p.1|)) * freqTail τhat T) := by
            have hmid : ε' * freqTail τhat T ≤
                ε' * Real.exp (Real.log 2 * (T - |p.1|)) * freqTail τhat T :=
              mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hε_pos.le hexp1_ge)
                (freqTail_nonneg _ _)
            linarith
        _ = K_pref * Real.exp (Real.log 2 * (T - |p.1|)) := by dsimp [K_pref]; ring
    have hdiff_sq : (T - |p.1|) ^ 2 + (|p.2| - T) ^ 2 ≤ (|p.1| - |p.2|) ^ 2 := by
      have ha : 0 ≤ T - |p.1| := sub_nonneg.mpr hp1_hi
      have hb : 0 ≤ |p.2| - T := sub_nonneg.mpr hp.2.le
      nlinarith
    have hexp_ker : Real.exp (-(configNormSq w / 2) * (|p.1| - |p.2|) ^ 2) ≤
        Real.exp (-c * (T - |p.1|) ^ 2) * g₂ p.2 := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      dsimp [c, g₂]
      nlinarith [hc_pos]
    rw [hF_norm]
    calc ‖τhat p.1‖ * ‖τhat p.2‖ * ‖overlapLine (gaussEnv d) w p.1 p.2‖
        ≤ (K_pref * Real.exp (Real.log 2 * (T - |p.1|))) *
            Real.exp (-(configNormSq w / 2) * (|p.1| - |p.2|) ^ 2) :=
          mul_le_mul hamp (norm_overlapLine_gaussEnv_le w p.1 p.2) (norm_nonneg _) (by positivity)
      _ ≤ (K_pref * Real.exp (Real.log 2 * (T - |p.1|))) *
            (Real.exp (-c * (T - |p.1|) ^ 2) * g₂ p.2) :=
          mul_le_mul_of_nonneg_left hexp_ker (by positivity)
      _ = K_pref * ((Real.exp (Real.log 2 * (T - |p.1|)) * Real.exp (-c * (T - |p.1|) ^ 2)) *
            g₂ p.2) := by ring
      _ = K_pref * (g₁ p.1 * g₂ p.2) := by
          rw [← Real.exp_add]; dsimp [g₁]; congr 3; ring
  have hc_ge : ctilde / 4 ≤ c := by dsimp [c]; linarith
  have hexp_c : Real.exp ((Real.log 2) ^ 2 / (4 * c)) ≤
      Real.exp ((Real.log 2) ^ 2 / ctilde) := by
    refine Real.exp_le_exp.mpr ?_
    exact div_le_div_of_nonneg_left (sq_nonneg _) hct (by linarith)
  have hpi_c : Real.pi / c ≤ 4 * Real.pi / ctilde := by
    rw [div_le_div_iff₀ hc_pos hct]
    nlinarith [Real.pi_pos]
  have hKprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ K_pref * (g₁ p.1 * g₂ p.2))
      (Set.Icc (-T) T ×ˢ S_T) := hprod_int.const_mul K_pref
  calc (1 / (2 * Real.pi)) * ‖∫ p in S₂ ×ˢ S_T, F p‖
      ≤ (1 / (2 * Real.pi)) * ∫ p in S₂ ×ˢ S_T, ‖F p‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * ∫ p in S₂ ×ˢ S_T, K_pref * (g₁ p.1 * g₂ p.2) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on hF_norm_int
          (hKprod_int.mono_set hsub_prod) (hS₂.prod hS_T) hpt_le) (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * ∫ p in Set.Icc (-T) T ×ˢ S_T, K_pref * (g₁ p.1 * g₂ p.2) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hKprod_int
          (Eventually.of_forall fun p ↦ mul_nonneg hK_nn (mul_nonneg (Real.exp_pos _).le
            (Real.exp_pos _).le)) (Eventually.of_forall hsub_prod)) (by positivity)
    _ = (1 / (2 * Real.pi)) * (K_pref * ((∫ θ in Set.Icc (-T) T, g₁ θ) *
          (∫ θ' in S_T, g₂ θ'))) := by
        rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, integral_const_mul,
          integral_prod_mul g₁ g₂]
    _ ≤ (1 / (2 * Real.pi)) * (K_pref *
          ((2 * Real.exp ((Real.log 2) ^ 2 / (4 * c)) * Real.sqrt (Real.pi / c)) *
            Real.sqrt (Real.pi / c))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK_nn) (by positivity)
        exact mul_le_mul h1_val h2_val.le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          (by positivity)
    _ = (1 / (2 * Real.pi)) * (K_pref *
          (2 * Real.exp ((Real.log 2) ^ 2 / (4 * c)) * (Real.pi / c))) := by
        rw [mul_assoc (2 * Real.exp _), Real.mul_self_sqrt (by positivity)]
    _ ≤ (1 / (2 * Real.pi)) * (K_pref *
          (2 * Real.exp ((Real.log 2) ^ 2 / ctilde) * (4 * Real.pi / ctilde))) := by
        gcongr
    _ = ((6 * Real.exp ((Real.log 2) ^ 2 / ctilde) / ctilde) * ε') * freqTail τhat T := by
        dsimp [K_pref]
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        have hct_ne : ctilde ≠ 0 := hct.ne'
        field_simp [hpi_ne, hct_ne]
        ring

private lemma singleNeuron_eq_lowPass_add_bands {n d : ℕ} {τ τhat : ℝ → ℂ} {t_w T : ℝ}
    (ht_w : 0 < t_w) (hT : 2 * t_w ≤ T) (hint : IntegrableOn τhat {θ | t_w < |θ|})
    (w : Config n d) (b : ℝ) :
    singleNeuron τ w b = fun x ↦
      singleNeuron (lowPass τ τhat t_w) w b x +
        singleNeuron (highPassOn τhat {θ | t_w < |θ| ∧ |θ| ≤ T / 2}) w b x +
        singleNeuron (highPassOn τhat {θ | T / 2 < |θ| ∧ |θ| ≤ T}) w b x +
        singleNeuron (highPass τhat T) w b x := by
  ext x
  simp only [singleNeuron_apply, lowPass_def, highPass_def, highPassOn_def]
  set y : ℝ := configInner w x + b
  set S₀ : Set ℝ := {θ : ℝ | t_w < |θ|}
  set S₁ : Set ℝ := {θ : ℝ | t_w < |θ| ∧ |θ| ≤ T / 2}
  set S₂ : Set ℝ := {θ : ℝ | T / 2 < |θ| ∧ |θ| ≤ T}
  set S_T : Set ℝ := {θ : ℝ | T < |θ|}
  have hS₂ : MeasurableSet S₂ :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hS_T : MeasurableSet S_T := measurableSet_lt measurable_const continuous_abs.measurable
  have hdisj₁₂ : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  have hdisj₁₂T : Disjoint (S₁ ∪ S₂) S_T := Set.disjoint_left.mpr fun θ h12 hT' ↦ by
    rcases h12 with h1 | h2
    · linarith [h1.2, show T < |θ| from hT']
    · linarith [h2.2, show T < |θ| from hT']
  have hunion : S₀ = (S₁ ∪ S₂) ∪ S_T := by
    ext θ; simp only [S₀, S₁, S₂, S_T, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h0
      rcases le_or_gt |θ| (T / 2) with h1 | h1
      · exact Or.inl (Or.inl ⟨h0, h1⟩)
      · rcases le_or_gt |θ| T with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    · rintro ((⟨h0, _⟩ | ⟨h1, _⟩) | h2) <;> linarith
  let f : ℝ → ℂ := fun θ ↦ τhat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))
  have hf_int : IntegrableOn f S₀ := by
    refine hint.norm.mono' ?_ (ae_of_all _ fun θ ↦ ?_)
    · have hc : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))) := by fun_prop
      exact hint.aestronglyMeasurable.mul hc.aestronglyMeasurable
    · simp only [f, norm_mul,
        show Complex.I * (θ : ℂ) * (y : ℂ) = ((θ * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
  have hf₁ : IntegrableOn f S₁ := hf_int.mono_set (hunion ▸ Set.subset_union_left.trans'
    Set.subset_union_left)
  have hf₂ : IntegrableOn f S₂ := hf_int.mono_set (hunion ▸ Set.subset_union_left.trans'
    Set.subset_union_right)
  have hf₁₂ : IntegrableOn f (S₁ ∪ S₂) := hf_int.mono_set (hunion ▸ Set.subset_union_left)
  have hfT : IntegrableOn f S_T := hf_int.mono_set (hunion ▸ Set.subset_union_right)
  have hint_eq : (∫ θ in S₀, f θ) =
      (∫ θ in S₁, f θ) + (∫ θ in S₂, f θ) + (∫ θ in S_T, f θ) := by
    rw [hunion, setIntegral_union hdisj₁₂T hS_T hf₁₂ hfT,
      setIntegral_union hdisj₁₂ hS₂ hf₁ hf₂]
  set c_norm : ℂ := ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)
  have hhp : c_norm * (∫ θ in S₀, f θ) =
      c_norm * (∫ θ in S₁, f θ) + c_norm * (∫ θ in S₂, f θ) + c_norm * (∫ θ in S_T, f θ) := by
    rw [hint_eq]; ring
  change τ y =
    (τ y - c_norm * (∫ θ in S₀, f θ)) + c_norm * (∫ θ in S₁, f θ) +
      c_norm * (∫ θ in S₂, f θ) + c_norm * (∫ θ in S_T, f θ)
  rw [hhp]; ring

private lemma tendsto_freqTail_cocompact {τhat : ℝ → ℂ}
    (hint_sq : ∀ t > 0, IntegrableOn (fun θ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t ≤ |θ|}) :
    Tendsto (fun θ : ℝ ↦ freqTail τhat |θ|) (cocompact ℝ) (𝓝 0) := by
  have htail_atTop : Tendsto (fun t : ℝ ↦ freqTail τhat t) atTop (𝓝 0) := by
    let F : ℝ → ℝ → ℝ := fun t θ ↦ ({θ : ℝ | t ≤ |θ|}).indicator (fun θ ↦ ‖τhat θ‖ ^ 2) θ
    let bound : ℝ → ℝ := ({θ : ℝ | (1 : ℝ) ≤ |θ|}).indicator (fun θ ↦ ‖τhat θ‖ ^ 2)
    have hmeas_one : MeasurableSet {θ : ℝ | (1 : ℝ) ≤ |θ|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hbound_int : Integrable bound volume :=
      (MeasureTheory.integrable_indicator_iff hmeas_one).mpr (hint_sq 1 zero_lt_one)
    have hF_meas : ∀ᶠ t : ℝ in atTop, AEStronglyMeasurable (F t) volume := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hmeas : MeasurableSet {θ : ℝ | t ≤ |θ|} :=
        measurableSet_le measurable_const continuous_abs.measurable
      have hint_t : IntegrableOn (fun θ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t ≤ |θ|} :=
        hint_sq t (lt_of_lt_of_le zero_lt_one ht)
      exact ((MeasureTheory.integrable_indicator_iff hmeas).mpr hint_t).aestronglyMeasurable
    have hF_bound : ∀ᶠ t : ℝ in atTop, ∀ᵐ θ : ℝ ∂volume, ‖F t θ‖ ≤ bound θ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      refine ae_of_all _ fun θ ↦ ?_
      simp only [F, bound, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with h1 h2 h2
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      · exact False.elim (h2 (le_trans ht h1))
      · rw [norm_zero]; exact sq_nonneg _
      · rw [norm_zero]
    have hF_lim : ∀ᵐ θ : ℝ ∂volume, Tendsto (fun t : ℝ ↦ F t θ) atTop (𝓝 (0 : ℝ)) := by
      refine ae_of_all _ fun θ ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop |θ|] with t ht
      simp only [F, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with h
      · exact absurd h (not_le.mpr ht)
      · rfl
    have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      bound hF_meas hF_bound hbound_int hF_lim
    rw [integral_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t _
    have hmeas : MeasurableSet {θ : ℝ | t ≤ |θ|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    rw [freqTail_def, ← MeasureTheory.integral_indicator hmeas]
  exact (htail_atTop.comp (tendsto_norm_cocompact_atTop (E := ℝ))).congr
    fun θ ↦ by simp only [Function.comp_def, Real.norm_eq_abs]

private lemma eventually_le_mul_sqrt_div_log {c_t : ℝ} (hc_t : 0 < c_t) (T_min : ℝ) :
    ∀ᶠ n : ℕ in atTop, T_min ≤ c_t * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
  have htend : Tendsto (fun n : ℕ ↦ c_t * ((n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2)) atTop atTop :=
    (((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).atTop_div_const
      (Real.sqrt_pos.mpr zero_lt_two)).const_mul_atTop hc_t
  filter_upwards [htend.eventually_ge_atTop T_min, eventually_gt_atTop 1] with n hn_lb hn1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hsq := Real.log_sqrt hn_pos.le
    have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
    linarith only [hsq, hsub]
  have hdiv_ge : Real.sqrt (n : ℝ) / 2 ≤ (n : ℝ) / Real.log (n : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hlog_pos]
    calc Real.sqrt (n : ℝ) * Real.log (n : ℝ)
        ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) := by gcongr
      _ = (n : ℝ) * 2 := by rw [mul_left_comm, Real.mul_self_sqrt hn_pos.le]; ring
  have hsqrt_ge : (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 ≤
      Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    calc (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2
        = Real.sqrt (Real.sqrt (n : ℝ) / 2) := by
            rw [Real.sqrt_div (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
              Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
            norm_num
      _ ≤ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := Real.sqrt_le_sqrt hdiv_ge
  exact hn_lb.trans (mul_le_mul_of_nonneg_left hsqrt_ge hc_t.le)

private lemma typical_weight_threshold_bounds {n d : ℕ} {C ctilde : ℝ}
    (hd : 0 < d) (hn3 : 3 ≤ n) (hn_ct : 2 * ctilde ≤ (n : ℝ))
    {w : Config n d} (hw_typ : IsTypicalSingleWeight C ctilde w) (hw_sep : 0 < weightSep w)
    {T : ℝ} (hT_lb : (2 / weightSep w) *
      Real.sqrt ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹) ≤ T) :
    (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹ ≤ (weightSep w)⁻¹ ∧
      (weightSep w)⁻¹ ≤ T / 2 ∧
      (n : ℝ) * (weightSep w) ^ 2 ≤ configNormSq w ∧
      0 ≤ Real.log (weightSep w)⁻¹ ∧
      1 ≤ Real.log (n : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmul_sep : (n : ℝ) * (weightSep w) ^ 2 ≤ configNormSq w :=
    mul_sq_weightSep_le_configNormSq hn2 w
  have hw_sep_le1 : weightSep w ≤ 1 := by
    have hsq1 : (weightSep w) ^ 2 ≤ 1 := by
      have h2 : (n : ℝ) * (weightSep w) ^ 2 ≤ (n : ℝ) * 1 :=
        (hmul_sep.trans hw_typ.2.1).trans (hn_ct.trans (by rw [mul_one]))
      exact le_of_mul_le_mul_left h2 hn_pos
    exact le_of_sq_le_sq (by simpa using hsq1) zero_le_one
  have hlog_sep_nn : 0 ≤ Real.log (weightSep w)⁻¹ :=
    Real.log_nonneg ((one_le_inv₀ hw_sep).mpr hw_sep_le1)
  have hlog_n_ge1 : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      ((le_trans Real.exp_one_lt_d9.le (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans
        (by exact_mod_cast hn3))
  have harg_ge1 : 1 ≤ (n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹ := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have h4 : 1 ≤ (n : ℝ) * Real.log (n : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by linarith only [h3]) hlog_n_ge1
    linarith only [h4, hlog_sep_nn]
  have hsqrt_ge1 : 1 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt harg_ge1
  have hT_ge_inv : (weightSep w)⁻¹ ≤ T / 2 := by
    calc (weightSep w)⁻¹ = ((2 / weightSep w) * 1) / 2 := by ring
      _ ≤ ((2 / weightSep w) *
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹)) / 2 := by
          gcongr
      _ ≤ T / 2 := by linarith only [hT_lb]
  have hw_sep_le_sup : weightSep w ≤ 2 * Real.sqrt (d : ℝ) * configSupNorm w := by
    have hsq_le : (weightSep w) ^ 2 ≤ (2 * Real.sqrt (d : ℝ) * configSupNorm w) ^ 2 := by
      have h1 : (n : ℝ) * (weightSep w) ^ 2 ≤ (n * d : ℝ) * (configSupNorm w) ^ 2 :=
        hmul_sep.trans (configNormSq_le_mul_configSupNorm_sq w)
      have h2 : (weightSep w) ^ 2 ≤ (d : ℝ) * (configSupNorm w) ^ 2 := by
        rw [mul_assoc] at h1
        exact le_of_mul_le_mul_left h1 hn_pos
      have h3 : (2 * Real.sqrt (d : ℝ) * configSupNorm w) ^ 2 =
          4 * ((d : ℝ) * (configSupNorm w) ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring
      have hnn : 0 ≤ (d : ℝ) * (configSupNorm w) ^ 2 := by positivity
      linarith only [h2, h3, hnn]
    exact le_of_sq_le_sq hsq_le (mul_nonneg (by positivity) (configSupNorm_nonneg w))
  have ht_w_le_inv : (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹ ≤ (weightSep w)⁻¹ :=
    inv_anti₀ hw_sep hw_sep_le_sup
  exact ⟨ht_w_le_inv, hT_ge_inv, hmul_sep, hlog_sep_nn, hlog_n_ge1⟩

/-- Cross-term lower lemma (`lem:lowerlemma`, `main_jml.tex:936–992`) for activations with upper
tail decay and vanishing pointwise-to-tail ratio and arbitrary bias `b : ℝ`: there exists
`C_err > 0` independent of `η` such that for every `η > 0`, eventually in `n`, for typical
single-neuron weights `w` with `0 < δ_w` and threshold `T ≥ (2 / δ_w) √(n log n + log(1 / δ_w))`,
`‖τ_{w,b}^{HP(T)}‖_𝒩^2 - C_err e^{-n log n} - η T_{τ̂}(T) ≤ ‖𝒜 τ_{w,b}‖_𝒩^2`. -/
theorem lowerlemma_bound {d deg : ℕ} (hd : 0 < d) {τ τhat : ℝ → ℂ}
    (hfi : HasFourierInversionDeg τ τhat deg) (horig : HasPolyOriginBound τhat)
    {K : ℝ} (htail : HasUpperTailDecay τhat K)
    (hratio : Filter.Tendsto (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2 / freqTail τhat |θ|)
      (Filter.cocompact ℝ) (𝓝 0))
    {C ctilde : ℝ} (hC : 0 < C) (hct : 0 < ctilde) :
    ∃ C_err > (0 : ℝ), ∀ {η : ℝ}, 0 < η → ∀ᶠ n : ℕ in atTop,
      ∀ (w : Config n d) (b : ℝ), IsTypicalSingleWeight C ctilde w → 0 < weightSep w →
        ∀ {T : ℝ}, (2 / weightSep w) *
          Real.sqrt ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹) ≤ T →
          rhoNormSq (gaussEnv d) (singleNeuron (highPass τhat T) w b) -
              C_err * Real.exp (-((n : ℝ) * Real.log (n : ℝ))) - η * freqTail τhat T ≤
            rhoNormSq (gaussEnv d) (antisym (singleNeuron τ w b)) := by
  rcases (hasFourierInversionDeg_def τ τhat deg).mp hfi with ⟨_, hτhat, hint_gt, _⟩
  have hint_sq : ∀ t > 0, IntegrableOn (fun θ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t ≤ |θ|} :=
    ((hasUpperTailDecay_def τhat K).mp htail).1
  obtain ⟨c_exp, hc_exp, c_t, hc_t, C_lp, hC_lp, hlp_ev⟩ :=
    exists_lowPass_exp_decay_typical hd hfi horig hC hct
  let M_H : ℝ := 4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (ctilde / 2)) * (freqTail τhat 1 + 1)
  have hM_H_pos : 0 < M_H := by
    have htail1_pos : 0 < freqTail τhat 1 + 1 :=
      add_pos_of_nonneg_of_pos (freqTail_nonneg τhat 1) zero_lt_one
    positivity
  let C_err : ℝ := 4 / Real.pi + 2 * Real.sqrt C_lp * Real.sqrt M_H + 8 / (Real.pi * ctilde)
  have hC_err_pos : 0 < C_err := by positivity
  refine ⟨C_err, hC_err_pos, fun {η} hη ↦ ?_⟩
  have htail_cc : Tendsto (fun θ : ℝ ↦ freqTail τhat |θ|) (cocompact ℝ) (𝓝 0) :=
    tendsto_freqTail_cocompact hint_sq
  have hn_ct_ev : ∀ᶠ n : ℕ in atTop, 2 * ctilde ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * ctilde)
  by_cases hpos_all : ∀ t > (0 : ℝ), 0 < freqTail τhat t
  · let E_max : ℝ := Real.exp ((Real.log 2) ^ 2 / ctilde)
    let ε' : ℝ := min (1 / 4 : ℝ) (η * ctilde / (12 * E_max))
    have hε'_pos : 0 < ε' := lt_min (by norm_num) (by positivity)
    have hε'_le : ε' ≤ 1 / 4 := min_le_left _ _
    have hε'_eta : 2 * ((6 * E_max / ctilde) * ε') ≤ η := by
      have h1 : ε' ≤ η * ctilde / (12 * E_max) := min_le_right _ _
      have h2 : (6 * E_max / ctilde) * ε' ≤ η / 2 := by
        calc (6 * E_max / ctilde) * ε'
            ≤ (6 * E_max / ctilde) * (η * ctilde / (12 * E_max)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = η / 2 := by
              have hE_ne : E_max ≠ 0 := (Real.exp_pos _).ne'
              field_simp [hct.ne', hE_ne]; ring
      linarith only [h2]
    have hge1_cc : ∀ᶠ θ : ℝ in cocompact ℝ, (1 : ℝ) ≤ |θ| := by
      simpa only [Real.norm_eq_abs] using
        (tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop 1
    have hnorm_cc : Tendsto (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) (cocompact ℝ) (𝓝 0) := by
      have hzero := hratio.mul htail_cc
      rw [mul_zero] at hzero
      refine hzero.congr' ?_
      filter_upwards [hge1_cc] with θ hθ
      have hpos_tail : 0 < freqTail τhat |θ| := hpos_all |θ| (lt_of_lt_of_le zero_lt_one hθ)
      exact div_mul_cancel₀ _ hpos_tail.ne'
    have hcc_both : ∀ᶠ θ : ℝ in cocompact ℝ,
        ‖τhat θ‖ ^ 2 < 1 ∧ ‖τhat θ‖ ^ 2 ≤ ε' * freqTail τhat |θ| := by
      filter_upwards [hnorm_cc.eventually (gt_mem_nhds zero_lt_one),
        hratio.eventually (gt_mem_nhds hε'_pos), hge1_cc] with θ h1 h2 h3
      refine ⟨h1, ?_⟩
      have hpos_tail : 0 < freqTail τhat |θ| := hpos_all |θ| (lt_of_lt_of_le zero_lt_one h3)
      exact ((div_lt_iff₀ hpos_tail).mp h2).le
    obtain ⟨R_max, hR_ge1, hR_bd⟩ := cocompact_eventually_abs_ge hcc_both
    let T_min : ℝ := max R_max 1
    have hT_min_pos : 0 < T_min := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have htw_ev := eventually_le_mul_sqrt_div_log hc_t T_min
    have hexp_ev : ∀ᶠ n : ℕ in atTop,
        (2 : ℝ) ^ (-(c_exp * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) ≤
          (Real.exp (-((n : ℝ) * Real.log (n : ℝ)))) ^ 2 := by
      have hlog_o : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / (d : ℝ)))
          atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by positivity : 0 < 1 / (d : ℝ))).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop
      have hrate_pos : 0 < c_exp * Real.log 2 / 2 := by positivity
      filter_upwards [hlog_o.eventually (gt_mem_nhds hrate_pos), eventually_gt_atTop 0] with
        n hlog_n hn0
      have hn_pos : (0 : ℝ) < n := by positivity
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hpow_pos : 0 < (n : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hn_pos _
      have h1 : Real.log (n : ℝ) ≤ (c_exp * Real.log 2 / 2) * (n : ℝ) ^ (1 / (d : ℝ)) :=
        ((div_lt_iff₀ hpow_pos).mp hlog_n).le
      have h2 : 2 * ((n : ℝ) * Real.log (n : ℝ)) ≤
          c_exp * Real.log 2 * (n : ℝ) ^ (1 + 1 / (d : ℝ)) := by
        rw [Real.rpow_add hn_pos, Real.rpow_one]
        calc 2 * ((n : ℝ) * Real.log (n : ℝ))
            ≤ 2 * ((n : ℝ) * ((c_exp * Real.log 2 / 2) * (n : ℝ) ^ (1 / (d : ℝ)))) := by gcongr
          _ = c_exp * Real.log 2 * ((n : ℝ) * (n : ℝ) ^ (1 / (d : ℝ))) := by ring
      calc (2 : ℝ) ^ (-(c_exp * (n : ℝ) ^ (1 + 1 / (d : ℝ))))
          = Real.exp (-(c_exp * Real.log 2 * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) := by
            rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
        _ ≤ Real.exp (-(2 * ((n : ℝ) * Real.log (n : ℝ)))) :=
            Real.exp_le_exp.mpr (by linarith only [h2])
        _ = (Real.exp (-((n : ℝ) * Real.log (n : ℝ)))) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    filter_upwards [hlp_ev, htw_ev, hexp_ev, hn_ct_ev, eventually_ge_atTop 3] with
      n hlp_n htw_n hexp_n hn_ct hn3
    intro w b hw_typ hw_sep T hT_lb
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by positivity
    obtain ⟨ht_w_le_inv, hT_ge_inv, hmul_sep, hlog_sep_nn, hlog_n_ge1⟩ :=
      typical_weight_threshold_bounds hd hn3 hn_ct hw_typ hw_sep hT_lb
    have harg_ge1 : 1 ≤ (n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹ := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have h4 : 1 ≤ (n : ℝ) * Real.log (n : ℝ) :=
        one_le_mul_of_one_le_of_one_le (by linarith only [h3]) hlog_n_ge1
      linarith only [h4, hlog_sep_nn]
    set t_w : ℝ := (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹
    obtain ⟨ht_w_lb, hlp_decay⟩ := hlp_n w b hw_typ
    have ht_w_ge_Tmin : T_min ≤ t_w := htw_n.trans ht_w_lb
    have ht_w_pos : 0 < t_w := lt_of_lt_of_le hT_min_pos ht_w_ge_Tmin
    have ht_w_le_T2 : t_w ≤ T / 2 := ht_w_le_inv.trans hT_ge_inv
    have hT_ge_2Tmin : 2 * T_min ≤ T := by linarith only [ht_w_ge_Tmin, ht_w_le_T2]
    have hT_pos : 0 < T := by linarith only [hT_min_pos, hT_ge_2Tmin]
    have hT2_R : R_max ≤ T / 2 := le_trans (le_max_left _ _) (ht_w_ge_Tmin.trans ht_w_le_T2)
    have hbd_w : ∀ θ : ℝ, t_w < |θ| → ‖τhat θ‖ ≤ 1 := fun θ hθ ↦ by
      have h1 := (hR_bd θ (le_trans (le_max_left _ _) (ht_w_ge_Tmin.trans hθ.le))).1
      exact le_of_sq_le_sq (by simpa using h1.le) zero_le_one
    have hbd_T : ∀ θ : ℝ, T < |θ| → ‖τhat θ‖ ≤ 1 := fun θ hθ ↦
      hbd_w θ (by linarith only [hθ, ht_w_le_T2, hT_pos])
    have herr_sub := rhoNormSq_antisym_highPass_gaussEnv_sub_single_threshold_le hn2 τhat w b T 1
      hw_sep hT_pos (hint_gt T hT_pos) hbd_T (by linarith only [harg_ge1]) hT_lb
    have hsub_hp : rhoNormSq (gaussEnv d) (singleNeuron (highPass τhat T) w b) -
        (4 / Real.pi) * Real.exp (-((n : ℝ) * Real.log (n : ℝ))) ≤
        rhoNormSq (gaussEnv d) (antisym (singleNeuron (highPass τhat T) w b)) := by
      have h1 := (abs_le.mp herr_sub).1
      rw [one_pow, mul_one] at h1
      linarith only [h1]
    let S₁ : Set ℝ := {θ : ℝ | t_w < |θ| ∧ |θ| ≤ T / 2}
    let S₂ : Set ℝ := {θ : ℝ | T / 2 < |θ| ∧ |θ| ≤ T}
    let fA : Config n d → ℂ := antisym (singleNeuron (lowPass τ τhat t_w) w b)
    let fB : Config n d → ℂ := antisym (singleNeuron (highPassOn τhat S₁) w b)
    let fC : Config n d → ℂ := antisym (singleNeuron (highPassOn τhat S₂) w b)
    let fH : Config n d → ℂ := antisym (singleNeuron (highPass τhat T) w b)
    have hmem_tot : MemLp (antisym (singleNeuron τ w b)) 2 (prodMeasure (gaussEnv d)) :=
      memLp_two_antisym (gaussEnv d) (memLp_singleNeuron_of_hasFourierInversion_gaussEnv
        ((hasFourierInversion_iff_exists_deg _ _).mpr ⟨deg, hfi⟩) w b)
    have hmem_B : MemLp fB 2 (prodMeasure (gaussEnv d)) :=
      memLp_two_antisym (gaussEnv d)
        (memLp_singleNeuron_highPassOn (gaussEnv d)
          ((hint_gt t_w ht_w_pos).mono_set fun _ (h : _ ∈ S₁) ↦ h.1) w b)
    have hmem_C : MemLp fC 2 (prodMeasure (gaussEnv d)) :=
      memLp_two_antisym (gaussEnv d)
        (memLp_singleNeuron_highPassOn (gaussEnv d)
          ((hint_gt (T / 2) (by positivity)).mono_set fun _ (h : _ ∈ S₂) ↦ h.1) w b)
    have hmem_H : MemLp fH 2 (prodMeasure (gaussEnv d)) := by
      have h_eq : singleNeuron (highPass τhat T) w b =
          singleNeuron (highPassOn τhat {θ : ℝ | T < |θ|}) w b := by
        ext x; simp only [singleNeuron_apply, highPass_eq_highPassOn]
      dsimp [fH]; rw [h_eq]
      exact memLp_two_antisym (gaussEnv d)
        (memLp_singleNeuron_highPassOn (gaussEnv d) (hint_gt T hT_pos) w b)
    have hmem_A : MemLp fA 2 (prodMeasure (gaussEnv d)) := by
      have heq : fA = fun x ↦ antisym (singleNeuron τ w b) x - (fB x + fC x + fH x) := by
        ext x
        have hsp := congrArg (fun g ↦ antisym g x)
          (singleNeuron_eq_lowPass_add_bands (τ := τ) (T := T) ht_w_pos
            (by linarith only [ht_w_le_T2]) (hint_gt t_w ht_w_pos) w b)
        simp only [antisym_add_apply] at hsp
        dsimp [fA, fB, fC, fH]
        exact eq_sub_of_add_eq (by rw [hsp]; ring)
      rw [heq]
      exact hmem_tot.sub ((hmem_B.add hmem_C).add hmem_H)
    have hmem_lp : MemLp (fun x ↦ fA x + fB x + fC x) 2 (prodMeasure (gaussEnv d)) :=
      (hmem_A.add hmem_B).add hmem_C
    have hsplit_fn : antisym (singleNeuron τ w b) = fun x ↦ fA x + fB x + fC x + fH x := by
      ext x
      have hsp := congrArg (fun g ↦ antisym g x)
        (singleNeuron_eq_lowPass_add_bands (τ := τ) (T := T) ht_w_pos
          (by linarith only [ht_w_le_T2]) (hint_gt t_w ht_w_pos) w b)
      simp only [antisym_add_apply] at hsp
      exact hsp
    have hexpand : rhoNormSq (gaussEnv d) fH - 2 * ‖rhoInner (gaussEnv d)
        (fun x ↦ fA x + fB x + fC x) fH‖ ≤ rhoNormSq (gaussEnv d) (antisym (singleNeuron τ w b)) :=
      by
      rw [hsplit_fn, rhoNormSq_add (gaussEnv d) hmem_lp hmem_H]
      have h1 := rhoNormSq_nonneg (gaussEnv d) (fun x ↦ fA x + fB x + fC x)
      have h2 : -‖rhoInner (gaussEnv d) (fun x ↦ fA x + fB x + fC x) fH‖ ≤
          (rhoInner (gaussEnv d) (fun x ↦ fA x + fB x + fC x) fH).re := by
        have hre :=
          Complex.abs_re_le_norm (rhoInner (gaussEnv d) (fun x ↦ fA x + fB x + fC x) fH)
        linarith only [(abs_le.mp hre).1]
      linarith only [h1, h2]
    have hinner_split : ‖rhoInner (gaussEnv d) (fun x ↦ fA x + fB x + fC x) fH‖ ≤
        ‖rhoInner (gaussEnv d) fA fH‖ + ‖rhoInner (gaussEnv d) fB fH‖ +
          ‖rhoInner (gaussEnv d) fC fH‖ := by
      have hmem_AB : MemLp (fun x ↦ fA x + fB x) 2 (prodMeasure (gaussEnv d)) := hmem_A.add hmem_B
      rw [show (fun x ↦ fA x + fB x + fC x) = fun x ↦ (fA x + fB x) + fC x from rfl,
        rhoInner_add_left_of_memLp (gaussEnv d) hmem_AB hmem_C hmem_H,
        rhoInner_add_left_of_memLp (gaussEnv d) hmem_A hmem_B hmem_H]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hA_bound : 2 * ‖rhoInner (gaussEnv d) fA fH‖ ≤
        (2 * Real.sqrt C_lp * Real.sqrt M_H) * Real.exp (-((n : ℝ) * Real.log (n : ℝ))) := by
      have hw_sq_pos : 0 < configNormSq w := lt_of_lt_of_le (by positivity) hw_typ.1
      have hH_le : rhoNormSq (gaussEnv d) fH ≤ M_H := by
        have h1 := rhoNormSq_antisym_highPass_gaussEnv_le hτhat hT_pos (hint_gt T hT_pos)
          (hint_sq T hT_pos) hw_sq_pos b
        have hpref : 4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (configNormSq w)) ≤
            4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (ctilde / 2)) := by
          gcongr; exact hw_typ.1
        have htail_le : freqTail τhat T ≤ freqTail τhat 1 + 1 := by
          have h1_T : 1 ≤ T := by
            have h1_min : 1 ≤ T_min := le_max_right _ _
            linarith only [h1_min, hT_ge_2Tmin, hT_min_pos]
          exact (freqTail_anti_of_integrableOn h1_T (hint_sq 1 zero_lt_one)).trans (by linarith)
        exact h1.trans (mul_le_mul hpref htail_le (freqTail_nonneg _ _) (by positivity))
      have hA_sqrt : Real.sqrt (rhoNormSq (gaussEnv d) fA) ≤
          Real.sqrt C_lp * Real.exp (-((n : ℝ) * Real.log (n : ℝ))) := by
        have h1 : rhoNormSq (gaussEnv d) fA ≤
            C_lp * (Real.exp (-((n : ℝ) * Real.log (n : ℝ)))) ^ 2 :=
          hlp_decay.trans (mul_le_mul_of_nonneg_left hexp_n hC_lp.le)
        calc Real.sqrt (rhoNormSq (gaussEnv d) fA)
            ≤ Real.sqrt (C_lp * (Real.exp (-((n : ℝ) * Real.log (n : ℝ)))) ^ 2) :=
              Real.sqrt_le_sqrt h1
          _ = Real.sqrt C_lp * Real.exp (-((n : ℝ) * Real.log (n : ℝ))) := by
              rw [Real.sqrt_mul hC_lp.le, Real.sqrt_sq (Real.exp_pos _).le]
      have hcs := norm_rhoInner_le (gaussEnv d) hmem_A hmem_H
      have hprod : Real.sqrt (rhoNormSq (gaussEnv d) fA) * Real.sqrt (rhoNormSq (gaussEnv d) fH) ≤
          (Real.sqrt C_lp * Real.exp (-((n : ℝ) * Real.log (n : ℝ)))) * Real.sqrt M_H :=
        mul_le_mul hA_sqrt (Real.sqrt_le_sqrt hH_le) (Real.sqrt_nonneg _) (by positivity)
      calc 2 * ‖rhoInner (gaussEnv d) fA fH‖
          ≤ 2 * ((Real.sqrt C_lp * Real.exp (-((n : ℝ) * Real.log (n : ℝ)))) * Real.sqrt M_H) :=
            mul_le_mul_of_nonneg_left (hcs.trans hprod) zero_le_two
        _ = (2 * Real.sqrt C_lp * Real.sqrt M_H) * Real.exp (-((n : ℝ) * Real.log (n : ℝ))) := by
            ring
    have hB_bound : 2 * ‖rhoInner (gaussEnv d) fB fH‖ ≤
        (8 / (Real.pi * ctilde)) * Real.exp (-((n : ℝ) * Real.log (n : ℝ))) := by
      have hB := lowerlemma_pieceB_bound (b := b) ht_w_pos hT_pos hw_typ.1 hct
        (hint_gt t_w ht_w_pos) (hint_gt T hT_pos) hbd_w hbd_T
      have hquad : (n : ℝ) * Real.log (n : ℝ) ≤ configNormSq w * T ^ 2 / 8 := by
        have hT_sq : (4 / (weightSep w) ^ 2) *
            ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹) ≤ T ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hT_lb 2
          rw [mul_pow, Real.sq_sqrt (by linarith only [harg_ge1]), div_pow,
            show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
          linarith only [hsq]
        have hmul_c : configNormSq w * ((4 / (weightSep w) ^ 2) *
            ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹)) ≤ configNormSq w * T ^ 2 :=
          mul_le_mul_of_nonneg_left hT_sq (configNormSq_nonneg w)
        have hn_part : 4 * (n : ℝ) * ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹) ≤
            configNormSq w * ((4 / (weightSep w) ^ 2) *
              ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹)) := by
          calc 4 * (n : ℝ) * ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹)
              = ((n : ℝ) * (weightSep w) ^ 2) * ((4 / (weightSep w) ^ 2) *
                  ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹)) := by
                field_simp [hw_sep.ne']
            _ ≤ configNormSq w * ((4 / (weightSep w) ^ 2) *
                  ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹)) :=
                mul_le_mul_of_nonneg_right hmul_sep (by positivity)
        have h8 : 8 * ((n : ℝ) * Real.log (n : ℝ)) ≤ configNormSq w * T ^ 2 := by
          have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          calc 8 * ((n : ℝ) * Real.log (n : ℝ))
              = 4 * 2 * ((n : ℝ) * Real.log (n : ℝ)) := by ring
            _ ≤ 4 * (n : ℝ) * ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹) := by
                have hadd : (n : ℝ) * Real.log (n : ℝ) ≤
                    (n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹ :=
                  le_add_of_nonneg_right hlog_sep_nn
                exact mul_le_mul (mul_le_mul_of_nonneg_left hn2_r (by norm_num)) hadd
                  (mul_nonneg hn_pos.le (by linarith only [hlog_n_ge1])) (by positivity)
            _ ≤ configNormSq w * ((4 / (weightSep w) ^ 2) *
                  ((n : ℝ) * Real.log (n : ℝ) + Real.log (weightSep w)⁻¹)) := hn_part
            _ ≤ configNormSq w * T ^ 2 := hmul_c
        linarith only [h8]
      have hexp_B : Real.exp (-(configNormSq w * T ^ 2 / 8)) ≤
          Real.exp (-((n : ℝ) * Real.log (n : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith only [hquad])
      calc 2 * ‖rhoInner (gaussEnv d) fB fH‖
          ≤ 2 * ((4 / (Real.pi * ctilde)) * Real.exp (-(configNormSq w * T ^ 2 / 8))) :=
            mul_le_mul_of_nonneg_left hB zero_le_two
        _ ≤ 2 * ((4 / (Real.pi * ctilde)) * Real.exp (-((n : ℝ) * Real.log (n : ℝ)))) := by gcongr
        _ = (8 / (Real.pi * ctilde)) * Real.exp (-((n : ℝ) * Real.log (n : ℝ))) := by ring
    have hC_bound : 2 * ‖rhoInner (gaussEnv d) fC fH‖ ≤ η * freqTail τhat T := by
      have hC_lem := lowerlemma_pieceC_bound (b := b) hR_ge1 hT2_R hw_typ.1 hct hε'_pos hε'_le
        hint_sq (hint_gt (T / 2) (by positivity)) (hint_gt T hT_pos)
        (fun θ hθ ↦ (hR_bd θ hθ).2)
      have h2 := mul_le_mul_of_nonneg_left hC_lem zero_le_two
      calc 2 * ‖rhoInner (gaussEnv d) fC fH‖
          ≤ (2 * ((6 * E_max / ctilde) * ε')) * freqTail τhat T := by
            simpa only [mul_assoc] using h2
        _ ≤ η * freqTail τhat T :=
            mul_le_mul_of_nonneg_right hε'_eta (freqTail_nonneg _ _)
    have hcross_tot : 2 * ‖rhoInner (gaussEnv d) (fun x ↦ fA x + fB x + fC x) fH‖ ≤
        (2 * Real.sqrt C_lp * Real.sqrt M_H + 8 / (Real.pi * ctilde)) *
          Real.exp (-((n : ℝ) * Real.log (n : ℝ))) + η * freqTail τhat T := by
      have h1 := mul_le_mul_of_nonneg_left hinner_split zero_le_two
      linarith only [h1, hA_bound, hB_bound, hC_bound]
    have hfH_eq : fH = antisym (singleNeuron (highPass τhat T) w b) := rfl
    rw [hfH_eq] at hexpand hcross_tot
    calc rhoNormSq (gaussEnv d) (singleNeuron (highPass τhat T) w b) -
          C_err * Real.exp (-((n : ℝ) * Real.log (n : ℝ))) - η * freqTail τhat T
        = (rhoNormSq (gaussEnv d) (singleNeuron (highPass τhat T) w b) -
            (4 / Real.pi) * Real.exp (-((n : ℝ) * Real.log (n : ℝ)))) -
            ((2 * Real.sqrt C_lp * Real.sqrt M_H + 8 / (Real.pi * ctilde)) *
              Real.exp (-((n : ℝ) * Real.log (n : ℝ))) + η * freqTail τhat T) := by
          dsimp only [C_err]; ring
      _ ≤ rhoNormSq (gaussEnv d) (antisym (singleNeuron (highPass τhat T) w b)) -
            2 * ‖rhoInner (gaussEnv d) (fun x ↦ fA x + fB x + fC x)
              (antisym (singleNeuron (highPass τhat T) w b))‖ :=
          sub_le_sub hsub_hp hcross_tot
      _ ≤ rhoNormSq (gaussEnv d) (antisym (singleNeuron τ w b)) := hexpand
  · push Not at hpos_all
    obtain ⟨t_z, ht_z, hle_z⟩ := hpos_all
    have hfreq_tz : freqTail τhat t_z = 0 := le_antisymm hle_z (freqTail_nonneg τhat t_z)
    have hae_sq_zero : ∀ᵐ θ ∂(volume.restrict {θ : ℝ | t_z ≤ |θ|}), ‖τhat θ‖ ^ 2 = 0 := by
      have h0 : (∫ θ in {θ : ℝ | t_z ≤ |θ|}, ‖τhat θ‖ ^ 2) = 0 := by
        rw [← freqTail_def]; exact hfreq_tz
      exact (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ ↦ sq_nonneg _) (hint_sq t_z ht_z)).mp h0
    have hae_zero : ∀ᵐ θ ∂(volume.restrict {θ : ℝ | t_z ≤ |θ|}), τhat θ = 0 :=
      hae_sq_zero.mono fun θ hθ ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hθ)
    let T_min : ℝ := max t_z 1
    have hT_min_pos : 0 < T_min := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have htw_ev := eventually_le_mul_sqrt_div_log hc_t T_min
    filter_upwards [hlp_ev, htw_ev, hn_ct_ev, eventually_ge_atTop 3] with
      n hlp_n htw_n hn_ct hn3
    intro w b hw_typ hw_sep T hT_lb
    obtain ⟨ht_w_le_inv, hT_ge_inv, _, _, _⟩ :=
      typical_weight_threshold_bounds hd hn3 hn_ct hw_typ hw_sep hT_lb
    have ht_w_ge_Tmin : T_min ≤ (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹ :=
      htw_n.trans (hlp_n w b hw_typ).1
    have ht_w_le_T2 : (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹ ≤ T / 2 :=
      ht_w_le_inv.trans hT_ge_inv
    have hT_ge_2Tmin : 2 * T_min ≤ T := by linarith only [ht_w_ge_Tmin, ht_w_le_T2]
    have ht_z_le_T : t_z ≤ T := by linarith only [le_max_left t_z 1, hT_ge_2Tmin, hT_min_pos]
    have htail_T : freqTail τhat T = 0 :=
      le_antisymm ((freqTail_anti_of_integrableOn ht_z_le_T (hint_sq t_z ht_z)).trans_eq hfreq_tz)
        (freqTail_nonneg τhat T)
    have hsub_T : {θ : ℝ | T < |θ|} ⊆ {θ : ℝ | t_z ≤ |θ|} :=
      fun _ h ↦ le_trans ht_z_le_T (le_of_lt h)
    have hae_T : ∀ᵐ θ ∂(volume.restrict {θ : ℝ | T < |θ|}), τhat θ = 0 :=
      MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono hsub_T le_rfl) hae_zero
    have hhp_zero : ∀ y : ℝ, highPass τhat T y = 0 := fun y ↦ by
      have hint_zero :
          (∫ θ in {θ : ℝ | T < |θ|}, τhat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))) =
            0 :=
        MeasureTheory.integral_eq_zero_of_ae (hae_T.mono fun θ hθ ↦ by simp [hθ])
      rw [highPass_def, hint_zero, mul_zero]
    have hsn_zero : singleNeuron (highPass τhat T) w b = 0 := by
      ext x; simp [singleNeuron_apply, hhp_zero]
    have hnorm_hp : rhoNormSq (gaussEnv d) (singleNeuron (highPass τhat T) w b) = 0 := by
      rw [hsn_zero, rhoNormSq_def]; simp
    simp only [hnorm_hp, htail_T, mul_zero, sub_zero, zero_sub]
    exact (neg_nonpos.mpr (by positivity)).trans (rhoNormSq_nonneg _ _)

end LowerLemma

end Papers.arxiv_2205_12250

end
