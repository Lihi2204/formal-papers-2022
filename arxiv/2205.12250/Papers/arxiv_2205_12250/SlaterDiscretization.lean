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

public import Papers.arxiv_2205_12250.SmoothDecayMain
public import Papers.arxiv_2205_12250.FourierOverlap
public import Papers.arxiv_2205_12250.WeightConcentration

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Truncated Fourier Antisymmetrization and Slater Discretization

Formalizes the frequency-truncated antisymmetrized single neuron (`\eqref{cutoff}`), the
truncation error bound (`lem:truncerror`), the even-grid Slater determinant discretization
(`\eqref{discsum}`), and the discretization error bound (`lem:discerror`) using the overlap
kernel derivative bound (`cor:Dgradbound`) in Lean with standard axioms.

## Main declarations

* Truncated antisymmetrization: `truncAntisym`, `truncAntisym_eq_antisym_highPassOn`,
  `isAntisymmetric_truncAntisym`, `memLp_truncAntisym`.
* Truncation error: `rhoNormSq_antisym_singleNeuron_sub_truncAntisym_le`,
  `exists_trunc_error_typical`.
* Even-grid Slater discretization: `slaterGridPt`, `slaterInterval`, `slaterSamplePoint`,
  `slaterCoeff`, `slaterSumSingle`, `slaterSumNN`, `isAntisymmetric_slaterSumSingle`,
  `isAntisymmetric_slaterSumNN`, `slaterSumSingle_eq_antisym`, `memLp_slaterSumSingle`,
  `memLp_slaterSumNN`.
* Discretization error: `rhoNormSq_slaterSumSingle_sub_truncAntisym_le`,
  `rhoNormSq_slaterSumSingle_sub_truncAntisym_le_of_pos`.

## Source correspondence

Section 9 (`\eqref{cutoff}`, `lem:truncerror`, `\eqref{discsum}`, `lem:discerror`, `cor:Dgradbound`)
of `arXiv:2205.12250v2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_12250

open MeasureTheory ProbabilityTheory Filter
open scoped ComplexConjugate InnerProductSpace Matrix Topology NNReal ENNReal BigOperators

/-! ### 1. Truncated Antisymmetrization (`\eqref{cutoff}`) -/
section TruncatedAntisym

/-- Frequency-truncated antisymmetrization of a single neuron (`\eqref{cutoff}`):
`α_w(x) = (2π n!)^(-1/2) ∫_{t < |θ| ≤ T} τ̂_b(θ) det((exp(i θ w_i · x_j))_{ij}) dθ`. -/
@[expose]
def truncAntisym {n d : ℕ} (τhat : ℝ → ℂ) (t T : ℝ) (w : Config n d) (b : ℝ)
    (x : Config n d) : ℂ :=
  ((Real.sqrt (2 * Real.pi * (Nat.factorial n : ℝ)))⁻¹ : ℂ) *
    ∫ θ in {θ : ℝ | t < |θ| ∧ |θ| ≤ T}, shiftedHat τhat b θ *
      (Matrix.of fun i j ↦ Complex.exp (Complex.I * (θ : ℂ) * (⟪w i, x j⟫_ℝ : ℂ))).det

theorem truncAntisym_def {n d : ℕ} (τhat : ℝ → ℂ) (t T : ℝ) (w : Config n d) (b : ℝ) :
    truncAntisym τhat t T w b = fun x ↦
      ((Real.sqrt (2 * Real.pi * (Nat.factorial n : ℝ)))⁻¹ : ℂ) *
        ∫ θ in {θ : ℝ | t < |θ| ∧ |θ| ≤ T}, shiftedHat τhat b θ *
          (Matrix.of fun i j ↦ Complex.exp (Complex.I * (θ : ℂ) * (⟪w i, x j⟫_ℝ : ℂ))).det :=
  rfl

@[simp]
theorem truncAntisym_apply {n d : ℕ} (τhat : ℝ → ℂ) (t T : ℝ) (w : Config n d) (b : ℝ)
    (x : Config n d) :
    truncAntisym τhat t T w b x =
      ((Real.sqrt (2 * Real.pi * (Nat.factorial n : ℝ)))⁻¹ : ℂ) *
        ∫ θ in {θ : ℝ | t < |θ| ∧ |θ| ≤ T}, shiftedHat τhat b θ *
          (Matrix.of fun i j ↦ Complex.exp (Complex.I * (θ : ℂ) * (⟪w i, x j⟫_ℝ : ℂ))).det :=
  rfl

private lemma inv_sqrt_two_pi_mul_factorial (n : ℕ) :
    ((Real.sqrt (2 * Real.pi * (Nat.factorial n : ℝ)))⁻¹ : ℂ) =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) := by
  rw [Real.sqrt_mul (by positivity), Complex.ofReal_mul, mul_inv]

/-- Identification of `truncAntisym` with `antisym` of the frequency-banded high-pass neuron. -/
theorem truncAntisym_eq_antisym_highPassOn {n d : ℕ} {τhat : ℝ → ℂ} {t T : ℝ}
    (hint : IntegrableOn τhat {θ : ℝ | t < |θ| ∧ |θ| ≤ T}) (w : Config n d) (b : ℝ) :
    truncAntisym τhat t T w b =
      antisym (singleNeuron (highPassOn τhat {θ : ℝ | t < |θ| ∧ |θ| ≤ T}) w b) := by
  ext x
  rw [truncAntisym_apply, antisym_singleNeuron_highPassOn hint w b x,
    inv_sqrt_two_pi_mul_factorial, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun
    ((measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)) fun θ _ ↦ ?_
  rw [antisym_expNeuron_zero (θ • w) x]
  have hmat :
      (Matrix.of fun i j ↦ Complex.exp (Complex.I * (⟪(θ • w) i, x j⟫_ℝ : ℂ))) =
        Matrix.of fun i j ↦ Complex.exp (Complex.I * (θ : ℂ) * (⟪w i, x j⟫_ℝ : ℂ)) := by
    ext i j
    simp only [Matrix.of_apply, Pi.smul_apply, real_inner_smul_left, Complex.ofReal_mul, mul_assoc]
  rw [hmat]
  ring

/-- `truncAntisym` is antisymmetric in the particle configuration `x`. -/
theorem isAntisymmetric_truncAntisym {n d : ℕ} (τhat : ℝ → ℂ) (t T : ℝ)
    (w : Config n d) (b : ℝ) :
    IsAntisymmetric (truncAntisym τhat t T w b) := by
  intro π x
  rw [permAct_def, truncAntisym_apply, truncAntisym_apply]
  have hmat : ∀ θ : ℝ,
      (Matrix.of fun i j ↦ Complex.exp (Complex.I * (θ : ℂ) * (⟪w i, x (π j)⟫_ℝ : ℂ))).det =
        ((Equiv.Perm.sign π : ℤ) : ℂ) *
          (Matrix.of fun i j ↦ Complex.exp (Complex.I * (θ : ℂ) * (⟪w i, x j⟫_ℝ : ℂ))).det := by
    intro θ
    have hsub :
        (Matrix.of fun i j ↦ Complex.exp (Complex.I * (θ : ℂ) * (⟪w i, x (π j)⟫_ℝ : ℂ))) =
          (Matrix.of fun i j ↦ Complex.exp (Complex.I * (θ : ℂ) * (⟪w i, x j⟫_ℝ : ℂ))).submatrix
            id π := by
      ext i j; rfl
    rw [hsub, Matrix.det_permute']
  simp_rw [hmat, mul_left_comm (shiftedHat τhat b _) ((Equiv.Perm.sign π : ℤ) : ℂ) _]
  rw [integral_const_mul]
  ring

/-- `truncAntisym` lies in `L^2(ρ_n)` whenever `τ̂` is integrable on `{t < |θ| ≤ T}`. -/
theorem memLp_truncAntisym {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] {τhat : ℝ → ℂ} {t T : ℝ}
    (hint : IntegrableOn τhat {θ : ℝ | t < |θ| ∧ |θ| ≤ T}) (w : Config n d) (b : ℝ) :
    MemLp (truncAntisym τhat t T w b) 2 (prodMeasure ρ) := by
  rw [truncAntisym_eq_antisym_highPassOn hint w b]
  exact memLp_two_antisym ρ (memLp_singleNeuron_highPassOn ρ hint w b)

end TruncatedAntisym

/-! ### 2. Truncation Error Bound (`lem:truncerror`) -/
section TruncationError

private lemma highPass_eq_highPassOn_add_highPass {τhat : ℝ → ℂ} {t T : ℝ} (htT : t ≤ T)
    (hint : IntegrableOn τhat {θ : ℝ | t < |θ|}) (y : ℝ) :
    highPass τhat t y =
      highPassOn τhat {θ : ℝ | t < |θ| ∧ |θ| ≤ T} y + highPass τhat T y := by
  have hsplit : {θ : ℝ | t < |θ|} =
      {θ : ℝ | t < |θ| ∧ |θ| ≤ T} ∪ {θ : ℝ | T < |θ|} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      rcases le_or_gt |θ| T with hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr hgt
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact lt_of_le_of_lt htT h
  have hdisj : Disjoint {θ : ℝ | t < |θ| ∧ |θ| ≤ T} {θ : ℝ | T < |θ|} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
  have hm2 : MeasurableSet {θ : ℝ | T < |θ|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  let F : ℝ → ℂ := fun θ ↦ τhat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))
  have hF_int : IntegrableOn F {θ : ℝ | t < |θ|} := by
    refine hint.norm.mono' (hint.aestronglyMeasurable.mul (by fun_prop)) (ae_of_all _ fun θ ↦ ?_)
    have harg : Complex.I * (θ : ℂ) * (y : ℂ) = ((θ * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [highPass_def, highPassOn_def, highPass_def]
  change ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (∫ θ in {θ : ℝ | t < |θ|}, F θ) = _
  rw [hsplit, setIntegral_union hdisj hm2 (hF_int.mono_set (hsplit ▸ Set.subset_union_left))
    (hF_int.mono_set (hsplit ▸ Set.subset_union_right)), mul_add]

/-- Deterministic truncation error bound (`lem:truncerror` step) for arbitrary bias `b : ℝ`. -/
theorem rhoNormSq_antisym_singleNeuron_sub_truncAntisym_le {n d : ℕ}
    {τ τhat : ℝ → ℂ} (hτhat : Measurable τhat) {t T : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (hint : IntegrableOn τhat {θ : ℝ | t < |θ|})
    (hint_sq : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | T ≤ |θ|})
    {w : Config n d} (hw : 0 < configNormSq w) (b : ℝ)
    (hmem : MemLp (antisym (singleNeuron τ w b)) 2 (prodMeasure (gaussEnv d))) :
    rhoNormSq (gaussEnv d) (fun x ↦
      antisym (singleNeuron τ w b) x - truncAntisym τhat t T w b x) ≤
      2 * rhoNormSq (gaussEnv d) (antisym (singleNeuron (lowPass τ τhat t) w b)) +
        (8 / (Real.sqrt (2 * Real.pi) * Real.sqrt (configNormSq w))) * freqTail τhat T := by
  have hint_tT : IntegrableOn τhat {θ : ℝ | t < |θ| ∧ |θ| ≤ T} :=
    hint.mono_set fun _ h ↦ h.1
  have hint_T : IntegrableOn τhat {θ : ℝ | T < |θ|} :=
    hint.mono_set fun _ h ↦ lt_of_le_of_lt htT h
  have hT_pos : 0 < T := lt_of_lt_of_le ht htT
  have hdecomp :
      (fun x ↦ antisym (singleNeuron τ w b) x - truncAntisym τhat t T w b x) =
        fun x ↦ antisym (singleNeuron (lowPass τ τhat t) w b) x +
          antisym (singleNeuron (highPass τhat T) w b) x := by
    ext x
    have hsplit_sn : singleNeuron τ w b =
        (singleNeuron (lowPass τ τhat t) w b +
          singleNeuron (highPassOn τhat {θ : ℝ | t < |θ| ∧ |θ| ≤ T}) w b) +
          singleNeuron (highPass τhat T) w b := by
      ext y
      simp only [Pi.add_apply, singleNeuron_apply, lowPass_def]
      rw [highPass_eq_highPassOn_add_highPass htT hint]
      ring
    have h1 : antisym (singleNeuron τ w b) x =
        antisym (singleNeuron (lowPass τ τhat t) w b) x +
          truncAntisym τhat t T w b x +
          antisym (singleNeuron (highPass τhat T) w b) x := by
      rw [hsplit_sn, antisym_add, antisym_add, truncAntisym_eq_antisym_highPassOn hint_tT w b]
      rfl
    rw [h1]
    ring
  have hmem_hp_t :
      MemLp (antisym (singleNeuron (highPass τhat t) w b)) 2 (prodMeasure (gaussEnv d)) := by
    rw [show singleNeuron (highPass τhat t) w b =
        singleNeuron (highPassOn τhat {θ : ℝ | t < |θ|}) w b from by
      ext x; simp [highPass_eq_highPassOn]]
    exact memLp_two_antisym (gaussEnv d) (memLp_singleNeuron_highPassOn (gaussEnv d) hint w b)
  have hmem_lp :
      MemLp (antisym (singleNeuron (lowPass τ τhat t) w b)) 2 (prodMeasure (gaussEnv d)) := by
    rw [show antisym (singleNeuron (lowPass τ τhat t) w b) =
        antisym (singleNeuron τ w b) - antisym (singleNeuron (highPass τhat t) w b) from by
      ext x
      rw [show singleNeuron (lowPass τ τhat t) w b =
          singleNeuron τ w b - singleNeuron (highPass τhat t) w b from by
        ext y; simp [lowPass_def], antisym_sub]]
    exact hmem.sub hmem_hp_t
  have hmem_hp_T :
      MemLp (antisym (singleNeuron (highPass τhat T) w b)) 2 (prodMeasure (gaussEnv d)) := by
    rw [show singleNeuron (highPass τhat T) w b =
        singleNeuron (highPassOn τhat {θ : ℝ | T < |θ|}) w b from by
      ext x; simp [highPass_eq_highPassOn]]
    exact memLp_two_antisym (gaussEnv d) (memLp_singleNeuron_highPassOn (gaussEnv d) hint_T w b)
  have hhp := rhoNormSq_antisym_highPass_gaussEnv_le hτhat hT_pos hint_T hint_sq hw b
  rw [hdecomp]
  calc rhoNormSq (gaussEnv d) (fun x ↦ antisym (singleNeuron (lowPass τ τhat t) w b) x +
          antisym (singleNeuron (highPass τhat T) w b) x)
      ≤ 2 * rhoNormSq (gaussEnv d) (antisym (singleNeuron (lowPass τ τhat t) w b)) +
          2 * rhoNormSq (gaussEnv d) (antisym (singleNeuron (highPass τhat T) w b)) :=
        rhoNormSq_add_le_two_mul (gaussEnv d) hmem_lp hmem_hp_T
    _ ≤ 2 * rhoNormSq (gaussEnv d) (antisym (singleNeuron (lowPass τ τhat t) w b)) +
          2 * (4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (configNormSq w)) * freqTail τhat T) := by
        gcongr
    _ = 2 * rhoNormSq (gaussEnv d) (antisym (singleNeuron (lowPass τ τhat t) w b)) +
          (8 / (Real.sqrt (2 * Real.pi) * Real.sqrt (configNormSq w))) * freqTail τhat T := by
        ring

/-- Truncation error bound for typical weights (`lem:truncerror`, arbitrary bias `b : ℝ`). -/
theorem exists_trunc_error_typical {d deg : ℕ} (hd : 0 < d)
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg)
    (horig : HasPolyOriginBound τhat) {K : ℝ} (hK : 0 < K)
    (htail : HasUpperTailDecay τhat K) {C ctilde : ℝ} (hC : 0 < C) (hct : 0 < ctilde) :
    ∃ c > (0 : ℝ), ∃ C_lp > (0 : ℝ), ∃ C_hp > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (w : Config n d) (b : ℝ), IsTypicalSingleWeight C ctilde w →
        1 ≤ (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹ ∧
          ∀ {ε : ℝ}, 0 < ε →
            (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹ < ε ^ (-1 / K) →
            rhoNormSq (gaussEnv d) (fun x ↦ antisym (singleNeuron τ w b) x -
              truncAntisym τhat ((2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹)
                (ε ^ (-1 / K)) w b x) ≤
              C_lp * (2 : ℝ) ^ (-(c * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) + C_hp * ε := by
  rcases (hasFourierInversionDeg_def τ τhat deg).mp hfi with ⟨_, hτhat, hint_abs, _⟩
  rcases (hasUpperTailDecay_def τhat K).mp htail with ⟨hint_sq, C_tail, hC_tail, t₀, _, htail_bd⟩
  obtain ⟨c, hc, c_t, hc_t, C_lp0, hC_lp0, hlp_ev⟩ :=
    exists_lowPass_exp_decay_typical hd hfi horig hC hct
  let C_tail' : ℝ := max C_tail (freqTail τhat 1 * t₀ ^ K)
  have hC_tail' : 0 < C_tail' := lt_of_lt_of_le hC_tail (le_max_left _ _)
  let C_lp : ℝ := 2 * C_lp0
  let C_hp : ℝ := 8 / (Real.sqrt (2 * Real.pi) * Real.sqrt (ctilde / 2)) * C_tail'
  have ht_ge1_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ c_t * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    have htend : Tendsto (fun n : ℕ ↦ c_t * ((n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2)) atTop atTop :=
      (((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).atTop_div_const
          (by positivity : (0 : ℝ) < Real.sqrt 2)).const_mul_atTop hc_t
    filter_upwards [htend.eventually_ge_atTop 1, eventually_gt_atTop 1] with n hn_lb hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hsq := Real.log_sqrt hn_pos.le
      have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
      linarith
    have hdiv_ge : Real.sqrt (n : ℝ) / 2 ≤ (n : ℝ) / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hlog_pos]
      calc Real.sqrt (n : ℝ) * Real.log (n : ℝ)
          ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) := by gcongr
        _ = (n : ℝ) * 2 := by rw [mul_left_comm, Real.mul_self_sqrt hn_pos.le]; ring
    have hsqrt_ge : (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 ≤
        Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
      calc (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2
          = Real.sqrt (Real.sqrt (n : ℝ) / 2) := by
              rw [Real.sqrt_div (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
                Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
              norm_num
        _ ≤ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := Real.sqrt_le_sqrt hdiv_ge
    exact hn_lb.trans (mul_le_mul_of_nonneg_left hsqrt_ge hc_t.le)
  refine ⟨c, hc, C_lp, by positivity, C_hp, by positivity, ?_⟩
  filter_upwards [hlp_ev, ht_ge1_ev] with n hlp_n ht_ge1
  intro w b hw_typ
  obtain ⟨ht_lb, hlp_bd⟩ := hlp_n w b hw_typ
  set t : ℝ := (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹
  have ht_ge1' : 1 ≤ t := ht_ge1.trans ht_lb
  refine ⟨ht_ge1', ?_⟩
  intro ε hε htT
  set T : ℝ := ε ^ (-1 / K)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1'
  have hT_ge1 : 1 ≤ T := le_trans ht_ge1' htT.le
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  have hw_sq_ge : ctilde / 2 ≤ configNormSq w := hw_typ.1
  have hw_sq_pos : 0 < configNormSq w := lt_of_lt_of_le (by positivity) hw_sq_ge
  have hmem : MemLp (antisym (singleNeuron τ w b)) 2 (prodMeasure (gaussEnv d)) :=
    memLp_two_antisym (gaussEnv d) (memLp_singleNeuron_of_hasFourierInversion_gaussEnv
      ((hasFourierInversion_iff_exists_deg _ _).mpr ⟨deg, hfi⟩) w b)
  have htail_T : freqTail τhat T ≤ C_tail' * ε := by
    have hT_pow : T ^ (-K) = ε := by
      dsimp only [T]
      rw [← Real.rpow_mul hε.le]
      have hexp : (-1 / K) * (-K) = (1 : ℝ) := by field_simp [hK.ne']
      rw [hexp, Real.rpow_one]
    rw [← hT_pow]
    rcases le_or_gt t₀ T with ht0 | ht0
    · exact (htail_bd T ht0).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT_pos.le _))
    · have hanti := freqTail_anti_of_integrableOn hT_ge1 (hint_sq 1 zero_lt_one)
      have hTK_le : T ^ K ≤ t₀ ^ K := Real.rpow_le_rpow hT_pos.le ht0.le hK.le
      have h1_le : 1 ≤ t₀ ^ K * T ^ (-K) := by
        rw [Real.rpow_neg hT_pos.le]
        have hTK_pos : 0 < T ^ K := Real.rpow_pos_of_pos hT_pos K
        calc (1 : ℝ) = T ^ K * (T ^ K)⁻¹ := (mul_inv_cancel₀ hTK_pos.ne').symm
          _ ≤ t₀ ^ K * (T ^ K)⁻¹ := mul_le_mul_of_nonneg_right hTK_le (inv_nonneg.mpr hTK_pos.le)
      calc freqTail τhat T ≤ freqTail τhat 1 := hanti
        _ = freqTail τhat 1 * 1 := (mul_one _).symm
        _ ≤ freqTail τhat 1 * (t₀ ^ K * T ^ (-K)) :=
            mul_le_mul_of_nonneg_left h1_le (freqTail_nonneg τhat 1)
        _ = (freqTail τhat 1 * t₀ ^ K) * T ^ (-K) := by ring
        _ ≤ C_tail' * T ^ (-K) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hT_pos.le _)
  have hpref : 8 / (Real.sqrt (2 * Real.pi) * Real.sqrt (configNormSq w)) ≤
      8 / (Real.sqrt (2 * Real.pi) * Real.sqrt (ctilde / 2)) := by
    have hsqrt : Real.sqrt (ctilde / 2) ≤ Real.sqrt (configNormSq w) := Real.sqrt_le_sqrt hw_sq_ge
    gcongr
  have htrunc := rhoNormSq_antisym_singleNeuron_sub_truncAntisym_le hτhat ht_pos htT.le
    (hint_abs t ht_pos) (hint_sq T hT_pos) hw_sq_pos b hmem
  calc rhoNormSq (gaussEnv d) (fun x ↦ antisym (singleNeuron τ w b) x -
          truncAntisym τhat t T w b x)
      ≤ 2 * rhoNormSq (gaussEnv d) (antisym (singleNeuron (lowPass τ τhat t) w b)) +
          (8 / (Real.sqrt (2 * Real.pi) * Real.sqrt (configNormSq w))) * freqTail τhat T :=
        htrunc
    _ ≤ 2 * (C_lp0 * (2 : ℝ) ^ (-(c * (n : ℝ) ^ (1 + 1 / (d : ℝ))))) +
          (8 / (Real.sqrt (2 * Real.pi) * Real.sqrt (ctilde / 2))) * (C_tail' * ε) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hlp_bd zero_le_two) ?_
        exact mul_le_mul hpref htail_T (freqTail_nonneg τhat T) (by positivity)
    _ = C_lp * (2 : ℝ) ^ (-(c * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) + C_hp * ε := by
        dsimp only [C_lp, C_hp]
        ring

end TruncationError

/-! ### 3. Even-Grid Slater Discretization (`\eqref{discsum}`, Sec. 9) -/
section SlaterDiscretizationDef

/-- Uniform grid point `t_k = t + k * (T - t) / N` on `[t, T]`. -/
@[expose]
def slaterGridPt (t T : ℝ) (N : ℕ) (k : ℕ) : ℝ :=
  t + (k : ℝ) * ((T - t) / (N : ℝ))

/-- Subinterval `I_p` indexed by sign `s : Bool` and grid cell `k : Fin N`. -/
@[expose]
def slaterInterval (t T : ℝ) (N : ℕ) (s : Bool) (k : Fin N) : Set ℝ :=
  if s then Set.Ioc (slaterGridPt t T N (k : ℕ)) (slaterGridPt t T N ((k : ℕ) + 1))
  else Set.Ico (-slaterGridPt t T N ((k : ℕ) + 1)) (-slaterGridPt t T N (k : ℕ))

/-- Midpoint sample frequency `θ_p ∈ I_p` for `p : Bool × Fin N`. -/
@[expose]
def slaterSamplePoint (t T : ℝ) (N : ℕ) (p : Bool × Fin N) : ℝ :=
  (if p.1 then (1 : ℝ) else -1) *
    ((slaterGridPt t T N (p.2 : ℕ) + slaterGridPt t T N ((p.2 : ℕ) + 1)) / 2)

/-- Discretized Fourier coefficient `c_p = ∫_{I_p} τ̂_b(θ) dθ`. -/
@[expose]
def slaterCoeff (τhat : ℝ → ℂ) (b t T : ℝ) (N : ℕ) (p : Bool × Fin N) : ℂ :=
  ∫ θ in slaterInterval t T N p.1 p.2, shiftedHat τhat b θ

/-- Discrete Slater determinant sum approximating `truncAntisym` (`\eqref{discsum}`). -/
@[expose]
def slaterSumSingle {n d : ℕ} (τhat : ℝ → ℂ) (t T : ℝ) (N : ℕ) (w : Config n d) (b : ℝ)
    (x : Config n d) : ℂ :=
  ((Real.sqrt (2 * Real.pi * (Nat.factorial n : ℝ)))⁻¹ : ℂ) *
    ∑ p : Bool × Fin N, slaterCoeff τhat b t T N p *
      (Matrix.of fun i j ↦
        Complex.exp (Complex.I * (slaterSamplePoint t T N p : ℂ) * (⟪w i, x j⟫_ℝ : ℂ))).det

/-- Discrete Slater determinant approximation to a two-layer neural network (`\eqref{discsum}`). -/
@[expose]
def slaterSumNN {m n d : ℕ} (τhat : ℝ → ℂ) (t : Fin m → ℝ) (T : ℝ) (N : ℕ)
    (W : Fin m → Config n d) (a b : Fin m → ℝ) (x : Config n d) : ℂ :=
  ∑ k : Fin m, (a k : ℂ) * slaterSumSingle τhat (t k) T N (W k) (b k) x

theorem slaterGridPt_def (t T : ℝ) (N k : ℕ) :
    slaterGridPt t T N k = t + (k : ℝ) * ((T - t) / (N : ℝ)) := rfl

theorem slaterInterval_def (t T : ℝ) (N : ℕ) (s : Bool) (k : Fin N) :
    slaterInterval t T N s k =
      if s then Set.Ioc (slaterGridPt t T N (k : ℕ)) (slaterGridPt t T N ((k : ℕ) + 1))
      else Set.Ico (-slaterGridPt t T N ((k : ℕ) + 1)) (-slaterGridPt t T N (k : ℕ)) := rfl

theorem slaterSamplePoint_def (t T : ℝ) (N : ℕ) (p : Bool × Fin N) :
    slaterSamplePoint t T N p =
      (if p.1 then (1 : ℝ) else -1) *
        ((slaterGridPt t T N (p.2 : ℕ) + slaterGridPt t T N ((p.2 : ℕ) + 1)) / 2) := rfl

theorem slaterCoeff_def (τhat : ℝ → ℂ) (b t T : ℝ) (N : ℕ) (p : Bool × Fin N) :
    slaterCoeff τhat b t T N p =
      ∫ θ in slaterInterval t T N p.1 p.2, shiftedHat τhat b θ := rfl

theorem slaterSumSingle_def {n d : ℕ} (τhat : ℝ → ℂ) (t T : ℝ) (N : ℕ)
    (w : Config n d) (b : ℝ) :
    slaterSumSingle τhat t T N w b = fun x ↦
      ((Real.sqrt (2 * Real.pi * (Nat.factorial n : ℝ)))⁻¹ : ℂ) *
        ∑ p : Bool × Fin N, slaterCoeff τhat b t T N p *
          (Matrix.of fun i j ↦ Complex.exp
            (Complex.I * (slaterSamplePoint t T N p : ℂ) * (⟪w i, x j⟫_ℝ : ℂ))).det := rfl

@[simp]
theorem slaterSumSingle_apply {n d : ℕ} (τhat : ℝ → ℂ) (t T : ℝ) (N : ℕ)
    (w : Config n d) (b : ℝ) (x : Config n d) :
    slaterSumSingle τhat t T N w b x =
      ((Real.sqrt (2 * Real.pi * (Nat.factorial n : ℝ)))⁻¹ : ℂ) *
        ∑ p : Bool × Fin N, slaterCoeff τhat b t T N p *
          (Matrix.of fun i j ↦ Complex.exp
            (Complex.I * (slaterSamplePoint t T N p : ℂ) * (⟪w i, x j⟫_ℝ : ℂ))).det := rfl

theorem slaterSumNN_def {m n d : ℕ} (τhat : ℝ → ℂ) (t : Fin m → ℝ) (T : ℝ) (N : ℕ)
    (W : Fin m → Config n d) (a b : Fin m → ℝ) :
    slaterSumNN τhat t T N W a b = fun x ↦
      ∑ k : Fin m, (a k : ℂ) * slaterSumSingle τhat (t k) T N (W k) (b k) x := rfl

@[simp]
theorem slaterSumNN_apply {m n d : ℕ} (τhat : ℝ → ℂ) (t : Fin m → ℝ) (T : ℝ) (N : ℕ)
    (W : Fin m → Config n d) (a b : Fin m → ℝ) (x : Config n d) :
    slaterSumNN τhat t T N W a b x =
      ∑ k : Fin m, (a k : ℂ) * slaterSumSingle τhat (t k) T N (W k) (b k) x := rfl

private lemma slaterSumSingle_eq_sum {n d : ℕ} (τhat : ℝ → ℂ) (t T : ℝ) (N : ℕ)
    (w : Config n d) (b : ℝ) (x : Config n d) :
    slaterSumSingle τhat t T N w b x =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∑ p : Bool × Fin N,
        slaterCoeff τhat b t T N p * antisym (expNeuron (slaterSamplePoint t T N p • w) 0) x := by
  rw [slaterSumSingle_apply, inv_sqrt_two_pi_mul_factorial, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [antisym_expNeuron_zero]
  have hmat :
      (Matrix.of fun i j ↦ Complex.exp
          (Complex.I * (slaterSamplePoint t T N p : ℂ) * (⟪w i, x j⟫_ℝ : ℂ))) =
        Matrix.of fun i j ↦ Complex.exp
          (Complex.I * (⟪(slaterSamplePoint t T N p • w) i, x j⟫_ℝ : ℂ)) := by
    ext i j
    simp only [Matrix.of_apply, Pi.smul_apply, real_inner_smul_left, Complex.ofReal_mul, mul_assoc]
  rw [hmat]
  ring

/-- Identification of `slaterSumSingle` as the antisymmetrization of a finite complex-exponential
sum neuron. -/
theorem slaterSumSingle_eq_antisym {n d : ℕ} (τhat : ℝ → ℂ) (t T : ℝ) (N : ℕ)
    (w : Config n d) (b : ℝ) :
    slaterSumSingle τhat t T N w b =
      antisym (singleNeuron (fun y : ℝ ↦
        ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          ∑ p : Bool × Fin N, slaterCoeff τhat b t T N p *
            Complex.exp (Complex.I * (slaterSamplePoint t T N p : ℂ) * (y : ℂ))) w 0) := by
  ext x
  have hsn :
      singleNeuron (fun y : ℝ ↦
          ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
            ∑ p : Bool × Fin N, slaterCoeff τhat b t T N p *
              Complex.exp (Complex.I * (slaterSamplePoint t T N p : ℂ) * (y : ℂ))) w 0 =
        fun z : Config n d ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          ∑ p : Bool × Fin N, slaterCoeff τhat b t T N p *
            expNeuron (slaterSamplePoint t T N p • w) 0 z := by
    ext z
    simp only [singleNeuron_apply, expNeuron_def, configInner_smul_left, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 2
    push_cast
    ring
  rw [hsn, antisym_const_mul, antisym_sum]
  simp_rw [antisym_const_mul]
  exact slaterSumSingle_eq_sum τhat t T N w b x

/-- `slaterSumSingle` is exactly antisymmetric in `x`. -/
theorem isAntisymmetric_slaterSumSingle {n d : ℕ} (τhat : ℝ → ℂ) (t T : ℝ) (N : ℕ)
    (w : Config n d) (b : ℝ) :
    IsAntisymmetric (slaterSumSingle τhat t T N w b) := by
  rw [slaterSumSingle_eq_antisym]
  exact isAntisymmetric_antisym _

/-- `slaterSumNN` is exactly antisymmetric in `x`. -/
theorem isAntisymmetric_slaterSumNN {m n d : ℕ} (τhat : ℝ → ℂ) (t : Fin m → ℝ) (T : ℝ)
    (N : ℕ) (W : Fin m → Config n d) (a b : Fin m → ℝ) :
    IsAntisymmetric (slaterSumNN τhat t T N W a b) := by
  intro π x
  rw [permAct_def, slaterSumNN_apply, slaterSumNN_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := (isAntisymmetric_def (slaterSumSingle τhat (t k) T N (W k) (b k))).mp
    (isAntisymmetric_slaterSumSingle τhat (t k) T N (W k) (b k)) π x
  rw [permAct_def] at hk
  rw [hk]
  ring

/-- Every `slaterSumSingle` belongs to `L^2(ρ_n)` for any probability measure `ρ`. -/
theorem memLp_slaterSumSingle {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (τhat : ℝ → ℂ) (t T : ℝ) (N : ℕ)
    (w : Config n d) (b : ℝ) :
    MemLp (slaterSumSingle τhat t T N w b) 2 (prodMeasure ρ) := by
  rw [funext (slaterSumSingle_eq_sum τhat t T N w b)]
  exact (memLp_finsetSum Finset.univ fun p _ ↦
    (memLp_two_antisym ρ
      (memLp_expNeuron ρ (slaterSamplePoint t T N p • w) 0)).const_mul _).const_mul _

/-- Every `slaterSumNN` belongs to `L^2(ρ_n)` for any probability measure `ρ`. -/
theorem memLp_slaterSumNN {m n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (τhat : ℝ → ℂ) (t : Fin m → ℝ) (T : ℝ) (N : ℕ)
    (W : Fin m → Config n d) (a b : Fin m → ℝ) :
    MemLp (slaterSumNN τhat t T N W a b) 2 (prodMeasure ρ) := by
  rw [slaterSumNN_def]
  exact memLp_finsetSum Finset.univ fun k _ ↦
    (memLp_slaterSumSingle ρ τhat (t k) T N (W k) (b k)).const_mul _

end SlaterDiscretizationDef

/-! ### 4. Discretization Error Bound (`lem:discerror`, `cor:Dgradbound`) -/
section DiscretizationError

private lemma slaterGridPt_zero (t T : ℝ) (N : ℕ) : slaterGridPt t T N 0 = t := by
  simp [slaterGridPt_def]

private lemma slaterGridPt_N (t T : ℝ) {N : ℕ} (hN : 0 < N) :
    slaterGridPt t T N N = T := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [slaterGridPt_def, mul_div_cancel₀ _ hN_ne]
  ring

private lemma slaterGridPt_mono {t T : ℝ} (htT : t ≤ T) (N : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    slaterGridPt t T N j ≤ slaterGridPt t T N k := by
  rw [slaterGridPt_def, slaterGridPt_def]
  have hstep : 0 ≤ (T - t) / (N : ℝ) := div_nonneg (sub_nonneg.mpr htT) (Nat.cast_nonneg N)
  gcongr

private lemma measurableSet_slaterInterval (t T : ℝ) (N : ℕ) (s : Bool) (k : Fin N) :
    MeasurableSet (slaterInterval t T N s k) := by
  rw [slaterInterval_def]
  cases s <;> simp [measurableSet_Ico, measurableSet_Ioc]

private lemma slaterInterval_subset {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {N : ℕ} (hN : 0 < N)
    (p : Bool × Fin N) :
    slaterInterval t T N p.1 p.2 ⊆ {θ : ℝ | t < |θ| ∧ |θ| ≤ T} := by
  intro θ hθ
  have h0 : t ≤ slaterGridPt t T N (p.2 : ℕ) := by
    calc t = slaterGridPt t T N 0 := (slaterGridPt_zero t T N).symm
      _ ≤ slaterGridPt t T N (p.2 : ℕ) := slaterGridPt_mono htT N (Nat.zero_le _)
  have hN_le : slaterGridPt t T N ((p.2 : ℕ) + 1) ≤ T := by
    calc slaterGridPt t T N ((p.2 : ℕ) + 1) ≤ slaterGridPt t T N N :=
          slaterGridPt_mono htT N p.2.isLt
      _ = T := slaterGridPt_N t T hN
  rw [slaterInterval_def] at hθ
  simp only [Set.mem_ofPred_eq]
  cases hp : p.1 <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at hθ
  · rcases hθ with ⟨h1, h2⟩
    have hneg : θ < 0 := lt_of_lt_of_le h2 (neg_nonpos.mpr (le_trans ht h0))
    rw [abs_of_neg hneg]
    exact ⟨lt_of_le_of_lt h0 (lt_neg.mp h2), le_trans (neg_le.mp h1) hN_le⟩
  · rcases hθ with ⟨h1, h2⟩
    have hpos : 0 < θ := lt_of_le_of_lt (le_trans ht h0) h1
    rw [abs_of_pos hpos]
    exact ⟨lt_of_le_of_lt h0 h1, le_trans h2 hN_le⟩

private lemma iUnion_slaterInterval {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {N : ℕ} (hN : 0 < N) :
    (⋃ p : Bool × Fin N, slaterInterval t T N p.1 p.2) = {θ : ℝ | t < |θ| ∧ |θ| ≤ T} := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun p ↦ slaterInterval_subset ht htT hN p) ?_
  intro θ ⟨htθ, hθT⟩
  have h_pos_step : 0 < (T - t) / (N : ℝ) := by
    have htT' : t < T := lt_of_lt_of_le htθ hθT
    positivity
  set q : ℝ := (|θ| - t) / ((T - t) / (N : ℝ))
  have hq_pos : 0 < q := div_pos (sub_pos.mpr htθ) h_pos_step
  have hq_le : q ≤ (N : ℝ) := by
    dsimp only [q]
    rw [div_le_iff₀ h_pos_step, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
    linarith
  set m : ℕ := Nat.ceil q - 1
  have hceil_pos : 0 < Nat.ceil q := Nat.ceil_pos.mpr hq_pos
  have hceil_le : Nat.ceil q ≤ N := Nat.ceil_le.mpr hq_le
  have hm_lt : m < N := by omega
  have hm_succ : m + 1 = Nat.ceil q := by omega
  have hq_gt_m : (m : ℝ) < q := by
    by_contra hle
    push Not at hle
    have hceil_m : Nat.ceil q ≤ m := Nat.ceil_le.mpr hle
    omega
  have hq_le_m1 : q ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [hm_succ]
    exact Nat.le_ceil q
  have hgrid_lt : slaterGridPt t T N m < |θ| := by
    rw [slaterGridPt_def]
    have h1 := (lt_div_iff₀ h_pos_step).mp hq_gt_m
    linarith
  have hgrid_le : |θ| ≤ slaterGridPt t T N (m + 1) := by
    rw [slaterGridPt_def]
    have h1 := (div_le_iff₀ h_pos_step).mp hq_le_m1
    linarith
  rcases lt_trichotomy θ 0 with hneg | rfl | hpos
  · refine Set.mem_iUnion.mpr ⟨(false, ⟨m, hm_lt⟩), ?_⟩
    rw [slaterInterval_def]
    simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Ico]
    rw [abs_of_neg hneg] at hgrid_lt hgrid_le
    exact ⟨by linarith, by linarith⟩
  · exfalso; rw [abs_zero] at htθ; linarith
  · refine Set.mem_iUnion.mpr ⟨(true, ⟨m, hm_lt⟩), ?_⟩
    rw [slaterInterval_def]
    simp only [↓reduceIte, Set.mem_Ioc]
    rw [abs_of_pos hpos] at hgrid_lt hgrid_le
    exact ⟨hgrid_lt, hgrid_le⟩

private lemma pairwise_disjoint_slaterInterval {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (N : ℕ) :
    Pairwise (Function.onFun Disjoint fun p : Bool × Fin N ↦ slaterInterval t T N p.1 p.2) := by
  intro p q hpq
  rw [Function.onFun, Set.disjoint_left]
  intro θ hp hq
  rw [slaterInterval_def] at hp hq
  have h0_p : t ≤ slaterGridPt t T N (p.2 : ℕ) := by
    calc t = slaterGridPt t T N 0 := (slaterGridPt_zero t T N).symm
      _ ≤ slaterGridPt t T N (p.2 : ℕ) := slaterGridPt_mono htT N (Nat.zero_le _)
  have h0_q : t ≤ slaterGridPt t T N (q.2 : ℕ) := by
    calc t = slaterGridPt t T N 0 := (slaterGridPt_zero t T N).symm
      _ ≤ slaterGridPt t T N (q.2 : ℕ) := slaterGridPt_mono htT N (Nat.zero_le _)
  cases hp1 : p.1 <;> cases hq1 : q.1 <;>
    simp only [hp1, hq1, Bool.false_eq_true, ↓reduceIte] at hp hq
  · have hne : (p.2 : ℕ) ≠ (q.2 : ℕ) := by
      intro h; apply hpq; exact Prod.ext (hp1.trans hq1.symm) (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle := slaterGridPt_mono htT N (Nat.succ_le_of_lt hlt)
      linarith [hp.1, hq.2]
    · have hle := slaterGridPt_mono htT N (Nat.succ_le_of_lt hlt)
      linarith [hq.1, hp.2]
  · linarith [ht, h0_p, h0_q, hp.2, hq.1]
  · linarith [ht, h0_p, h0_q, hp.1, hq.2]
  · have hne : (p.2 : ℕ) ≠ (q.2 : ℕ) := by
      intro h; apply hpq; exact Prod.ext (hp1.trans hq1.symm) (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle := slaterGridPt_mono htT N (Nat.succ_le_of_lt hlt)
      linarith [hp.2, hq.1]
    · have hle := slaterGridPt_mono htT N (Nat.succ_le_of_lt hlt)
      linarith [hq.2, hp.1]

private lemma dist_slaterSamplePoint_le {t T : ℝ} (_htT : t ≤ T) (N : ℕ)
    (p : Bool × Fin N) {θ : ℝ} (hθ : θ ∈ slaterInterval t T N p.1 p.2) :
    ‖slaterSamplePoint t T N p - θ‖ ≤ ((T - t) / (N : ℝ)) / 2 := by
  rw [slaterInterval_def] at hθ
  rw [slaterSamplePoint_def, Real.norm_eq_abs, abs_le]
  have hdiff : slaterGridPt t T N ((p.2 : ℕ) + 1) - slaterGridPt t T N (p.2 : ℕ) =
      (T - t) / (N : ℝ) := by
    rw [slaterGridPt_def, slaterGridPt_def, Nat.cast_add, Nat.cast_one]
    ring
  cases hp : p.1 <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at hθ ⊢
  · constructor <;> linarith [hθ.1, hθ.2, hdiff]
  · constructor <;> linarith [hθ.1, hθ.2, hdiff]

private lemma integrableOn_shiftedHat {τhat : ℝ → ℂ} {S : Set ℝ}
    (hint : IntegrableOn τhat S) (b : ℝ) : IntegrableOn (shiftedHat τhat b) S := by
  refine hint.norm.mono' ?_ (ae_of_all _ fun θ ↦ by rw [norm_shiftedHat])
  have hc : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ) * (b : ℂ))) := by fun_prop
  exact (hint.aestronglyMeasurable.mul hc.aestronglyMeasurable).congr
    (ae_of_all _ fun θ ↦ by simp [shiftedHat_def])

private lemma integrableOn_shiftedHat_mul_overlapLine {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {τhat : ℝ → ℂ} {S : Set ℝ} (hint : IntegrableOn τhat S) (b : ℝ) (w : Config n d) (θ₀ : ℝ) :
    IntegrableOn (fun θ : ℝ ↦ shiftedHat τhat b θ * overlapLine ρ w θ₀ θ) S := by
  have hb := integrableOn_shiftedHat hint b
  have hk : Continuous (fun θ : ℝ ↦ overlapLine ρ w θ₀ θ) := by
    simp_rw [overlapLine_def]
    have hpair : Continuous (fun θ : ℝ ↦ (θ₀, θ)) := continuous_const.prodMk continuous_id
    simpa only [Function.comp_def] using (continuous_overlapKernel_smul ρ w w).comp hpair
  exact (hb.bdd_mul hk.aestronglyMeasurable
    (ae_of_all _ fun θ ↦ norm_overlapLine_le_one ρ w θ₀ θ)).congr
    (ae_of_all _ fun θ ↦ mul_comm _ _)

private lemma rhoInner_antisym_expNeuron_highPassOn {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {τhat : ℝ → ℂ} {S : Set ℝ} (hS : MeasurableSet S) (hint : IntegrableOn τhat S)
    (v w : Config n d) (b : ℝ) :
    rhoInner ρ (antisym (expNeuron v 0))
        (antisym (singleNeuron (highPassOn τhat S) w b)) =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ θ' in S, shiftedHat τhat b θ' * overlapKernel ρ v (θ' • w) := by
  let f₁ : Config n d → ℂ := antisym (expNeuron v 0)
  let G : Config n d → ℝ → ℂ := fun x θ' ↦
    starRingEnd ℂ (f₁ x) * (shiftedHat τhat b θ' * antisym (expNeuron (θ' • w) 0) x)
  have hf₁_cont : Continuous f₁ := by
    change Continuous fun x ↦ antisym (expNeuron v 0) x
    simp only [antisym_def, permAct_def, expNeuron_def, configInner_def, add_zero]
    fun_prop
  have hψ_cont : Continuous (fun q : Config n d × ℝ ↦ antisym (expNeuron (q.2 • w) 0) q.1) := by
    simp only [antisym_def, permAct_def, expNeuron_def, configInner_def, Pi.smul_apply,
      real_inner_smul_left, add_zero]; fun_prop
  have hG_meas : AEStronglyMeasurable (Function.uncurry G)
      ((prodMeasure ρ).prod (volume.restrict S)) := by
    have h1 : AEStronglyMeasurable (fun q : Config n d × ℝ ↦ starRingEnd ℂ (f₁ q.1))
        ((prodMeasure ρ).prod (volume.restrict S)) :=
      (Complex.continuous_conj.comp hf₁_cont).measurable.comp measurable_fst |>.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun q : Config n d × ℝ ↦ shiftedHat τhat b q.2)
        ((prodMeasure ρ).prod (volume.restrict S)) :=
      (integrableOn_shiftedHat hint b).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    exact h1.mul (h2.mul hψ_cont.aestronglyMeasurable)
  have hG_int : Integrable (Function.uncurry G) ((prodMeasure ρ).prod (volume.restrict S)) := by
    have hbd : Integrable (fun q : Config n d × ℝ ↦ (Nat.factorial n : ℝ) * ‖τhat q.2‖)
        ((prodMeasure ρ).prod (volume.restrict S)) :=
      ((integrable_const (1 : ℝ)).mul_prod (hint.norm.const_mul (Nat.factorial n : ℝ))).congr
        (ae_of_all _ fun _ ↦ by simp only [one_mul])
    refine hbd.mono' hG_meas (ae_of_all _ fun q ↦ ?_)
    simp only [Function.uncurry, G, norm_mul, Complex.norm_conj, norm_shiftedHat]
    have h1 : ‖f₁ q.1‖ ≤ Real.sqrt (Nat.factorial n : ℝ) := norm_antisym_expNeuron_le v 0 q.1
    have h2 : ‖antisym (expNeuron (q.2 • w) 0) q.1‖ ≤ Real.sqrt (Nat.factorial n : ℝ) :=
      norm_antisym_expNeuron_le (q.2 • w) 0 q.1
    calc ‖f₁ q.1‖ * (‖τhat q.2‖ * ‖antisym (expNeuron (q.2 • w) 0) q.1‖)
        ≤ Real.sqrt (Nat.factorial n : ℝ) * (‖τhat q.2‖ * Real.sqrt (Nat.factorial n : ℝ)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity)
            (Real.sqrt_nonneg _)
      _ = (Nat.factorial n : ℝ) * ‖τhat q.2‖ := by
          rw [mul_left_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]
  have hstep : (fun x : Config n d ↦
      starRingEnd ℂ (f₁ x) * antisym (singleNeuron (highPassOn τhat S) w b) x) =
      fun x ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ θ' in S, G x θ' := by
    ext x
    rw [antisym_singleNeuron_highPassOn hint w b x, mul_left_comm, ← integral_const_mul]
  rw [rhoInner_def]
  change ∫ x : Config n d, starRingEnd ℂ (f₁ x) *
      antisym (singleNeuron (highPassOn τhat S) w b) x ∂(prodMeasure ρ) = _
  rw [hstep, integral_const_mul, integral_integral_swap hG_int]
  congr 1
  refine setIntegral_congr_fun hS fun θ' _ ↦ ?_
  calc ∫ x : Config n d, G x θ' ∂(prodMeasure ρ)
      = ∫ x : Config n d, shiftedHat τhat b θ' *
          (starRingEnd ℂ (f₁ x) * antisym (expNeuron (θ' • w) 0) x) ∂(prodMeasure ρ) :=
        integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [G]; ring)
    _ = shiftedHat τhat b θ' *
          rhoInner ρ (antisym (expNeuron v 0)) (antisym (expNeuron (θ' • w) 0)) :=
        integral_const_mul _ _
    _ = shiftedHat τhat b θ' * overlapKernel ρ v (θ' • w) := by
        rw [rhoInner_antisym_expNeuron_zero]

private lemma rhoInner_highPassOn_antisym_expNeuron {n d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {τhat : ℝ → ℂ} {S : Set ℝ} (hS : MeasurableSet S) (hint : IntegrableOn τhat S)
    (v w : Config n d) (b : ℝ) :
    rhoInner ρ (antisym (singleNeuron (highPassOn τhat S) w b)) (antisym (expNeuron v 0)) =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ θ in S, starRingEnd ℂ (shiftedHat τhat b θ) * overlapKernel ρ (θ • w) v := by
  have h := congrArg (starRingEnd ℂ) (rhoInner_antisym_expNeuron_highPassOn ρ hS hint v w b)
  rw [rhoInner_conj_symm, map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj] at h
  refine h.trans ?_
  congr 1
  refine setIntegral_congr_fun hS fun θ _ ↦ ?_
  rw [map_mul, overlapKernel_conj_symm]

private lemma rhoInner_finset_sum_left {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    {ι : Type*} (s : Finset ι) (f : ι → Config n d → ℂ) (g : Config n d → ℂ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 (prodMeasure ρ)) (hg : MemLp g 2 (prodMeasure ρ)) :
    rhoInner ρ (fun x ↦ ∑ i ∈ s, f i x) g = ∑ i ∈ s, rhoInner ρ (f i) g := by
  rw [rhoInner_def]
  have hint : ∀ i ∈ s, Integrable (fun x ↦ starRingEnd ℂ (f i x) * g x) (prodMeasure ρ) :=
    fun i hi ↦ (hf i hi).star.integrable_mul hg
  rw [show (fun x ↦ starRingEnd ℂ (∑ i ∈ s, f i x) * g x) =
      fun x ↦ ∑ i ∈ s, starRingEnd ℂ (f i x) * g x from by
    ext x; rw [map_sum, Finset.sum_mul]]
  rw [integral_finsetSum s hint]
  rfl

private lemma rhoInner_finset_sum_right {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    {ι : Type*} (s : Finset ι) (f : Config n d → ℂ) (g : ι → Config n d → ℂ)
    (hf : MemLp f 2 (prodMeasure ρ)) (hg : ∀ i ∈ s, MemLp (g i) 2 (prodMeasure ρ)) :
    rhoInner ρ f (fun x ↦ ∑ i ∈ s, g i x) = ∑ i ∈ s, rhoInner ρ f (g i) := by
  rw [rhoInner_def]
  have hint : ∀ i ∈ s, Integrable (fun x ↦ starRingEnd ℂ (f x) * g i x) (prodMeasure ρ) :=
    fun i hi ↦ hf.star.integrable_mul (hg i hi)
  rw [show (fun x ↦ starRingEnd ℂ (f x) * ∑ i ∈ s, g i x) =
      fun x ↦ ∑ i ∈ s, starRingEnd ℂ (f x) * g i x from by
    ext x; rw [Finset.mul_sum]]
  rw [integral_finsetSum s hint]
  rfl

private lemma continuous_overlapLine {n d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (w : Config n d) :
    Continuous (fun p : ℝ × ℝ ↦ overlapLine ρ w p.1 p.2) := by
  simp_rw [overlapLine_def]
  exact continuous_overlapKernel_smul ρ w w

private lemma integrableOn_shiftedHat_prod_of_bound {τhat : ℝ → ℂ} {S : Set ℝ}
    (hint : IntegrableOn τhat S) (b : ℝ) {K : ℝ × ℝ → ℂ}
    (hKc : Continuous K) (hKb : ∀ p : ℝ × ℝ, ‖K p‖ ≤ 1) :
    IntegrableOn (fun u : ℝ × ℝ ↦
      starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 * K u) (S ×ˢ S) := by
  have hb := integrableOn_shiftedHat hint b
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  have hm1 : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ starRingEnd ℂ (shiftedHat τhat b u.1))
      ((volume.restrict S).prod (volume.restrict S)) :=
    (Complex.continuous_conj.comp_aestronglyMeasurable
      hb.aestronglyMeasurable).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hm2 : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ shiftedHat τhat b u.2)
      ((volume.restrict S).prod (volume.restrict S)) :=
    hb.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  refine (hb.norm.mul_prod hb.norm).mono' ((hm1.mul hm2).mul hKc.aestronglyMeasurable)
    (ae_of_all _ fun u ↦ ?_)
  simp only [norm_mul, Complex.norm_conj, norm_shiftedHat]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hKb u)

private lemma norm_overlapLine_square_diff_le {n d : ℕ} (w : Config n d)
    (θp θ θ' θq : ℝ) :
    ‖overlapLine (gaussEnv d) w θp θq + overlapLine (gaussEnv d) w θ θ' -
        overlapLine (gaussEnv d) w θp θ' - overlapLine (gaussEnv d) w θ θq‖ ≤
      2 * ((n : ℝ) ^ (3 / 2 : ℝ) * configNorm w / Real.sqrt (Real.exp 1)) * ‖θ - θp‖ := by
  let M : ℝ := (n : ℝ) ^ (3 / 2 : ℝ) * configNorm w / Real.sqrt (Real.exp 1)
  have h1 : ‖overlapLine (gaussEnv d) w θp θq - overlapLine (gaussEnv d) w θ θq‖ ≤
      M * ‖θp - θ‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun u ↦ overlapLine (gaussEnv d) w u θq)
      (fun u _ ↦ differentiable_overlapLine_gaussEnv_left w θq u)
      (fun u _ ↦ norm_deriv_overlapLine_gaussEnv_left_le w u θq)
      convex_univ (Set.mem_univ θ) (Set.mem_univ θp)
  have h2 : ‖overlapLine (gaussEnv d) w θ θ' - overlapLine (gaussEnv d) w θp θ'‖ ≤
      M * ‖θ - θp‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun u ↦ overlapLine (gaussEnv d) w u θ')
      (fun u _ ↦ differentiable_overlapLine_gaussEnv_left w θ' u)
      (fun u _ ↦ norm_deriv_overlapLine_gaussEnv_left_le w u θ')
      convex_univ (Set.mem_univ θp) (Set.mem_univ θ)
  rw [norm_sub_rev θp θ] at h1
  have hrewrite :
      overlapLine (gaussEnv d) w θp θq + overlapLine (gaussEnv d) w θ θ' -
          overlapLine (gaussEnv d) w θp θ' - overlapLine (gaussEnv d) w θ θq =
        (overlapLine (gaussEnv d) w θp θq - overlapLine (gaussEnv d) w θ θq) +
          (overlapLine (gaussEnv d) w θ θ' - overlapLine (gaussEnv d) w θp θ') := by
    ring
  rw [hrewrite]
  calc ‖(overlapLine (gaussEnv d) w θp θq - overlapLine (gaussEnv d) w θ θq) +
          (overlapLine (gaussEnv d) w θ θ' - overlapLine (gaussEnv d) w θp θ')‖
      ≤ ‖overlapLine (gaussEnv d) w θp θq - overlapLine (gaussEnv d) w θ θq‖ +
          ‖overlapLine (gaussEnv d) w θ θ' - overlapLine (gaussEnv d) w θp θ'‖ :=
        norm_add_le _ _
    _ ≤ M * ‖θ - θp‖ + M * ‖θ - θp‖ := add_le_add h1 h2
    _ = 2 * M * ‖θ - θp‖ := by ring

private lemma rhoNormSq_slaterSumSingle_sub_truncAntisym_eq {n d : ℕ}
    {τhat : ℝ → ℂ} {t T : ℝ} {N : ℕ} (ht : 0 ≤ t) (htT : t ≤ T) (hN : 0 < N)
    (hint : IntegrableOn τhat {θ : ℝ | t < |θ| ∧ |θ| ≤ T}) (w : Config n d) (b : ℝ) :
    ((rhoNormSq (gaussEnv d) (fun x ↦
        slaterSumSingle τhat t T N w b x - truncAntisym τhat t T w b x) : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∑ p : Bool × Fin N, ∑ q : Bool × Fin N,
        ∫ u : ℝ × ℝ in slaterInterval t T N p.1 p.2 ×ˢ slaterInterval t T N q.1 q.2,
          starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
            (overlapLine (gaussEnv d) w (slaterSamplePoint t T N p) (slaterSamplePoint t T N q) +
              overlapLine (gaussEnv d) w u.1 u.2 -
              overlapLine (gaussEnv d) w (slaterSamplePoint t T N p) u.2 -
              overlapLine (gaussEnv d) w u.1 (slaterSamplePoint t T N q)) := by
  let ρ := gaussEnv d
  let S : Set ℝ := {θ : ℝ | t < |θ| ∧ |θ| ≤ T}
  let I : Bool × Fin N → Set ℝ := fun p ↦ slaterInterval t T N p.1 p.2
  let θ_pt : Bool × Fin N → ℝ := slaterSamplePoint t T N
  let c : Bool × Fin N → ℂ := slaterCoeff τhat b t T N
  let e : Bool × Fin N → Config n d → ℂ := fun p ↦ antisym (expNeuron (θ_pt p • w) 0)
  let c2pi : ℂ := ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)
  let inv2pi : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hc2pi_sq : c2pi * c2pi = inv2pi := by
    dsimp only [c2pi, inv2pi]
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hI_meas : ∀ p : Bool × Fin N, MeasurableSet (I p) := fun p ↦
    measurableSet_slaterInterval t T N p.1 p.2
  have hI_disj : Pairwise (Function.onFun Disjoint I) := pairwise_disjoint_slaterInterval ht htT N
  have hI_union : (⋃ p : Bool × Fin N, I p) = S := iUnion_slaterInterval ht htT hN
  have hI_sub : ∀ p : Bool × Fin N, I p ⊆ S := fun p ↦ slaterInterval_subset ht htT hN p
  have hSw_eq : slaterSumSingle τhat t T N w b =
      fun x ↦ ∑ p : Bool × Fin N, (c2pi * c p) * e p x := by
    ext x
    rw [slaterSumSingle_apply, inv_sqrt_two_pi_mul_factorial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show e p x = ((Real.sqrt (Nat.factorial n : ℝ))⁻¹ : ℂ) *
        (Matrix.of fun i j ↦ Complex.exp (Complex.I * (θ_pt p : ℂ) * (⟪w i, x j⟫_ℝ : ℂ))).det
      from by
        dsimp only [e]
        rw [antisym_expNeuron_zero]
        have hmat :
            (Matrix.of fun i j ↦ Complex.exp (Complex.I * (⟪(θ_pt p • w) i, x j⟫_ℝ : ℂ))) =
              Matrix.of fun i j ↦
                Complex.exp (Complex.I * (θ_pt p : ℂ) * (⟪w i, x j⟫_ℝ : ℂ)) := by
          ext i j
          simp only [Matrix.of_apply, Pi.smul_apply, real_inner_smul_left, Complex.ofReal_mul,
            mul_assoc]
        rw [hmat]]
    dsimp only [c2pi, c]
    ring
  have he_mem : ∀ p : Bool × Fin N, MemLp (e p) 2 (prodMeasure ρ) := fun p ↦
    memLp_two_antisym ρ (memLp_expNeuron ρ (θ_pt p • w) 0)
  have hSw_mem : MemLp (slaterSumSingle τhat t T N w b) 2 (prodMeasure ρ) :=
    memLp_slaterSumSingle ρ τhat t T N w b
  have hα_mem : MemLp (truncAntisym τhat t T w b) 2 (prodMeasure ρ) :=
    memLp_truncAntisym ρ hint w b
  have hT1 : rhoInner ρ (slaterSumSingle τhat t T N w b) (slaterSumSingle τhat t T N w b) =
      inv2pi * ∑ p : Bool × Fin N, ∑ q : Bool × Fin N,
        ∫ u : ℝ × ℝ in I p ×ˢ I q,
          starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
            overlapLine ρ w (θ_pt p) (θ_pt q) := by
    rw [hSw_eq, rhoInner_finset_sum_left ρ Finset.univ _ _ (fun p _ ↦ (he_mem p).const_mul _)
      (memLp_finsetSum Finset.univ fun q _ ↦ (he_mem q).const_mul _)]
    have hc_prod : ∀ p q : Bool × Fin N,
        starRingEnd ℂ (c2pi * c p) * ((c2pi * c q) * overlapLine ρ w (θ_pt p) (θ_pt q)) =
          inv2pi * ∫ u : ℝ × ℝ in I p ×ˢ I q,
            starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
              overlapLine ρ w (θ_pt p) (θ_pt q) := by
      intro p q
      have hconj : starRingEnd ℂ (c p) = ∫ u₁ in I p, starRingEnd ℂ (shiftedHat τhat b u₁) :=
        (integral_conj).symm
      have hpm : starRingEnd ℂ (c p) * c q =
          ∫ u : ℝ × ℝ in I p ×ˢ I q,
            starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 := by
        rw [hconj, show c q = ∫ u₂ in I q, shiftedHat τhat b u₂ from rfl,
          Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
        exact (integral_prod_mul (fun u₁ ↦ starRingEnd ℂ (shiftedHat τhat b u₁))
          (fun u₂ ↦ shiftedHat τhat b u₂)).symm
      rw [integral_mul_const, ← hpm, map_mul, show starRingEnd ℂ c2pi = c2pi from by
        dsimp only [c2pi]; rw [map_inv₀, Complex.conj_ofReal]]
      calc (c2pi * starRingEnd ℂ (c p)) * ((c2pi * c q) * overlapLine ρ w (θ_pt p) (θ_pt q))
          = (c2pi * c2pi) * (starRingEnd ℂ (c p) * c q * overlapLine ρ w (θ_pt p) (θ_pt q)) := by
            ring
        _ = inv2pi * _ := by rw [hc2pi_sq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [rhoInner_finset_sum_right ρ Finset.univ _ _ ((he_mem p).const_mul _)
      (fun q _ ↦ (he_mem q).const_mul _)]
    dsimp only [e]
    simp_rw [rhoInner_smul_left, rhoInner_smul_right,
      rhoInner_antisym_expNeuron_zero, ← overlapLine_def, hc_prod]
    rw [Finset.mul_sum]
  have hT2 : rhoInner ρ (slaterSumSingle τhat t T N w b) (truncAntisym τhat t T w b) =
      inv2pi * ∑ p : Bool × Fin N, ∑ q : Bool × Fin N,
        ∫ u : ℝ × ℝ in I p ×ˢ I q,
          starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
            overlapLine ρ w (θ_pt p) u.2 := by
    rw [hSw_eq, rhoInner_finset_sum_left ρ Finset.univ _ _ (fun p _ ↦ (he_mem p).const_mul _)
      hα_mem]
    have hterm : ∀ p : Bool × Fin N,
        rhoInner ρ (fun x ↦ (c2pi * c p) * e p x) (truncAntisym τhat t T w b) =
          inv2pi * ∑ q : Bool × Fin N,
            ∫ u : ℝ × ℝ in I p ×ˢ I q,
              starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
                overlapLine ρ w (θ_pt p) u.2 := by
      intro p
      rw [rhoInner_smul_left, truncAntisym_eq_antisym_highPassOn hint w b]
      change starRingEnd ℂ (c2pi * c p) *
          rhoInner ρ (e p) (antisym (singleNeuron (highPassOn τhat S) w b)) = _
      rw [rhoInner_antisym_expNeuron_highPassOn ρ hS_meas hint (θ_pt p • w) w b]
      have hsplit_q :
          (∫ θ' in S, shiftedHat τhat b θ' * overlapKernel ρ (θ_pt p • w) (θ' • w)) =
            ∑ q : Bool × Fin N,
              ∫ u₂ in I q, shiftedHat τhat b u₂ * overlapLine ρ w (θ_pt p) u₂ := by
        rw [← hI_union]
        exact integral_iUnion_fintype hI_meas hI_disj fun q ↦
          (integrableOn_shiftedHat_mul_overlapLine ρ hint b w (θ_pt p)).mono_set (hI_sub q)
      rw [hsplit_q, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_mul, show starRingEnd ℂ c2pi = c2pi from by
        dsimp only [c2pi]; rw [map_inv₀, Complex.conj_ofReal]]
      have hconj : starRingEnd ℂ (c p) = ∫ u₁ in I p, starRingEnd ℂ (shiftedHat τhat b u₁) :=
        (integral_conj).symm
      have hpm :
          starRingEnd ℂ (c p) *
              (∫ u₂ in I q, shiftedHat τhat b u₂ * overlapLine ρ w (θ_pt p) u₂) =
            ∫ u : ℝ × ℝ in I p ×ˢ I q,
              starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
                overlapLine ρ w (θ_pt p) u.2 := by
        rw [hconj, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
        refine (integral_prod_mul (fun u₁ ↦ starRingEnd ℂ (shiftedHat τhat b u₁))
          (fun u₂ ↦ shiftedHat τhat b u₂ * overlapLine ρ w (θ_pt p) u₂)).symm.trans ?_
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        ring
      rw [← hpm]
      calc (c2pi * starRingEnd ℂ (c p)) *
            (c2pi * ∫ u₂ in I q, shiftedHat τhat b u₂ * overlapLine ρ w (θ_pt p) u₂)
          = (c2pi * c2pi) * (starRingEnd ℂ (c p) *
              ∫ u₂ in I q, shiftedHat τhat b u₂ * overlapLine ρ w (θ_pt p) u₂) := by ring
        _ = inv2pi * _ := by rw [hc2pi_sq]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ hterm p
  have hT2_conj :
      starRingEnd ℂ (rhoInner ρ (slaterSumSingle τhat t T N w b) (truncAntisym τhat t T w b)) =
        inv2pi * ∑ p : Bool × Fin N, ∑ q : Bool × Fin N,
          ∫ u : ℝ × ℝ in I p ×ˢ I q,
            starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
              overlapLine ρ w u.1 (θ_pt q) := by
    rw [hT2, map_mul, show starRingEnd ℂ inv2pi = inv2pi from by
      dsimp only [inv2pi]; rw [Complex.conj_ofReal]]
    congr 1
    rw [map_sum]
    simp_rw [map_sum, ← integral_conj]
    have hswap : ∀ p q : Bool × Fin N,
        (∫ u : ℝ × ℝ in I p ×ˢ I q,
          starRingEnd ℂ (starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
            overlapLine ρ w (θ_pt p) u.2)) =
          ∫ v : ℝ × ℝ in I q ×ˢ I p,
            starRingEnd ℂ (shiftedHat τhat b v.1) * shiftedHat τhat b v.2 *
              overlapLine ρ w v.1 (θ_pt p) := by
      intro p q
      have h1 :
          (∫ u : ℝ × ℝ in I p ×ˢ I q,
            starRingEnd ℂ (starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
              overlapLine ρ w (θ_pt p) u.2)) =
            ∫ u : ℝ × ℝ in I p ×ˢ I q,
              starRingEnd ℂ (shiftedHat τhat b u.2) * shiftedHat τhat b u.1 *
                overlapLine ρ w u.2 (θ_pt p) := by
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        simp only [map_mul, Complex.conj_conj, overlapLine_conj_symm]
        ring
      rw [h1, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, ← Measure.prod_restrict]
      exact (Measure.measurePreserving_swap (μ := volume.restrict (I p))
        (ν := volume.restrict (I q))).integral_comp' (f := MeasurableEquiv.prodComm)
        (fun v : ℝ × ℝ ↦ starRingEnd ℂ (shiftedHat τhat b v.1) * shiftedHat τhat b v.2 *
          overlapLine ρ w v.1 (θ_pt p))
    simp_rw [hswap]
    exact Finset.sum_comm
  have hT3 : rhoInner ρ (truncAntisym τhat t T w b) (truncAntisym τhat t T w b) =
      inv2pi * ∑ p : Bool × Fin N, ∑ q : Bool × Fin N,
        ∫ u : ℝ × ℝ in I p ×ˢ I q,
          starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
            overlapLine ρ w u.1 u.2 := by
    rw [truncAntisym_eq_antisym_highPassOn hint w b,
      rhoInner_antisym_singleNeuron_highPassOn ρ hS_meas hS_meas hint hint w w b b]
    congr 1
    have hSS_union : (⋃ r : (Bool × Fin N) × (Bool × Fin N), I r.1 ×ˢ I r.2) = S ×ˢ S := by
      ext ⟨u₁, u₂⟩
      simp only [Set.mem_iUnion, Set.mem_prod, ← hI_union]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨⟨r.1, hr.1⟩, ⟨r.2, hr.2⟩⟩,
        fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ⟨(p, q), hp, hq⟩⟩
    have hSS_meas : ∀ r : (Bool × Fin N) × (Bool × Fin N), MeasurableSet (I r.1 ×ˢ I r.2) :=
      fun r ↦ (hI_meas r.1).prod (hI_meas r.2)
    have hSS_disj :
        Pairwise (Function.onFun Disjoint fun r : (Bool × Fin N) × (Bool × Fin N) ↦
          I r.1 ×ˢ I r.2) := by
      intro r₁ r₂ hr
      rw [Function.onFun, Set.disjoint_left]
      intro u hu₁ hu₂
      by_cases h1 : r₁.1 = r₂.1
      · have h2 : r₁.2 ≠ r₂.2 := fun h2 ↦ hr (Prod.ext h1 h2)
        exact Set.disjoint_left.mp (hI_disj h2) hu₁.2 hu₂.2
      · exact Set.disjoint_left.mp (hI_disj h1) hu₁.1 hu₂.1
    have hK_int : IntegrableOn (fun u : ℝ × ℝ ↦
        starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
          overlapLine ρ w u.1 u.2) (S ×ˢ S) :=
      integrableOn_shiftedHat_prod_of_bound hint b (continuous_overlapLine ρ w)
        (fun u ↦ norm_overlapLine_le_one ρ w u.1 u.2)
    simp_rw [← overlapLine_def]
    rw [← hSS_union, integral_iUnion_fintype hSS_meas hSS_disj fun r ↦
      hK_int.mono_set (hSS_union ▸
        Set.subset_iUnion (fun s : (Bool × Fin N) × (Bool × Fin N) ↦ I s.1 ×ˢ I s.2) r),
      Fintype.sum_prod_type]
  have hint_pq : ∀ p q : Bool × Fin N,
      IntegrableOn (fun u : ℝ × ℝ ↦
        starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
          overlapLine ρ w (θ_pt p) (θ_pt q)) (I p ×ˢ I q) ∧
      IntegrableOn (fun u : ℝ × ℝ ↦
        starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
          overlapLine ρ w u.1 u.2) (I p ×ˢ I q) ∧
      IntegrableOn (fun u : ℝ × ℝ ↦
        starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
          overlapLine ρ w (θ_pt p) u.2) (I p ×ˢ I q) ∧
      IntegrableOn (fun u : ℝ × ℝ ↦
        starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
          overlapLine ρ w u.1 (θ_pt q)) (I p ×ˢ I q) := by
    intro p q
    have hsub : I p ×ˢ I q ⊆ S ×ˢ S := Set.prod_mono (hI_sub p) (hI_sub q)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (integrableOn_shiftedHat_prod_of_bound hint b continuous_const
        (fun _ ↦ norm_overlapLine_le_one ρ w (θ_pt p) (θ_pt q))).mono_set hsub
    · exact (integrableOn_shiftedHat_prod_of_bound hint b (continuous_overlapLine ρ w)
        (fun u ↦ norm_overlapLine_le_one ρ w u.1 u.2)).mono_set hsub
    · have hc : Continuous (fun u : ℝ × ℝ ↦ overlapLine ρ w (θ_pt p) u.2) := by
        have hpair : Continuous (fun u : ℝ × ℝ ↦ (θ_pt p, u.2)) :=
          continuous_const.prodMk continuous_snd
        simpa only [Function.comp_def] using (continuous_overlapLine ρ w).comp hpair
      exact (integrableOn_shiftedHat_prod_of_bound hint b hc
        (fun u ↦ norm_overlapLine_le_one ρ w (θ_pt p) u.2)).mono_set hsub
    · have hc : Continuous (fun u : ℝ × ℝ ↦ overlapLine ρ w u.1 (θ_pt q)) := by
        have hpair : Continuous (fun u : ℝ × ℝ ↦ (u.1, θ_pt q)) :=
          continuous_fst.prodMk continuous_const
        simpa only [Function.comp_def] using (continuous_overlapLine ρ w).comp hpair
      exact (integrableOn_shiftedHat_prod_of_bound hint b hc
        (fun u ↦ norm_overlapLine_le_one ρ w u.1 (θ_pt q))).mono_set hsub
  have hsub_eq := rhoNormSq_sub ρ hSw_mem hα_mem
  have hcast :
      ((rhoNormSq ρ (fun x ↦
          slaterSumSingle τhat t T N w b x - truncAntisym τhat t T w b x) : ℝ) : ℂ) =
        rhoInner ρ (slaterSumSingle τhat t T N w b) (slaterSumSingle τhat t T N w b) -
          (rhoInner ρ (slaterSumSingle τhat t T N w b) (truncAntisym τhat t T w b) +
            starRingEnd ℂ
              (rhoInner ρ (slaterSumSingle τhat t T N w b) (truncAntisym τhat t T w b))) +
          rhoInner ρ (truncAntisym τhat t T w b) (truncAntisym τhat t T w b) := by
    rw [hsub_eq, rhoInner_self_eq_ofReal_rhoNormSq, rhoInner_self_eq_ofReal_rhoNormSq,
      Complex.add_conj]
    push_cast
    ring
  rw [hcast, hT1, hT2_conj, hT2, hT3]
  rw [← mul_add, ← mul_sub, ← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨hi1, hi2, hi3, hi4⟩ := hint_pq p q
  symm
  calc (∫ u : ℝ × ℝ in I p ×ˢ I q,
          starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
            (overlapLine ρ w (θ_pt p) (θ_pt q) + overlapLine ρ w u.1 u.2 -
              overlapLine ρ w (θ_pt p) u.2 - overlapLine ρ w u.1 (θ_pt q)))
      = ∫ u : ℝ × ℝ in I p ×ˢ I q,
          ((starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
              overlapLine ρ w (θ_pt p) (θ_pt q) -
            (starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
              overlapLine ρ w (θ_pt p) u.2 +
            starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
              overlapLine ρ w u.1 (θ_pt q))) +
            starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
              overlapLine ρ w u.1 u.2) :=
        integral_congr_ae (ae_of_all _ fun u ↦ by ring)
    _ = (∫ u : ℝ × ℝ in I p ×ˢ I q,
          starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
            overlapLine ρ w (θ_pt p) (θ_pt q) -
          (starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
            overlapLine ρ w (θ_pt p) u.2 +
          starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
            overlapLine ρ w u.1 (θ_pt q))) +
          ∫ u : ℝ × ℝ in I p ×ˢ I q,
            starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
              overlapLine ρ w u.1 u.2 :=
        integral_add (hi1.sub (hi3.add hi4)) hi2
    _ = ((∫ u : ℝ × ℝ in I p ×ˢ I q,
            starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
              overlapLine ρ w (θ_pt p) (θ_pt q)) -
          ∫ u : ℝ × ℝ in I p ×ˢ I q,
            starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
              overlapLine ρ w (θ_pt p) u.2 +
            starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
              overlapLine ρ w u.1 (θ_pt q)) +
          ∫ u : ℝ × ℝ in I p ×ˢ I q,
            starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
              overlapLine ρ w u.1 u.2 := by
        congr 1
        exact integral_sub hi1 (hi3.add hi4)
    _ = _ := by rw [integral_add hi3 hi4]

/-- Discretization error bound for the even-grid Slater determinant sum (`lem:discerror`). -/
theorem rhoNormSq_slaterSumSingle_sub_truncAntisym_le {n d : ℕ}
    {τhat : ℝ → ℂ} {t T : ℝ} {N : ℕ} (ht : 0 ≤ t) (htT : t ≤ T) (hN : 0 < N)
    (hint : IntegrableOn τhat {θ : ℝ | t < |θ| ∧ |θ| ≤ T}) (w : Config n d) (b : ℝ) :
    rhoNormSq (gaussEnv d) (fun x ↦
        slaterSumSingle τhat t T N w b x - truncAntisym τhat t T w b x) ≤
      (2 / Real.pi) * (T / (N : ℝ)) *
        ((n : ℝ) ^ (3 / 2 : ℝ) * configNorm w / Real.sqrt (Real.exp 1)) *
        (∫ θ in {θ : ℝ | t < |θ| ∧ |θ| ≤ T}, ‖τhat θ‖) ^ 2 := by
  let S : Set ℝ := {θ : ℝ | t < |θ| ∧ |θ| ≤ T}
  let I : Bool × Fin N → Set ℝ := fun p ↦ slaterInterval t T N p.1 p.2
  let θ_pt : Bool × Fin N → ℝ := slaterSamplePoint t T N
  let M : ℝ := (n : ℝ) ^ (3 / 2 : ℝ) * configNorm w / Real.sqrt (Real.exp 1)
  have hI_meas : ∀ p : Bool × Fin N, MeasurableSet (I p) := fun p ↦
    measurableSet_slaterInterval t T N p.1 p.2
  have hI_disj : Pairwise (Function.onFun Disjoint I) := pairwise_disjoint_slaterInterval ht htT N
  have hI_union : (⋃ p : Bool × Fin N, I p) = S := iUnion_slaterInterval ht htT hN
  have hI_sub : ∀ p : Bool × Fin N, I p ⊆ S := fun p ↦ slaterInterval_subset ht htT hN p
  let F : Bool × Fin N → Bool × Fin N → ℝ × ℝ → ℂ := fun p q u ↦
    starRingEnd ℂ (shiftedHat τhat b u.1) * shiftedHat τhat b u.2 *
      (overlapLine (gaussEnv d) w (θ_pt p) (θ_pt q) + overlapLine (gaussEnv d) w u.1 u.2 -
        overlapLine (gaussEnv d) w (θ_pt p) u.2 - overlapLine (gaussEnv d) w u.1 (θ_pt q))
  have hF_int : ∀ p q : Bool × Fin N, IntegrableOn (F p q) (I p ×ˢ I q) := by
    intro p q
    have hcont : Continuous (fun u : ℝ × ℝ ↦
        overlapLine (gaussEnv d) w (θ_pt p) (θ_pt q) + overlapLine (gaussEnv d) w u.1 u.2 -
          overlapLine (gaussEnv d) w (θ_pt p) u.2 -
          overlapLine (gaussEnv d) w u.1 (θ_pt q)) := by
      have h12 := continuous_overlapLine (gaussEnv d) w
      have h2 : Continuous (fun u : ℝ × ℝ ↦ overlapLine (gaussEnv d) w (θ_pt p) u.2) := by
        have hp : Continuous (fun u : ℝ × ℝ ↦ (θ_pt p, u.2)) :=
          continuous_const.prodMk continuous_snd
        simpa only [Function.comp_def] using h12.comp hp
      have h3 : Continuous (fun u : ℝ × ℝ ↦ overlapLine (gaussEnv d) w u.1 (θ_pt q)) := by
        have hp : Continuous (fun u : ℝ × ℝ ↦ (u.1, θ_pt q)) :=
          continuous_fst.prodMk continuous_const
        simpa only [Function.comp_def] using h12.comp hp
      exact ((continuous_const.add h12).sub h2).sub h3
    have hb := integrableOn_shiftedHat hint b
    have hmeas : AEStronglyMeasurable (F p q) (volume.restrict (I p ×ˢ I q)) := by
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
      have hm1 : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ starRingEnd ℂ (shiftedHat τhat b u.1))
          ((volume.restrict (I p)).prod (volume.restrict (I q))) :=
        (Complex.continuous_conj.comp_aestronglyMeasurable
          (hb.mono_set (hI_sub p)).aestronglyMeasurable).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
      have hm2 : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ shiftedHat τhat b u.2)
          ((volume.restrict (I p)).prod (volume.restrict (I q))) :=
        (hb.mono_set (hI_sub q)).aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      exact (hm1.mul hm2).mul hcont.aestronglyMeasurable
    have hdom : IntegrableOn (fun u : ℝ × ℝ ↦ (4 : ℝ) * (‖τhat u.1‖ * ‖τhat u.2‖))
        (I p ×ˢ I q) := by
      rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
      exact ((hint.mono_set (hI_sub p)).norm.mul_prod
        (hint.mono_set (hI_sub q)).norm).const_mul 4
    refine hdom.mono' hmeas (ae_of_all _ fun u ↦ ?_)
    simp only [F, norm_mul, Complex.norm_conj, norm_shiftedHat]
    have h4 :
        ‖overlapLine (gaussEnv d) w (θ_pt p) (θ_pt q) + overlapLine (gaussEnv d) w u.1 u.2 -
          overlapLine (gaussEnv d) w (θ_pt p) u.2 -
          overlapLine (gaussEnv d) w u.1 (θ_pt q)‖ ≤ 4 := by
      have hn := norm_overlapLine_le_one (gaussEnv d) w
      calc ‖overlapLine (gaussEnv d) w (θ_pt p) (θ_pt q) + overlapLine (gaussEnv d) w u.1 u.2 -
            overlapLine (gaussEnv d) w (θ_pt p) u.2 -
            overlapLine (gaussEnv d) w u.1 (θ_pt q)‖
          ≤ ‖overlapLine (gaussEnv d) w (θ_pt p) (θ_pt q) + overlapLine (gaussEnv d) w u.1 u.2 -
              overlapLine (gaussEnv d) w (θ_pt p) u.2‖ +
              ‖overlapLine (gaussEnv d) w u.1 (θ_pt q)‖ := norm_sub_le _ _
        _ ≤ (‖overlapLine (gaussEnv d) w (θ_pt p) (θ_pt q) +
              overlapLine (gaussEnv d) w u.1 u.2‖ +
              ‖overlapLine (gaussEnv d) w (θ_pt p) u.2‖) +
              ‖overlapLine (gaussEnv d) w u.1 (θ_pt q)‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ((‖overlapLine (gaussEnv d) w (θ_pt p) (θ_pt q)‖ +
              ‖overlapLine (gaussEnv d) w u.1 u.2‖) +
              ‖overlapLine (gaussEnv d) w (θ_pt p) u.2‖) +
              ‖overlapLine (gaussEnv d) w u.1 (θ_pt q)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ((1 + 1) + 1) + 1 := by
            gcongr <;> exact hn _ _
        _ = 4 := by norm_num
    calc ‖τhat u.1‖ * ‖τhat u.2‖ *
          ‖overlapLine (gaussEnv d) w (θ_pt p) (θ_pt q) + overlapLine (gaussEnv d) w u.1 u.2 -
            overlapLine (gaussEnv d) w (θ_pt p) u.2 -
            overlapLine (gaussEnv d) w u.1 (θ_pt q)‖
        ≤ ‖τhat u.1‖ * ‖τhat u.2‖ * 4 :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = 4 * (‖τhat u.1‖ * ‖τhat u.2‖) := by ring
  have hM_nn : 0 ≤ M := by
    dsimp only [M]
    have hw : 0 ≤ configNorm w := by rw [configNorm_def]; exact Real.sqrt_nonneg _
    positivity
  have hterm_bd : ∀ p q : Bool × Fin N,
      ‖∫ u : ℝ × ℝ in I p ×ˢ I q, F p q u‖ ≤
        ((T - t) / (N : ℝ)) * M *
          ((∫ u₁ in I p, ‖τhat u₁‖) * (∫ u₂ in I q, ‖τhat u₂‖)) := by
    intro p q
    have hprod_int : IntegrableOn (fun u : ℝ × ℝ ↦ ‖τhat u.1‖ * ‖τhat u.2‖) (I p ×ˢ I q) := by
      rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
      exact (hint.mono_set (hI_sub p)).norm.mul_prod (hint.mono_set (hI_sub q)).norm
    have hprod_eq : (∫ u : ℝ × ℝ in I p ×ˢ I q, ‖τhat u.1‖ * ‖τhat u.2‖) =
        (∫ u₁ in I p, ‖τhat u₁‖) * (∫ u₂ in I q, ‖τhat u₂‖) := by
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
      exact integral_prod_mul (fun u₁ ↦ ‖τhat u₁‖) (fun u₂ ↦ ‖τhat u₂‖)
    calc ‖∫ u : ℝ × ℝ in I p ×ˢ I q, F p q u‖
        ≤ ∫ u : ℝ × ℝ in I p ×ˢ I q, ‖F p q u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ × ℝ in I p ×ˢ I q,
            ((T - t) / (N : ℝ)) * M * (‖τhat u.1‖ * ‖τhat u.2‖) := by
          refine setIntegral_mono_on (hF_int p q).norm (hprod_int.const_mul _)
            ((hI_meas p).prod (hI_meas q)) fun u hu ↦ ?_
          simp only [F, norm_mul, Complex.norm_conj, norm_shiftedHat]
          have hdist : ‖u.1 - θ_pt p‖ ≤ ((T - t) / (N : ℝ)) / 2 := by
            rw [norm_sub_rev]
            exact dist_slaterSamplePoint_le htT N p hu.1
          have hsq := norm_overlapLine_square_diff_le w (θ_pt p) u.1 u.2 (θ_pt q)
          have h2M : 2 * M * ‖u.1 - θ_pt p‖ ≤ ((T - t) / (N : ℝ)) * M := by
            calc 2 * M * ‖u.1 - θ_pt p‖
                ≤ 2 * M * (((T - t) / (N : ℝ)) / 2) := by gcongr
              _ = ((T - t) / (N : ℝ)) * M := by ring
          calc ‖τhat u.1‖ * ‖τhat u.2‖ *
                ‖overlapLine (gaussEnv d) w (θ_pt p) (θ_pt q) +
                  overlapLine (gaussEnv d) w u.1 u.2 -
                  overlapLine (gaussEnv d) w (θ_pt p) u.2 -
                  overlapLine (gaussEnv d) w u.1 (θ_pt q)‖
              ≤ ‖τhat u.1‖ * ‖τhat u.2‖ * (2 * M * ‖u.1 - θ_pt p‖) :=
                mul_le_mul_of_nonneg_left hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ ≤ ‖τhat u.1‖ * ‖τhat u.2‖ * (((T - t) / (N : ℝ)) * M) :=
                mul_le_mul_of_nonneg_left h2M (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = ((T - t) / (N : ℝ)) * M * (‖τhat u.1‖ * ‖τhat u.2‖) := by ring
      _ = ((T - t) / (N : ℝ)) * M *
            ((∫ u₁ in I p, ‖τhat u₁‖) * (∫ u₂ in I q, ‖τhat u₂‖)) := by
          rw [integral_const_mul, hprod_eq]
  have hsum_int : (∑ p : Bool × Fin N, ∫ u₁ in I p, ‖τhat u₁‖) = ∫ θ in S, ‖τhat θ‖ := by
    rw [← hI_union]
    exact (integral_iUnion_fintype hI_meas hI_disj
      fun p ↦ (hint.mono_set (hI_sub p)).norm).symm
  have heq := rhoNormSq_slaterSumSingle_sub_truncAntisym_eq ht htT hN hint w b
  have hnorm_eq :
      rhoNormSq (gaussEnv d) (fun x ↦
          slaterSumSingle τhat t T N w b x - truncAntisym τhat t T w b x) =
        (1 / (2 * Real.pi)) *
          ‖∑ p : Bool × Fin N, ∑ q : Bool × Fin N, ∫ u : ℝ × ℝ in I p ×ˢ I q, F p q u‖ := by
    have h1 := congrArg norm heq
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rhoNormSq_nonneg _ _),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    exact h1
  have hsharp :
      rhoNormSq (gaussEnv d) (fun x ↦
          slaterSumSingle τhat t T N w b x - truncAntisym τhat t T w b x) ≤
        (1 / (2 * Real.pi)) * ((T - t) / (N : ℝ)) * M * (∫ θ in S, ‖τhat θ‖) ^ 2 := by
    rw [hnorm_eq]
    calc (1 / (2 * Real.pi)) *
          ‖∑ p : Bool × Fin N, ∑ q : Bool × Fin N, ∫ u : ℝ × ℝ in I p ×ˢ I q, F p q u‖
        ≤ (1 / (2 * Real.pi)) *
            ∑ p : Bool × Fin N, ∑ q : Bool × Fin N, ‖∫ u : ℝ × ℝ in I p ×ˢ I q, F p q u‖ := by
          gcongr
          refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
          exact norm_sum_le Finset.univ _
      _ ≤ (1 / (2 * Real.pi)) * ∑ p : Bool × Fin N, ∑ q : Bool × Fin N,
            ((T - t) / (N : ℝ)) * M * ((∫ u₁ in I p, ‖τhat u₁‖) * (∫ u₂ in I q, ‖τhat u₂‖)) := by
          gcongr with p _ q _
          exact hterm_bd p q
      _ = (1 / (2 * Real.pi)) * ((T - t) / (N : ℝ)) * M *
            ∑ p : Bool × Fin N, ∑ q : Bool × Fin N,
              (∫ u₁ in I p, ‖τhat u₁‖) * (∫ u₂ in I q, ‖τhat u₂‖) := by
          simp_rw [← Finset.mul_sum]; ring
      _ = (1 / (2 * Real.pi)) * ((T - t) / (N : ℝ)) * M * (∫ θ in S, ‖τhat θ‖) ^ 2 := by
          rw [← Finset.sum_mul_sum, hsum_int, sq]
  have hc_le : (1 / (2 * Real.pi) : ℝ) ≤ 2 / Real.pi := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_le_div_iff₀ (by positivity) hpi]
    linarith
  have hT_le : (T - t) / (N : ℝ) ≤ T / (N : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  have hTt_nn : 0 ≤ (T - t) / (N : ℝ) := div_nonneg (sub_nonneg.mpr htT) (Nat.cast_nonneg N)
  refine hsharp.trans ?_
  gcongr

/-- Discretization error bound with `∫_{1 < |θ|} ‖τ̂(θ)‖ dθ` when `1 ≤ t` (`lem:discerror`). -/
theorem rhoNormSq_slaterSumSingle_sub_truncAntisym_le_of_pos {n d : ℕ}
    {τhat : ℝ → ℂ} {t T : ℝ} {N : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (hN : 0 < N)
    (hint : IntegrableOn τhat {θ : ℝ | 1 < |θ|}) (w : Config n d) (b : ℝ) :
    rhoNormSq (gaussEnv d) (fun x ↦
        slaterSumSingle τhat t T N w b x - truncAntisym τhat t T w b x) ≤
      (2 / Real.pi) * (T / (N : ℝ)) *
        ((n : ℝ) ^ (3 / 2 : ℝ) * configNorm w / Real.sqrt (Real.exp 1)) *
        (∫ θ in {θ : ℝ | 1 < |θ|}, ‖τhat θ‖) ^ 2 := by
  have hsub : {θ : ℝ | t < |θ| ∧ |θ| ≤ T} ⊆ {θ : ℝ | 1 < |θ|} := fun θ hθ ↦ lt_of_le_of_lt ht hθ.1
  have hint_tT : IntegrableOn τhat {θ : ℝ | t < |θ| ∧ |θ| ≤ T} := hint.mono_set hsub
  have hle := rhoNormSq_slaterSumSingle_sub_truncAntisym_le (by linarith) htT hN hint_tT w b
  have hint_le :
      ∫ θ in {θ : ℝ | t < |θ| ∧ |θ| ≤ T}, ‖τhat θ‖ ≤ ∫ θ in {θ : ℝ | 1 < |θ|}, ‖τhat θ‖ :=
    setIntegral_mono_set hint.norm (ae_of_all _ fun _ ↦ norm_nonneg _) hsub.eventuallySubset
  have hint_nn : 0 ≤ ∫ θ in {θ : ℝ | t < |θ| ∧ |θ| ≤ T}, ‖τhat θ‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hsq_le :
      (∫ θ in {θ : ℝ | t < |θ| ∧ |θ| ≤ T}, ‖τhat θ‖) ^ 2 ≤
        (∫ θ in {θ : ℝ | 1 < |θ|}, ‖τhat θ‖) ^ 2 :=
    pow_le_pow_left₀ hint_nn hint_le 2
  have hpre_nn :
      0 ≤ (2 / Real.pi) * (T / (N : ℝ)) *
        ((n : ℝ) ^ (3 / 2 : ℝ) * configNorm w / Real.sqrt (Real.exp 1)) := by
    have hT : 0 ≤ T := by linarith
    have hw : 0 ≤ configNorm w := by rw [configNorm_def]; exact Real.sqrt_nonneg _
    positivity
  exact hle.trans (mul_le_mul_of_nonneg_left hsq_le hpre_nn)

end DiscretizationError

end Papers.arxiv_2205_12250

end
