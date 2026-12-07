module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Rauh, Pradeep Kr. Banerjee,
   Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, "Continuity and Additivity Properties
   of Information Decompositions", arXiv:2204.10982 (v2), https://arxiv.org/abs/2204.10982.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2204_10982.BrojaAndDep
public import Papers.arxiv_2204_10982.Continuity

/-!
# Asymptotic Continuity of Entropy, Conditional Mutual Information, and `UI_BROJA`

Formalizes asymptotic continuity results from Section 3 of
`arXiv:2204.10982v2`:

- Asymptotic continuity of discrete Shannon entropy (`abs_entropy_sub_le`).
- Conditional entropy mixture bounds (`condEntropy_mix_bounds`) and asymptotic continuity of
  conditional mutual information (`abs_cmiSYZ_sub_le`, `abs_cmiSZY_sub_le`).
- Quantitative and asymptotic continuity of `UI_BROJA` (`abs_uIYBROJA_sub_le_of_le`,
  `abs_uIZBROJA_sub_le_of_le`, `uIYBROJA_asymptotic_continuous`,
  `uIZBROJA_asymptotic_continuous`), formalizing Lemma 6.

## Source correspondence

- `CAD-PID.tex` (Section 3, ).

## Formalization Notes

- None in this module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

section OverlapAndConcavity

private lemma prob_mix_eq {α : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF α) (x : α) :
    prob (p.mix hab q) x = (a : ℝ) * prob p x + (b : ℝ) * prob q x := by
  rw [prob_def, PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ← prob_def, ← prob_def]

private lemma exists_overlap_mix {α : Type*} [Fintype α] (P P' : PMF α)
    (ht0 : 0 < pmfTVDist P P') (ht1 : pmfTVDist P P' < 1) :
    ∃ (a b : ℝ≥0) (hab : a + b = 1) (M₀ Q₁ Q₂ : PMF α),
      (a : ℝ) = 1 - pmfTVDist P P' ∧ (b : ℝ) = pmfTVDist P P' ∧
        M₀.mix hab Q₁ = P ∧ M₀.mix hab Q₂ = P' := by
  let t : ℝ := pmfTVDist P P'
  have h1t_pos : 0 < 1 - t := sub_pos.2 ht1
  have hmin_sum : ∑ x : α, min (prob P x) (prob P' x) = 1 - t := by
    have hpt : ∀ u v : ℝ, min u v = (u + v - |u - v|) / 2 := fun u v ↦ by
      rcases le_total u v with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring
    simp_rw [hpt, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, sum_prob_eq_one, ← pmfL1Dist_def]
    dsimp [t]; rw [pmfTVDist_def]; ring
  have hmax : ∀ u v : ℝ, max (u - v) 0 = u - min u v := fun u v ↦ by
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]
  let M₀ : PMF α := pmfOfReal (fun x ↦ min (prob P x) (prob P' x) / (1 - t))
    (fun x ↦ div_nonneg (le_min (prob_nonneg P x) (prob_nonneg P' x)) h1t_pos.le)
    (by rw [← Finset.sum_div, hmin_sum, div_self h1t_pos.ne'])
  let Q₁ : PMF α := pmfOfReal (fun x ↦ max (prob P x - prob P' x) 0 / t)
    (fun _ ↦ div_nonneg (le_max_right _ _) ht0.le) (by
      simp_rw [← Finset.sum_div, hmax, Finset.sum_sub_distrib, sum_prob_eq_one, hmin_sum]
      rw [show 1 - (1 - t) = t by ring, div_self ht0.ne'])
  let Q₂ : PMF α := pmfOfReal (fun x ↦ max (prob P' x - prob P x) 0 / t)
    (fun _ ↦ div_nonneg (le_max_right _ _) ht0.le) (by
      simp_rw [← Finset.sum_div, hmax, min_comm, Finset.sum_sub_distrib, sum_prob_eq_one,
        hmin_sum]
      rw [show 1 - (1 - t) = t by ring, div_self ht0.ne'])
  let a : ℝ≥0 := ⟨1 - t, h1t_pos.le⟩
  let b : ℝ≥0 := ⟨t, ht0.le⟩
  have hab : a + b = 1 := Subtype.ext (by change (1 - t) + t = 1; ring)
  refine ⟨a, b, hab, M₀, Q₁, Q₂, rfl, rfl, pmf_ext_prob fun x ↦ ?_, pmf_ext_prob fun x ↦ ?_⟩
  · rw [prob_mix_eq, prob_pmfOfReal, prob_pmfOfReal]
    change (1 - t) * (min (prob P x) (prob P' x) / (1 - t)) +
      t * (max (prob P x - prob P' x) 0 / t) = prob P x
    rw [mul_div_cancel₀ _ h1t_pos.ne', mul_div_cancel₀ _ ht0.ne', hmax]; ring
  · rw [prob_mix_eq, prob_pmfOfReal, prob_pmfOfReal]
    change (1 - t) * (min (prob P x) (prob P' x) / (1 - t)) +
      t * (max (prob P' x - prob P x) 0 / t) = prob P' x
    rw [mul_div_cancel₀ _ h1t_pos.ne', mul_div_cancel₀ _ ht0.ne', hmax, min_comm]; ring

private lemma lift_concavity_binEntropy {x t ε L c : ℝ} (hc : 0 ≤ c) (ht0 : 0 ≤ t)
    (htε : t ≤ ε) (hε1 : ε ≤ 1) (hx_t : x ≤ t * L + c * Real.binEntropy t) (hx_1 : x ≤ L) :
    x ≤ ε * L + c * Real.binEntropy ε := by
  rcases (htε.trans hε1).eq_or_lt with rfl | ht1
  · have hε_eq : ε = 1 := by linarith
    subst hε_eq; simpa [Real.binEntropy_one] using hx_1
  · have h1t : 0 < 1 - t := sub_pos.2 ht1
    let θ : ℝ := (ε - t) / (1 - t)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 htε) h1t.le
    have hθ1 : θ ≤ 1 := (div_le_one h1t).2 (sub_le_sub_right hε1 t)
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
    have hcomb : (1 - θ) * t + θ * 1 = ε := by dsimp [θ]; field_simp [h1t.ne']; ring
    have hbin := Real.strictConcave_binEntropy.concaveOn.2 ⟨ht0, ht1.le⟩
      ⟨zero_le_one, le_rfl⟩ h1θ hθ0 (by ring)
    simp only [smul_eq_mul, hcomb, Real.binEntropy_one, mul_zero, add_zero] at hbin
    have hmul1 := mul_le_mul_of_nonneg_left hx_t h1θ
    have hmul2 := mul_le_mul_of_nonneg_left hx_1 hθ0
    have hmul_c := mul_le_mul_of_nonneg_left hbin hc
    have hlin : (1 - θ) * (t * L + c * Real.binEntropy t) + θ * L =
        ε * L + c * ((1 - θ) * Real.binEntropy t) := by rw [← hcomb]; ring
    linarith

end OverlapAndConcavity

section EntropyAsymptoticContinuity

/-- Asymptotic continuity of discrete Shannon entropy with respect to total variation distance. -/
theorem abs_entropy_sub_le {α : Type*} [Fintype α] (P P' : PMF α) {ε : ℝ}
    (hε : pmfTVDist P P' ≤ ε) (hε1 : ε ≤ 1) :
    |entropy P - entropy P'| ≤ ε * Real.log (Fintype.card α) + Real.binEntropy ε := by
  let t : ℝ := pmfTVDist P P'
  have ht0 : 0 ≤ t := pmfTVDist_nonneg P P'
  have ht1 : t ≤ 1 := pmfTVDist_le_one P P'
  have hx1 : |entropy P - entropy P'| ≤ Real.log (Fintype.card α) :=
    abs_sub_le_iff.2 ⟨by linarith [entropy_nonneg P', entropy_le_log_card P],
      by linarith [entropy_nonneg P, entropy_le_log_card P']⟩
  have hxt : |entropy P - entropy P'| ≤ t * Real.log (Fintype.card α) + Real.binEntropy t := by
    rcases ht0.eq_or_lt with h0 | ht_pos
    · have hPP' : P = P' := pmfTVDist_eq_zero_iff.1 h0.symm
      subst hPP'; simp [t, ← h0]
    · rcases ht1.eq_or_lt with h1 | ht_lt
      · rw [h1, one_mul, Real.binEntropy_one, add_zero]; exact hx1
      · obtain ⟨a, b, hab, M₀, Q₁, Q₂, ha, hb, hP, hP'⟩ := exists_overlap_mix P P' ht_pos ht_lt
        have ha' : (a : ℝ) = 1 - t := ha
        have hb' : (b : ℝ) = t := hb
        have hP_lo : (1 - t) * entropy M₀ + t * entropy Q₁ ≤ entropy P := by
          rw [← hP, ← ha', ← hb']; exact add_mul_pmfShannonEntropyReal_le_mix hab M₀ Q₁
        have hP_hi : entropy P ≤ (1 - t) * entropy M₀ + t * entropy Q₁ + Real.binEntropy t := by
          rw [← hP, ← Real.binEntropy_one_sub t, ← ha', ← hb']
          exact pmfShannonEntropyReal_mix_le_add_binEntropy hab M₀ Q₁
        have hP'_lo : (1 - t) * entropy M₀ + t * entropy Q₂ ≤ entropy P' := by
          rw [← hP', ← ha', ← hb']; exact add_mul_pmfShannonEntropyReal_le_mix hab M₀ Q₂
        have hP'_hi : entropy P' ≤ (1 - t) * entropy M₀ + t * entropy Q₂ + Real.binEntropy t := by
          rw [← hP', ← Real.binEntropy_one_sub t, ← ha', ← hb']
          exact pmfShannonEntropyReal_mix_le_add_binEntropy hab M₀ Q₂
        have hQ_pos : t * (entropy Q₁ - entropy Q₂) ≤ t * Real.log (Fintype.card α) :=
          mul_le_mul_of_nonneg_left (by linarith [entropy_nonneg Q₂, entropy_le_log_card Q₁])
            ht_pos.le
        have hQ_neg : t * (entropy Q₂ - entropy Q₁) ≤ t * Real.log (Fintype.card α) :=
          mul_le_mul_of_nonneg_left (by linarith [entropy_nonneg Q₁, entropy_le_log_card Q₂])
            ht_pos.le
        exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  simpa only [one_mul] using
    lift_concavity_binEntropy zero_le_one ht0 hε hε1 (by simpa only [one_mul] using hxt) hx1

end EntropyAsymptoticContinuity

section CMIAsymptoticContinuity

private lemma condEntropy_mix_bounds_aux {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF (α × β)) :
    (a : ℝ) * condEntropy p + (b : ℝ) * condEntropy q ≤ condEntropy (p.mix hab q) ∧
      condEntropy (p.mix hab q) ≤
        (a : ℝ) * condEntropy p + (b : ℝ) * condEntropy q + Real.binEntropy (a : ℝ) := by
  have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  rcases eq_or_ne a 0 with rfl | ha0
  · have hb1 : b = 1 := by simpa using hab
    subst hb1
    rw [show p.mix hab q = q from pmf_ext_prob fun x ↦ by simp [prob_mix_eq]]
    simp only [NNReal.coe_zero, NNReal.coe_one, zero_mul, one_mul, zero_add, add_zero,
      Real.binEntropy_zero, le_refl, and_self]
  rcases eq_or_ne b 0 with rfl | hb0
  · have ha1 : a = 1 := by simpa using hab
    subst ha1
    rw [show p.mix hab q = p from pmf_ext_prob fun x ↦ by simp [prob_mix_eq]]
    simp only [NNReal.coe_zero, NNReal.coe_one, zero_mul, one_mul, add_zero,
      Real.binEntropy_one, le_refl, and_self]
  have ha_pos : 0 < (a : ℝ) := lt_of_le_of_ne a.2 (Ne.symm (NNReal.coe_ne_zero.2 ha0))
  have hb_pos : 0 < (b : ℝ) := lt_of_le_of_ne b.2 (Ne.symm (NNReal.coe_ne_zero.2 hb0))
  let wFun : (α × β) × Bool → ℝ := fun x ↦
    cond x.2 ((b : ℝ) * prob q x.1) ((a : ℝ) * prob p x.1)
  have hw_nn : ∀ x, 0 ≤ wFun x := fun ⟨z, bit⟩ ↦ by
    cases bit <;> [exact mul_nonneg a.2 (prob_nonneg p z); exact mul_nonneg b.2 (prob_nonneg q z)]
  have hw_sum : ∑ x : (α × β) × Bool, wFun x = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]
    change ∑ z : α × β, ((b : ℝ) * prob q z + (a : ℝ) * prob p z) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_prob_eq_one,
      sum_prob_eq_one]; linarith
  let W : PMF ((α × β) × Bool) := pmfOfReal wFun hw_nn hw_sum
  have hW_false (z : α × β) : prob W (z, false) = (a : ℝ) * prob p z := prob_pmfOfReal _ _ _ _
  have hW_true (z : α × β) : prob W (z, true) = (b : ℝ) * prob q z := prob_pmfOfReal _ _ _ _
  let U : (α × β) × Bool → α := fun x ↦ x.1.1
  let V : (α × β) × Bool → β := fun x ↦ x.1.2
  let B : (α × β) × Bool → Bool := fun x ↦ x.2
  have hU : AEMeasurable U W.toMeasure := (measurable_fst.comp measurable_fst).aemeasurable
  have hV : AEMeasurable V W.toMeasure := (measurable_snd.comp measurable_fst).aemeasurable
  have hB : AEMeasurable B W.toMeasure := measurable_snd.aemeasurable
  have hW_fst : W.map Prod.fst = p.mix hab q := pmf_ext_prob fun z ↦ by
    rw [prob_map_fst, Fintype.sum_bool, hW_false, hW_true, prob_mix_eq, add_comm]
  have hUV_eq : condEntropyRVReal U V W.toMeasure = condEntropy (p.mix hab q) := by
    rw [condEntropy_eq_condEntropyRVReal, ← hW_fst, condEntropyRVReal_def, condEntropyRVReal_def,
      ← PMF.toMeasure_map Prod.fst W measurable_fst,
      Measure.map_map (measurable_fst.prodMk measurable_snd) measurable_fst]; rfl
  have hB_ent : shannonEntropyRVReal B W.toMeasure = Real.binEntropy (a : ℝ) := by
    have hfalse : prob (W.map Prod.snd) false = (a : ℝ) := by
      rw [prob_map_snd]; simp_rw [hW_false, ← Finset.mul_sum, sum_prob_eq_one, mul_one]
    have htrue : prob (W.map Prod.snd) true = (b : ℝ) := by
      rw [prob_map_snd]; simp_rw [hW_true, ← Finset.mul_sum, sum_prob_eq_one, mul_one]
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map Prod.snd W measurable_snd,
      shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def]
    simp_rw [← prob_def]
    rw [Fintype.sum_bool, hfalse, htrue, show (b : ℝ) = 1 - (a : ℝ) by linarith,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
  have hUVB_eq : condEntropyRVReal U (fun ω ↦ (V ω, B ω)) W.toMeasure =
      (a : ℝ) * condEntropy p + (b : ℝ) * condEntropy q := by
    let e : (α × β) × Bool ≃ᵐ α × (β × Bool) := MeasurableEquiv.prodAssoc
    let ρ : Measure (α × (β × Bool)) := W.toMeasure.map e
    have hρ_def : condEntropyRVReal U (fun ω ↦ (V ω, B ω)) W.toMeasure = condEntropyReal ρ := rfl
    have hρ_sing (u : α) (v : β) (bit : Bool) :
        ρ.real {(u, (v, bit))} = prob W ((u, v), bit) := by
      have hpre : e ⁻¹' ({(u, (v, bit))} : Set (α × (β × Bool))) = {((u, v), bit)} := by
        ext ⟨⟨u', v'⟩, bit'⟩; simp [e, MeasurableEquiv.prodAssoc, Prod.ext_iff, and_assoc]
      rw [Measure.real, Measure.map_apply e.measurable (measurableSet_singleton _), hpre,
        ← Measure.real, prob_eq_toMeasure_real]
    let g : (α × β) × Bool → β × Bool := fun ω ↦ (ω.1.2, ω.2)
    have hg_meas : Measurable g := (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have hsnd : ρ.snd = (W.map g).toMeasure := by
      rw [Measure.snd, Measure.map_map measurable_snd e.measurable,
        ← PMF.toMeasure_map g W hg_meas]; rfl
    have hprob_g (v : β) (bit : Bool) : prob (W.map g) (v, bit) =
        cond bit ((b : ℝ) * prob (q.map Prod.snd) v) ((a : ℝ) * prob (p.map Prod.snd) v) := by
      classical
      rw [prob_map, Fintype.sum_prod_type]
      have hinner : ∀ z : α × β,
          (∑ x : Bool, if (v, bit) = g (z, x) then prob W (z, x) else 0) =
            if v = z.2 then prob W (z, bit) else 0 := fun z ↦ by
        rw [Fintype.sum_bool]; cases bit <;> simp [g, Prod.mk.injEq]
      simp_rw [hinner, Fintype.sum_prod_type]; rw [Finset.sum_comm]
      rw [Finset.sum_eq_single v (fun v' _ hv' ↦ Finset.sum_eq_zero fun u _ ↦ by
        simp [Ne.symm hv']) (by simp)]
      cases bit <;> simp [hW_false, hW_true, ← Finset.mul_sum, ← prob_map_snd]
    have hρ_snd_f (v : β) : ρ.snd.real {(v, false)} = (a : ℝ) * prob (p.map Prod.snd) v := by
      rw [hsnd, prob_eq_toMeasure_real, hprob_g v false]; rfl
    have hρ_snd_t (v : β) : ρ.snd.real {(v, true)} = (b : ℝ) * prob (q.map Prod.snd) v := by
      rw [hsnd, prob_eq_toMeasure_real, hprob_g v true]; rfl
    rw [hρ_def, condEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_bool]
    simp_rw [hρ_sing, hW_false, hW_true, hρ_snd_f, hρ_snd_t, mul_div_mul_left _ _ ha_pos.ne',
      mul_div_mul_left _ _ hb_pos.ne', mul_assoc, ← Finset.mul_sum, ← condEntropy_def]
    ring
  have hlo : condEntropyRVReal U (fun ω ↦ (V ω, B ω)) W.toMeasure ≤
      condEntropyRVReal U V W.toMeasure :=
    condEntropyRVReal_le_comp_right (h := Prod.fst) hU (hV.prodMk hB) measurable_fst
  have hup : condEntropyRVReal U V W.toMeasure ≤
      condEntropyRVReal U (fun ω ↦ (V ω, B ω)) W.toMeasure +
        shannonEntropyRVReal B W.toMeasure := by
    have h4 : condEntropyRVReal U (fun ω ↦ (B ω, V ω)) W.toMeasure =
        condEntropyRVReal U (fun ω ↦ (V ω, B ω)) W.toMeasure :=
      (condEntropyRVReal_comp_equiv_right
        (MeasurableEquiv.prodComm : Bool × β ≃ᵐ β × Bool) hU (hB.prodMk hV)).symm
    linarith [condMutualInfoRVReal_eq_cond_sub hU hB hV, condMutualInfoRVReal_comm hU hB hV,
      condMutualInfoRVReal_eq_cond_sub hB hU hV,
      condEntropyRVReal_nonneg B (fun ω ↦ (U ω, V ω)) W.toMeasure,
      condEntropyRVReal_le_shannonEntropyRVReal hB hV]
  rw [hUV_eq, hUVB_eq] at hlo
  rw [hUV_eq, hUVB_eq, hB_ent] at hup
  exact ⟨hlo, hup⟩

/-- Lower and upper bounds on the conditional entropy of a binary mixture of joint `PMF`s. -/
lemma condEntropy_mix_bounds {α β : Type*} [Fintype α] [Fintype β] {a b : ℝ≥0}
    (hab : a + b = 1) (p q : PMF (α × β)) :
    (a : ℝ) * condEntropy p + (b : ℝ) * condEntropy q ≤ condEntropy (p.mix hab q) ∧
      condEntropy (p.mix hab q) ≤
        (a : ℝ) * condEntropy p + (b : ℝ) * condEntropy q + Real.binEntropy (a : ℝ) :=
  @condEntropy_mix_bounds_aux α β _ _ ⊤ (@MeasurableSingletonClass.mk α ⊤ fun _ ↦ trivial)
    ⊤ (@MeasurableSingletonClass.mk β ⊤ fun _ ↦ trivial) a b hab p q

private lemma cmiSYZ_eq_condEntropy_sub_aux {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (P : PMF (S × Y × Z)) :
    cmiSYZ P = condEntropy (P.map fun x ↦ (x.1, x.2.2)) -
      condEntropy (P.map fun x ↦ (x.1, (x.2.1, x.2.2))) := by
  have m1 : Measurable (fun x : S × Y × Z ↦ (x.1, x.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have m2 : Measurable (fun x : S × Y × Z ↦ (x.1, (x.2.1, x.2.2))) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd))
  have h1 : condEntropy (P.map fun x ↦ (x.1, x.2.2)) =
      condEntropyRVReal Prod.fst (fun x ↦ x.2.2) P.toMeasure := by
    rw [condEntropy_eq_condEntropyRVReal, condEntropyRVReal_def, condEntropyRVReal_def,
      ← PMF.toMeasure_map _ P m1, Measure.map_map (measurable_fst.prodMk measurable_snd) m1]; rfl
  have h2 : condEntropy (P.map fun x ↦ (x.1, (x.2.1, x.2.2))) =
      condEntropyRVReal Prod.fst (fun x ↦ (x.2.1, x.2.2)) P.toMeasure := by
    rw [condEntropy_eq_condEntropyRVReal, condEntropyRVReal_def, condEntropyRVReal_def,
      ← PMF.toMeasure_map _ P m2, Measure.map_map (measurable_fst.prodMk measurable_snd) m2]; rfl
  rw [h1, h2, cmiSYZ_def, condMutualInfo_eq_condMutualInfoRVReal]
  exact condMutualInfoRVReal_eq_cond_sub measurable_fst.aemeasurable
    (measurable_fst.comp measurable_snd).aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable

private lemma cmiSYZ_eq_condEntropy_sub {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) :
    cmiSYZ P = condEntropy (P.map fun x ↦ (x.1, x.2.2)) -
      condEntropy (P.map fun x ↦ (x.1, (x.2.1, x.2.2))) :=
  @cmiSYZ_eq_condEntropy_sub_aux S Y Z _ _ _ ⊤ (@MeasurableSingletonClass.mk S ⊤ fun _ ↦ trivial)
    ⊤ (@MeasurableSingletonClass.mk Y ⊤ fun _ ↦ trivial)
    ⊤ (@MeasurableSingletonClass.mk Z ⊤ fun _ ↦ trivial) P

private lemma pmf_map_mix {α β : Type*} {a b : ℝ≥0} (hab : a + b = 1)
    (p q : PMF α) (f : α → β) :
    (p.mix hab q).map f = (p.map f).mix hab (q.map f) := by
  classical
  refine PMF.ext fun y ↦ ?_
  rw [PMF.map_apply, PMF.mix_apply, PMF.map_apply, PMF.map_apply]
  simp_rw [PMF.mix_apply]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun x ↦ ?_
  split_ifs <;> simp

private lemma cmiSYZ_mix_bounds {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF (S × Y × Z)) :
    (a : ℝ) * cmiSYZ p + (b : ℝ) * cmiSYZ q - Real.binEntropy (a : ℝ) ≤ cmiSYZ (p.mix hab q) ∧
      cmiSYZ (p.mix hab q) ≤
        (a : ℝ) * cmiSYZ p + (b : ℝ) * cmiSYZ q + Real.binEntropy (a : ℝ) := by
  rw [cmiSYZ_eq_condEntropy_sub, cmiSYZ_eq_condEntropy_sub, cmiSYZ_eq_condEntropy_sub,
    pmf_map_mix, pmf_map_mix]
  have h1 := condEntropy_mix_bounds hab (p.map fun x ↦ (x.1, x.2.2)) (q.map fun x ↦ (x.1, x.2.2))
  have h2 := condEntropy_mix_bounds hab (p.map fun x ↦ (x.1, (x.2.1, x.2.2)))
    (q.map fun x ↦ (x.1, (x.2.1, x.2.2)))
  exact ⟨by linarith, by linarith⟩

private lemma cmiSYZ_le_min_log_card {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) :
    cmiSYZ P ≤ Real.log (min (Fintype.card S : ℝ) (Fintype.card Y)) :=
  condMutualInfo_le_min_log_card P

/-- Asymptotic continuity of conditional mutual information `I(S; Y | Z)`. -/
theorem abs_cmiSYZ_sub_le {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P P' : PMF (S × Y × Z)) {ε : ℝ} (hε : pmfTVDist P P' ≤ ε) (hε1 : ε ≤ 1) :
    |cmiSYZ P - cmiSYZ P'| ≤
      ε * Real.log (min (Fintype.card S : ℝ) (Fintype.card Y)) + 2 * Real.binEntropy ε := by
  let t : ℝ := pmfTVDist P P'
  have ht0 : 0 ≤ t := pmfTVDist_nonneg P P'
  have ht1 : t ≤ 1 := pmfTVDist_le_one P P'
  have hx1 : |cmiSYZ P - cmiSYZ P'| ≤ Real.log (min (Fintype.card S : ℝ) (Fintype.card Y)) :=
    abs_sub_le_iff.2 ⟨by linarith [cmiSYZ_nonneg P', cmiSYZ_le_min_log_card P],
      by linarith [cmiSYZ_nonneg P, cmiSYZ_le_min_log_card P']⟩
  have hxt : |cmiSYZ P - cmiSYZ P'| ≤
      t * Real.log (min (Fintype.card S : ℝ) (Fintype.card Y)) + 2 * Real.binEntropy t := by
    rcases ht0.eq_or_lt with h0 | ht_pos
    · have hPP' : P = P' := pmfTVDist_eq_zero_iff.1 h0.symm
      subst hPP'; simp [t, ← h0]
    · rcases ht1.eq_or_lt with h1 | ht_lt
      · rw [h1, one_mul, Real.binEntropy_one, mul_zero, add_zero]; exact hx1
      · obtain ⟨a, b, hab, M₀, Q₁, Q₂, ha, hb, hP, hP'⟩ := exists_overlap_mix P P' ht_pos ht_lt
        have hP_b := cmiSYZ_mix_bounds hab M₀ Q₁
        have hP'_b := cmiSYZ_mix_bounds hab M₀ Q₂
        rw [hP, ha, hb, Real.binEntropy_one_sub t] at hP_b
        rw [hP', ha, hb, Real.binEntropy_one_sub t] at hP'_b
        have hQ_pos : t * (cmiSYZ Q₁ - cmiSYZ Q₂) ≤
            t * Real.log (min (Fintype.card S : ℝ) (Fintype.card Y)) :=
          mul_le_mul_of_nonneg_left (by linarith [cmiSYZ_nonneg Q₂, cmiSYZ_le_min_log_card Q₁])
            ht_pos.le
        have hQ_neg : t * (cmiSYZ Q₂ - cmiSYZ Q₁) ≤
            t * Real.log (min (Fintype.card S : ℝ) (Fintype.card Y)) :=
          mul_le_mul_of_nonneg_left (by linarith [cmiSYZ_nonneg Q₁, cmiSYZ_le_min_log_card Q₂])
            ht_pos.le
        exact abs_sub_le_iff.2 ⟨by linarith [hP_b.2, hP'_b.1], by linarith [hP_b.1, hP'_b.2]⟩
  exact lift_concavity_binEntropy (by norm_num) ht0 hε hε1 hxt hx1

/-- Asymptotic continuity of conditional mutual information `I(S; Z | Y)`. -/
theorem abs_cmiSZY_sub_le {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P P' : PMF (S × Y × Z)) {ε : ℝ} (hε : pmfTVDist P P' ≤ ε) (hε1 : ε ≤ 1) :
    |cmiSZY P - cmiSZY P'| ≤
      ε * Real.log (min (Fintype.card S : ℝ) (Fintype.card Z)) + 2 * Real.binEntropy ε := by
  rw [← cmiSYZ_swapYZ P, ← cmiSYZ_swapYZ P']
  exact abs_cmiSYZ_sub_le (swapYZ P) (swapYZ P') ((pmfTVDist_map_le P P' _).trans hε) hε1

end CMIAsymptoticContinuity

section UIBROJAAsymptoticContinuity

/-- Clamped binary-entropy remainder bounding asymptotic continuity errors on the unit
interval. -/
def asympContRemainder (ε : ℝ) : ℝ := 2 * Real.binEntropy (max 0 (min ε 1))

lemma asympContRemainder_def :
    asympContRemainder = fun ε ↦ 2 * Real.binEntropy (max 0 (min ε 1)) := by rfl

@[simp]
lemma asympContRemainder_apply (ε : ℝ) :
    asympContRemainder ε = 2 * Real.binEntropy (max 0 (min ε 1)) := by rfl

lemma asympContRemainder_eq_of_mem_Icc {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    asympContRemainder ε = 2 * Real.binEntropy ε := by
  rw [asympContRemainder_apply, min_eq_left hε.2, max_eq_right hε.1]

lemma asympContRemainder_zero : asympContRemainder 0 = 0 := by
  rw [asympContRemainder_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩, Real.binEntropy_zero, mul_zero]

lemma asympContRemainder_nonneg (ε : ℝ) : 0 ≤ asympContRemainder ε := by
  rw [asympContRemainder_apply]
  exact mul_nonneg (by norm_num)
    (Real.binEntropy_nonneg (le_max_left 0 _) (max_le zero_le_one (min_le_right ε 1)))

lemma asympContRemainder_le (ε : ℝ) : asympContRemainder ε ≤ 2 * Real.log 2 := by
  rw [asympContRemainder_apply]
  exact mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two (by norm_num)

@[fun_prop]
lemma continuous_asympContRemainder : Continuous asympContRemainder := by
  rw [asympContRemainder_def]; fun_prop

lemma tendsto_asympContRemainder_zero : Filter.Tendsto asympContRemainder (𝓝 0) (𝓝 0) := by
  have h := continuous_asympContRemainder.continuousAt (x := (0 : ℝ))
  rwa [ContinuousAt, asympContRemainder_zero] at h

/-- Quantitative asymptotic continuity bound for `UI_BROJA(S; Y \ Z)`. -/
theorem abs_uIYBROJA_sub_le_of_le {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P P' : PMF (S × Y × Z)) {ε : ℝ} (hε : pmfL1Dist P P' ≤ ε) (hε1 : ε ≤ 1) :
    |uIYBROJA P - uIYBROJA P'| ≤
      (5 / 2 : ℝ) * ε * Real.log (min (Fintype.card S : ℝ) (Fintype.card Y)) +
        asympContRemainder ε := by
  have hε0 : 0 ≤ ε := (pmfL1Dist_nonneg P P').trans hε
  have hrem := asympContRemainder_eq_of_mem_Icc ⟨hε0, hε1⟩
  obtain ⟨x₀, _⟩ := P.support_nonempty
  have hL_nn : 0 ≤ Real.log (min (Fintype.card S : ℝ) (Fintype.card Y)) := Real.log_nonneg
    (le_min (Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨x₀.1⟩))
      (Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨x₀.2.1⟩)))
  have hside : ∀ A B : PMF (S × Y × Z), pmfL1Dist A B ≤ ε →
      uIYBROJA B - uIYBROJA A ≤
        (5 / 2 : ℝ) * ε * Real.log (min (Fintype.card S : ℝ) (Fintype.card Y)) +
          asympContRemainder ε := fun A B hAB ↦ by
    obtain ⟨Q, hQmem, hQeq⟩ := exists_isMin_uIYBROJA A
    obtain ⟨Q', hQ'mem, hQ'dist⟩ := exists_mem_deltaSet_pmfL1Dist_le A B hQmem
    have htv : pmfTVDist Q' Q ≤ ε := by
      rw [pmfTVDist_def]; rw [pmfL1Dist_comm] at hAB; linarith
    have hcmi := (le_abs_self _).trans (abs_cmiSYZ_sub_le Q' Q htv hε1)
    have hle : uIYBROJA B ≤ cmiSYZ Q' := uIYBROJA_le_cmiSYZ_of_mem hQ'mem
    have h52 := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hε0 (show (1 : ℝ) ≤ 5 / 2 by norm_num)) hL_nn
    linarith
  exact abs_sub_le_iff.2 ⟨hside P' P (by rwa [pmfL1Dist_comm]), hside P P' hε⟩

/-- Quantitative asymptotic continuity bound for `UI_BROJA(S; Z \ Y)`. -/
theorem abs_uIZBROJA_sub_le_of_le {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (P P' : PMF (S × Y × Z)) {ε : ℝ} (hε : pmfL1Dist P P' ≤ ε) (hε1 : ε ≤ 1) :
    |uIZBROJA P - uIZBROJA P'| ≤
      (5 / 2 : ℝ) * ε * Real.log (min (Fintype.card S : ℝ) (Fintype.card Z)) +
        asympContRemainder ε := by
  rw [uIZBROJA_def, uIZBROJA_def]
  exact abs_uIYBROJA_sub_le_of_le (swapYZ P) (swapYZ P')
    ((pmfL1Dist_map_le P P' _).trans hε) hε1

/-- `UI_BROJA(S; Y \ Z)` is asymptotically continuous with universal continuous remainder `ζ`. -/
theorem uIYBROJA_asymptotic_continuous :
    ∃ ζ : ℝ → ℝ, Continuous ζ ∧
      (∀ ε ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ζ ε ∧ ζ ε ≤ 2 * Real.log 2) ∧
      Filter.Tendsto ζ (𝓝 0) (𝓝 0) ∧
      ∀ {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
        (P P' : PMF (S × Y × Z)) {ε : ℝ}, ε ∈ Set.Icc (0 : ℝ) 1 → pmfL1Dist P P' = ε →
          |uIYBROJA P - uIYBROJA P'| ≤
            (5 / 2 : ℝ) * ε * Real.log (min (Fintype.card S : ℝ) (Fintype.card Y)) + ζ ε :=
  ⟨asympContRemainder, continuous_asympContRemainder,
    fun ε _ ↦ ⟨asympContRemainder_nonneg ε, asympContRemainder_le ε⟩,
    tendsto_asympContRemainder_zero,
    fun {_ _ _} _ _ _ P P' {_} hε hdist ↦ abs_uIYBROJA_sub_le_of_le P P' hdist.le hε.2⟩

/-- `UI_BROJA(S; Z \ Y)` is asymptotically continuous with universal continuous remainder `ζ`. -/
theorem uIZBROJA_asymptotic_continuous :
    ∃ ζ : ℝ → ℝ, Continuous ζ ∧
      (∀ ε ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ζ ε ∧ ζ ε ≤ 2 * Real.log 2) ∧
      Filter.Tendsto ζ (𝓝 0) (𝓝 0) ∧
      ∀ {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
        (P P' : PMF (S × Y × Z)) {ε : ℝ}, ε ∈ Set.Icc (0 : ℝ) 1 → pmfL1Dist P P' = ε →
          |uIZBROJA P - uIZBROJA P'| ≤
            (5 / 2 : ℝ) * ε * Real.log (min (Fintype.card S : ℝ) (Fintype.card Z)) + ζ ε :=
  ⟨asympContRemainder, continuous_asympContRemainder,
    fun ε _ ↦ ⟨asympContRemainder_nonneg ε, asympContRemainder_le ε⟩,
    tendsto_asympContRemainder_zero,
    fun {_ _ _} _ _ _ P P' {_} hε hdist ↦ abs_uIZBROJA_sub_le_of_le P P' hdist.le hε.2⟩

end UIBROJAAsymptoticContinuity

end Papers.arxiv_2204_10982
