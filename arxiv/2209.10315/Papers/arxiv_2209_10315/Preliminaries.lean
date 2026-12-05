module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Khmelnitsky, Serge Haddad, Lina Ye,
   Benoît Barbot, Benedikt Bollig, Martin Leucker, Daniel Neider, Rajarshi Roy, "Analyzing
   Robustness of Angluin's L* Algorithm in Presence of Noise", arXiv:2209.10315,
   https://arxiv.org/abs/2209.10315, DOI: https://doi.org/10.4204/EPTCS.370.6. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.RE
public import Papers.arxiv_2209_10315.Defs

import CslibFrontier.Probability.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Moments.SubGaussian

/-!
# Preliminaries, Noise Properties, Statistical Bounds, and Counter DFA Computability

Formalization of the supporting mathematical results in Sections 2, 3, 4, and 5 of Khmelnitsky et
al. (`arXiv:2209.10315`):

- `geomWordPMF_expected_length` (`main.tex:362, 620–621, 819`): expected word length under `D_μ`
  equals `1 / μ - 1` (in particular, `99` when `μ = 10⁻²`).
- `hoeffding_languageDist_bound` (`main.tex:372–380`): Chernoff–Hoeffding statistical approximation
  bound for `languageDist D L₁ L₂` via `CslibFrontier.Probability.SubGaussian`.
- `pac_round_miss_prob_lt` (`main.tex:422–426`): PAC `L*` approximate equivalence query failure
  probability bound `< δ / 2 ^ (r + 1)` at round `r` (summing to `δ` over all rounds).
- `expected_languageDist_noisyOutput` (`main.tex:580–581`): the expected distance
  `E[d_D(L, L^{→ p})]` equals `p`.
- `counterLanguage_computablePred` and `counterLanguage_rePred` (`main.tex:592–599, 859`): every
  counter DFA language `L(A_c)` over a finite primcodable alphabet is computable and hence
  recursively enumerable.
- `noisyInput_top_ae_eq` and `noisyInput_oddLength_ae_eq` (`main.tex:896–900`): `α*` and the
  odd-length language are unchanged almost surely under noisy input perturbation.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2209_10315

section GeometricWordDistribution

variable {α : Type*}

/-- Expected length of a random word sampled from the geometric distribution `D_μ` equals
`1 / μ - 1` (`main.tex:362, 819`). -/
theorem geomWordPMF_expected_length [Fintype α] [Nonempty α] {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (∑' w : List α, (w.length : ℝ) * (geomWordPMF (α := α) hμ0 hμ1 w).toReal) = 1 / μ - 1 := by
  let e : List α ≃ Σ n : ℕ, Fin n → α :=
    { toFun := fun w ↦ ⟨w.length, fun i ↦ w[i]⟩
      invFun := fun p ↦ List.ofFn p.2
      left_inv := fun w ↦ by simp
      right_inv := fun ⟨n, f⟩ ↦ by
        refine Sigma.ext (by simp) ?_
        apply Function.hfunext (by simp)
        intro i j hij
        have hval : ∀ {m : ℕ} (hm : m = n) (a : Fin m) (b : Fin n), HEq a b → a.1 = b.1 := by
          rintro _ rfl a b hab
          cases eq_of_heq hab
          rfl
        have hij' : i.1 = j.1 := hval (by simp) i j hij
        refine heq_of_eq ?_
        simp only [Fin.getElem_fin, List.getElem_ofFn]
        exact congrArg f (Fin.ext hij') }
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnonneg : ∀ w : List α,
      0 ≤ (w.length : ℝ) * (geomWordPMF (α := α) hμ0 hμ1 w).toReal := fun w ↦ by
    rw [geomWordPMF_toReal]
    exact mul_nonneg (Nat.cast_nonneg _) (geomWordWeight_nonneg hμ0 hμ1 w)
  have hinner : ∀ n : ℕ,
      (∑' f : Fin n → α,
        ((e.symm ⟨n, f⟩).length : ℝ) * (geomWordPMF (α := α) hμ0 hμ1 (e.symm ⟨n, f⟩)).toReal) =
        μ * ((n : ℝ) * (1 - μ) ^ n) := by
    intro n
    have hpt : ∀ f : Fin n → α,
        ((e.symm ⟨n, f⟩).length : ℝ) * (geomWordPMF (α := α) hμ0 hμ1 (e.symm ⟨n, f⟩)).toReal =
          (n : ℝ) * (μ * ((1 - μ) / (Fintype.card α : ℝ)) ^ n) := by
      intro f
      rw [geomWordPMF_toReal, geomWordWeight_eq]
      simp [e]
    simp_rw [hpt, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul]
    rw [div_pow, Nat.cast_pow]
    have hc : ((Fintype.card α : ℝ) ^ n) ≠ 0 := pow_ne_zero n hcard_pos.ne'
    field_simp [hc]
  have hnorm : ‖(1 - μ : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hμ1.le)]
    linarith
  have hsum_geom : HasSum (fun n : ℕ ↦ (n : ℝ) * (1 - μ) ^ n) ((1 - μ) / (1 - (1 - μ)) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hsum_scaled : HasSum (fun n : ℕ ↦ μ * ((n : ℝ) * (1 - μ) ^ n)) (1 / μ - 1) := by
    have h := hsum_geom.mul_left μ
    have hval : μ * ((1 - μ) / (1 - (1 - μ)) ^ 2) = 1 / μ - 1 := by
      have hμne : μ ≠ 0 := hμ0.ne'
      field_simp [hμne]
      ring
    rwa [hval] at h
  have hsummable_sigma : Summable (fun p : (Σ n : ℕ, Fin n → α) ↦
      ((e.symm p).length : ℝ) * (geomWordPMF (α := α) hμ0 hμ1 (e.symm p)).toReal) := by
    refine (summable_sigma_of_nonneg (fun p ↦ hnonneg (e.symm p))).mpr
      ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
    simp_rw [hinner]
    exact hsum_scaled.summable
  rw [← e.symm.tsum_eq, hsummable_sigma.tsum_sigma]
  simp_rw [hinner]
  exact hsum_scaled.tsum_eq

/-- For `μ = 10⁻²`, the expected word length under `D_μ` is `99` (`main.tex:620–621`). -/
theorem geomWordPMF_expected_length_hundredth [Fintype α] [Nonempty α] :
    (∑' w : List α,
      (w.length : ℝ) *
        (geomWordPMF (α := α) (μ := 1 / 100) (by norm_num) (by norm_num) w).toReal) = 99 := by
  rw [geomWordPMF_expected_length]
  norm_num

end GeometricWordDistribution

section ExpectedNoisyOutputDistance

variable {α : Type*}

/-- **Expected distance of noisy output** (`main.tex:580–581`):
for any word distribution `D` over a countable alphabet `α`, any language `L`, and any
`p ∈ [0, 1]`, the expected distance `E[d_D(L, L^{→ p})]` equals `p`. -/
theorem expected_languageDist_noisyOutput [Countable α] (D : PMF (List α)) (L : Language α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω, languageDist D L (toLanguage ω) ∂(noisyOutput L hp0 hp1).measure = p := by
  classical
  let R := noisyOutput L hp0 hp1
  let f : List α → (List α → Bool) → ℝ≥0∞ :=
    fun w ω ↦ if w ∈ symmDiff L (toLanguage ω) then D w else 0
  have hset_eq : ∀ w : List α,
      {ω : List α → Bool | w ∈ symmDiff L (toLanguage ω)} =
        (fun ω : List α → Bool ↦ ω w) ⁻¹' (if w ∈ L then ({false} : Set Bool) else {true}) := by
    intro w
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_preimage]
    have hsd : w ∈ symmDiff L (toLanguage ω) ↔
        (w ∈ L ∧ ω w ≠ true) ∨ (ω w = true ∧ w ∉ L) := by
      change (w ∈ L ∧ w ∉ toLanguage ω) ∨ (w ∈ toLanguage ω ∧ w ∉ L) ↔ _
      simp only [mem_toLanguage]
    rw [hsd]
    by_cases hwL : w ∈ L
    · simp [hwL]
    · simp [hwL]
  have hset_meas : ∀ w : List α,
      MeasurableSet {ω : List α → Bool | w ∈ symmDiff L (toLanguage ω)} := by
    intro w
    rw [hset_eq w]
    exact (measurable_pi_apply w) (by split_ifs <;> exact measurableSet_singleton _)
  have hf_meas : ∀ w : List α, Measurable (f w) := fun w ↦
    measurable_const.ite (hset_meas w) measurable_const
  have hdist_eq : ∀ ω : List α → Bool,
      ENNReal.ofReal (languageDist D L (toLanguage ω)) = ∑' w : List α, f w ω := by
    intro ω
    rw [languageDist_eq_toOuterMeasure_toReal]
    have hle : D.toOuterMeasure {w | w ∈ symmDiff L (toLanguage ω)} ≤ 1 := by
      calc
        D.toOuterMeasure {w | w ∈ symmDiff L (toLanguage ω)} ≤ D.toOuterMeasure Set.univ :=
          D.toOuterMeasure.mono (Set.subset_univ _)
        _ = 1 := by simp [PMF.toOuterMeasure_apply]
    have hne : D.toOuterMeasure {w | w ∈ symmDiff L (toLanguage ω)} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hle
    rw [ENNReal.ofReal_toReal hne, PMF.toOuterMeasure_apply]
    refine tsum_congr fun w ↦ ?_
    by_cases hw : w ∈ symmDiff L (toLanguage ω)
    · simp [f, Set.indicator_of_mem, hw]
    · simp [f, Set.indicator_of_notMem, hw]
  have hmeas_tsum : Measurable (fun ω : List α → Bool ↦ ∑' w : List α, f w ω) := by
    have hsup : (fun ω : List α → Bool ↦ ∑' w : List α, f w ω) =
        fun ω ↦ ⨆ s : Finset (List α), ∑ w ∈ s, f w ω := by
      ext ω
      exact tsum_eq_iSup_sum
    rw [hsup]
    exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun w _ ↦ hf_meas w
  have hmeas_dist : Measurable (fun ω ↦ languageDist D L (toLanguage ω)) := by
    have hfun : (fun ω ↦ languageDist D L (toLanguage ω)) =
        (fun ω ↦ (∑' w : List α, f w ω).toReal) := by
      ext ω
      rw [← hdist_eq ω, ENNReal.toReal_ofReal (languageDist_nonneg D L (toLanguage ω))]
    rw [hfun]
    exact hmeas_tsum.ennreal_toReal
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun ω ↦ languageDist_nonneg D L (toLanguage ω)) hmeas_dist.aestronglyMeasurable]
  simp_rw [hdist_eq]
  rw [lintegral_tsum (fun w ↦ (hf_meas w).aemeasurable)]
  have hterm : ∀ w : List α, ∫⁻ ω, f w ω ∂R.measure = D w * ENNReal.ofReal p := by
    intro w
    have hind : f w = {ω : List α → Bool | w ∈ symmDiff L (toLanguage ω)}.indicator
        (fun _ ↦ D w) := by
      ext ω
      by_cases hw : w ∈ symmDiff L (toLanguage ω)
      · simp [f, Set.indicator_of_mem, hw]
      · simp [f, Set.indicator_of_notMem, hw]
    rw [hind, lintegral_indicator_const (hset_meas w), hset_eq w]
    by_cases hwL : w ∈ L
    · simp only [hwL, ↓reduceIte]
      have hpre : (fun ω : List α → Bool ↦ ω w) ⁻¹' ({false} : Set Bool) =
          {ω | w ∉ toLanguage ω} := by
        ext ω; simp
      rw [hpre, R.measure_notMem_word w, noisyOutput_prob_of_mem hp0 hp1 hwL, sub_sub_cancel]
    · simp only [hwL, ↓reduceIte]
      have hpre : (fun ω : List α → Bool ↦ ω w) ⁻¹' ({true} : Set Bool) =
          {ω | w ∈ toLanguage ω} := by
        ext ω; simp
      rw [hpre, R.measure_mem_word w, noisyOutput_prob_of_notMem hp0 hp1 hwL]
  change (∑' w : List α, ∫⁻ ω, f w ω ∂R.measure).toReal = p
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, D.tsum_coe, one_mul, ENNReal.toReal_ofReal hp0]

end ExpectedNoisyOutputDistance

section StatisticalBounds

variable {α : Type*}

/-- Empirical language distance `|S ∩ (L₁ Δ L₂)| / |S|` computed from an `m`-word sample
`S : Fin m → List α` (Section 2, `main.tex:375–376`). -/
noncomputable def empiricalDist (L₁ L₂ : Language α) {m : ℕ} (S : Fin m → List α) : ℝ :=
  let _ := Classical.decPred (· ∈ symmDiff L₁ L₂)
  ((Finset.univ.filter fun i : Fin m ↦ S i ∈ symmDiff L₁ L₂).card : ℝ) / (m : ℝ)

/-- **Chernoff–Hoeffding language-distance approximation bound** (Section 2, `main.tex:372–380`):
for `m > 0` and `ε > 0`, the i.i.d. sampling error satisfies
`Pr_D(|d_D(L₁, L₂) - empiricalDist| ≥ ε) ≤ 2 exp(-2 m ε²)`. -/
theorem hoeffding_languageDist_le
    (D : PMF (List α)) (L₁ L₂ : Language α) {m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : MeasurableSpace (List α) := ⊤
    (Measure.pi (fun _ : Fin m ↦ D.toMeasure)).real
        {S | ε ≤ |languageDist D L₁ L₂ - empiricalDist L₁ L₂ S|} ≤
      2 * Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
  intro _
  have : DiscreteMeasurableSpace (List α) := ⟨fun _ ↦ trivial⟩
  classical
  let f : List α → ℝ := fun w ↦ if w ∈ symmDiff L₁ L₂ then 1 else 0
  have hf_meas : Measurable f := fun _ _ ↦ MeasurableSet.of_discrete
  have hf01 : ∀ w : List α, f w ∈ Set.Icc (0 : ℝ) 1 := fun w ↦ by
    dsimp only [f]
    split_ifs <;> simp
  have hint : ∫ w, f w ∂D.toMeasure = languageDist D L₁ L₂ := by
    have hset : MeasurableSet {w : List α | w ∈ symmDiff L₁ L₂} := MeasurableSet.of_discrete
    have hfind : f = {w : List α | w ∈ symmDiff L₁ L₂}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext w
      by_cases hw : w ∈ symmDiff L₁ L₂ <;> simp [f, Set.indicator, hw]
    rw [hfind, integral_indicator_const _ hset, smul_eq_mul, mul_one, Measure.real,
      PMF.toMeasure_apply _ hset, ← PMF.toOuterMeasure_apply,
      ← languageDist_eq_toOuterMeasure_toReal]
  have hemp : ∀ S : Fin m → List α, (∑ i : Fin m, f (S i)) / (m : ℝ) = empiricalDist L₁ L₂ S := by
    intro S
    unfold empiricalDist
    congr 1
    simp [f]
  have hsubG : HasSubgaussianMGF
      (fun S : Fin m → List α ↦ languageDist D L₁ L₂ - empiricalDist L₁ L₂ S)
      (4 * (m : ℝ≥0))⁻¹ (Measure.pi fun _ : Fin m ↦ D.toMeasure) := by
    have h := Cslib.Probability.hasSubgaussianMGF_integral_sub_sum_div D.toMeasure hf_meas hf01 hm
    simp_rw [hint, hemp] at h
    exact h
  have hexp_eq : -ε ^ 2 / (2 * ((4 * (m : ℝ≥0))⁻¹ : ℝ≥0)) = -2 * (m : ℝ) * ε ^ 2 := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    field_simp [hm_ne]
    ring
  have hpos := hsubG.measure_ge_le hε.le
  have hneg := hsubG.neg.measure_ge_le hε.le
  rw [hexp_eq] at hpos hneg
  have hunion :
      {S : Fin m → List α | ε ≤ |languageDist D L₁ L₂ - empiricalDist L₁ L₂ S|} ⊆
        {S | ε ≤ languageDist D L₁ L₂ - empiricalDist L₁ L₂ S} ∪
          {S | ε ≤ -(languageDist D L₁ L₂ - empiricalDist L₁ L₂ S)} := by
    intro S hS
    rw [Set.mem_ofPred_eq, le_abs] at hS
    exact hS
  calc
    (Measure.pi (fun _ : Fin m ↦ D.toMeasure)).real
        {S | ε ≤ |languageDist D L₁ L₂ - empiricalDist L₁ L₂ S|}
      ≤ (Measure.pi (fun _ : Fin m ↦ D.toMeasure)).real
          ({S | ε ≤ languageDist D L₁ L₂ - empiricalDist L₁ L₂ S} ∪
            {S | ε ≤ -(languageDist D L₁ L₂ - empiricalDist L₁ L₂ S)}) :=
        measureReal_mono hunion
    _ ≤ (Measure.pi (fun _ : Fin m ↦ D.toMeasure)).real
          {S | ε ≤ languageDist D L₁ L₂ - empiricalDist L₁ L₂ S} +
        (Measure.pi (fun _ : Fin m ↦ D.toMeasure)).real
          {S | ε ≤ -(languageDist D L₁ L₂ - empiricalDist L₁ L₂ S)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (m : ℝ) * ε ^ 2) + Real.exp (-2 * (m : ℝ) * ε ^ 2) :=
        add_le_add hpos hneg
    _ = 2 * Real.exp (-2 * (m : ℝ) * ε ^ 2) := (two_mul _).symm

/-- Corollary matching the sample-size condition `m ≥ log(2 / γ) / (2 ε²)` of Section 2
(`main.tex:374–380`): `Pr_D(|d_D(L₁, L₂) - empiricalDist| > ε) ≤ γ`. -/
theorem hoeffding_languageDist_bound
    (D : PMF (List α)) (L₁ L₂ : Language α) {m : ℕ} (hm : 0 < m)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (hsize : Real.log (2 / γ) / (2 * ε ^ 2) ≤ (m : ℝ)) :
    let _ : MeasurableSpace (List α) := ⊤
    (Measure.pi (fun _ : Fin m ↦ D.toMeasure)).real
        {S | ε < |languageDist D L₁ L₂ - empiricalDist L₁ L₂ S|} ≤ γ := by
  intro _
  have hsub : {S : Fin m → List α | ε < |languageDist D L₁ L₂ - empiricalDist L₁ L₂ S|} ⊆
      {S | ε ≤ |languageDist D L₁ L₂ - empiricalDist L₁ L₂ S|} := fun _ h ↦
    le_of_lt (show ε < _ from h)
  have h2ε : 0 < 2 * ε ^ 2 := by positivity
  have hlog : Real.log (2 / γ) ≤ 2 * (m : ℝ) * ε ^ 2 := by
    have hmul := (div_le_iff₀ h2ε).mp hsize
    linarith
  calc
    (Measure.pi (fun _ : Fin m ↦ D.toMeasure)).real
        {S | ε < |languageDist D L₁ L₂ - empiricalDist L₁ L₂ S|}
      ≤ (Measure.pi (fun _ : Fin m ↦ D.toMeasure)).real
          {S | ε ≤ |languageDist D L₁ L₂ - empiricalDist L₁ L₂ S|} := measureReal_mono hsub
    _ ≤ 2 * Real.exp (-2 * (m : ℝ) * ε ^ 2) := hoeffding_languageDist_le D L₁ L₂ hm hε
    _ ≤ 2 * Real.exp (-Real.log (2 / γ)) := by
        gcongr
        linarith
    _ = γ := by
        rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hγ)]
        field_simp [hγ.ne']

/-- **PAC `L*` approximate equivalence-query round bound** (Section 2, `main.tex:422–426`):
if a hypothesis language `L_hyp` has distance `> ε` from `L` under `D`, and `k` independent
membership queries are drawn at round `r` with `k ≥ (log(1 / δ) + (r + 1) log 2) / ε` (where
`0 < ε`, `0 < δ ≤ 1`), then the probability that all `k` queries miss `L Δ L_hyp` is strictly
less than `δ / 2 ^ (r + 1)`. -/
theorem pac_round_miss_prob_lt
    (D : PMF (List α)) (L L_hyp : Language α) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hbad : ε < languageDist D L L_hyp) (r k : ℕ)
    (hk : (Real.log (1 / δ) + ((r + 1 : ℕ) : ℝ) * Real.log 2) / ε ≤ (k : ℝ)) :
    let _ : MeasurableSpace (List α) := ⊤
    (Measure.pi (fun _ : Fin k ↦ D.toMeasure)).real
        {S : Fin k → List α | ∀ i : Fin k, S i ∉ symmDiff L L_hyp} <
      δ / (2 : ℝ) ^ (r + 1) := by
  intro _
  have : DiscreteMeasurableSpace (List α) := ⟨fun _ ↦ trivial⟩
  have hd_le_one : languageDist D L L_hyp ≤ 1 := languageDist_le_one D L L_hyp
  have hε1 : ε < 1 := lt_of_lt_of_le hbad hd_le_one
  have hlog1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := by
    refine lt_of_lt_of_le ?_ hk
    have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
    exact div_pos (by positivity) hε
  have hk_pos : 0 < k := Nat.cast_pos.mp hk_pos_real
  have hset : {S : Fin k → List α | ∀ i : Fin k, S i ∉ symmDiff L L_hyp} =
      Set.univ.pi (fun _ : Fin k ↦ {w : List α | w ∉ symmDiff L L_hyp}) := by
    ext S
    simp
  have hcompl_real :
      D.toMeasure.real {w : List α | w ∉ symmDiff L L_hyp} = 1 - languageDist D L L_hyp := by
    have hset_eq : {w : List α | w ∉ symmDiff L L_hyp} =
        ({w : List α | w ∈ symmDiff L L_hyp})ᶜ := rfl
    rw [hset_eq, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    congr 1
    rw [Measure.real, PMF.toMeasure_apply _ MeasurableSet.of_discrete, ← PMF.toOuterMeasure_apply,
      ← languageDist_eq_toOuterMeasure_toReal]
  have hpi_real :
      (Measure.pi (fun _ : Fin k ↦ D.toMeasure)).real
          {S : Fin k → List α | ∀ i : Fin k, S i ∉ symmDiff L L_hyp} =
        (1 - languageDist D L L_hyp) ^ k := by
    rw [hset, Measure.real, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow]
    exact congrArg (· ^ k) hcompl_real
  rw [hpi_real]
  have hpow_lt : (1 - languageDist D L L_hyp) ^ k < (1 - ε) ^ k :=
    pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr hd_le_one) hk_pos.ne'
  have hpow_le : (1 - ε) ^ k ≤ Real.exp (-ε * (k : ℝ)) := by
    have h1 : 0 ≤ 1 - ε := sub_nonneg.mpr hε1.le
    calc
      (1 - ε) ^ k ≤ (Real.exp (-ε)) ^ k := by
        gcongr
        linarith [Real.add_one_le_exp (-ε)]
      _ = Real.exp ((k : ℝ) * (-ε)) := (Real.exp_nat_mul (-ε) k).symm
      _ = Real.exp (-ε * (k : ℝ)) := by ring_nf
  have hexp_le : Real.exp (-ε * (k : ℝ)) ≤ δ / (2 : ℝ) ^ (r + 1) := by
    have hεk : Real.log (1 / δ) + ((r + 1 : ℕ) : ℝ) * Real.log 2 ≤ ε * (k : ℝ) := by
      have hmul := (div_le_iff₀ hε).mp hk
      linarith
    calc
      Real.exp (-ε * (k : ℝ))
        ≤ Real.exp (-(Real.log (1 / δ) + ((r + 1 : ℕ) : ℝ) * Real.log 2)) := by
          gcongr
          linarith
      _ = Real.exp (-Real.log (1 / δ)) * Real.exp (-(((r + 1 : ℕ) : ℝ) * Real.log 2)) := by
          rw [neg_add, Real.exp_add]
      _ = δ * ((2 : ℝ) ^ (r + 1))⁻¹ := by
          congr 1
          · rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ0)]
            field_simp [hδ0.ne']
          · rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ = δ / (2 : ℝ) ^ (r + 1) := div_eq_mul_inv _ _
  exact lt_of_lt_of_le hpow_lt (le_trans hpow_le hexp_le)

/-- **PAC `L*` union bound across all rounds** (Section 2, `main.tex:423–426`):
if at each round `r : ℕ` the probability of terminating early with a hypothesis at distance
`> ε` is strictly less than `δ / 2 ^ (r + 1)` (as ensured by `pac_round_miss_prob_lt`), then the
overall probability of an `ε`-bad early termination across all rounds is strictly less than `δ`. -/
theorem pac_union_bound_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) (bad : ℕ → Set Ω)
    (hbad : ∀ r : ℕ, μ.real (bad r) < δ / (2 : ℝ) ^ (r + 1)) :
    μ.real (⋃ r : ℕ, bad r) < δ := by
  have hsum_geom : HasSum (fun r : ℕ ↦ δ / (2 : ℝ) ^ (r + 1)) δ := by
    have h1 : HasSum (fun r : ℕ ↦ ((1 / 2 : ℝ) ^ r)) 2 := by
      have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      norm_num at h
      exact h
    have h2 : HasSum (fun r : ℕ ↦ (δ / 2) * (1 / 2 : ℝ) ^ r) ((δ / 2) * 2) := h1.mul_left (δ / 2)
    have hval : (δ / 2) * 2 = δ := by ring
    rw [hval] at h2
    refine h2.congr_fun fun r ↦ ?_
    rw [pow_succ, one_div, inv_pow]
    ring
  have hsummable_mu : Summable (fun r : ℕ ↦ μ.real (bad r)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun r ↦ (hbad r).le) hsum_geom.summable
  have hlt_tsum : ∑' r : ℕ, μ.real (bad r) < ∑' r : ℕ, δ / (2 : ℝ) ^ (r + 1) :=
    hsummable_mu.tsum_lt_tsum (i := 0) (fun r ↦ (hbad r).le) (hbad 0) hsum_geom.summable
  have hmeas_le : μ.real (⋃ r : ℕ, bad r) ≤ ∑' r : ℕ, μ.real (bad r) := by
    have h1 : μ (⋃ r : ℕ, bad r) ≤ ∑' r : ℕ, μ (bad r) := measure_iUnion_le bad
    have hfin : ∑' r : ℕ, μ (bad r) ≠ ⊤ := by
      have hle_enn : ∑' r : ℕ, μ (bad r) ≤ ∑' r : ℕ, ENNReal.ofReal (δ / (2 : ℝ) ^ (r + 1)) := by
        refine CompleteLattice.summable.tsum_le_tsum (fun r ↦ ?_) CompleteLattice.summable
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ (bad r))]
        exact ENNReal.ofReal_le_ofReal (hbad r).le
      have hsum_enn : ∑' r : ℕ, ENNReal.ofReal (δ / (2 : ℝ) ^ (r + 1)) = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ by positivity) hsum_geom.summable,
          hsum_geom.tsum_eq]
      exact ne_top_of_le_ne_top (hsum_enn ▸ ENNReal.ofReal_ne_top) hle_enn
    calc
      μ.real (⋃ r : ℕ, bad r)
        = (μ (⋃ r : ℕ, bad r)).toReal := rfl
      _ ≤ (∑' r : ℕ, μ (bad r)).toReal := ENNReal.toReal_mono hfin h1
      _ = ∑' r : ℕ, (μ (bad r)).toReal :=
          ENNReal.tsum_toReal_eq (fun r ↦ measure_ne_top μ (bad r))
  linarith [hsum_geom.tsum_eq]

end StatisticalBounds

section CounterDFAComputability

variable {α Q : Type*}

/-- Every counter DFA language `L(A_c) = L(A) ∪ {w | c̄(w) ≤ 0}` over a finite primcodable
alphabet is computable (`ComputablePred`) (Section 3.2, Section 5 `main.tex:859`). -/
theorem counterLanguage_computablePred [Finite α] [Primcodable α] [Finite Q]
    (A : DFA α Q) (c : Option α → ℤ) :
    ComputablePred (· ∈ counterLanguage A c) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let stepFin : Fin (Fintype.card Q) × α → Fin (Fintype.card Q) :=
    fun p ↦ eQ (A.step (eQ.symm p.1) p.2)
  have hstep_prim : Primrec stepFin := Primrec.dom_finite stepFin
  have heval_prim : Primrec (fun w : List α ↦ eQ (A.eval w)) := by
    have hfold : (fun w : List α ↦ eQ (A.eval w)) =
        (fun w : List α ↦ w.foldl (fun s a ↦ stepFin (s, a)) (eQ A.start)) := by
      funext w
      have hgen : ∀ (q : Q) (u : List α),
          eQ (A.evalFrom q u) = u.foldl (fun s a ↦ stepFin (s, a)) (eQ q) := by
        intro q u
        induction u generalizing q with
        | nil => rfl
        | cons a u ih =>
          rw [DFA.evalFrom_cons, List.foldl_cons, ih]
          simp [stepFin]
      exact hgen A.start w
    rw [hfold]
    exact Primrec.list_foldl Primrec.id (Primrec.const (eQ A.start))
      (hstep_prim.comp Primrec.snd)
  let accFin : Fin (Fintype.card Q) → Bool := fun s ↦ decide (eQ.symm s ∈ A.accept)
  have hacc_prim : Primrec accFin := Primrec.dom_finite accFin
  let posPart : Option α → ℕ := fun o ↦ (c o).toNat
  let negPart : Option α → ℕ := fun o ↦ (-c o).toNat
  have hpart_diff : ∀ o : Option α, ((posPart o : ℤ) - (negPart o : ℤ)) = c o := fun o ↦ by
    dsimp only [posPart, negPart]
    omega
  let stepPair : (ℕ × ℕ) × α → ℕ × ℕ :=
    fun p ↦ (p.1.1 + posPart (some p.2), p.1.2 + negPart (some p.2))
  let cPair : List α → ℕ × ℕ :=
    fun w ↦ w.foldl (fun acc a ↦ stepPair (acc, a)) (posPart none, negPart none)
  have hcPair_diff : ∀ w : List α,
      ((cPair w).1 : ℤ) - ((cPair w).2 : ℤ) = counterEval c w := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      simpa [cPair] using hpart_diff none
    | append_singleton u a ih =>
      rw [counterEval_append_singleton]
      have hstep : cPair (u ++ [a]) =
          ((cPair u).1 + posPart (some a), (cPair u).2 + negPart (some a)) := by
        simp [cPair, stepPair]
      rw [hstep]
      have ha := hpart_diff (some a)
      push_cast
      linarith
  have hpos_prim : Primrec (fun a : α ↦ posPart (some a)) := Primrec.dom_finite _
  have hneg_prim : Primrec (fun a : α ↦ negPart (some a)) := Primrec.dom_finite _
  have hstepPair_prim : Primrec stepPair :=
    Primrec.pair
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (hpos_prim.comp Primrec.snd))
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (hneg_prim.comp Primrec.snd))
  have hcPair_prim : Primrec cPair :=
    Primrec.list_foldl Primrec.id (Primrec.const (posPart none, negPart none))
      (hstepPair_prim.comp Primrec.snd)
  have hle_prim : Primrec (fun w : List α ↦ decide ((cPair w).1 ≤ (cPair w).2)) :=
    PrimrecPred.decide
      (PrimrecRel.comp Primrec.nat_le (Primrec.fst.comp hcPair_prim)
        (Primrec.snd.comp hcPair_prim))
  have hdec_prim : Primrec (fun w : List α ↦
      accFin (eQ (A.eval w)) || decide ((cPair w).1 ≤ (cPair w).2)) :=
    Primrec.or.comp (hacc_prim.comp heval_prim) hle_prim
  refine ComputablePred.computable_iff.mpr
    ⟨fun w ↦ accFin (eQ (A.eval w)) || decide ((cPair w).1 ≤ (cPair w).2), hdec_prim.to_comp, ?_⟩
  ext w
  rw [mem_counterLanguage, DFA.mem_accepts]
  have hiff_le : (cPair w).1 ≤ (cPair w).2 ↔ counterEval c w ≤ 0 := by
    rw [← hcPair_diff w]
    omega
  simp [accFin, hiff_le]

/-- Every counter DFA language `L(A_c)` over a finite primcodable alphabet is recursively
enumerable (`REPred`) (Section 5, `main.tex:859`). -/
theorem counterLanguage_rePred [Finite α] [Primcodable α] [Finite Q]
    (A : DFA α Q) (c : Option α → ℤ) :
    REPred (· ∈ counterLanguage A c) :=
  (counterLanguage_computablePred A c).to_re

end CounterDFAComputability

section InvariantNoisyInputExamples

variable {α : Type*}

/-- Under noisy input perturbation, the universal language `α*` has inclusion probability `1`
on every word (`main.tex:896–897`). -/
theorem noisyInputProb_top [Fintype α] (hα : 1 < Fintype.card α) (p : ℝ) (w : List α) :
    noisyInputProb (⊤ : Language α) p w = 1 := by
  classical
  rw [noisyInputProb_eq_sum]
  have htop : ∀ f : Fin w.length → α, List.ofFn f ∈ (⊤ : Language α) := fun _ ↦ trivial
  have hpt : ∀ f : Fin w.length → α,
      (if List.ofFn f ∈ (⊤ : Language α) then noisyWordProb p w (List.ofFn f) else 0) =
        noisyWordProb p w (List.ofFn f) := fun f ↦ by
    have hf := htop f
    simp only [hf, ↓reduceIte]
  simp_rw [hpt]
  exact sum_noisyWordProb_ofFn hα p w

/-- Almost surely `(α*)^{← p} = α*` (`main.tex:896–897`). -/
theorem noisyInput_top_ae_eq [Fintype α] (hα : 1 < Fintype.card α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ ω ∂(noisyInput hα (⊤ : Language α) hp0 hp1).measure, toLanguage ω = ⊤ := by
  let R := noisyInput hα (⊤ : Language α) hp0 hp1
  have hword : ∀ w : List α, ∀ᵐ ω ∂R.measure, w ∈ toLanguage ω := by
    intro w
    rw [ae_iff]
    change R.measure {ω | w ∉ toLanguage ω} = 0
    rw [R.measure_notMem_word w, noisyInput_prob, noisyInputProb_top hα p w, sub_self,
      ENNReal.ofReal_zero]
  have hall : ∀ᵐ ω ∂R.measure, ∀ w : List α, w ∈ toLanguage ω := ae_all_iff.mpr hword
  filter_upwards [hall] with ω hω
  ext w
  exact ⟨fun _ ↦ trivial, fun _ ↦ hω w⟩

/-- Under noisy input perturbation, the odd-length language `{w | Odd |w|}` has deterministic
inclusion probability `1` on odd-length words and `0` on even-length words (`main.tex:898–900`). -/
theorem noisyInputProb_oddLength [Fintype α] (hα : 1 < Fintype.card α) (p : ℝ) (w : List α) :
    noisyInputProb ({u : List α | Odd u.length} : Language α) p w =
      if Odd w.length then 1 else 0 := by
  classical
  let L : Language α := {u | Odd u.length}
  change noisyInputProb L p w = if Odd w.length then 1 else 0
  rw [noisyInputProb_eq_sum L p w]
  by_cases hodd : Odd w.length
  · simp only [hodd, ↓reduceIte]
    have hpt : ∀ f : Fin w.length → α,
        (if List.ofFn f ∈ L then noisyWordProb p w (List.ofFn f) else 0) =
          noisyWordProb p w (List.ofFn f) := by
      intro f
      have hmem : List.ofFn f ∈ L := by
        change Odd (List.ofFn f).length
        simpa using hodd
      simp only [hmem, ↓reduceIte]
    simp_rw [hpt]
    exact sum_noisyWordProb_ofFn hα p w
  · simp only [hodd, ↓reduceIte]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    have hnmem : List.ofFn f ∉ L := by
      change ¬ Odd (List.ofFn f).length
      simpa using hodd
    simp only [hnmem, ↓reduceIte]

/-- Almost surely the noisy-input perturbation of the odd-length language equals the odd-length
language (`main.tex:898–900`). -/
theorem noisyInput_oddLength_ae_eq [Fintype α] (hα : 1 < Fintype.card α)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ ω ∂(noisyInput hα ({u : List α | Odd u.length} : Language α) hp0 hp1).measure,
      toLanguage ω = {u : List α | Odd u.length} := by
  let L : Language α := {u | Odd u.length}
  let R := noisyInput hα L hp0 hp1
  have hword : ∀ w : List α, ∀ᵐ ω ∂R.measure, (w ∈ toLanguage ω ↔ w ∈ L) := by
    intro w
    by_cases hodd : Odd w.length
    · have h1 : R.prob w = 1 := by
        rw [noisyInput_prob, noisyInputProb_oddLength hα p w]
        simp only [hodd, ↓reduceIte]
      rw [ae_iff]
      have hsub : {ω | ¬ (w ∈ toLanguage ω ↔ w ∈ L)} ⊆ {ω | w ∉ toLanguage ω} := by
        intro ω hω
        have hwL : w ∈ L := hodd
        simpa [hwL] using hω
      refine measure_mono_null hsub ?_
      rw [R.measure_notMem_word w, h1, sub_self, ENNReal.ofReal_zero]
    · have h0 : R.prob w = 0 := by
        rw [noisyInput_prob, noisyInputProb_oddLength hα p w]
        simp only [hodd, ↓reduceIte]
      rw [ae_iff]
      have hsub : {ω | ¬ (w ∈ toLanguage ω ↔ w ∈ L)} ⊆ {ω | w ∈ toLanguage ω} := by
        intro ω hω
        have hwL : w ∉ L := hodd
        simpa [hwL] using hω
      refine measure_mono_null hsub ?_
      rw [R.measure_mem_word w, h0, ENNReal.ofReal_zero]
  have hall : ∀ᵐ ω ∂R.measure, ∀ w : List α, (w ∈ toLanguage ω ↔ w ∈ L) := ae_all_iff.mpr hword
  filter_upwards [hall] with ω hω
  ext w
  exact hω w

end InvariantNoisyInputExamples

end Papers.arxiv_2209_10315
