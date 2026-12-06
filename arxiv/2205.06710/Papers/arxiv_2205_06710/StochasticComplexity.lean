module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Bellavia, Eugenio Fabrizi,
   Benedetta Morini, "Linesearch Newton-CG methods for convex optimization with noise",
   arXiv:2205.06710, https://arxiv.org/abs/2205.06710. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06710.Setting
public import Papers.arxiv_2205_06710.StochasticCounting

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Stochastic Process Complexity and Expected Hitting-Time Bounds

Formalizes the stochastic-process complexity framework of Bellavia, Fabrizi, and Morini
(`arXiv:2205.06710`, Sections 3.1 and 4.1) using canonical start-of-iteration filtration indexing
`ℱ k` and exact `ENat.toENNReal (N ω)` expectations:
- **Theorem 3.3** (eq. (25) — Berahas, Cao, and Scheinberg 2019, Theorem 3.13):
  unconditional expected hitting-time bounds `berahas_cao_scheinberg_expected_hitting_time_of_le`
  and `berahas_cao_scheinberg_expected_hitting_time` on the `τ`-grid (`h (t_bar)`), together with
  the grid-free counterpart `berahas_cao_scheinberg_expected_hitting_time_gridfree`
  (`h (τ * t_bar)` under `t_bar ≤ t_max` alone), via integer step-level potential counters
  (`upCount`, `downCount`, `stepLevel`), pathwise counting inequalities (`StochasticCounting`),
  conditional expectation on `ℱ k`, and monotone convergence (`iSup_truncN_eq_toENNReal`);
- **Theorem 4.4 / Cartis–Scheinberg Theorem 2.1** (`main.tex:767-775`, eq. (33)): specializations
  `cartis_scheinberg_expected_hitting_time_of_le`, `cartis_scheinberg_expected_hitting_time`, and
  grid-free `cartis_scheinberg_expected_hitting_time_gridfree` to the zero-residual regime
  `r_eps = 0` with `δ_g < 1 / 2` and `t_bar ≤ t_0`;
- `erratum_non_grid_t0_exceeds_printed_bound`: counterexample showing that the printed `h (t_bar)`
  bound fails without `τ`-grid alignment when non-grid `t_0` oscillates across `t_bar`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_06710

section ExpectedHittingTime

private lemma setIntegral_indicator_not_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {I : ℕ → Ω → Prop} {δ_g : ℝ}
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω})
    (hI_acc : IsProbAccurateGradient P ℱ I δ_g)
    {k : ℕ} {E : Set Ω} (hE : MeasurableSet[ℱ k] E) :
    ∫ ω in E, Set.indicator {ω' | ¬ I k ω'} (fun _ ↦ (1 : ℝ)) ω ∂P ≤ δ_g * P.real E := by
  have hImΩ : MeasurableSet {ω' | I k ω'} := ℱ.le (k + 1) _ (hI_meas k)
  let fI : Ω → ℝ := Set.indicator {ω' | I k ω'} (fun _ ↦ (1 : ℝ))
  let fNot : Ω → ℝ := Set.indicator {ω' | ¬ I k ω'} (fun _ ↦ (1 : ℝ))
  have hfI_int : Integrable fI P := (integrable_const (1 : ℝ)).indicator hImΩ
  have hfNot_int : Integrable fNot P := (integrable_const (1 : ℝ)).indicator hImΩ.compl
  have hae : ∀ᵐ ω ∂P, 1 - δ_g ≤ P[fI | ℱ k] ω :=
    (isProbAccurateGradient_def.mp hI_acc).2.2 k
  have hcond_eq : ∫ ω in E, P[fI | ℱ k] ω ∂P = ∫ ω in E, fI ω ∂P :=
    MeasureTheory.setIntegral_condExp (ℱ.le k) hfI_int hE
  have hmono : ∫ _ in E, (1 - δ_g) ∂P ≤ ∫ ω in E, P[fI | ℱ k] ω ∂P :=
    setIntegral_mono_ae (integrable_const (1 - δ_g)).integrableOn
      integrable_condExp.integrableOn hae
  have hconst : ∫ _ in E, (1 - δ_g) ∂P = (1 - δ_g) * P.real E := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hsum_one : ∀ ω : Ω, fI ω + fNot ω = (1 : ℝ) := by
    intro ω
    by_cases h : I k ω <;> simp [fI, fNot, h]
  have hadd : ∫ ω in E, fI ω ∂P + ∫ ω in E, fNot ω ∂P = P.real E := by
    rw [← integral_add hfI_int.integrableOn hfNot_int.integrableOn]
    simp_rw [hsum_one]
    rw [setIntegral_const, smul_eq_mul, mul_one]
  linarith

private lemma measurableSet_truncN_preimage
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {N : Ω → ℕ∞}
    (hN_stop : ∀ k, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω}) (M : ℕ) :
    Measurable (truncN N M) := by
  refine measurable_to_nat fun ω₀ ↦ ?_
  set n : ℕ := truncN N M ω₀
  have heq : truncN N M ⁻¹' {n} =
      {ω | n = 0 ∨ (((n - 1 : ℕ) : ℕ∞) < N ω ∧ n - 1 < M)} ∩
        {ω | (n : ℕ∞) < N ω ∧ n < M}ᶜ := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro hω
      constructor
      · rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
        · exact Or.inl hn0
        · right
          have hlt1 : n - 1 < truncN N M ω := by rw [hω]; exact Nat.sub_lt hn_pos Nat.one_pos
          have hM1 : n - 1 < M := lt_of_lt_of_le hlt1 (truncN_le N M ω)
          exact ⟨(lt_truncN_iff hM1).mp hlt1, hM1⟩
      · intro ⟨hN, hM⟩
        have hlt2 : n < truncN N M ω := (lt_truncN_iff hM).mpr hN
        omega
    · rintro ⟨hlow, hhigh⟩
      have hnotlt : ¬ (n < truncN N M ω) := by
        intro hlt
        have hM : n < M := lt_of_lt_of_le hlt (truncN_le N M ω)
        exact hhigh ⟨(lt_truncN_iff hM).mp hlt, hM⟩
      rcases hlow with hn0 | ⟨hN1, hM1⟩
      · omega
      · have hlt1 : n - 1 < truncN N M ω := (lt_truncN_iff hM1).mpr hN1
        omega
  rw [heq]
  have hmeas : ∀ k : ℕ, MeasurableSet {ω | (k : ℕ∞) < N ω ∧ k < M} := by
    intro k
    by_cases hk : k < M
    · simp only [hk, and_true]
      exact ℱ.le k _ (hN_stop k)
    · simp [hk]
  have hlow_meas : MeasurableSet {ω | n = 0 ∨ (((n - 1 : ℕ) : ℕ∞) < N ω ∧ n - 1 < M)} := by
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, false_or]
      exact hmeas (n - 1)
  exact hlow_meas.inter (hmeas n).compl

private lemma filter_card_eq_sum_indicator
    {Ω : Type*} {N : Ω → ℕ∞} {M : ℕ} (A : ℕ → Ω → Prop) [∀ k, DecidablePred (A k)] (ω : Ω) :
    (((Finset.range (truncN N M ω)).filter (fun k ↦ A k ω)).card : ℝ) =
      ∑ k ∈ Finset.range M,
        Set.indicator ({ω' | (k : ℕ∞) < N ω'} ∩ {ω' | A k ω'}) (fun _ ↦ (1 : ℝ)) ω := by
  classical
  have hsub : Finset.range (truncN N M ω) ⊆ Finset.range M :=
    Finset.range_mono (truncN_le N M ω)
  rw [← Finset.sum_boole]
  symm
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_tr : k < truncN N M ω := Finset.mem_range.mp hk
    have hkM : k < M := lt_of_lt_of_le hk_tr (truncN_le N M ω)
    have hN : (k : ℕ∞) < N ω := (lt_truncN_iff hkM).mp hk_tr
    by_cases hA : A k ω <;> simp [hN, hA]
  · intro k hk hnot
    have hkM : k < M := Finset.mem_range.mp hk
    have hnotN : ¬ ((k : ℕ∞) < N ω) := fun hN ↦
      hnot (Finset.mem_range.mpr ((lt_truncN_iff hkM).mpr hN))
    simp [hnotN]

private lemma integrable_sum_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ k < M, Integrable (f k) P) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range M, f k ω) P := by
  induction M with
  | zero => simp
  | succ M ih =>
    have heq : (fun ω ↦ ∑ k ∈ Finset.range (M + 1), f k ω) =
        fun ω ↦ (∑ k ∈ Finset.range M, f k ω) + f M ω := by
      ext ω; exact Finset.sum_range_succ _ M
    rw [heq]
    exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf M (Nat.lt_succ_self M))

private lemma integral_sum_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ k < M, Integrable (f k) P) :
    ∫ ω, (∑ k ∈ Finset.range M, f k ω) ∂P = ∑ k ∈ Finset.range M, ∫ ω, f k ω ∂P := by
  induction M with
  | zero => simp
  | succ M ih =>
    have heq : (fun ω ↦ ∑ k ∈ Finset.range (M + 1), f k ω) =
        fun ω ↦ (∑ k ∈ Finset.range M, f k ω) + f M ω := by
      ext ω; exact Finset.sum_range_succ _ M
    rw [heq, integral_add (integrable_sum_range M f fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))
      (hf M (Nat.lt_succ_self M)), ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk),
      Finset.sum_range_succ]

private lemma integrable_filter_card
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Ω → ℕ∞}
    (hN_stop : ∀ k, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω})
    {A : ℕ → Ω → Prop} [∀ k, DecidablePred (A k)]
    (hA_meas : ∀ k, MeasurableSet {ω | A k ω}) (M : ℕ) :
    Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter (fun k ↦ A k ω)).card : ℝ)) P := by
  have heq : (fun ω ↦ (((Finset.range (truncN N M ω)).filter (fun k ↦ A k ω)).card : ℝ)) =
      fun ω ↦ ∑ k ∈ Finset.range M,
        Set.indicator ({ω' | (k : ℕ∞) < N ω'} ∩ {ω' | A k ω'}) (fun _ ↦ (1 : ℝ)) ω :=
    funext (filter_card_eq_sum_indicator A)
  rw [heq]
  refine integrable_sum_range M _ fun k _ ↦ ?_
  have hmeas : MeasurableSet ({ω' | (k : ℕ∞) < N ω'} ∩ {ω' | A k ω'}) :=
    (ℱ.le k _ (hN_stop k)).inter (hA_meas k)
  exact (integrable_const (1 : ℝ)).indicator hmeas

private lemma integral_filter_card_not_I_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Ω → ℕ∞}
    (hN_stop : ∀ k, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω})
    {I : ℕ → Ω → Prop} [∀ k, DecidablePred (I k)] {δ_g : ℝ}
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω})
    (hI_acc : IsProbAccurateGradient P ℱ I δ_g)
    {A : ℕ → Ω → Prop} [∀ k, DecidablePred (A k)]
    (hA_pred : ∀ k, MeasurableSet[ℱ k] {ω | A k ω}) (M : ℕ) :
    ∫ ω, (((Finset.range (truncN N M ω)).filter (fun k ↦ A k ω ∧ ¬ I k ω)).card : ℝ) ∂P ≤
      δ_g * ∫ ω, (((Finset.range (truncN N M ω)).filter (fun k ↦ A k ω)).card : ℝ) ∂P := by
  have hAmΩ : ∀ k, MeasurableSet {ω | A k ω} := fun k ↦ ℱ.le k _ (hA_pred k)
  have hImΩ : ∀ k, MeasurableSet {ω | I k ω} := fun k ↦ ℱ.le (k + 1) _ (hI_meas k)
  have h1 : (fun ω ↦ (((Finset.range (truncN N M ω)).filter (fun k ↦ A k ω ∧ ¬ I k ω)).card : ℝ)) =
      fun ω ↦ ∑ k ∈ Finset.range M,
        Set.indicator ({ω' | (k : ℕ∞) < N ω'} ∩ {ω' | A k ω' ∧ ¬ I k ω'}) (fun _ ↦ (1 : ℝ)) ω :=
    funext (filter_card_eq_sum_indicator (fun k ω ↦ A k ω ∧ ¬ I k ω))
  have h2 : (fun ω ↦ (((Finset.range (truncN N M ω)).filter (fun k ↦ A k ω)).card : ℝ)) =
      fun ω ↦ ∑ k ∈ Finset.range M,
        Set.indicator ({ω' | (k : ℕ∞) < N ω'} ∩ {ω' | A k ω'}) (fun _ ↦ (1 : ℝ)) ω :=
    funext (filter_card_eq_sum_indicator A)
  have hL := integral_sum_range (P := P) M
    (fun k ω ↦
      Set.indicator ({ω' | (k : ℕ∞) < N ω'} ∩ {ω' | A k ω' ∧ ¬ I k ω'}) (fun _ ↦ (1 : ℝ)) ω)
    (fun k _ ↦ (integrable_const (1 : ℝ)).indicator
      ((ℱ.le k _ (hN_stop k)).inter ((hAmΩ k).inter (hImΩ k).compl)))
  have hR := integral_sum_range (P := P) M
    (fun k ω ↦ Set.indicator ({ω' | (k : ℕ∞) < N ω'} ∩ {ω' | A k ω'}) (fun _ ↦ (1 : ℝ)) ω)
    (fun k _ ↦ (integrable_const (1 : ℝ)).indicator
      ((ℱ.le k _ (hN_stop k)).inter (hAmΩ k)))
  rw [h1, h2, hL, hR, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let E : Set Ω := {ω' | (k : ℕ∞) < N ω'} ∩ {ω' | A k ω'}
  have hE : MeasurableSet[ℱ k] E := (hN_stop k).inter (hA_pred k)
  have hEmΩ : MeasurableSet E := ℱ.le k E hE
  have hset_eq : {ω' | (k : ℕ∞) < N ω'} ∩ {ω' | A k ω' ∧ ¬ I k ω'} = E ∩ {ω' | ¬ I k ω'} := by
    ext ω; simp [E, and_assoc]
  have hind_eq : (E ∩ {ω' | ¬ I k ω'}).indicator (fun _ ↦ (1 : ℝ)) =
      E.indicator ({ω' | ¬ I k ω'}.indicator (fun _ ↦ (1 : ℝ))) := by
    ext ω; by_cases hω : ω ∈ E <;> by_cases hI : I k ω <;> simp [hω, hI]
  rw [hset_eq, hind_eq, integral_indicator hEmΩ,
    integral_indicator_const (1 : ℝ) hEmΩ, smul_eq_mul, mul_one]
  exact setIntegral_indicator_not_le hI_meas hI_acc hE

private lemma h_tbar_pos_of_le_mul
    {t_bar t_max τ : ℝ} {h : ℝ → ℝ}
    (ht_bar_pos : 0 < t_bar) (hτ_pos : 0 < τ) (hτ_lt_one : τ < 1)
    (ht_bar_le : t_bar ≤ τ * t_max) (hh_pos : ∀ t ∈ Set.Ioc 0 t_max, 0 < h t) :
    0 < h t_bar := by
  have ht_max_pos : 0 < t_max :=
    pos_of_mul_pos_right (lt_of_lt_of_le ht_bar_pos ht_bar_le) hτ_pos.le
  have ht_bar_le_max : t_bar ≤ t_max :=
    ht_bar_le.trans (mul_le_of_le_one_left ht_max_pos.le hτ_lt_one.le)
  exact hh_pos t_bar ⟨ht_bar_pos, ht_bar_le_max⟩

/-- Expectation bound on the truncated stopping time `truncN N M` for fixed horizon `M : ℕ`. -/
private theorem truncated_expectation_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {T : ℕ → Ω → ℝ}
    {I S : ℕ → Ω → Prop} [∀ k, DecidablePred (I k)] [∀ k, DecidablePred (S k)]
    {N : Ω → ℕ∞}
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | S k ω})
    (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hN_stop : ∀ k, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω})
    {t_bar t_0 t_max τ δ_g γ B D0 : ℝ} {h : ℝ → ℝ}
    (ht_bar_pos : 0 < t_bar)
    (hτ_pos : 0 < τ) (hτ_lt_one : τ < 1) (ht_bar_le : t_bar ≤ τ * t_max)
    (h0_grid : ∃ m₀ : ℤ, t_0 = τ⁻¹ ^ m₀ * t_bar)
    (hmax_grid : ∃ m_max : ℤ, t_max = τ⁻¹ ^ m_max * t_bar)
    (hγ_nonneg : 0 ≤ γ) (hγ_lt_one : γ < 1)
    (h12δ : 0 < 1 - 2 * δ_g) (hdenom_pos : 0 < (1 - 2 * δ_g) ^ 2 - γ)
    (hB_nonneg : 0 ≤ B) (hD0_nonneg : 0 ≤ D0)
    (hD0_ge : (max 0 (-floorStepLevel τ t_bar t_0) : ℝ) ≤ D0)
    (hh_pos : ∀ t ∈ Set.Ioc 0 t_max, 0 < h t)
    (hI_acc : IsProbAccurateGradient P ℱ I δ_g)
    (hT0 : ∀ ω, T 0 ω = t_0)
    (hT_pos : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → 0 < T k ω)
    (hT_succ : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T (k + 1) ω = if S k ω then min t_max (τ⁻¹ * T k ω) else τ * T k ω)
    (h_ii_imp : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → T k ω ≤ t_bar → I k ω → S k ω)
    (M : ℕ)
    (hlyapM : ∀ ω : Ω,
      (1 - γ) * (((Finset.range (truncN N M ω)).filter
          (fun k ↦ I k ω ∧ S k ω ∧ t_bar ≤ T k ω)).card : ℝ) ≤
        B / h t_bar +
          γ * (((Finset.range (truncN N M ω)).filter
            (fun k ↦ S k ω ∧ ¬ (I k ω ∧ t_bar ≤ T k ω))).card : ℝ)) :
    ∫ ω, (truncN N M ω : ℝ) ∂P ≤
      (2 * (1 - δ_g) / ((1 - 2 * δ_g) ^ 2 - γ)) *
        (2 * B / h t_bar + (1 - γ) * (upCount τ t_bar t_0 : ℝ) + D0) := by
  classical
  have hh_tbar_pos : 0 < h t_bar :=
    h_tbar_pos_of_le_mul ht_bar_pos hτ_pos hτ_lt_one ht_bar_le hh_pos
  have hδ_pos : 0 < δ_g := (isProbAccurateGradient_def.mp hI_acc).1
  have hm_lt : ∀ (ω : Ω) (k : ℕ), k < truncN N M ω → (k : ℕ∞) < N ω := fun ω k hk ↦
    (lt_truncN_iff (lt_of_lt_of_le hk (truncN_le N M ω))).mp hk
  have hT_meas_mΩ : ∀ k, Measurable (T k) := fun k ↦
    (hT_meas k).measurable.mono (ℱ.le k) le_rfl
  have hI_meas_mΩ : ∀ k, MeasurableSet {ω | I k ω} := fun k ↦ ℱ.le (k + 1) _ (hI_meas k)
  have hS_meas_mΩ : ∀ k, MeasurableSet {ω | S k ω} := fun k ↦ ℱ.le (k + 1) _ (hS_meas k)
  have hbelow_pred : ∀ k, MeasurableSet[ℱ k] {ω | T k ω ≤ t_bar} := fun k ↦
    (hT_meas k).measurable measurableSet_Iic
  have habove_pred : ∀ k, MeasurableSet[ℱ k] {ω | t_bar < T k ω} := fun k ↦
    (hT_meas k).measurable measurableSet_Ioi
  have hE_below_F := integral_filter_card_not_I_le hN_stop hI_meas hI_acc hbelow_pred M
  have hE_above_F := integral_filter_card_not_I_le hN_stop hI_meas hI_acc habove_pred M
  have hU0_eq : (max 0 (stepLevel τ t_bar t_0) : ℝ) = (upCount τ t_bar t_0 : ℝ) := by
    have hcast : max 0 (stepLevel τ t_bar t_0) = (upCount τ t_bar t_0 : ℤ) :=
      (upCount_cast_eq_max_stepLevel τ t_bar t_0).symm
    exact_mod_cast hcast
  have hpath1 : ∀ ω, (truncN N M ω : ℝ) =
      (((Finset.range (truncN N M ω)).filter (fun k ↦ t_bar < T k ω)).card : ℝ) +
      (((Finset.range (truncN N M ω)).filter (fun k ↦ T k ω ≤ t_bar)).card : ℝ) := by
    intro ω
    have h1 := (pathwise_count_system hτ_pos hτ_lt_one ht_bar_pos ht_bar_le h0_grid hmax_grid
      (hT0 ω) (fun k hk ↦ hT_pos ω k (hm_lt ω k hk))
      (fun k hk ↦ hT_succ ω k (hm_lt ω k hk))
      (fun k hk hle hIk ↦ h_ii_imp ω k (hm_lt ω k hk) hle hIk)).1
    linarith
  have hpath2 : ∀ ω,
      (((Finset.range (truncN N M ω)).filter
        (fun k ↦ I k ω ∧ S k ω ∧ t_bar ≤ T k ω)).card : ℝ) =
      (((Finset.range (truncN N M ω)).filter
        (fun k ↦ I k ω ∧ S k ω ∧ T k ω = t_bar)).card : ℝ) +
      (((Finset.range (truncN N M ω)).filter
        (fun k ↦ I k ω ∧ S k ω ∧ t_bar < T k ω)).card : ℝ) := fun ω ↦
    (pathwise_count_system hτ_pos hτ_lt_one ht_bar_pos ht_bar_le h0_grid hmax_grid (hT0 ω)
      (fun k hk ↦ hT_pos ω k (hm_lt ω k hk))
      (fun k hk ↦ hT_succ ω k (hm_lt ω k hk))
      (fun k hk hle hIk ↦ h_ii_imp ω k (hm_lt ω k hk) hle hIk)).2.1
  have hpath3 : ∀ ω,
      (((Finset.range (truncN N M ω)).filter (fun k ↦ T k ω ≤ t_bar)).card : ℝ) ≤
      (((Finset.range (truncN N M ω)).filter
        (fun k ↦ I k ω ∧ S k ω ∧ T k ω = t_bar)).card : ℝ) + D0 +
      2 * (((Finset.range (truncN N M ω)).filter
        (fun k ↦ T k ω ≤ t_bar ∧ ¬ I k ω)).card : ℝ) := by
    intro ω
    have h3 :=
      (pathwise_count_system hτ_pos hτ_lt_one ht_bar_pos ht_bar_le h0_grid hmax_grid (hT0 ω)
        (fun k hk ↦ hT_pos ω k (hm_lt ω k hk))
        (fun k hk ↦ hT_succ ω k (hm_lt ω k hk))
        (fun k hk hle hIk ↦ h_ii_imp ω k (hm_lt ω k hk) hle hIk)).2.2.1
    linarith
  have hpath4 : ∀ ω,
      (((Finset.range (truncN N M ω)).filter (fun k ↦ t_bar < T k ω)).card : ℝ) ≤
      (upCount τ t_bar t_0 : ℝ) +
      2 * (((Finset.range (truncN N M ω)).filter
        (fun k ↦ I k ω ∧ S k ω ∧ t_bar < T k ω)).card : ℝ) +
      2 * (((Finset.range (truncN N M ω)).filter
        (fun k ↦ t_bar < T k ω ∧ ¬ I k ω)).card : ℝ) +
      (((Finset.range (truncN N M ω)).filter (fun k ↦ T k ω ≤ t_bar)).card : ℝ) := by
    intro ω
    have h4 :=
      (pathwise_count_system hτ_pos hτ_lt_one ht_bar_pos ht_bar_le h0_grid hmax_grid (hT0 ω)
        (fun k hk ↦ hT_pos ω k (hm_lt ω k hk))
        (fun k hk ↦ hT_succ ω k (hm_lt ω k hk))
        (fun k hk hle hIk ↦ h_ii_imp ω k (hm_lt ω k hk) hle hIk)).2.2.2.1
    rwa [hU0_eq] at h4
  have hpath5 : ∀ ω,
      (((Finset.range (truncN N M ω)).filter
        (fun k ↦ S k ω ∧ ¬ (I k ω ∧ t_bar ≤ T k ω))).card : ℝ) ≤
      D0 +
      (((Finset.range (truncN N M ω)).filter
        (fun k ↦ T k ω ≤ t_bar ∧ ¬ I k ω)).card : ℝ) +
      (((Finset.range (truncN N M ω)).filter
        (fun k ↦ t_bar < T k ω ∧ ¬ I k ω)).card : ℝ) := by
    intro ω
    have h5 :=
      (pathwise_count_system hτ_pos hτ_lt_one ht_bar_pos ht_bar_le h0_grid hmax_grid (hT0 ω)
        (fun k hk ↦ hT_pos ω k (hm_lt ω k hk))
        (fun k hk ↦ hT_succ ω k (hm_lt ω k hk))
        (fun k hk hle hIk ↦ h_ii_imp ω k (hm_lt ω k hk) hle hIk)).2.2.2.2
    linarith
  have hm_int_eq : ∫ ω, (truncN N M ω : ℝ) ∂P =
      ∫ ω, (((Finset.range (truncN N M ω)).filter (fun k ↦ t_bar < T k ω)).card : ℝ) ∂P +
      ∫ ω, (((Finset.range (truncN N M ω)).filter (fun k ↦ T k ω ≤ t_bar)).card : ℝ) ∂P := by
    have hIoi : ∀ k : ℕ, MeasurableSet {ω | t_bar < T k ω} :=
      fun k ↦ (hT_meas_mΩ k) measurableSet_Ioi
    have hIic : ∀ k : ℕ, MeasurableSet {ω | T k ω ≤ t_bar} :=
      fun k ↦ (hT_meas_mΩ k) measurableSet_Iic
    rw [← integral_add (integrable_filter_card hN_stop hIoi M)
      (integrable_filter_card hN_stop hIic M)]
    exact integral_congr_ae (Filter.Eventually.of_forall hpath1)
  have hInt_eq : ∀ _k : ℕ, Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter
      (fun j ↦ I j ω ∧ S j ω ∧ T j ω = t_bar)).card : ℝ)) P := fun _ ↦
    integrable_filter_card hN_stop (fun j ↦
      (hI_meas_mΩ j).inter
        ((hS_meas_mΩ j).inter ((hT_meas_mΩ j) (measurableSet_singleton t_bar)))) M
  have hInt_gt : ∀ _k : ℕ, Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter
      (fun j ↦ I j ω ∧ S j ω ∧ t_bar < T j ω)).card : ℝ)) P := fun _ ↦
    integrable_filter_card hN_stop (fun j ↦
      (hI_meas_mΩ j).inter ((hS_meas_mΩ j).inter ((hT_meas_mΩ j) measurableSet_Ioi))) M
  have hInt_le : Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter
      (fun j ↦ T j ω ≤ t_bar)).card : ℝ)) P :=
    integrable_filter_card hN_stop (fun j ↦ (hT_meas_mΩ j) measurableSet_Iic) M
  have hInt_gt0 : Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter
      (fun j ↦ t_bar < T j ω)).card : ℝ)) P :=
    integrable_filter_card hN_stop (fun j ↦ (hT_meas_mΩ j) measurableSet_Ioi) M
  have hInt_le_notI : Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter
      (fun j ↦ T j ω ≤ t_bar ∧ ¬ I j ω)).card : ℝ)) P :=
    integrable_filter_card hN_stop (fun j ↦
      ((hT_meas_mΩ j) measurableSet_Iic).inter (hI_meas_mΩ j).compl) M
  have hInt_gt_notI : Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter
      (fun j ↦ t_bar < T j ω ∧ ¬ I j ω)).card : ℝ)) P :=
    integrable_filter_card hN_stop (fun j ↦
      ((hT_meas_mΩ j) measurableSet_Ioi).inter (hI_meas_mΩ j).compl) M
  have hE_nSA_split :
      ∫ ω, (((Finset.range (truncN N M ω)).filter
        (fun k ↦ I k ω ∧ S k ω ∧ t_bar ≤ T k ω)).card : ℝ) ∂P =
      ∫ ω, (((Finset.range (truncN N M ω)).filter
        (fun k ↦ I k ω ∧ S k ω ∧ T k ω = t_bar)).card : ℝ) ∂P +
      ∫ ω, (((Finset.range (truncN N M ω)).filter
        (fun k ↦ I k ω ∧ S k ω ∧ t_bar < T k ω)).card : ℝ) ∂P := by
    rw [← integral_add (hInt_eq 0) (hInt_gt 0)]
    exact integral_congr_ae (Filter.Eventually.of_forall hpath2)
  have hE_below_step :
      (1 - 2 * δ_g) *
        ∫ ω, (((Finset.range (truncN N M ω)).filter (fun k ↦ T k ω ≤ t_bar)).card : ℝ) ∂P ≤
      ∫ ω, (((Finset.range (truncN N M ω)).filter
        (fun k ↦ I k ω ∧ S k ω ∧ T k ω = t_bar)).card : ℝ) ∂P + D0 := by
    have h1 := integral_mono hInt_le
      (((hInt_eq 0).add (integrable_const D0)).add (hInt_le_notI.const_mul 2)) hpath3
    simp only [Pi.add_apply] at h1
    rw [integral_add _ _, integral_add (hInt_eq 0) (integrable_const D0), integral_const,
      probReal_univ, one_smul, integral_const_mul] at h1
    · linarith
    · exact (hInt_eq 0).add (integrable_const D0)
    · exact hInt_le_notI.const_mul 2
  have hE_above_step :
      (1 - 2 * δ_g) *
        ∫ ω, (((Finset.range (truncN N M ω)).filter (fun k ↦ t_bar < T k ω)).card : ℝ) ∂P ≤
      (upCount τ t_bar t_0 : ℝ) +
        2 * ∫ ω, (((Finset.range (truncN N M ω)).filter
          (fun k ↦ I k ω ∧ S k ω ∧ t_bar < T k ω)).card : ℝ) ∂P +
        ∫ ω, (((Finset.range (truncN N M ω)).filter (fun k ↦ T k ω ≤ t_bar)).card : ℝ) ∂P := by
    have h1 := integral_mono hInt_gt0
      (((((integrable_const (upCount τ t_bar t_0 : ℝ)).add ((hInt_gt 0).const_mul 2)).add
        (hInt_gt_notI.const_mul 2))).add hInt_le) hpath4
    simp only [Pi.add_apply] at h1
    rw [integral_add _ _, integral_add _ _, integral_add (integrable_const _) _,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at h1
    · linarith
    · exact (hInt_gt 0).const_mul 2
    · exact (integrable_const _).add ((hInt_gt 0).const_mul 2)
    · exact hInt_gt_notI.const_mul 2
    · exact ((integrable_const _).add ((hInt_gt 0).const_mul 2)).add (hInt_gt_notI.const_mul 2)
    · exact hInt_le
  have hInt_nSB : Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter
      (fun j ↦ S j ω ∧ ¬ (I j ω ∧ t_bar ≤ T j ω))).card : ℝ)) P :=
    integrable_filter_card hN_stop (fun j ↦
      (hS_meas_mΩ j).inter ((hI_meas_mΩ j).inter ((hT_meas_mΩ j) measurableSet_Ici)).compl) M
  have hE_nSB :
      ∫ ω, (((Finset.range (truncN N M ω)).filter
        (fun k ↦ S k ω ∧ ¬ (I k ω ∧ t_bar ≤ T k ω))).card : ℝ) ∂P ≤
      D0 + δ_g * ∫ ω, (truncN N M ω : ℝ) ∂P := by
    have h1 := integral_mono hInt_nSB
      (((integrable_const D0).add hInt_le_notI).add hInt_gt_notI) hpath5
    simp only [Pi.add_apply] at h1
    rw [integral_add _ _, integral_add (integrable_const D0) hInt_le_notI, integral_const,
      probReal_univ, one_smul] at h1
    · nlinarith
    · exact (integrable_const D0).add hInt_le_notI
    · exact hInt_gt_notI
  have hInt_nSA : Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter
      (fun j ↦ I j ω ∧ S j ω ∧ t_bar ≤ T j ω)).card : ℝ)) P :=
    integrable_filter_card hN_stop (fun j ↦
      (hI_meas_mΩ j).inter ((hS_meas_mΩ j).inter ((hT_meas_mΩ j) measurableSet_Ici))) M
  have hE_nSA :
      (1 - γ) * ∫ ω, (((Finset.range (truncN N M ω)).filter
        (fun k ↦ I k ω ∧ S k ω ∧ t_bar ≤ T k ω)).card : ℝ) ∂P ≤
      B / h t_bar +
        γ * ∫ ω, (((Finset.range (truncN N M ω)).filter
          (fun k ↦ S k ω ∧ ¬ (I k ω ∧ t_bar ≤ T k ω))).card : ℝ) ∂P := by
    have h1 := integral_mono (hInt_nSA.const_mul (1 - γ))
      ((integrable_const (B / h t_bar)).add (hInt_nSB.const_mul γ)) hlyapM
    simp only [Pi.add_apply] at h1
    rw [integral_const_mul, integral_add (integrable_const _) _, integral_const, probReal_univ,
      one_smul, integral_const_mul] at h1
    · exact h1
    · exact hInt_nSB.const_mul γ
  exact expectation_linear_algebra hδ_pos h12δ hγ_nonneg hγ_lt_one hdenom_pos
    hB_nonneg hh_tbar_pos (Nat.cast_nonneg _) hD0_nonneg
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    hm_int_eq hE_nSA_split hE_below_step hE_above_step hE_nSB hE_nSA

/-- Core expectation and monotone-convergence assembly parameterized by an abstract Lyapunov
progress bound `B` and lower-level offset bound `D0`, returning the exact `ENat.toENNReal`
integral bound via `iSup_truncN_eq_toENNReal`. -/
private theorem expected_hitting_time_core
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {T : ℕ → Ω → ℝ}
    {I S : ℕ → Ω → Prop} [∀ k, DecidablePred (I k)] [∀ k, DecidablePred (S k)]
    {N : Ω → ℕ∞}
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | S k ω})
    (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hN_stop : ∀ k, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω})
    {t_bar t_0 t_max τ δ_g γ B D0 : ℝ} {h : ℝ → ℝ}
    (ht_bar_pos : 0 < t_bar)
    (hτ_pos : 0 < τ) (hτ_lt_one : τ < 1) (ht_bar_le : t_bar ≤ τ * t_max)
    (h0_grid : ∃ m₀ : ℤ, t_0 = τ⁻¹ ^ m₀ * t_bar)
    (hmax_grid : ∃ m_max : ℤ, t_max = τ⁻¹ ^ m_max * t_bar)
    (hγ_nonneg : 0 ≤ γ) (hγ_lt_one : γ < 1)
    (h12δ : 0 < 1 - 2 * δ_g) (hdenom_pos : 0 < (1 - 2 * δ_g) ^ 2 - γ)
    (hB_nonneg : 0 ≤ B) (hD0_nonneg : 0 ≤ D0)
    (hD0_ge : (max 0 (-floorStepLevel τ t_bar t_0) : ℝ) ≤ D0)
    (hh_pos : ∀ t ∈ Set.Ioc 0 t_max, 0 < h t)
    (hI_acc : IsProbAccurateGradient P ℱ I δ_g)
    (hT0 : ∀ ω, T 0 ω = t_0)
    (hT_pos : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → 0 < T k ω)
    (hT_succ : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T (k + 1) ω = if S k ω then min t_max (τ⁻¹ * T k ω) else τ * T k ω)
    (h_ii_imp : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → T k ω ≤ t_bar → I k ω → S k ω)
    (hlyap : ∀ (M : ℕ) (ω : Ω),
      (1 - γ) * (((Finset.range (truncN N M ω)).filter
          (fun k ↦ I k ω ∧ S k ω ∧ t_bar ≤ T k ω)).card : ℝ) ≤
        B / h t_bar +
          γ * (((Finset.range (truncN N M ω)).filter
            (fun k ↦ S k ω ∧ ¬ (I k ω ∧ t_bar ≤ T k ω))).card : ℝ)) :
    ∫⁻ ω, ENat.toENNReal (N ω) ∂P ≤
      ENNReal.ofReal ((2 * (1 - δ_g) / ((1 - 2 * δ_g) ^ 2 - γ)) *
        (2 * B / h t_bar + (1 - γ) * (upCount τ t_bar t_0 : ℝ) + D0)) := by
  let C : ℝ := (2 * (1 - δ_g) / ((1 - 2 * δ_g) ^ 2 - γ)) *
    (2 * B / h t_bar + (1 - γ) * (upCount τ t_bar t_0 : ℝ) + D0)
  have hlintegral_M : ∀ M : ℕ, ∫⁻ ω, (truncN N M ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal C := by
    intro M
    have hm_int : Integrable (fun ω ↦ (truncN N M ω : ℝ)) P := by
      have heq : (fun ω ↦ (truncN N M ω : ℝ)) =
          fun ω ↦ (((Finset.range (truncN N M ω)).filter (fun _ ↦ True)).card : ℝ) := by
        ext ω; simp
      rw [heq]
      exact integrable_filter_card hN_stop (fun _ ↦ MeasurableSet.univ) M
    have hofReal : ∫⁻ ω, (truncN N M ω : ℝ≥0∞) ∂P =
        ENNReal.ofReal (∫ ω, (truncN N M ω : ℝ) ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hm_int
        (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      simp [ENNReal.ofReal_natCast]
    rw [hofReal]
    exact ENNReal.ofReal_le_ofReal (truncated_expectation_bound hI_meas hS_meas hT_meas hN_stop
      ht_bar_pos hτ_pos hτ_lt_one ht_bar_le h0_grid hmax_grid hγ_nonneg hγ_lt_one h12δ hdenom_pos
      hB_nonneg hD0_nonneg hD0_ge hh_pos hI_acc hT0 hT_pos hT_succ h_ii_imp M (hlyap M))
  have hmeas_seq : ∀ M : ℕ, Measurable (fun ω ↦ (truncN N M ω : ℝ≥0∞)) := fun M ↦
    measurable_from_top.comp (measurableSet_truncN_preimage hN_stop M)
  calc
    ∫⁻ ω, ENat.toENNReal (N ω) ∂P
        = ∫⁻ ω, ⨆ M : ℕ, (truncN N M ω : ℝ≥0∞) ∂P :=
      lintegral_congr fun ω ↦ (iSup_truncN_eq_toENNReal N ω).symm
    _ = ⨆ M : ℕ, ∫⁻ ω, (truncN N M ω : ℝ≥0∞) ∂P :=
      MeasureTheory.lintegral_iSup hmeas_seq (truncN_mono N)
    _ ≤ ENNReal.ofReal C := iSup_le hlintegral_M

private lemma denom_pos_of_lt_half_sub {γ δ_g : ℝ} (hγ_pos : 0 < γ)
    (hδ_lt : δ_g < 1 / 2 - Real.sqrt γ / 2) :
    0 < 1 - 2 * δ_g ∧ 0 < (1 - 2 * δ_g) ^ 2 - γ := by
  have hsqrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
  have h12δ : 0 < 1 - 2 * δ_g := by linarith
  refine ⟨h12δ, ?_⟩
  have h1 : Real.sqrt γ < 1 - 2 * δ_g := by linarith
  have h2 : Real.sqrt γ ^ 2 < (1 - 2 * δ_g) ^ 2 := by nlinarith
  rw [Real.sq_sqrt hγ_pos.le] at h2
  linarith

/-- **Theorem 3.3** (eq. (25) — Berahas, Cao, and Scheinberg 2019, Theorem 3.13) under
the uniform bound `Z k ω ≤ Z_eps` for `(k : ℕ∞) ≤ N ω`: unconditional expectation bound on the
stopping time `N` in terms of `Z_eps`, `h t_bar`, `upCount τ t_bar t_0`, and
`downCount τ t_bar t_0`. -/
theorem berahas_cao_scheinberg_expected_hitting_time_of_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z T : ℕ → Ω → ℝ}
    {I S : ℕ → Ω → Prop} [∀ k, DecidablePred (S k)]
    {N : Ω → ℕ∞}
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | S k ω})
    (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hN_stop : ∀ k, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω})
    {t_bar t_0 t_max τ δ_g γ Z_eps r_eps : ℝ} {h : ℝ → ℝ}
    (ht_bar_pos : 0 < t_bar) (ht_0_pos : 0 < t_0)
    (hτ_pos : 0 < τ) (hτ_lt_one : τ < 1) (ht_bar_le : t_bar ≤ τ * t_max)
    (h0_grid : ∃ m₀ : ℤ, t_0 = τ⁻¹ ^ m₀ * t_bar)
    (hmax_grid : ∃ m_max : ℤ, t_max = τ⁻¹ ^ m_max * t_bar)
    (hγ_pos : 0 < γ) (hγ_lt_one : γ < 1)
    (hδ_lt : δ_g < 1 / 2 - Real.sqrt γ / 2)
    (hZ_eps_nonneg : 0 ≤ Z_eps)
    (hh_mono : Monotone h) (hh_pos : ∀ t ∈ Set.Ioc 0 t_max, 0 < h t)
    (hr_nonneg : 0 ≤ r_eps) (hr_le : r_eps ≤ γ * h t_bar)
    (hI_acc : IsProbAccurateGradient P ℱ I δ_g)
    (hT0 : ∀ ω, T 0 ω = t_0)
    (hZ0 : ∀ ω, Z 0 ω = 0)
    (hZ_le : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) ≤ N ω → Z k ω ≤ Z_eps)
    (hT_pos : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → 0 < T k ω)
    (hT_succ : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T (k + 1) ω = if S k ω then min t_max (τ⁻¹ * T k ω) else τ * T k ω)
    (h_i : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      I k ω → S k ω → Z (k + 1) ω ≥ Z k ω + h (T k ω) - r_eps)
    (h_ii : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T k ω ≤ t_bar → I k ω → S k ω ∧ T (k + 1) ω = τ⁻¹ * T k ω)
    (h_iii : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      (S k ω → Z (k + 1) ω ≥ Z k ω - r_eps) ∧ (¬ S k ω → Z (k + 1) ω ≥ Z k ω)) :
    ∫⁻ ω, ENat.toENNReal (N ω) ∂P ≤
      ENNReal.ofReal ((2 * (1 - δ_g) / ((1 - 2 * δ_g) ^ 2 - γ)) *
        (2 * Z_eps / h t_bar + (1 - γ) * (upCount τ t_bar t_0 : ℝ) +
          (downCount τ t_bar t_0 : ℝ))) := by
  classical
  have hh_tbar_pos : 0 < h t_bar :=
    h_tbar_pos_of_le_mul ht_bar_pos hτ_pos hτ_lt_one ht_bar_le hh_pos
  obtain ⟨h12δ, hdenom_pos⟩ := denom_pos_of_lt_half_sub hγ_pos hδ_lt
  refine expected_hitting_time_core hI_meas hS_meas hT_meas hN_stop
    ht_bar_pos hτ_pos hτ_lt_one ht_bar_le h0_grid hmax_grid hγ_pos.le hγ_lt_one h12δ hdenom_pos
    hZ_eps_nonneg (Nat.cast_nonneg _)
    (by exact_mod_cast max_neg_stepLevel_le_downCount τ ht_bar_pos ht_0_pos)
    hh_pos hI_acc hT0 hT_pos hT_succ
    (fun ω k hk hle hIk ↦ (h_ii ω k hk hle hIk).1)
    fun M ω ↦ ?_
  have hm_lt : ∀ k < truncN N M ω, (k : ℕ∞) < N ω := fun k hk ↦
    (lt_truncN_iff (lt_of_lt_of_le hk (truncN_le N M ω))).mp hk
  have hm_le : (truncN N M ω : ℕ∞) ≤ N ω :=
    (ENat.natCast_toNat
      (ne_top_of_le_ne_top (ENat.natCast_ne_top M) (min_le_right _ _))).symm ▸
      min_le_left _ _
  exact lyapunov_count_bound hr_nonneg hr_le hh_tbar_pos (hZ0 ω) (hZ_le ω _ hm_le)
    (fun k _ _ _ hge ↦ hh_mono hge)
    (fun k hk ↦ h_i ω k (hm_lt k hk))
    (fun k hk ↦ h_iii ω k (hm_lt k hk))

/-- **Theorem 3.3** (eq. (25) — Berahas, Cao, and Scheinberg 2019, Theorem 3.13) under
the strict pre-hitting bound `Z k ω < Z_eps` for `(k : ℕ∞) < N ω` and drift bounds `h_i`/`h_iii`
for `((k + 1 : ℕ) : ℕ∞) < N ω`: accounts for the single final step `k = N - 1` by replacing
`Z_eps` with `Z_eps + h t_bar`. -/
theorem berahas_cao_scheinberg_expected_hitting_time
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z T : ℕ → Ω → ℝ}
    {I S : ℕ → Ω → Prop} [∀ k, DecidablePred (S k)]
    {N : Ω → ℕ∞}
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | S k ω})
    (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hN_stop : ∀ k, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω})
    {t_bar t_0 t_max τ δ_g γ Z_eps r_eps : ℝ} {h : ℝ → ℝ}
    (ht_bar_pos : 0 < t_bar) (ht_0_pos : 0 < t_0)
    (hτ_pos : 0 < τ) (hτ_lt_one : τ < 1) (ht_bar_le : t_bar ≤ τ * t_max)
    (h0_grid : ∃ m₀ : ℤ, t_0 = τ⁻¹ ^ m₀ * t_bar)
    (hmax_grid : ∃ m_max : ℤ, t_max = τ⁻¹ ^ m_max * t_bar)
    (hγ_pos : 0 < γ) (hγ_lt_one : γ < 1)
    (hδ_lt : δ_g < 1 / 2 - Real.sqrt γ / 2)
    (hZ_eps_nonneg : 0 ≤ Z_eps)
    (hh_mono : Monotone h) (hh_pos : ∀ t ∈ Set.Ioc 0 t_max, 0 < h t)
    (hr_nonneg : 0 ≤ r_eps) (hr_le : r_eps ≤ γ * h t_bar)
    (hI_acc : IsProbAccurateGradient P ℱ I δ_g)
    (hT0 : ∀ ω, T 0 ω = t_0)
    (hZ0 : ∀ ω, Z 0 ω = 0)
    (hZ_lt : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → Z k ω < Z_eps)
    (hT_pos : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → 0 < T k ω)
    (hT_succ : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T (k + 1) ω = if S k ω then min t_max (τ⁻¹ * T k ω) else τ * T k ω)
    (h_i : ∀ (ω : Ω) (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω →
      I k ω → S k ω → Z (k + 1) ω ≥ Z k ω + h (T k ω) - r_eps)
    (h_ii : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T k ω ≤ t_bar → I k ω → S k ω ∧ T (k + 1) ω = τ⁻¹ * T k ω)
    (h_iii : ∀ (ω : Ω) (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω →
      (S k ω → Z (k + 1) ω ≥ Z k ω - r_eps) ∧ (¬ S k ω → Z (k + 1) ω ≥ Z k ω)) :
    ∫⁻ ω, ENat.toENNReal (N ω) ∂P ≤
      ENNReal.ofReal ((2 * (1 - δ_g) / ((1 - 2 * δ_g) ^ 2 - γ)) *
        (2 * (Z_eps + h t_bar) / h t_bar + (1 - γ) * (upCount τ t_bar t_0 : ℝ) +
          (downCount τ t_bar t_0 : ℝ))) := by
  classical
  have hh_tbar_pos : 0 < h t_bar :=
    h_tbar_pos_of_le_mul ht_bar_pos hτ_pos hτ_lt_one ht_bar_le hh_pos
  obtain ⟨h12δ, hdenom_pos⟩ := denom_pos_of_lt_half_sub hγ_pos hδ_lt
  refine expected_hitting_time_core hI_meas hS_meas hT_meas hN_stop
    ht_bar_pos hτ_pos hτ_lt_one ht_bar_le h0_grid hmax_grid hγ_pos.le hγ_lt_one h12δ hdenom_pos
    (by linarith) (Nat.cast_nonneg _)
    (by exact_mod_cast max_neg_stepLevel_le_downCount τ ht_bar_pos ht_0_pos)
    hh_pos hI_acc hT0 hT_pos hT_succ
    (fun ω k hk hle hIk ↦ (h_ii ω k hk hle hIk).1)
    fun M ω ↦ ?_
  have hm_lt : ∀ k < truncN N M ω, (k : ℕ∞) < N ω := fun k hk ↦
    (lt_truncN_iff (lt_of_lt_of_le hk (truncN_le N M ω))).mp hk
  exact lyapunov_count_bound_strict hγ_pos.le hγ_lt_one hr_nonneg hr_le hh_tbar_pos
    hZ_eps_nonneg (hZ0 ω) (fun k hk ↦ hZ_lt ω k (hm_lt k hk))
    (fun k _ _ _ hge ↦ hh_mono hge)
    (fun k hk ↦ h_i ω k (hm_lt (k + 1) hk))
    (fun k hk ↦ h_iii ω k (hm_lt (k + 1) hk))

/-- **Theorem 4.4 / Cartis–Scheinberg Theorem 2.1** (`main.tex:767-775`, eq. (33)) under the
uniform bound `Z k ω ≤ Z_eps` for `(k : ℕ∞) ≤ N ω`: specialization of the expected hitting-time
bound to the zero-residual regime (`r_eps = 0`) with `δ_g < 1 / 2` and `t_bar ≤ t_0`. -/
theorem cartis_scheinberg_expected_hitting_time_of_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z T : ℕ → Ω → ℝ}
    {I S : ℕ → Ω → Prop} [∀ k, DecidablePred (S k)]
    {N : Ω → ℕ∞}
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | S k ω})
    (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hN_stop : ∀ k, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω})
    {t_bar t_0 t_max τ δ_g Z_eps : ℝ} {h : ℝ → ℝ}
    (ht_bar_pos : 0 < t_bar) (ht_bar_le_t0 : t_bar ≤ t_0)
    (hτ_pos : 0 < τ) (hτ_lt_one : τ < 1) (ht_bar_le : t_bar ≤ τ * t_max)
    (h0_grid : ∃ m₀ : ℤ, t_0 = τ⁻¹ ^ m₀ * t_bar)
    (hmax_grid : ∃ m_max : ℤ, t_max = τ⁻¹ ^ m_max * t_bar)
    (hδ_lt : δ_g < 1 / 2)
    (hZ_eps_nonneg : 0 ≤ Z_eps)
    (hh_mono : Monotone h) (hh_pos : ∀ t ∈ Set.Ioc 0 t_max, 0 < h t)
    (hI_acc : IsProbAccurateGradient P ℱ I δ_g)
    (hT0 : ∀ ω, T 0 ω = t_0)
    (hZ0 : ∀ ω, Z 0 ω = 0)
    (hZ_le : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) ≤ N ω → Z k ω ≤ Z_eps)
    (hT_pos : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → 0 < T k ω)
    (hT_succ : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T (k + 1) ω = if S k ω then min t_max (τ⁻¹ * T k ω) else τ * T k ω)
    (h_i : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      I k ω → S k ω → Z (k + 1) ω ≥ Z k ω + h (T k ω))
    (h_ii : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T k ω ≤ t_bar → I k ω → S k ω ∧ T (k + 1) ω = τ⁻¹ * T k ω)
    (h_iii : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      (S k ω → Z (k + 1) ω ≥ Z k ω) ∧ (¬ S k ω → Z (k + 1) ω ≥ Z k ω)) :
    ∫⁻ ω, ENat.toENNReal (N ω) ∂P ≤
      ENNReal.ofReal ((2 * (1 - δ_g) / (1 - 2 * δ_g) ^ 2) *
        (2 * Z_eps / h t_bar + (upCount τ t_bar t_0 : ℝ))) := by
  classical
  have hh_tbar_pos : 0 < h t_bar :=
    h_tbar_pos_of_le_mul ht_bar_pos hτ_pos hτ_lt_one ht_bar_le hh_pos
  have h12δ : 0 < 1 - 2 * δ_g := by linarith
  have hdenom_pos : 0 < (1 - 2 * δ_g) ^ 2 - 0 := by nlinarith
  have hD0_eq : (max 0 (-floorStepLevel τ t_bar t_0) : ℝ) ≤ 0 := by
    exact_mod_cast (max_neg_stepLevel_eq_zero_of_ge hτ_pos hτ_lt_one ht_bar_pos ht_bar_le_t0).le
  have hcore := expected_hitting_time_core (γ := 0) (D0 := 0) (B := Z_eps)
    hI_meas hS_meas hT_meas hN_stop ht_bar_pos hτ_pos hτ_lt_one ht_bar_le h0_grid hmax_grid
    le_rfl zero_lt_one h12δ hdenom_pos hZ_eps_nonneg le_rfl hD0_eq hh_pos hI_acc hT0
    hT_pos hT_succ (fun ω k hk hle hIk ↦ (h_ii ω k hk hle hIk).1)
    fun M ω ↦ ?_
  · simpa using hcore
  · have hm_lt : ∀ k < truncN N M ω, (k : ℕ∞) < N ω := fun k hk ↦
      (lt_truncN_iff (lt_of_lt_of_le hk (truncN_le N M ω))).mp hk
    have hm_le : (truncN N M ω : ℕ∞) ≤ N ω :=
      (ENat.natCast_toNat
        (ne_top_of_le_ne_top (ENat.natCast_ne_top M) (min_le_right _ _))).symm ▸
        min_le_left _ _
    have hlyap0 := lyapunov_count_bound (r_eps := 0) (γ := 0) le_rfl (by simp) hh_tbar_pos
      (hZ0 ω) (hZ_le ω _ hm_le)
      (fun k _ _ _ hge ↦ hh_mono hge)
      (fun k hk hIk hSk ↦ by
        simpa [sub_zero] using h_i ω k (hm_lt k hk) hIk hSk)
      (fun k hk ↦ by
        obtain ⟨hs, hu⟩ := h_iii ω k (hm_lt k hk)
        exact ⟨fun hSk ↦ by linarith [hs hSk], hu⟩)
    simpa using hlyap0

/-- **Theorem 4.4 / Cartis–Scheinberg Theorem 2.1** (`main.tex:767-775`, eq. (33)) under the
strict pre-hitting bound `Z k ω < Z_eps` for `(k : ℕ∞) < N ω` and drift bounds `h_i`/`h_iii` for
`((k + 1 : ℕ) : ℕ∞) < N ω`: accounts for the single final step `k = N - 1` by replacing
`Z_eps` with `Z_eps + h t_bar`. -/
theorem cartis_scheinberg_expected_hitting_time
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z T : ℕ → Ω → ℝ}
    {I S : ℕ → Ω → Prop} [∀ k, DecidablePred (S k)]
    {N : Ω → ℕ∞}
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | S k ω})
    (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hN_stop : ∀ k, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω})
    {t_bar t_0 t_max τ δ_g Z_eps : ℝ} {h : ℝ → ℝ}
    (ht_bar_pos : 0 < t_bar) (ht_bar_le_t0 : t_bar ≤ t_0)
    (hτ_pos : 0 < τ) (hτ_lt_one : τ < 1) (ht_bar_le : t_bar ≤ τ * t_max)
    (h0_grid : ∃ m₀ : ℤ, t_0 = τ⁻¹ ^ m₀ * t_bar)
    (hmax_grid : ∃ m_max : ℤ, t_max = τ⁻¹ ^ m_max * t_bar)
    (hδ_lt : δ_g < 1 / 2)
    (hZ_eps_nonneg : 0 ≤ Z_eps)
    (hh_mono : Monotone h) (hh_pos : ∀ t ∈ Set.Ioc 0 t_max, 0 < h t)
    (hI_acc : IsProbAccurateGradient P ℱ I δ_g)
    (hT0 : ∀ ω, T 0 ω = t_0)
    (hZ0 : ∀ ω, Z 0 ω = 0)
    (hZ_lt : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → Z k ω < Z_eps)
    (hT_pos : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → 0 < T k ω)
    (hT_succ : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T (k + 1) ω = if S k ω then min t_max (τ⁻¹ * T k ω) else τ * T k ω)
    (h_i : ∀ (ω : Ω) (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω →
      I k ω → S k ω → Z (k + 1) ω ≥ Z k ω + h (T k ω))
    (h_ii : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T k ω ≤ t_bar → I k ω → S k ω ∧ T (k + 1) ω = τ⁻¹ * T k ω)
    (h_iii : ∀ (ω : Ω) (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω →
      (S k ω → Z (k + 1) ω ≥ Z k ω) ∧ (¬ S k ω → Z (k + 1) ω ≥ Z k ω)) :
    ∫⁻ ω, ENat.toENNReal (N ω) ∂P ≤
      ENNReal.ofReal ((2 * (1 - δ_g) / (1 - 2 * δ_g) ^ 2) *
        (2 * (Z_eps + h t_bar) / h t_bar + (upCount τ t_bar t_0 : ℝ))) := by
  classical
  have hh_tbar_pos : 0 < h t_bar :=
    h_tbar_pos_of_le_mul ht_bar_pos hτ_pos hτ_lt_one ht_bar_le hh_pos
  have h12δ : 0 < 1 - 2 * δ_g := by linarith
  have hdenom_pos : 0 < (1 - 2 * δ_g) ^ 2 - 0 := by nlinarith
  have hD0_eq : (max 0 (-floorStepLevel τ t_bar t_0) : ℝ) ≤ 0 := by
    exact_mod_cast (max_neg_stepLevel_eq_zero_of_ge hτ_pos hτ_lt_one ht_bar_pos ht_bar_le_t0).le
  have hcore := expected_hitting_time_core (γ := 0) (D0 := 0) (B := Z_eps + h t_bar)
    hI_meas hS_meas hT_meas hN_stop ht_bar_pos hτ_pos hτ_lt_one ht_bar_le h0_grid hmax_grid
    le_rfl zero_lt_one h12δ hdenom_pos (by linarith) le_rfl hD0_eq hh_pos hI_acc hT0
    hT_pos hT_succ (fun ω k hk hle hIk ↦ (h_ii ω k hk hle hIk).1)
    fun M ω ↦ ?_
  · simpa using hcore
  · have hm_lt : ∀ k < truncN N M ω, (k : ℕ∞) < N ω := fun k hk ↦
      (lt_truncN_iff (lt_of_lt_of_le hk (truncN_le N M ω))).mp hk
    have hlyap0 := lyapunov_count_bound_strict (r_eps := 0) (γ := 0) le_rfl zero_lt_one
      le_rfl (by simp) hh_tbar_pos hZ_eps_nonneg (hZ0 ω)
      (fun k hk ↦ hZ_lt ω k (hm_lt k hk))
      (fun k _ _ _ hge ↦ hh_mono hge)
      (fun k hk hIk hSk ↦ by
        simpa [sub_zero] using h_i ω k (hm_lt (k + 1) hk) hIk hSk)
      (fun k hk ↦ by
        obtain ⟨hs, hu⟩ := h_iii ω k (hm_lt (k + 1) hk)
        exact ⟨fun hSk ↦ by linarith [hs hSk], hu⟩)
    simpa using hlyap0

private lemma lyapunov_count_bound_pred
    {t_thresh γ r_eps Z_bound : ℝ} {h : ℝ → ℝ}
    (hr_nonneg : 0 ≤ r_eps) (hr_le : r_eps ≤ γ * h t_thresh)
    (hh_pos : 0 < h t_thresh)
    {Z T : ℕ → ℝ} {I S P_pred : ℕ → Prop}
    [DecidablePred I] [DecidablePred S] [DecidablePred P_pred] {m : ℕ}
    (hZ0 : Z 0 = 0) (hZm : Z m ≤ Z_bound)
    (hT_ge : ∀ k < m, I k → S k → P_pred k → h t_thresh ≤ h (T k))
    (h_i : ∀ k < m, I k → S k → Z (k + 1) ≥ Z k + h (T k) - r_eps)
    (h_iii : ∀ k < m, (S k → Z (k + 1) ≥ Z k - r_eps) ∧ (¬ S k → Z (k + 1) ≥ Z k)) :
    (1 - γ) * (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ P_pred k)).card : ℝ) ≤
      Z_bound / h t_thresh +
        γ * (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ P_pred k))).card : ℝ) := by
  have hstep : ∀ k ∈ Finset.range m,
      (if I k ∧ S k ∧ P_pred k then h t_thresh - r_eps else 0) +
        (if S k ∧ ¬ (I k ∧ P_pred k) then -r_eps else 0) ≤
        Z (k + 1) - Z k := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    by_cases h1 : I k ∧ S k ∧ P_pred k
    · simp [h1.1, h1.2.1, h1.2.2]
      linarith [h_i k hkm h1.1 h1.2.1, hT_ge k hkm h1.1 h1.2.1 h1.2.2]
    · by_cases h2 : S k ∧ ¬ (I k ∧ P_pred k)
      · simp [h2.1, h2.2]
        linarith [(h_iii k hkm).1 h2.1]
      · have hSk : ¬ S k := fun hSk ↦ h2 ⟨hSk, fun hIt ↦ h1 ⟨hIt.1, hSk, hIt.2⟩⟩
        simp [hSk]
        linarith [(h_iii k hkm).2 hSk]
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_range_sub Z m, hZ0, sub_zero] at hsum
  have hsum_ite : ∀ (p : ℕ → Prop) [DecidablePred p] (c : ℝ),
      ∑ k ∈ Finset.range m, (if p k then c else 0) =
        (((Finset.range m).filter p).card : ℝ) * c := by
    intro p _ c
    induction (Finset.range m) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      by_cases hp : p a
      · simp [hp, ha, ih]; ring
      · simp [hp, ih]
  rw [hsum_ite (fun k ↦ I k ∧ S k ∧ P_pred k) (h t_thresh - r_eps),
    hsum_ite (fun k ↦ S k ∧ ¬ (I k ∧ P_pred k)) (-r_eps)] at hsum
  have hbound : (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ P_pred k)).card : ℝ) *
      (h t_thresh - r_eps) +
      (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ P_pred k))).card : ℝ) * (-r_eps) ≤
      Z_bound := hsum.trans hZm
  have hdiv := div_le_div_of_nonneg_right hbound hh_pos.le
  have hr_div : r_eps / h t_thresh ≤ γ := (div_le_iff₀ hh_pos).mpr hr_le
  have hnonneg_r : 0 ≤ r_eps / h t_thresh := div_nonneg hr_nonneg hh_pos.le
  set nSA : ℝ := (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ P_pred k)).card : ℝ)
  set nSB : ℝ := (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ P_pred k))).card : ℝ)
  have hnSA_nonneg : 0 ≤ nSA := Nat.cast_nonneg _
  have hnSB_nonneg : 0 ≤ nSB := Nat.cast_nonneg _
  have hdiv' : nSA * (1 - r_eps / h t_thresh) - nSB * (r_eps / h t_thresh) ≤
      Z_bound / h t_thresh := by
    have heq : (nSA * (h t_thresh - r_eps) + nSB * (-r_eps)) / h t_thresh =
        nSA * (1 - r_eps / h t_thresh) - nSB * (r_eps / h t_thresh) := by
      field_simp [hh_pos.ne']; ring
    rwa [heq] at hdiv
  have h1 : (1 - γ) * nSA ≤ nSA * (1 - r_eps / h t_thresh) := by nlinarith
  have h2 : nSB * (r_eps / h t_thresh) ≤ γ * nSB := by nlinarith
  linarith

private lemma lyapunov_count_bound_strict_pred
    {t_thresh γ r_eps Z_eps : ℝ} {h : ℝ → ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr_nonneg : 0 ≤ r_eps) (hr_le : r_eps ≤ γ * h t_thresh)
    (hh_pos : 0 < h t_thresh) (hZ_eps_nonneg : 0 ≤ Z_eps)
    {Z T : ℕ → ℝ} {I S P_pred : ℕ → Prop}
    [DecidablePred I] [DecidablePred S] [DecidablePred P_pred] {m : ℕ}
    (hZ0 : Z 0 = 0) (hZ_lt : ∀ k < m, Z k < Z_eps)
    (hT_ge : ∀ k < m, I k → S k → P_pred k → h t_thresh ≤ h (T k))
    (h_i : ∀ k, k + 1 < m → I k → S k → Z (k + 1) ≥ Z k + h (T k) - r_eps)
    (h_iii : ∀ k, k + 1 < m → (S k → Z (k + 1) ≥ Z k - r_eps) ∧ (¬ S k → Z (k + 1) ≥ Z k)) :
    (1 - γ) * (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ P_pred k)).card : ℝ) ≤
      (Z_eps + h t_thresh) / h t_thresh +
        γ * (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ P_pred k))).card : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, CharP.cast_eq_zero,
      mul_zero, le_add_iff_nonneg_left]
    exact div_nonneg (by linarith) hh_pos.le
  · have hm_sub : m - 1 < m := Nat.sub_lt hm Nat.one_pos
    have hZm1 : Z (m - 1) ≤ Z_eps := (hZ_lt (m - 1) hm_sub).le
    have hbase := lyapunov_count_bound_pred hr_nonneg hr_le hh_pos hZ0 hZm1
      (fun k hk ↦ hT_ge k (lt_trans hk hm_sub))
      (fun k hk ↦ h_i k (by omega))
      (fun k hk ↦ h_iii k (by omega))
    have hrange : Finset.range m = insert (m - 1) (Finset.range (m - 1)) := by
      rw [← Finset.range_add_one, Nat.sub_add_cancel hm]
    have hnotmem : m - 1 ∉ Finset.range (m - 1) := Finset.notMem_range_self
    have hcardA : (((Finset.range m).filter (fun k ↦ I k ∧ S k ∧ P_pred k)).card : ℝ) ≤
        (((Finset.range (m - 1)).filter (fun k ↦ I k ∧ S k ∧ P_pred k)).card : ℝ) + 1 := by
      rw [hrange, Finset.filter_insert]
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp [hnotmem]), Nat.cast_add, Nat.cast_one]
      · simp
    have hcardB : (((Finset.range (m - 1)).filter
        (fun k ↦ S k ∧ ¬ (I k ∧ P_pred k))).card : ℝ) ≤
        (((Finset.range m).filter (fun k ↦ S k ∧ ¬ (I k ∧ P_pred k))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.range_mono (Nat.sub_le m 1)))
    rw [add_div, div_self hh_pos.ne']
    nlinarith

private theorem truncated_expectation_bound_gridfree
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {T : ℕ → Ω → ℝ}
    {I S : ℕ → Ω → Prop} [∀ k, DecidablePred (I k)] [∀ k, DecidablePred (S k)]
    {N : Ω → ℕ∞}
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | S k ω})
    (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hN_stop : ∀ k, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω})
    {t_bar t_0 t_max τ δ_g γ B D0 : ℝ} {h : ℝ → ℝ}
    (ht_bar_pos : 0 < t_bar) (hτ_pos : 0 < τ) (hτ_lt_one : τ < 1)
    (ht_bar_le_max : t_bar ≤ t_max)
    (hγ_nonneg : 0 ≤ γ) (hγ_lt_one : γ < 1)
    (h12δ : 0 < 1 - 2 * δ_g) (hdenom_pos : 0 < (1 - 2 * δ_g) ^ 2 - γ)
    (hB_nonneg : 0 ≤ B) (hD0_nonneg : 0 ≤ D0)
    (hD0_ge : (max 0 (-stepLevel τ t_bar t_0) : ℝ) ≤ D0)
    (hh_pos : ∀ t ∈ Set.Ioc 0 t_max, 0 < h t)
    (hI_acc : IsProbAccurateGradient P ℱ I δ_g)
    (hT0 : ∀ ω, T 0 ω = t_0)
    (hT_pos : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → 0 < T k ω)
    (hT_succ : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T (k + 1) ω = if S k ω then min t_max (τ⁻¹ * T k ω) else τ * T k ω)
    (h_ii_imp : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → T k ω ≤ t_bar → I k ω → S k ω)
    (M : ℕ)
    (hlyapM : ∀ ω : Ω,
      (1 - γ) * (((Finset.range (truncN N M ω)).filter
          (fun k ↦ I k ω ∧ S k ω ∧ τ * t_bar < T k ω)).card : ℝ) ≤
        B / h (τ * t_bar) +
          γ * (((Finset.range (truncN N M ω)).filter
            (fun k ↦ S k ω ∧ ¬ (I k ω ∧ τ * t_bar < T k ω))).card : ℝ)) :
    ∫ ω, (truncN N M ω : ℝ) ∂P ≤
      (2 * (1 - δ_g) / ((1 - 2 * δ_g) ^ 2 - γ)) *
        (2 * B / h (τ * t_bar) + (1 - γ) * (upCount τ t_bar t_0 : ℝ) + D0) := by
  classical
  have hh_τtbar_pos : 0 < h (τ * t_bar) :=
    hh_pos (τ * t_bar) ⟨mul_pos hτ_pos ht_bar_pos,
      (mul_le_of_le_one_left ht_bar_pos.le hτ_lt_one.le).trans ht_bar_le_max⟩
  have hδ_pos : 0 < δ_g := (isProbAccurateGradient_def.mp hI_acc).1
  have hm_lt : ∀ (ω : Ω) (k : ℕ), k < truncN N M ω → (k : ℕ∞) < N ω := fun ω k hk ↦
    (lt_truncN_iff (lt_of_lt_of_le hk (truncN_le N M ω))).mp hk
  have hT_meas_mΩ : ∀ k, Measurable (T k) := fun k ↦
    (hT_meas k).measurable.mono (ℱ.le k) le_rfl
  have hI_meas_mΩ : ∀ k, MeasurableSet {ω | I k ω} := fun k ↦ ℱ.le (k + 1) _ (hI_meas k)
  have hS_meas_mΩ : ∀ k, MeasurableSet {ω | S k ω} := fun k ↦ ℱ.le (k + 1) _ (hS_meas k)
  have hbelow_pred : ∀ k, MeasurableSet[ℱ k] {ω | T k ω ≤ t_bar} := fun k ↦
    (hT_meas k).measurable measurableSet_Iic
  have habove_pred : ∀ k, MeasurableSet[ℱ k] {ω | t_bar < T k ω} := fun k ↦
    (hT_meas k).measurable measurableSet_Ioi
  have hE_below_F := integral_filter_card_not_I_le hN_stop hI_meas hI_acc hbelow_pred M
  have hE_above_F := integral_filter_card_not_I_le hN_stop hI_meas hI_acc habove_pred M
  have hU0_eq : (max 0 (stepLevel τ t_bar t_0) : ℝ) = (upCount τ t_bar t_0 : ℝ) := by
    have hcast : max 0 (stepLevel τ t_bar t_0) = (upCount τ t_bar t_0 : ℤ) :=
      (upCount_cast_eq_max_stepLevel τ t_bar t_0).symm
    exact_mod_cast hcast
  have hsys : ∀ ω,
      (((Finset.range (truncN N M ω)).filter (fun k ↦ T k ω ≤ t_bar)).card : ℝ) +
        (((Finset.range (truncN N M ω)).filter (fun k ↦ t_bar < T k ω)).card : ℝ) =
        (truncN N M ω : ℝ) ∧
      (((Finset.range (truncN N M ω)).filter
        (fun k ↦ I k ω ∧ S k ω ∧ τ * t_bar < T k ω)).card : ℝ) =
        (((Finset.range (truncN N M ω)).filter
          (fun k ↦ I k ω ∧ S k ω ∧ τ * t_bar < T k ω ∧ T k ω ≤ t_bar)).card : ℝ) +
          (((Finset.range (truncN N M ω)).filter
            (fun k ↦ I k ω ∧ S k ω ∧ t_bar < T k ω)).card : ℝ) ∧
      (((Finset.range (truncN N M ω)).filter (fun k ↦ T k ω ≤ t_bar)).card : ℝ) ≤
        (((Finset.range (truncN N M ω)).filter
          (fun k ↦ I k ω ∧ S k ω ∧ τ * t_bar < T k ω ∧ T k ω ≤ t_bar)).card : ℝ) +
          (max 0 (-stepLevel τ t_bar t_0) : ℝ) +
          2 * (((Finset.range (truncN N M ω)).filter
            (fun k ↦ T k ω ≤ t_bar ∧ ¬ I k ω)).card : ℝ) ∧
      (((Finset.range (truncN N M ω)).filter (fun k ↦ t_bar < T k ω)).card : ℝ) ≤
        (max 0 (stepLevel τ t_bar t_0) : ℝ) +
          2 * (((Finset.range (truncN N M ω)).filter
            (fun k ↦ I k ω ∧ S k ω ∧ t_bar < T k ω)).card : ℝ) +
          2 * (((Finset.range (truncN N M ω)).filter
            (fun k ↦ t_bar < T k ω ∧ ¬ I k ω)).card : ℝ) +
          (((Finset.range (truncN N M ω)).filter (fun k ↦ T k ω ≤ t_bar)).card : ℝ) ∧
      (((Finset.range (truncN N M ω)).filter
        (fun k ↦ S k ω ∧ ¬ (I k ω ∧ τ * t_bar < T k ω))).card : ℝ) ≤
        (max 0 (-stepLevel τ t_bar t_0) : ℝ) +
          (((Finset.range (truncN N M ω)).filter (fun k ↦ T k ω ≤ t_bar ∧ ¬ I k ω)).card : ℝ) +
          (((Finset.range (truncN N M ω)).filter
            (fun k ↦ t_bar < T k ω ∧ ¬ I k ω)).card : ℝ) := fun ω ↦
    pathwise_count_system_gridfree hτ_pos hτ_lt_one ht_bar_pos ht_bar_le_max (hT0 ω)
      (fun k hk ↦ hT_pos ω k (hm_lt ω k hk))
      (fun k hk ↦ hT_succ ω k (hm_lt ω k hk))
      (fun k hk hle hIk ↦ h_ii_imp ω k (hm_lt ω k hk) hle hIk)
  have hInt_mid : Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter
      (fun j ↦ I j ω ∧ S j ω ∧ τ * t_bar < T j ω ∧ T j ω ≤ t_bar)).card : ℝ)) P :=
    integrable_filter_card hN_stop (fun j ↦
      (hI_meas_mΩ j).inter ((hS_meas_mΩ j).inter
        (((hT_meas_mΩ j) measurableSet_Ioi).inter ((hT_meas_mΩ j) measurableSet_Iic)))) M
  have hInt_gt : Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter
      (fun j ↦ I j ω ∧ S j ω ∧ t_bar < T j ω)).card : ℝ)) P :=
    integrable_filter_card hN_stop (fun j ↦
      (hI_meas_mΩ j).inter ((hS_meas_mΩ j).inter ((hT_meas_mΩ j) measurableSet_Ioi))) M
  have hInt_le : Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter
      (fun j ↦ T j ω ≤ t_bar)).card : ℝ)) P :=
    integrable_filter_card hN_stop (fun j ↦ (hT_meas_mΩ j) measurableSet_Iic) M
  have hInt_gt0 : Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter
      (fun j ↦ t_bar < T j ω)).card : ℝ)) P :=
    integrable_filter_card hN_stop (fun j ↦ (hT_meas_mΩ j) measurableSet_Ioi) M
  have hInt_le_notI : Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter
      (fun j ↦ T j ω ≤ t_bar ∧ ¬ I j ω)).card : ℝ)) P :=
    integrable_filter_card hN_stop (fun j ↦
      ((hT_meas_mΩ j) measurableSet_Iic).inter (hI_meas_mΩ j).compl) M
  have hInt_gt_notI : Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter
      (fun j ↦ t_bar < T j ω ∧ ¬ I j ω)).card : ℝ)) P :=
    integrable_filter_card hN_stop (fun j ↦
      ((hT_meas_mΩ j) measurableSet_Ioi).inter (hI_meas_mΩ j).compl) M
  have hInt_nSA : Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter
      (fun j ↦ I j ω ∧ S j ω ∧ τ * t_bar < T j ω)).card : ℝ)) P :=
    integrable_filter_card hN_stop (fun j ↦
      (hI_meas_mΩ j).inter ((hS_meas_mΩ j).inter ((hT_meas_mΩ j) measurableSet_Ioi))) M
  have hInt_nSB : Integrable (fun ω ↦ (((Finset.range (truncN N M ω)).filter
      (fun j ↦ S j ω ∧ ¬ (I j ω ∧ τ * t_bar < T j ω))).card : ℝ)) P :=
    integrable_filter_card hN_stop (fun j ↦
      (hS_meas_mΩ j).inter ((hI_meas_mΩ j).inter ((hT_meas_mΩ j) measurableSet_Ioi)).compl) M
  have hm_int_eq : ∫ ω, (truncN N M ω : ℝ) ∂P =
      ∫ ω, (((Finset.range (truncN N M ω)).filter (fun k ↦ t_bar < T k ω)).card : ℝ) ∂P +
      ∫ ω, (((Finset.range (truncN N M ω)).filter (fun k ↦ T k ω ≤ t_bar)).card : ℝ) ∂P := by
    rw [← integral_add hInt_gt0 hInt_le]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by linarith [(hsys ω).1])
  have hE_nSA_split :
      ∫ ω, (((Finset.range (truncN N M ω)).filter
        (fun k ↦ I k ω ∧ S k ω ∧ τ * t_bar < T k ω)).card : ℝ) ∂P =
      ∫ ω, (((Finset.range (truncN N M ω)).filter
        (fun k ↦ I k ω ∧ S k ω ∧ τ * t_bar < T k ω ∧ T k ω ≤ t_bar)).card : ℝ) ∂P +
      ∫ ω, (((Finset.range (truncN N M ω)).filter
        (fun k ↦ I k ω ∧ S k ω ∧ t_bar < T k ω)).card : ℝ) ∂P := by
    rw [← integral_add hInt_mid hInt_gt]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (hsys ω).2.1)
  have hE_below_step :
      (1 - 2 * δ_g) *
        ∫ ω, (((Finset.range (truncN N M ω)).filter (fun k ↦ T k ω ≤ t_bar)).card : ℝ) ∂P ≤
      ∫ ω, (((Finset.range (truncN N M ω)).filter
        (fun k ↦ I k ω ∧ S k ω ∧ τ * t_bar < T k ω ∧ T k ω ≤ t_bar)).card : ℝ) ∂P + D0 := by
    have h1 := integral_mono hInt_le
      (((hInt_mid.add (integrable_const D0)).add (hInt_le_notI.const_mul 2)))
      fun ω ↦ by simp only [Pi.add_apply]; linarith [(hsys ω).2.2.1, hD0_ge]
    simp only [Pi.add_apply] at h1
    rw [integral_add _ _, integral_add hInt_mid (integrable_const D0), integral_const,
      probReal_univ, one_smul, integral_const_mul] at h1
    · linarith
    · exact hInt_mid.add (integrable_const D0)
    · exact hInt_le_notI.const_mul 2
  have hE_above_step :
      (1 - 2 * δ_g) *
        ∫ ω, (((Finset.range (truncN N M ω)).filter (fun k ↦ t_bar < T k ω)).card : ℝ) ∂P ≤
      (upCount τ t_bar t_0 : ℝ) +
        2 * ∫ ω, (((Finset.range (truncN N M ω)).filter
          (fun k ↦ I k ω ∧ S k ω ∧ t_bar < T k ω)).card : ℝ) ∂P +
        ∫ ω, (((Finset.range (truncN N M ω)).filter (fun k ↦ T k ω ≤ t_bar)).card : ℝ) ∂P := by
    have h1 := integral_mono hInt_gt0
      (((((integrable_const (upCount τ t_bar t_0 : ℝ)).add (hInt_gt.const_mul 2)).add
        (hInt_gt_notI.const_mul 2))).add hInt_le)
      fun ω ↦ by have h := (hsys ω).2.2.2.1; rwa [hU0_eq] at h
    simp only [Pi.add_apply] at h1
    rw [integral_add _ _, integral_add _ _, integral_add (integrable_const _) _,
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at h1
    · linarith
    · exact hInt_gt.const_mul 2
    · exact (integrable_const _).add (hInt_gt.const_mul 2)
    · exact hInt_gt_notI.const_mul 2
    · exact ((integrable_const _).add (hInt_gt.const_mul 2)).add (hInt_gt_notI.const_mul 2)
    · exact hInt_le
  have hE_nSB :
      ∫ ω, (((Finset.range (truncN N M ω)).filter
        (fun k ↦ S k ω ∧ ¬ (I k ω ∧ τ * t_bar < T k ω))).card : ℝ) ∂P ≤
      D0 + δ_g * ∫ ω, (truncN N M ω : ℝ) ∂P := by
    have h1 := integral_mono hInt_nSB
      (((integrable_const D0).add hInt_le_notI).add hInt_gt_notI)
      fun ω ↦ by simp only [Pi.add_apply]; linarith [(hsys ω).2.2.2.2, hD0_ge]
    simp only [Pi.add_apply] at h1
    rw [integral_add _ _, integral_add (integrable_const D0) hInt_le_notI, integral_const,
      probReal_univ, one_smul] at h1
    · nlinarith
    · exact (integrable_const D0).add hInt_le_notI
    · exact hInt_gt_notI
  have hE_nSA :
      (1 - γ) * ∫ ω, (((Finset.range (truncN N M ω)).filter
        (fun k ↦ I k ω ∧ S k ω ∧ τ * t_bar < T k ω)).card : ℝ) ∂P ≤
      B / h (τ * t_bar) +
        γ * ∫ ω, (((Finset.range (truncN N M ω)).filter
          (fun k ↦ S k ω ∧ ¬ (I k ω ∧ τ * t_bar < T k ω))).card : ℝ) ∂P := by
    have h1 := integral_mono (hInt_nSA.const_mul (1 - γ))
      ((integrable_const (B / h (τ * t_bar))).add (hInt_nSB.const_mul γ)) hlyapM
    simp only [Pi.add_apply] at h1
    rw [integral_const_mul, integral_add (integrable_const _) _, integral_const, probReal_univ,
      one_smul, integral_const_mul] at h1
    · exact h1
    · exact hInt_nSB.const_mul γ
  exact expectation_linear_algebra hδ_pos h12δ hγ_nonneg hγ_lt_one hdenom_pos
    hB_nonneg hh_τtbar_pos (Nat.cast_nonneg _) hD0_nonneg
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    hm_int_eq hE_nSA_split hE_below_step hE_above_step hE_nSB hE_nSA

private theorem expected_hitting_time_core_gridfree
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {T : ℕ → Ω → ℝ}
    {I S : ℕ → Ω → Prop} [∀ k, DecidablePred (I k)] [∀ k, DecidablePred (S k)]
    {N : Ω → ℕ∞}
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | S k ω})
    (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hN_stop : ∀ k, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω})
    {t_bar t_0 t_max τ δ_g γ B D0 : ℝ} {h : ℝ → ℝ}
    (ht_bar_pos : 0 < t_bar) (hτ_pos : 0 < τ) (hτ_lt_one : τ < 1)
    (ht_bar_le_max : t_bar ≤ t_max)
    (hγ_nonneg : 0 ≤ γ) (hγ_lt_one : γ < 1)
    (h12δ : 0 < 1 - 2 * δ_g) (hdenom_pos : 0 < (1 - 2 * δ_g) ^ 2 - γ)
    (hB_nonneg : 0 ≤ B) (hD0_nonneg : 0 ≤ D0)
    (hD0_ge : (max 0 (-stepLevel τ t_bar t_0) : ℝ) ≤ D0)
    (hh_pos : ∀ t ∈ Set.Ioc 0 t_max, 0 < h t)
    (hI_acc : IsProbAccurateGradient P ℱ I δ_g)
    (hT0 : ∀ ω, T 0 ω = t_0)
    (hT_pos : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → 0 < T k ω)
    (hT_succ : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T (k + 1) ω = if S k ω then min t_max (τ⁻¹ * T k ω) else τ * T k ω)
    (h_ii_imp : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → T k ω ≤ t_bar → I k ω → S k ω)
    (hlyap : ∀ (M : ℕ) (ω : Ω),
      (1 - γ) * (((Finset.range (truncN N M ω)).filter
          (fun k ↦ I k ω ∧ S k ω ∧ τ * t_bar < T k ω)).card : ℝ) ≤
        B / h (τ * t_bar) +
          γ * (((Finset.range (truncN N M ω)).filter
            (fun k ↦ S k ω ∧ ¬ (I k ω ∧ τ * t_bar < T k ω))).card : ℝ)) :
    ∫⁻ ω, ENat.toENNReal (N ω) ∂P ≤
      ENNReal.ofReal ((2 * (1 - δ_g) / ((1 - 2 * δ_g) ^ 2 - γ)) *
        (2 * B / h (τ * t_bar) + (1 - γ) * (upCount τ t_bar t_0 : ℝ) + D0)) := by
  let C : ℝ := (2 * (1 - δ_g) / ((1 - 2 * δ_g) ^ 2 - γ)) *
    (2 * B / h (τ * t_bar) + (1 - γ) * (upCount τ t_bar t_0 : ℝ) + D0)
  have hlintegral_M : ∀ M : ℕ, ∫⁻ ω, (truncN N M ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal C := by
    intro M
    have hm_int : Integrable (fun ω ↦ (truncN N M ω : ℝ)) P := by
      have heq : (fun ω ↦ (truncN N M ω : ℝ)) =
          fun ω ↦ (((Finset.range (truncN N M ω)).filter (fun _ ↦ True)).card : ℝ) := by
        ext ω; simp
      rw [heq]
      exact integrable_filter_card hN_stop (fun _ ↦ MeasurableSet.univ) M
    have hofReal : ∫⁻ ω, (truncN N M ω : ℝ≥0∞) ∂P =
        ENNReal.ofReal (∫ ω, (truncN N M ω : ℝ) ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hm_int
        (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
      exact lintegral_congr fun ω ↦ by simp [ENNReal.ofReal_natCast]
    rw [hofReal]
    exact ENNReal.ofReal_le_ofReal (truncated_expectation_bound_gridfree hI_meas hS_meas hT_meas
      hN_stop ht_bar_pos hτ_pos hτ_lt_one ht_bar_le_max hγ_nonneg hγ_lt_one h12δ hdenom_pos
      hB_nonneg hD0_nonneg hD0_ge hh_pos hI_acc hT0 hT_pos hT_succ h_ii_imp M (hlyap M))
  have hmeas_seq : ∀ M : ℕ, Measurable (fun ω ↦ (truncN N M ω : ℝ≥0∞)) := fun M ↦
    measurable_from_top.comp (measurableSet_truncN_preimage hN_stop M)
  calc
    ∫⁻ ω, ENat.toENNReal (N ω) ∂P
        = ∫⁻ ω, ⨆ M : ℕ, (truncN N M ω : ℝ≥0∞) ∂P :=
      lintegral_congr fun ω ↦ (iSup_truncN_eq_toENNReal N ω).symm
    _ = ⨆ M : ℕ, ∫⁻ ω, (truncN N M ω : ℝ≥0∞) ∂P :=
      MeasureTheory.lintegral_iSup hmeas_seq (truncN_mono N)
    _ ≤ ENNReal.ofReal C := iSup_le hlintegral_M

/-- Grid-free variant of **Theorem 3.3** (eq. (25)): removes `t_0, t_max ∈ τ^ℤ * t_bar` and
weakens `t_bar ≤ τ * t_max` to `t_bar ≤ t_max`, replacing `h t_bar` with `h (τ * t_bar)` and
`downCount τ t_bar t_0` with `max 0 (-stepLevel τ t_bar t_0)`. -/
theorem berahas_cao_scheinberg_expected_hitting_time_gridfree
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z T : ℕ → Ω → ℝ}
    {I S : ℕ → Ω → Prop} [∀ k, DecidablePred (S k)]
    {N : Ω → ℕ∞}
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | S k ω})
    (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hN_stop : ∀ k, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω})
    {t_bar t_0 t_max τ δ_g γ Z_eps r_eps : ℝ} {h : ℝ → ℝ}
    (ht_bar_pos : 0 < t_bar)
    (hτ_pos : 0 < τ) (hτ_lt_one : τ < 1) (ht_bar_le_max : t_bar ≤ t_max)
    (hγ_pos : 0 < γ) (hγ_lt_one : γ < 1)
    (hδ_lt : δ_g < 1 / 2 - Real.sqrt γ / 2)
    (hZ_eps_nonneg : 0 ≤ Z_eps)
    (hh_mono : Monotone h) (hh_pos : ∀ t ∈ Set.Ioc 0 t_max, 0 < h t)
    (hr_nonneg : 0 ≤ r_eps) (hr_le : r_eps ≤ γ * h (τ * t_bar))
    (hI_acc : IsProbAccurateGradient P ℱ I δ_g)
    (hT0 : ∀ ω, T 0 ω = t_0)
    (hZ0 : ∀ ω, Z 0 ω = 0)
    (hZ_lt : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → Z k ω < Z_eps)
    (hT_pos : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → 0 < T k ω)
    (hT_succ : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T (k + 1) ω = if S k ω then min t_max (τ⁻¹ * T k ω) else τ * T k ω)
    (h_i : ∀ (ω : Ω) (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω →
      I k ω → S k ω → Z (k + 1) ω ≥ Z k ω + h (T k ω) - r_eps)
    (h_ii : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T k ω ≤ t_bar → I k ω → S k ω)
    (h_iii : ∀ (ω : Ω) (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω →
      (S k ω → Z (k + 1) ω ≥ Z k ω - r_eps) ∧ (¬ S k ω → Z (k + 1) ω ≥ Z k ω)) :
    ∫⁻ ω, ENat.toENNReal (N ω) ∂P ≤
      ENNReal.ofReal ((2 * (1 - δ_g) / ((1 - 2 * δ_g) ^ 2 - γ)) *
        (2 * (Z_eps + h (τ * t_bar)) / h (τ * t_bar) +
          (1 - γ) * (upCount τ t_bar t_0 : ℝ) +
          (max 0 (-stepLevel τ t_bar t_0) : ℝ))) := by
  classical
  have hh_τtbar_pos : 0 < h (τ * t_bar) :=
    hh_pos (τ * t_bar) ⟨mul_pos hτ_pos ht_bar_pos,
      (mul_le_of_le_one_left ht_bar_pos.le hτ_lt_one.le).trans ht_bar_le_max⟩
  obtain ⟨h12δ, hdenom_pos⟩ := denom_pos_of_lt_half_sub hγ_pos hδ_lt
  refine expected_hitting_time_core_gridfree hI_meas hS_meas hT_meas hN_stop
    ht_bar_pos hτ_pos hτ_lt_one ht_bar_le_max hγ_pos.le hγ_lt_one h12δ hdenom_pos
    (by linarith) (le_max_left 0 _) le_rfl hh_pos hI_acc hT0 hT_pos hT_succ h_ii
    fun M ω ↦ ?_
  have hm_lt : ∀ k < truncN N M ω, (k : ℕ∞) < N ω := fun k hk ↦
    (lt_truncN_iff (lt_of_lt_of_le hk (truncN_le N M ω))).mp hk
  exact lyapunov_count_bound_strict_pred hγ_pos.le hγ_lt_one hr_nonneg hr_le hh_τtbar_pos
    hZ_eps_nonneg (hZ0 ω) (fun k hk ↦ hZ_lt ω k (hm_lt k hk))
    (fun k _ _ _ hgt ↦ hh_mono hgt.le)
    (fun k hk ↦ h_i ω k (hm_lt (k + 1) hk))
    (fun k hk ↦ h_iii ω k (hm_lt (k + 1) hk))

/-- Grid-free variant of **Theorem 4.4 / Cartis–Scheinberg Theorem 2.1** (`main.tex:767-775`,
eq. (33)): removes `t_0, t_max ∈ τ^ℤ * t_bar` and weakens `t_bar ≤ τ * t_max` to `t_bar ≤ t_max`,
replacing `h t_bar` with `h (τ * t_bar)`. -/
theorem cartis_scheinberg_expected_hitting_time_gridfree
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z T : ℕ → Ω → ℝ}
    {I S : ℕ → Ω → Prop} [∀ k, DecidablePred (S k)]
    {N : Ω → ℕ∞}
    (hI_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | I k ω})
    (hS_meas : ∀ k, MeasurableSet[ℱ (k + 1)] {ω | S k ω})
    (hT_meas : ∀ k, StronglyMeasurable[ℱ k] (T k))
    (hN_stop : ∀ k, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω})
    {t_bar t_0 t_max τ δ_g Z_eps : ℝ} {h : ℝ → ℝ}
    (ht_bar_pos : 0 < t_bar) (ht_bar_le_t0 : t_bar ≤ t_0)
    (hτ_pos : 0 < τ) (hτ_lt_one : τ < 1) (ht_bar_le_max : t_bar ≤ t_max)
    (hδ_lt : δ_g < 1 / 2)
    (hZ_eps_nonneg : 0 ≤ Z_eps)
    (hh_mono : Monotone h) (hh_pos : ∀ t ∈ Set.Ioc 0 t_max, 0 < h t)
    (hI_acc : IsProbAccurateGradient P ℱ I δ_g)
    (hT0 : ∀ ω, T 0 ω = t_0)
    (hZ0 : ∀ ω, Z 0 ω = 0)
    (hZ_lt : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → Z k ω < Z_eps)
    (hT_pos : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → 0 < T k ω)
    (hT_succ : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T (k + 1) ω = if S k ω then min t_max (τ⁻¹ * T k ω) else τ * T k ω)
    (h_i : ∀ (ω : Ω) (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω →
      I k ω → S k ω → Z (k + 1) ω ≥ Z k ω + h (T k ω))
    (h_ii : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T k ω ≤ t_bar → I k ω → S k ω)
    (h_iii : ∀ (ω : Ω) (k : ℕ), ((k + 1 : ℕ) : ℕ∞) < N ω →
      (S k ω → Z (k + 1) ω ≥ Z k ω) ∧ (¬ S k ω → Z (k + 1) ω ≥ Z k ω)) :
    ∫⁻ ω, ENat.toENNReal (N ω) ∂P ≤
      ENNReal.ofReal ((2 * (1 - δ_g) / (1 - 2 * δ_g) ^ 2) *
        (2 * (Z_eps + h (τ * t_bar)) / h (τ * t_bar) + (upCount τ t_bar t_0 : ℝ))) := by
  classical
  have hh_τtbar_pos : 0 < h (τ * t_bar) :=
    hh_pos (τ * t_bar) ⟨mul_pos hτ_pos ht_bar_pos,
      (mul_le_of_le_one_left ht_bar_pos.le hτ_lt_one.le).trans ht_bar_le_max⟩
  have h12δ : 0 < 1 - 2 * δ_g := by linarith
  have hdenom_pos : 0 < (1 - 2 * δ_g) ^ 2 - 0 := by nlinarith
  have hτt_lt_t0 : τ * t_bar < t_0 :=
    (mul_lt_of_lt_one_left ht_bar_pos hτ_lt_one).trans_le ht_bar_le_t0
  have hD0_eq : (max 0 (-stepLevel τ t_bar t_0) : ℝ) ≤ 0 := by
    exact_mod_cast (max_neg_stepLevel_eq_zero_of_mul_lt hτ_pos hτ_lt_one ht_bar_pos hτt_lt_t0).le
  have hcore := expected_hitting_time_core_gridfree (γ := 0) (D0 := 0)
    (B := Z_eps + h (τ * t_bar)) hI_meas hS_meas hT_meas hN_stop ht_bar_pos hτ_pos hτ_lt_one
    ht_bar_le_max le_rfl zero_lt_one h12δ hdenom_pos (by linarith) le_rfl hD0_eq hh_pos hI_acc
    hT0 hT_pos hT_succ h_ii fun M ω ↦ ?_
  · simpa using hcore
  · have hm_lt : ∀ k < truncN N M ω, (k : ℕ∞) < N ω := fun k hk ↦
      (lt_truncN_iff (lt_of_lt_of_le hk (truncN_le N M ω))).mp hk
    have hlyap0 := lyapunov_count_bound_strict_pred (r_eps := 0) (γ := 0)
      (P_pred := fun k ↦ τ * t_bar < T k ω) le_rfl zero_lt_one
      le_rfl (by simp) hh_τtbar_pos hZ_eps_nonneg (hZ0 ω)
      (fun k hk ↦ hZ_lt ω k (hm_lt k hk))
      (fun k _ _ _ hgt ↦ hh_mono hgt.le)
      (fun k hk hIk hSk ↦ by
        simpa [sub_zero] using h_i ω k (hm_lt (k + 1) hk) hIk hSk)
      (fun k hk ↦ by
        obtain ⟨hs, hu⟩ := h_iii ω k (hm_lt (k + 1) hk)
        exact ⟨fun hSk ↦ by linarith [hs hSk], hu⟩)
    simpa using hlyap0

/-- Counterexample showing why the `τ`-grid hypothesis `t_0, t_max ∈ τ^ℤ * t_bar` is
mathematically necessary for the `h (t_bar)` denominator in **Theorem 3.3** and **Theorem 4.4**:
for `t_0 = 11 / 10`, `t_bar = 1`, `τ = 1 / 10`, `t_max = 11`, every non-grid hypothesis of
`cartis_scheinberg_expected_hitting_time` (and `cartis_scheinberg_expected_hitting_time_of_le`)
holds, yet `T k` oscillates between `11 / 10` (unsuccessful) and `11 / 100` (successful), yielding
`∫⁻ ω, ENat.toENNReal (N ω) ∂P = 200` while the `h (t_bar)` bound is strictly smaller. -/
theorem erratum_non_grid_t0_exceeds_printed_bound :
    let Ω := Bool
    let P : Measure Ω := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
      ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_top⟩
    let τ : ℝ := 1 / 10
    let t_bar : ℝ := 1
    let t_0 : ℝ := 11 / 10
    let t_max : ℝ := 11
    let δ_g : ℝ := 1 / 100
    let Z_eps : ℝ := 11
    let h : ℝ → ℝ := id
    let T : ℕ → Ω → ℝ := fun k _ ↦ if Even k then 11 / 10 else 11 / 100
    let Z : ℕ → Ω → ℝ := fun k _ ↦ ((k / 2 : ℕ) : ℝ) * (11 / 100)
    let I : ℕ → Ω → Prop := fun _ _ ↦ True
    let S : ℕ → Ω → Prop := fun k _ ↦ Odd k
    let N : Ω → ℕ∞ := fun _ ↦ 200
    IsProbabilityMeasure P ∧ 0 < t_bar ∧ t_bar ≤ t_0 ∧ 0 < τ ∧ τ < 1 ∧ t_bar ≤ τ * t_max ∧
      δ_g < 1 / 2 ∧ 0 ≤ Z_eps ∧ Monotone h ∧ (∀ t ∈ Set.Ioc 0 t_max, 0 < h t) ∧
      IsProbAccurateGradient P ℱ I δ_g ∧ (∀ ω, T 0 ω = t_0) ∧ (∀ ω, Z 0 ω = 0) ∧
      (∀ (ω : Ω) (k : ℕ), (k : ℕ∞) ≤ N ω → Z k ω ≤ Z_eps) ∧
      (∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → Z k ω < Z_eps) ∧
      (∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → 0 < T k ω) ∧
      (∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
        T (k + 1) ω = if S k ω then min t_max (τ⁻¹ * T k ω) else τ * T k ω) ∧
      (∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω → I k ω → S k ω → Z (k + 1) ω ≥ Z k ω + h (T k ω)) ∧
      (∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
        T k ω ≤ t_bar → I k ω → S k ω ∧ T (k + 1) ω = τ⁻¹ * T k ω) ∧
      (∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
        (S k ω → Z (k + 1) ω ≥ Z k ω) ∧ (¬ S k ω → Z (k + 1) ω ≥ Z k ω)) ∧
      ENNReal.ofReal ((2 * (1 - δ_g) / (1 - 2 * δ_g) ^ 2) *
        (2 * (Z_eps + h t_bar) / h t_bar + (upCount τ t_bar t_0 : ℝ))) <
        ∫⁻ ω, ENat.toENNReal (N ω) ∂P := by
  intro Ω P ℱ τ t_bar t_0 t_max δ_g Z_eps h T Z I S N
  have huniv : P Set.univ = 1 := by simp [P, ENNReal.inv_two_add_inv_two]
  have hprob : IsProbabilityMeasure P := ⟨huniv⟩
  have hI_acc : IsProbAccurateGradient P ℱ I δ_g := by
    refine isProbAccurateGradient_def.mpr ⟨by norm_num [δ_g], by norm_num [δ_g], fun k ↦ ?_⟩
    have hset : {ω' : Ω | I k ω'} = Set.univ := rfl
    rw [hset, Set.indicator_univ, condExp_const (ℱ.le k) (1 : ℝ)]
    exact Filter.Eventually.of_forall fun _ ↦ by norm_num [δ_g]
  have hT_succ : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T (k + 1) ω = if S k ω then min t_max (τ⁻¹ * T k ω) else τ * T k ω := by
    intro ω k _
    rcases Nat.even_or_odd k with hk | hk
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.not_even_iff_odd] using hk.add_one
      have hnS : ¬ S k ω := Nat.not_odd_iff_even.mpr hk
      simp only [T, hk, hk1, hnS, ↓reduceIte, τ]; norm_num
    · have hk1 : Even (k + 1) := hk.add_one
      have hnotk : ¬ Even k := Nat.not_even_iff_odd.mpr hk
      simp only [T, S, hk, hk1, hnotk, ↓reduceIte, τ, t_max]; norm_num
  have h_ii : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      T k ω ≤ t_bar → I k ω → S k ω ∧ T (k + 1) ω = τ⁻¹ * T k ω := by
    intro ω k _ hle _
    rcases Nat.even_or_odd k with hk | hk
    · exfalso; dsimp only [T, t_bar] at hle; simp [hk] at hle; norm_num at hle
    · have hk1 : Even (k + 1) := hk.add_one
      have hnotk : ¬ Even k := Nat.not_even_iff_odd.mpr hk
      refine ⟨hk, ?_⟩
      simp only [T, hk1, hnotk, ↓reduceIte, τ]; norm_num
  have h_i : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      I k ω → S k ω → Z (k + 1) ω ≥ Z k ω + h (T k ω) := by
    intro ω k _ _ hk
    have hnotk : ¬ Even k := Nat.not_even_iff_odd.mpr hk
    obtain ⟨m, rfl⟩ := hk
    have hdiv : (2 * m + 1) / 2 = m := by omega
    have hdiv1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    simp only [Z, T, h, id_eq, hnotk, ↓reduceIte, hdiv, hdiv1, Nat.cast_add, Nat.cast_one]
    linarith
  have h_iii : ∀ (ω : Ω) (k : ℕ), (k : ℕ∞) < N ω →
      (S k ω → Z (k + 1) ω ≥ Z k ω) ∧ (¬ S k ω → Z (k + 1) ω ≥ Z k ω) := by
    intro ω k _
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    · dsimp only [Z]
      have hdiv : k / 2 ≤ (k + 1) / 2 := Nat.div_le_div_right (Nat.le_succ k)
      have hcast : ((k / 2 : ℕ) : ℝ) ≤ (((k + 1) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr hdiv
      linarith
  have hup : upCount τ t_bar t_0 = 1 := by
    have hlog10 : Real.log 10 > 0 := Real.log_pos (by norm_num)
    have htau_inv : τ⁻¹ = 10 := by norm_num [τ]
    have hquot_pos : 0 < Real.log (t_0 / t_bar) / Real.log τ⁻¹ := by
      rw [htau_inv, show t_0 / t_bar = 11 / 10 by norm_num [t_0, t_bar]]
      exact div_pos (Real.log_pos (by norm_num)) hlog10
    have hquot_lt : Real.log (t_0 / t_bar) / Real.log τ⁻¹ < 1 := by
      rw [htau_inv, show t_0 / t_bar = 11 / 10 by norm_num [t_0, t_bar], div_lt_one hlog10]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hceil : ⌈max (Real.log (t_0 / t_bar) / Real.log τ⁻¹) 0⌉ = 1 := by
      rw [max_eq_left hquot_pos.le]
      exact Int.ceil_eq_iff.mpr
        ⟨by simpa [t_0, t_bar, τ] using hquot_pos,
         by simpa [t_0, t_bar, τ] using hquot_lt.le⟩
    rw [upCount_def, hceil]; rfl
  have hrhs_lt : (2 * (1 - δ_g) / (1 - 2 * δ_g) ^ 2) *
      (2 * (Z_eps + h t_bar) / h t_bar + (upCount τ t_bar t_0 : ℝ)) < 200 := by
    rw [hup]
    norm_num [δ_g, Z_eps, h, t_bar]
  refine ⟨⟨huniv⟩, by norm_num [t_bar], by norm_num [t_bar, t_0], by norm_num [τ],
    by norm_num [τ], by norm_num [t_bar, τ, t_max], by norm_num [δ_g], by norm_num [Z_eps],
    fun _ _ hle ↦ hle, fun t ht ↦ ht.1, hI_acc, fun _ ↦ by simp [T, t_0], fun _ ↦ by simp [Z],
    ?_, ?_, ?_, hT_succ, h_i, h_ii, h_iii, ?_⟩
  · intro ω k hk
    have hk200 : k ≤ 200 := Nat.cast_le.mp hk
    have hdiv : k / 2 ≤ 100 := by omega
    have hcast : ((k / 2 : ℕ) : ℝ) ≤ 100 := by exact_mod_cast hdiv
    dsimp only [Z, Z_eps]; linarith
  · intro ω k hk
    have hk200 : k < 200 := Nat.cast_lt.mp hk
    have hdiv : k / 2 ≤ 99 := by omega
    have hcast : ((k / 2 : ℕ) : ℝ) ≤ 99 := by exact_mod_cast hdiv
    dsimp only [Z, Z_eps]; linarith
  · intro ω k _
    by_cases hk : Even k <;> simp [T, hk]
  · simp only [N, lintegral_const, huniv, mul_one]
    rw [show ENat.toENNReal (200 : ℕ∞) = ENNReal.ofReal 200 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hrhs_lt

end ExpectedHittingTime

end Papers.arxiv_2205_06710
