module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.VolterraSolution

import TauCeti.Probability.Process.Predictable.Basic

/-!
# Euler Approximation Scheme: Definition, Uniqueness, and Existence

Defines the solution predicate `IsEulerVolterraSolution` for Nualart–Saikia's continuous-time
Euler scheme `\eqref{euler}` (`main.tex:118`),
$$X^n_t = X_0 + \int_0^t (t - \eta_n(s))^\alpha \sigma(X^n_{\eta_n(s)})\,dW_s,
\quad t \in [0, T],$$
using the `Ioc`-predictable left-endpoint grid `etaLeft n` (which agrees `nnvolume`-a.e. with
`etaGrid n`). Establishes $L^2$-uniqueness by grid induction and existence with a.s. continuous
sample paths via explicit step-by-step construction and Kolmogorov–Chentsov.

## Main declarations

* `Papers.«arxiv-2203.02460».idxLeft`: discrete grid index underlying `etaLeft`.
* `Papers.«arxiv-2203.02460».IsEulerVolterraSolution`: solution predicate for `\eqref{euler}`.
* `Papers.«arxiv-2203.02460».isEulerVolterraSolution_ae_eq`: $L^2$-uniqueness on $[0, T]$.
* `Papers.«arxiv-2203.02460».exists_isEulerVolterraSolution`: existence on $[0, T]$ with a.s.
  continuous sample paths and `L^{2k}(P)` integrability.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v1`):
  - `\eqref{euler}` (`L117–120`): `IsEulerVolterraSolution`.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Left-endpoint index and Euler scheme solution predicate -/

/-- Discrete grid index $j$ such that `etaLeft n s = j / n` for $n \ge 1$. -/
def idxLeft (n : ℕ) (s : ℝ≥0) : ℕ :=
  if n = 0 then 0 else if s = 0 then 0 else Nat.ceil (s * n) - 1

theorem idxLeft_def (n : ℕ) (s : ℝ≥0) :
    idxLeft n s = if n = 0 then 0 else if s = 0 then 0 else Nat.ceil (s * n) - 1 := by rfl

@[simp]
theorem idxLeft_zero (n : ℕ) : idxLeft n 0 = 0 := by
  simp [idxLeft_def]

@[simp]
theorem idxLeft_zero_step (s : ℝ≥0) : idxLeft 0 s = 0 := by
  simp [idxLeft_def]

theorem etaLeft_eq_idxLeft_div (n : ℕ) (s : ℝ≥0) :
    etaLeft n s = (idxLeft n s : ℝ≥0) / n := by
  rw [etaLeft_def, idxLeft_def]
  split_ifs <;> simp

theorem idxLeft_div_le (n : ℕ) (s : ℝ≥0) : (idxLeft n s : ℝ≥0) / n ≤ s := by
  simpa only [← etaLeft_eq_idxLeft_div] using etaLeft_le n s

theorem idxLeft_eq_of_mem_Ioc {n k : ℕ} (hn : 0 < n) {s : ℝ≥0}
    (hs : s ∈ Ioc ((k : ℝ≥0) / n) (((k + 1 : ℕ) : ℝ≥0) / n)) :
    idxLeft n s = k := by
  have hn_r : (0 : ℝ≥0) < n := Nat.cast_pos.mpr hn
  have hs0 : s ≠ 0 := (lt_of_le_of_lt zero_le hs.1).ne'
  rw [idxLeft_def, ite_eq_right hn.ne', ite_eq_right hs0]
  have h1 : (k : ℝ≥0) < s * n := (div_lt_iff₀ hn_r).mp hs.1
  have h2 : s * n ≤ (k.succ : ℝ≥0) := by
    have := (le_div_iff₀ hn_r).mp hs.2
    push_cast at this ⊢
    exact this
  have hceil : Nat.ceil (s * n) = k + 1 :=
    (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr ⟨by exact_mod_cast h1, h2⟩
  rw [hceil, Nat.add_sub_cancel]

theorem idxLeft_le_of_le {n i : ℕ} (hn : 0 < n) {s : ℝ≥0}
    (hs : s ≤ ((i + 1 : ℕ) : ℝ≥0) / n) :
    idxLeft n s ≤ i := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · have hn_r : (0 : ℝ≥0) < n := Nat.cast_pos.mpr hn
    rw [idxLeft_def, ite_eq_right hn.ne', ite_eq_right hs0]
    have hmul : s * n ≤ ((i + 1 : ℕ) : ℝ≥0) := (le_div_iff₀ hn_r).mp hs
    have hceil : Nat.ceil (s * n) ≤ i + 1 := Nat.ceil_le.mpr (by exact_mod_cast hmul)
    omega

theorem idxLeft_le_nat_ceil {n : ℕ} (hn : 0 < n) {s t : ℝ≥0} (hst : s ≤ t) :
    idxLeft n s ≤ Nat.ceil (t * n) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · have hmul : s * n ≤ t * n := by gcongr
    have hceil : Nat.ceil (s * n) ≤ Nat.ceil (t * n) := Nat.ceil_mono hmul
    rw [idxLeft_def, ite_eq_right hn.ne', ite_eq_right hs0]
    omega

theorem self_sub_etaLeft_le_inv {n : ℕ} (hn : 0 < n) (s : ℝ≥0) :
    |(s : ℝ) - (etaLeft n s : ℝ)| ≤ (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiff_nn : 0 ≤ (s : ℝ) - (etaLeft n s : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast etaLeft_le n s)
  rw [abs_of_nonneg hdiff_nn]
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [inv_nonneg.mpr hn_pos.le]
  · have hceil_pos : 1 ≤ Nat.ceil ((s : ℝ≥0) * n) :=
      Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos (pos_iff_ne_zero.mpr hs0)
        (Nat.cast_pos.mpr hn)))
    have heta_coe : (etaLeft n s : ℝ) = ((Nat.ceil ((s : ℝ≥0) * n) : ℝ) - 1) / n := by
      rw [etaLeft_def, ite_eq_right hn.ne', ite_eq_right hs0, NNReal.coe_div, NNReal.coe_natCast,
        NNReal.coe_natCast, Nat.cast_sub hceil_pos, Nat.cast_one]
    rw [heta_coe]
    have h1 : (s : ℝ) * n ≤ (Nat.ceil ((s : ℝ≥0) * n) : ℝ) := by
      exact_mod_cast Nat.le_ceil ((s : ℝ≥0) * n)
    calc (s : ℝ) - ((Nat.ceil ((s : ℝ≥0) * n) : ℝ) - 1) / n
        = ((s : ℝ) * n - ((Nat.ceil ((s : ℝ≥0) * n) : ℝ) - 1)) / n := by
          field_simp [hn_pos.ne']
      _ ≤ 1 / n := div_le_div_of_nonneg_right (by linarith) hn_pos.le
      _ = (n : ℝ)⁻¹ := one_div (n : ℝ)

/-- Solution predicate for the continuous-time Euler approximation scheme `\eqref{euler}` on
`[0, T]`: $X_t = X_0 + \int_0^t (t - \eta_n(s))^\alpha \sigma(X_{\eta_n(s)})\,dW_s$, formulated
with the `nnvolume`-a.e. equal `Ioc`-predictable grid `etaLeft n` so the integrand is strongly
predictable. -/
structure IsEulerVolterraSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ) (α : ℝ) (T : ℝ≥0)
    (X₀ : ℝ) (σ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop where
  stronglyPredictable : IsStronglyPredictable ℱ X
  memLp_two : ∀ t ≤ T, MemLp (X t) 2 P
  eLpNorm_two_bdd : ∃ M : ℝ, ∀ t ≤ T, (eLpNorm (X t) 2 P).toReal ≤ M
  eq_ae : ∀ t ≤ T, X t =ᵐ[P] fun ω ↦ X₀ + hW.itoIntegral
    (fun s ω' ↦ eulerVolterraKernel n α (t : ℝ) (s : ℝ) * σ (X (etaLeft n s) ω')) t ω

private lemma eLpNorm_const_toReal_le' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ) (q : ℝ≥0∞) :
    (eLpNorm (fun _ : Ω ↦ c) q P).toReal ≤ |c| := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [eLpNorm_exponent_zero aestronglyMeasurable_const]
    simp
  · rw [eLpNorm_const c hq0 (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow,
      mul_one, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma ae_prod_timeMeasure_of_forall_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] (T' : ℝ≥0) {P_prop : ℝ≥0 → Ω → Prop}
    (h : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, P_prop s ω) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T').prod P), P_prop p.1 p.2 := by
  let N : Set Ω := toMeasurable P {ω | ¬ ∀ s : ℝ≥0, P_prop s ω}
  have hN_zero : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp h
  have hprod0 : ((timeMeasure T').prod P) (Set.univ ×ˢ N) = 0 := by
    rw [Measure.prod_prod, hN_zero, mul_zero]
  rw [ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) hprod0
  refine ⟨trivial, subset_toMeasurable P _ ?_⟩
  exact fun hall ↦ hp (hall p.1)

theorem memLp_sigma_comp_and_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {k : ℕ} (hk : 1 ≤ k) {Z : ℝ≥0 → Ω → ℝ} (hZ_pred : IsStronglyPredictable ℱ Z)
    {s : ℝ≥0} (hZ_lp : MemLp (Z s) (2 * k : ℕ) P) :
    MemLp (fun ω ↦ σ (Z s ω)) (2 * k : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ (Z s ω)) (2 * k : ℕ) P).toReal ≤
        |σ 0| + (L : ℝ) * (eLpNorm (Z s) (2 * k : ℕ) P).toReal := by
  have hres := memLp_b_of_memLp
    (fun W hW ↦ isStronglyPredictable_comp_of_continuous hσ.continuous hW)
    (fun _ _ x y ↦ by simpa only [Real.dist_eq] using hσ.dist_le_mul x y)
    hk hZ_pred (memLp_const (σ 0)) hZ_lp
  exact ⟨hres.1, hres.2.trans (add_le_add (eLpNorm_const_toReal_le' (σ 0) _) le_rfl)⟩

theorem brownianIntegrable_euler_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0}
    {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable ℱ X)
    {k : ℕ} (hk : 1 ≤ k) (hX_lp : ∀ t ≤ T, MemLp (X t) (2 * k : ℕ) P)
    {M : ℝ} (hX_le : ∀ t ≤ T, (eLpNorm (X t) (2 * k : ℕ) P).toReal ≤ M)
    {t : ℝ≥0} (ht : t ≤ T) :
    BrownianIntegrable ℱ P
      (fun s ω' ↦ eulerVolterraKernel n α (t : ℝ) (s : ℝ) * σ (X (etaLeft n s) ω')) := by
  have hZ_pred := isStronglyPredictable_etaLeft_comp hX_pred.stronglyAdapted n
  have hpred_σ : IsStronglyPredictable ℱ (fun s ω ↦ σ (X (etaLeft n s) ω)) :=
    isStronglyPredictable_comp_of_continuous hσ.continuous hZ_pred
  have hZ_lp : ∀ s ∈ Ioc 0 t, MemLp (fun ω ↦ σ (X (etaLeft n s) ω)) (2 * k : ℕ) P := fun s hs ↦
    (memLp_sigma_comp_and_le hσ hk hZ_pred (hX_lp _ ((etaLeft_le n s).trans (hs.2.trans ht)))).1
  have hZ_le : ∀ s ∈ Ioc 0 t,
      (eLpNorm (fun ω ↦ σ (X (etaLeft n s) ω)) (2 * k : ℕ) P).toReal ≤
        |σ 0| + (L : ℝ) * M := fun s hs ↦
    (memLp_sigma_comp_and_le hσ hk hZ_pred
      (hX_lp _ ((etaLeft_le n s).trans (hs.2.trans ht)))).2.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hX_le _ ((etaLeft_le n s).trans (hs.2.trans ht))) L.coe_nonneg))
  exact brownianIntegrable_kernel_mul_const (measurable_eulerVolterraKernel n α (t : ℝ))
    (fun s hs ↦ by simp [eulerVolterraKernel_def, not_lt.mpr hs])
    hpred_σ hk hZ_lp hZ_le (intervalIntegrable_eulerVolterraKernel_sq hn hα_lo t.coe_nonneg)

/-! ### 2. `L^2`-uniqueness and explicit grid construction -/

/-- Pathwise `P`-a.e. uniqueness on `[0, T]` for solutions of the Euler scheme `\eqref{euler}`,
proved by strong induction over grid intervals `(k / n, (k + 1) / n]`. -/
theorem isEulerVolterraSolution_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0}
    {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X₁ X₂ : ℝ≥0 → Ω → ℝ}
    (hX₁ : IsEulerVolterraSolution ℱ P hW n α T X₀ σ X₁)
    (hX₂ : IsEulerVolterraSolution ℱ P hW n α T X₀ σ X₂) :
    ∀ t ≤ T, X₁ t =ᵐ[P] X₂ t := by
  obtain ⟨M₁_raw, hM₁_raw⟩ := hX₁.eLpNorm_two_bdd
  obtain ⟨M₂_raw, hM₂_raw⟩ := hX₂.eLpNorm_two_bdd
  let M₁ : ℝ := max M₁_raw 0
  let M₂ : ℝ := max M₂_raw 0
  have hM₁ : ∀ t ≤ T, (eLpNorm (X₁ t) 2 P).toReal ≤ M₁ :=
    fun t ht ↦ (hM₁_raw t ht).trans (le_max_left _ _)
  have hM₂ : ∀ t ≤ T, (eLpNorm (X₂ t) 2 P).toReal ≤ M₂ :=
    fun t ht ↦ (hM₂_raw t ht).trans (le_max_left _ _)
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  have hzero : X₁ 0 =ᵐ[P] X₂ 0 := by
    have hbi₁ := brownianIntegrable_euler_of_memLp hn hα_lo hσ hX₁.stronglyPredictable (k := 1)
      le_rfl (fun s hs ↦ h2_eq ▸ hX₁.memLp_two s hs) (fun s hs ↦ h2_eq ▸ hM₁ s hs)
      (zero_le : (0 : ℝ≥0) ≤ T)
    have hbi₂ := brownianIntegrable_euler_of_memLp hn hα_lo hσ hX₂.stronglyPredictable (k := 1)
      le_rfl (fun s hs ↦ h2_eq ▸ hX₂.memLp_two s hs) (fun s hs ↦ h2_eq ▸ hM₂ s hs)
      (zero_le : (0 : ℝ≥0) ≤ T)
    filter_upwards [hX₁.eq_ae 0 (zero_le : (0 : ℝ≥0) ≤ T),
      hX₂.eq_ae 0 (zero_le : (0 : ℝ≥0) ≤ T),
      hW.itoIntegral_zero_ae_eq hc hbi₁, hW.itoIntegral_zero_ae_eq hc hbi₂] with ω h1 h2 hi1 hi2
    simp only [NNReal.coe_zero, Pi.zero_apply] at h1 h2 hi1 hi2
    linarith [h1, h2, hi1, hi2]
  have hgrid : ∀ k : ℕ, ∀ t ≤ T, t ≤ ((k : ℝ≥0) / n) → X₁ t =ᵐ[P] X₂ t := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro t ht htk
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have ht0 : t = 0 := le_antisymm (by simpa using htk) zero_le
        simpa [ht0] using hzero
      · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
        subst hm_eq
        have hidx_eq : ∀ j : ℕ, j ≤ m → ((j : ℝ≥0) / n) ≤ T →
            X₁ ((j : ℝ≥0) / n) =ᵐ[P] X₂ ((j : ℝ≥0) / n) :=
          fun j hj hjT ↦ ih j (by omega) ((j : ℝ≥0) / n) hjT le_rfl
        have hall_j : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range (m + 1),
            ((j : ℝ≥0) / n) ≤ T → X₁ ((j : ℝ≥0) / n) ω = X₂ ((j : ℝ≥0) / n) ω := by
          rw [eventually_all_finset]
          intro j hj
          by_cases hjT : ((j : ℝ≥0) / n) ≤ T
          · filter_upwards [hidx_eq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjT] with
              ω hω _
            exact hω
          · exact Eventually.of_forall fun _ habs ↦ absurd habs hjT
        have hae_s : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
            eulerVolterraKernel n α (t : ℝ) (s : ℝ) * σ (X₁ (etaLeft n s) ω) =
            eulerVolterraKernel n α (t : ℝ) (s : ℝ) * σ (X₂ (etaLeft n s) ω) := by
          filter_upwards [hall_j] with ω hω s
          by_cases hst : (s : ℝ) < (t : ℝ)
          · have hst_nn : s ≤ t := by exact_mod_cast hst.le
            have hidx_le : idxLeft n s ≤ m := idxLeft_le_of_le hn (hst_nn.trans htk)
            have hetaT : ((idxLeft n s : ℝ≥0) / n) ≤ T := by
              rw [← etaLeft_eq_idxLeft_div]
              exact (etaLeft_le n s).trans (hst_nn.trans ht)
            have hX_eq := hω (idxLeft n s) (Finset.mem_range.mpr (by omega)) hetaT
            rw [etaLeft_eq_idxLeft_div, hX_eq]
          · simp [eulerVolterraKernel_def, hst]
        have hbi₁ := brownianIntegrable_euler_of_memLp hn hα_lo hσ hX₁.stronglyPredictable (k := 1)
          le_rfl (fun s hs ↦ h2_eq ▸ hX₁.memLp_two s hs) (fun s hs ↦ h2_eq ▸ hM₁ s hs) ht
        have hpred₂ : IsStronglyPredictable ℱ (fun s ω' ↦
            eulerVolterraKernel n α (t : ℝ) (s : ℝ) * σ (X₂ (etaLeft n s) ω')) :=
          isStronglyPredictable_time_mul
            ((measurable_eulerVolterraKernel n α (t : ℝ)).comp NNReal.continuous_coe.measurable)
            (isStronglyPredictable_comp_of_continuous hσ.continuous
              (isStronglyPredictable_etaLeft_comp hX₂.stronglyPredictable.stronglyAdapted n))
        have hind := hW.itoIntegral_congr_indist hc hbi₁ hpred₂
          (fun T' ↦ ae_prod_timeMeasure_of_forall_ae T' hae_s)
        filter_upwards [hX₁.eq_ae t ht, hX₂.eq_ae t ht, hind.ae_eq_eval t] with ω h1 h2 hi
        linarith [h1, h2, hi]
  intro t ht
  have hn_pos : (0 : ℝ≥0) < n := Nat.cast_pos.mpr hn
  obtain ⟨k, hk⟩ := exists_nat_ge (t * n)
  exact hgrid k t ht ((le_div_iff₀ hn_pos).mpr hk)

private noncomputable def eulerStepIntegrand {Ω : Type*}
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (m : ℕ) (prev : ℕ → Ω → ℝ) (t : ℝ≥0) :
    ℝ≥0 → Ω → ℝ :=
  fun s ω ↦ eulerVolterraKernel n α (t : ℝ) (s : ℝ) * σ (prev (min (idxLeft n s) m) ω)

private lemma isStronglyPredictable_gridIndex_comp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (n : ℕ) (hn : 0 < n) (g : ℕ → Ω → ℝ)
    (hg : ∀ j : ℕ, StronglyMeasurable[ℱ ((j : ℝ≥0) / n)] (g j)) :
    IsStronglyPredictable ℱ (fun s ω ↦ g (idxLeft n s) ω) := by
  have hmeas : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ g (idxLeft n p.1) p.2) := by
    intro A hA
    have he : (fun p : ℝ≥0 × Ω ↦ g (idxLeft n p.1) p.2) ⁻¹' A =
        ({0} ×ˢ (g 0 ⁻¹' A)) ∪ ⋃ j : ℕ,
          Ioc ((j : ℝ≥0) / n) (((j + 1 : ℕ) : ℝ≥0) / n) ×ˢ (g j ⁻¹' A) := by
      ext p
      simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, mem_iUnion]
      constructor
      · intro hp
        rcases eq_or_ne p.1 0 with h0 | hp0
        · exact Or.inl ⟨h0, by simpa [h0] using hp⟩
        · have hp0_pos : 0 < p.1 := pos_iff_ne_zero.mpr hp0
          let j : ℕ := idxLeft n p.1
          have hn_r : (0 : ℝ≥0) < n := Nat.cast_pos.mpr hn
          have hceil_pos : 1 ≤ Nat.ceil (p.1 * n) :=
            Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hp0_pos hn_r))
          have hj_eq : j = Nat.ceil (p.1 * n) - 1 := by simp [j, idxLeft_def, hn.ne', hp0]
          have hmem : p.1 ∈ Ioc ((j : ℝ≥0) / n) (((j + 1 : ℕ) : ℝ≥0) / n) := by
            rw [hj_eq, Nat.sub_add_cancel hceil_pos]
            refine ⟨(div_lt_iff₀ hn_r).mpr ?_, (le_div_iff₀ hn_r).mpr (Nat.le_ceil _)⟩
            rw [← NNReal.coe_lt_coe, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_natCast,
              Nat.cast_sub hceil_pos, Nat.cast_one, sub_lt_iff_lt_add]
            exact_mod_cast Nat.ceil_lt_add_one (mul_nonneg hp0_pos.le hn_r.le)
          exact Or.inr ⟨j, hmem, hp⟩
      · rintro (⟨h0, hp⟩ | ⟨j, hj, hp⟩)
        · simpa [h0] using hp
        · simpa [idxLeft_eq_of_mem_Ioc hn hj] using hp
    rw [he]
    have hg0 : StronglyMeasurable[ℱ ⊥] (g 0) := by
      rw [show (⊥ : ℝ≥0) = ((0 : ℕ) : ℝ≥0) / n by simp]
      exact hg 0
    exact (measurableSet_predictable_singleton_bot_prod (hg0.measurable hA)).union
      (.iUnion fun j ↦ measurableSet_predictable_Ioc_prod _ _ ((hg j).measurable hA))
  exact hmeas.stronglyMeasurable

private lemma isStronglyPredictable_eulerStepCoeff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (n : ℕ) (hn : 0 < n) (m : ℕ) (prev : ℕ → Ω → ℝ)
    (hprev : ∀ j ≤ m, StronglyMeasurable[ℱ ((j : ℝ≥0) / n)] (prev j)) :
    IsStronglyPredictable ℱ (fun s ω ↦ prev (min (idxLeft n s) m) ω) := by
  refine isStronglyPredictable_gridIndex_comp n hn (fun j ↦ prev (min j m)) fun j ↦ ?_
  have hmin_le : ((min j m : ℕ) : ℝ≥0) / n ≤ (j : ℝ≥0) / n := by
    gcongr; exact min_le_left j m
  exact (hprev (min j m) (min_le_right j m)).mono (ℱ.mono hmin_le)

private lemma eulerStep_node_props {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ) :
    let recPrefix : ℕ → ℕ → Ω → ℝ := Nat.rec (fun _ _ ↦ X₀) fun m prev j ω ↦
      if j ≤ m then prev j ω else
        X₀ + hW.itoIntegral (eulerStepIntegrand n α σ m prev (((m + 1 : ℕ) : ℝ≥0) / n))
          (((m + 1 : ℕ) : ℝ≥0) / n) ω
    ∀ m : ℕ,
      (∀ j ≤ m, StronglyMeasurable[ℱ ((j : ℝ≥0) / n)] (recPrefix m j)) ∧
      (∀ j ≤ m, ∀ k : ℕ, 1 ≤ k → MemLp (recPrefix m j) (2 * k : ℕ) P) ∧
      (∀ d : ℕ, ∀ j ≤ m, recPrefix (m + d) j = recPrefix m j) := by
  intro recPrefix m
  have hprefix_agree : ∀ m d : ℕ, ∀ j ≤ m, recPrefix (m + d) j = recPrefix m j := by
    intro m d j hj
    induction d with
    | zero => rfl
    | succ d ih =>
      have hjm : j ≤ m + d := hj.trans (Nat.le_add_right m d)
      have hrec : ∀ ω, recPrefix (m + d + 1) j ω =
          if j ≤ m + d then recPrefix (m + d) j ω else
            X₀ + hW.itoIntegral
              (eulerStepIntegrand n α σ (m + d) (recPrefix (m + d)) (((m + d + 1 : ℕ) : ℝ≥0) / n))
              (((m + d + 1 : ℕ) : ℝ≥0) / n) ω := fun _ ↦ rfl
      ext ω
      rw [← Nat.add_assoc, hrec ω, ite_eq_left hjm]
      exact congrFun ih ω
  induction m with
  | zero =>
    refine ⟨fun j hj ↦ ?_, fun j hj k _ ↦ ?_, fun d j hj ↦ hprefix_agree 0 d j hj⟩
    · have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0; exact stronglyMeasurable_const
    · have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0; exact memLp_const X₀
  | succ m ih =>
    rcases ih with ⟨ih_sm, ih_lp, _⟩
    have hcoeff_pred := isStronglyPredictable_eulerStepCoeff n hn m (recPrefix m) ih_sm
    have hσ_pred : IsStronglyPredictable ℱ
        (fun s ω ↦ σ (recPrefix m (min (idxLeft n s) m) ω)) :=
      isStronglyPredictable_comp_of_continuous hσ.continuous hcoeff_pred
    let tm : ℝ≥0 := ((m + 1 : ℕ) : ℝ≥0) / n
    have hstep_G : ∀ k : ℕ, 1 ≤ k →
        (∀ s ∈ Ioc 0 tm, MemLp (fun ω ↦ σ (recPrefix m (min (idxLeft n s) m) ω))
          (2 * k : ℕ) P) ∧
        ∃ M_σ : ℝ, ∀ s ∈ Ioc 0 tm,
          (eLpNorm (fun ω ↦ σ (recPrefix m (min (idxLeft n s) m) ω)) (2 * k : ℕ) P).toReal ≤
            M_σ := by
      intro k hk
      let M_prev : ℝ := ∑ j ∈ Finset.range (m + 1),
        (eLpNorm (recPrefix m j) (2 * k : ℕ) P).toReal
      refine ⟨fun s _ ↦ (memLp_sigma_comp_and_le hσ hk hcoeff_pred
          (ih_lp (min (idxLeft n s) m) (min_le_right _ _) k hk)).1,
        |σ 0| + (L : ℝ) * M_prev, fun s _ ↦ ?_⟩
      have hmem : min (idxLeft n s) m ∈ Finset.range (m + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))
      have hle_M : (eLpNorm (recPrefix m (min (idxLeft n s) m)) (2 * k : ℕ) P).toReal ≤ M_prev :=
        Finset.single_le_sum (f := fun j ↦ (eLpNorm (recPrefix m j) (2 * k : ℕ) P).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) hmem
      exact (memLp_sigma_comp_and_le hσ hk hcoeff_pred
        (ih_lp (min (idxLeft n s) m) (min_le_right _ _) k hk)).2.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle_M L.coe_nonneg))
    have hstep_memLp : ∀ k : ℕ, 1 ≤ k →
        MemLp (hW.itoIntegral (eulerStepIntegrand n α σ m (recPrefix m) tm) tm)
          (2 * k : ℕ) P := by
      intro k hk
      obtain ⟨hG_lp, M_σ, hG_le⟩ := hstep_G k hk
      exact memLp_kernel_itoIntegral_two_mul_of_le hW hc hk
        (measurable_eulerVolterraKernel n α (tm : ℝ))
        (fun s hs ↦ by simp [eulerVolterraKernel_def, not_lt.mpr (show (tm : ℝ) ≤ s from hs)])
        hσ_pred hG_lp measurable_const hG_le
        (by simpa only [mul_pow] using
          (intervalIntegrable_eulerVolterraKernel_sq hn hα_lo tm.coe_nonneg).mul_const (M_σ ^ 2))
    have hstep_sm : StronglyMeasurable[ℱ tm]
        (fun ω ↦ X₀ + hW.itoIntegral (eulerStepIntegrand n α σ m (recPrefix m) tm) tm ω) := by
      obtain ⟨hG_lp1, M_σ1, hG_le1⟩ := hstep_G 1 le_rfl
      have hbi : BrownianIntegrable ℱ P (eulerStepIntegrand n α σ m (recPrefix m) tm) :=
        brownianIntegrable_kernel_mul_const (measurable_eulerVolterraKernel n α (tm : ℝ))
          (fun s hs ↦ by simp [eulerVolterraKernel_def, not_lt.mpr (show (tm : ℝ) ≤ s from hs)])
          hσ_pred le_rfl hG_lp1 hG_le1
          (intervalIntegrable_eulerVolterraKernel_sq hn hα_lo tm.coe_nonneg)
      exact stronglyMeasurable_const.add
        ((hW.isStronglyPredictable_itoIntegral hc hbi).stronglyAdapted tm)
    have hstep_eq : ∀ j : ℕ, recPrefix (m + 1) j = fun ω ↦
        if j ≤ m then recPrefix m j ω else
          X₀ + hW.itoIntegral (eulerStepIntegrand n α σ m (recPrefix m) tm) tm ω :=
      fun _ ↦ rfl
    refine ⟨fun j hj ↦ ?_, fun j hj k hk ↦ ?_, fun d j hj ↦ hprefix_agree (m + 1) d j hj⟩
    · rw [hstep_eq j]
      by_cases hjm : j ≤ m
      · simpa only [ite_eq_left hjm] using ih_sm j hjm
      · have hj_eq : j = m + 1 := by omega
        subst hj_eq
        simpa only [ite_eq_right hjm] using hstep_sm
    · rw [hstep_eq j]
      by_cases hjm : j ≤ m
      · simpa only [ite_eq_left hjm] using ih_lp j hjm k hk
      · have hstep_add : MemLp (fun ω ↦ X₀ +
            hW.itoIntegral (eulerStepIntegrand n α σ m (recPrefix m) tm) tm ω) (2 * k : ℕ) P :=
          (memLp_const X₀).add (hstep_memLp k hk)
        simpa only [ite_eq_right hjm] using hstep_add

/-- Existence of a continuous-path solution to the Euler approximation scheme `\eqref{euler}` on
`[0, T]`, together with uniform `L^{2k}(P)` integrability for every `k ≥ 1`. -/
theorem exists_isEulerVolterraSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    (T : ℝ≥0) (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ) :
    ∃ X : ℝ≥0 → Ω → ℝ,
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ t ≤ T, MemLp (X t) (2 * k : ℕ) P) := by
  let recPrefix : ℕ → ℕ → Ω → ℝ := Nat.rec (fun _ _ ↦ X₀) fun m prev j ω ↦
    if j ≤ m then prev j ω else
      X₀ + hW.itoIntegral (eulerStepIntegrand n α σ m prev (((m + 1 : ℕ) : ℝ≥0) / n))
        (((m + 1 : ℕ) : ℝ≥0) / n) ω
  have hprops := eulerStep_node_props hW hc hn hα_lo X₀ hσ
  let node : ℕ → Ω → ℝ := fun j ω ↦ recPrefix j j ω
  have hnode_eq : ∀ m j : ℕ, j ≤ m → recPrefix m j = node j := fun m j hjm ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjm
    exact (hprops j).2.2 d j le_rfl
  have hnode_sm : ∀ j : ℕ, StronglyMeasurable[ℱ ((j : ℝ≥0) / n)] (node j) :=
    fun j ↦ (hprops j).1 j le_rfl
  have hnode_lp : ∀ j k : ℕ, 1 ≤ k → MemLp (node j) (2 * k : ℕ) P :=
    fun j k hk ↦ (hprops j).2.1 j le_rfl k hk
  have hnode_coeff_pred := isStronglyPredictable_gridIndex_comp n hn node hnode_sm
  have hσ_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ (node (idxLeft n s) ω)) :=
    isStronglyPredictable_comp_of_continuous hσ.continuous hnode_coeff_pred
  have hG_bound : ∀ t : ℝ≥0, ∀ k : ℕ, 1 ≤ k →
      (∀ s ∈ Ioc 0 t, MemLp (fun ω ↦ σ (node (idxLeft n s) ω)) (2 * k : ℕ) P) ∧
      ∃ M_σ : ℝ, 0 ≤ M_σ ∧ ∀ s ∈ Ioc 0 t,
        (eLpNorm (fun ω ↦ σ (node (idxLeft n s) ω)) (2 * k : ℕ) P).toReal ≤ M_σ := by
    intro t k hk
    let N_idx : ℕ := Nat.ceil (t * n)
    let M_node : ℝ := ∑ j ∈ Finset.range (N_idx + 1),
      (eLpNorm (node j) (2 * k : ℕ) P).toReal
    refine ⟨fun s _ ↦ (memLp_sigma_comp_and_le hσ hk hnode_coeff_pred
        (hnode_lp (idxLeft n s) k hk)).1,
      |σ 0| + (L : ℝ) * M_node, by positivity, fun s hs ↦ ?_⟩
    have hmem : idxLeft n s ∈ Finset.range (N_idx + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (idxLeft_le_nat_ceil hn hs.2))
    have hle_M : (eLpNorm (node (idxLeft n s)) (2 * k : ℕ) P).toReal ≤ M_node :=
      Finset.single_le_sum (f := fun j ↦ (eLpNorm (node j) (2 * k : ℕ) P).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) hmem
    exact (memLp_sigma_comp_and_le hσ hk hnode_coeff_pred
      (hnode_lp (idxLeft n s) k hk)).2.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle_M L.coe_nonneg))
  let X_raw : ℝ≥0 → Ω → ℝ := fun t ω ↦ X₀ + hW.itoIntegral
    (fun s ω' ↦ eulerVolterraKernel n α (t : ℝ) (s : ℝ) * σ (node (idxLeft n s) ω')) t ω
  have hbi_t : ∀ t : ℝ≥0, ∀ k : ℕ, 1 ≤ k →
      BrownianIntegrable ℱ P
        (fun s ω' ↦ eulerVolterraKernel n α (t : ℝ) (s : ℝ) * σ (node (idxLeft n s) ω')) ∧
      MemLp (hW.itoIntegral
        (fun s ω' ↦ eulerVolterraKernel n α (t : ℝ) (s : ℝ) * σ (node (idxLeft n s) ω')) t)
        (2 * k : ℕ) P := by
    intro t k hk
    obtain ⟨hG_lp, M_σ, _, hG_le⟩ := hG_bound t k hk
    have hker_int_m : IntervalIntegrable
        (fun s ↦ (eulerVolterraKernel n α (t : ℝ) s * M_σ) ^ 2) volume 0 (t : ℝ) := by
      simpa only [mul_pow] using
        (intervalIntegrable_eulerVolterraKernel_sq hn hα_lo t.coe_nonneg).mul_const (M_σ ^ 2)
    refine ⟨brownianIntegrable_kernel_mul_const (measurable_eulerVolterraKernel n α (t : ℝ))
        (fun s hs ↦ by simp [eulerVolterraKernel_def, not_lt.mpr hs])
        hσ_pred hk hG_lp hG_le (intervalIntegrable_eulerVolterraKernel_sq hn hα_lo t.coe_nonneg),
      memLp_kernel_itoIntegral_two_mul_of_le hW hc hk
        (measurable_eulerVolterraKernel n α (t : ℝ))
        (fun s hs ↦ by simp [eulerVolterraKernel_def, not_lt.mpr hs])
        hσ_pred hG_lp measurable_const hG_le hker_int_m⟩
  have hX_raw_adapt : StronglyAdapted ℱ X_raw := fun t ↦ stronglyMeasurable_const.add
    ((hW.isStronglyPredictable_itoIntegral hc (hbi_t t 1 le_rfl).1).stronglyAdapted t)
  have hX_raw_lp : ∀ k : ℕ, 1 ≤ k → ∀ t : ℝ≥0, MemLp (X_raw t) (2 * k : ℕ) P :=
    fun k hk t ↦ (memLp_const X₀).add (hbi_t t k hk).2
  let γ : ℝ := min (α + 1 / 2) (1 / 2)
  have hγ_pos : 0 < γ := lt_min (by linarith) (by norm_num)
  obtain ⟨m_k, hm_k⟩ := exists_nat_gt (1 / (2 * γ))
  let k₀ : ℕ := max m_k 1
  have hk₀ : 1 ≤ k₀ := le_max_right _ _
  have hq₀ : 1 < 2 * (k₀ : ℝ) * γ := by
    have h1 : 1 / (2 * γ) < (k₀ : ℝ) := lt_of_lt_of_le hm_k (by exact_mod_cast le_max_left m_k 1)
    have h2 : 1 < (k₀ : ℝ) * (2 * γ) := (div_lt_iff₀ (by positivity)).mp h1
    linarith
  obtain ⟨C_ker, hC_ker_pos, hker_inc⟩ := eLpNorm_eulerItoIntegral_sub_two_mul_le hW hc hα_lo hα_hi
  obtain ⟨hG_lp_T, M_σ_T, hM_σ_T_nn, hG_le_T⟩ := hG_bound T k₀ hk₀
  let R_T : ℝ := max (T : ℝ) 1
  have hR_T_ge1 : 1 ≤ R_T := le_max_right _ _
  let C_mod_r : ℝ := Real.sqrt (k₀ * (2 * k₀ - 1)) * M_σ_T * Real.sqrt C_ker *
    Real.sqrt (R_T ^ (2 * α + 1 - 2 * γ) + (n : ℝ) ^ (-(2 * α)) * R_T ^ (1 - 2 * γ))
  have hC_mod_nn : 0 ≤ C_mod_r := by positivity
  let C_mod : ℝ≥0 := ⟨C_mod_r, hC_mod_nn⟩
  have hX_raw_inc : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      (eLpNorm (fun ω ↦ X_raw t ω - X_raw s ω) (2 * k₀ : ℕ) P).toReal ≤
        (C_mod : ℝ) * ((t : ℝ) - (s : ℝ)) ^ γ := by
    intro s t hst ht
    have hsub_eq : (fun ω ↦ X_raw t ω - X_raw s ω) = fun ω ↦
        hW.itoIntegral
          (fun r ω' ↦ eulerVolterraKernel n α (t : ℝ) (r : ℝ) * σ (node (idxLeft n r) ω')) t ω -
        hW.itoIntegral
          (fun r ω' ↦ eulerVolterraKernel n α (s : ℝ) (r : ℝ) * σ (node (idxLeft n r) ω')) s ω := by
      ext ω; dsimp only [X_raw]; ring
    rw [hsub_eq]
    have hinc := hker_inc hn hk₀ hst hσ_pred
      (fun r hr ↦ hG_lp_T r ⟨hr.1, hr.2.trans ht⟩) hM_σ_T_nn
      (fun r hr ↦ hG_le_T r ⟨hr.1, hr.2.trans ht⟩)
    let dt : ℝ := (t : ℝ) - (s : ℝ)
    have hdt_nn : 0 ≤ dt := sub_nonneg.mpr (by exact_mod_cast hst)
    have hdt_le : dt ≤ R_T := by
      have ht_le : (t : ℝ) ≤ R_T := (by exact_mod_cast ht : (t : ℝ) ≤ T).trans (le_max_left _ _)
      linarith [show (0 : ℝ) ≤ (s : ℝ) from s.coe_nonneg]
    have h2γ_le1 : 2 * γ ≤ 2 * α + 1 := by
      dsimp only [γ]; linarith [min_le_left (α + 1 / 2) (1 / 2)]
    have h2γ_le2 : 2 * γ ≤ 1 := by
      dsimp only [γ]; linarith [min_le_right (α + 1 / 2) (1 / 2)]
    have hpow1 : dt ^ (2 * α + 1) ≤ dt ^ (2 * γ) * R_T ^ (2 * α + 1 - 2 * γ) := by
      rcases hdt_nn.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul]
      · have hexp : dt ^ (2 * α + 1) = dt ^ (2 * γ) * dt ^ (2 * α + 1 - 2 * γ) := by
          rw [← Real.rpow_add hpos]; ring_nf
        rw [hexp]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hdt_nn hdt_le (sub_nonneg.mpr h2γ_le1)) (Real.rpow_nonneg hdt_nn _)
    have hpow2 : dt ≤ dt ^ (2 * γ) * R_T ^ (1 - 2 * γ) := by
      rcases hdt_nn.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
      · have hexp : dt = dt ^ (2 * γ) * dt ^ (1 - 2 * γ) := by
          rw [← Real.rpow_add hpos]; ring_nf; exact (Real.rpow_one dt).symm
        conv_lhs => rw [hexp]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hdt_nn hdt_le (sub_nonneg.mpr h2γ_le2)) (Real.rpow_nonneg hdt_nn _)
    have hsum_le : dt ^ (2 * α + 1) + (if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * dt else 0) ≤
        dt ^ (2 * γ) * (R_T ^ (2 * α + 1 - 2 * γ) + (n : ℝ) ^ (-(2 * α)) * R_T ^ (1 - 2 * γ)) := by
      split_ifs with hα0
      · have hmul2 := mul_le_mul_of_nonneg_left hpow2
          (Real.rpow_nonneg (Nat.cast_nonneg n) (-(2 * α)))
        linarith [hpow1, hmul2]
      · have htail_nn : 0 ≤ dt ^ (2 * γ) * ((n : ℝ) ^ (-(2 * α)) * R_T ^ (1 - 2 * γ)) := by
          positivity
        linarith [hpow1, htail_nn]
    have hsqrt_le : Real.sqrt (dt ^ (2 * α + 1) +
          if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * dt else 0) ≤
        dt ^ γ * Real.sqrt (R_T ^ (2 * α + 1 - 2 * γ) +
          (n : ℝ) ^ (-(2 * α)) * R_T ^ (1 - 2 * γ)) := by
      refine (Real.sqrt_le_sqrt hsum_le).trans_eq ?_
      rw [Real.sqrt_mul (Real.rpow_nonneg hdt_nn _), Real.sqrt_eq_rpow (dt ^ (2 * γ)),
        ← Real.rpow_mul hdt_nn, show 2 * γ * (1 / 2 : ℝ) = γ by ring]
    refine hinc.trans ?_
    calc Real.sqrt (k₀ * (2 * k₀ - 1)) * M_σ_T * Real.sqrt C_ker *
          Real.sqrt (dt ^ (2 * α + 1) + if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * dt else 0)
        ≤ Real.sqrt (k₀ * (2 * k₀ - 1)) * M_σ_T * Real.sqrt C_ker *
          (dt ^ γ * Real.sqrt (R_T ^ (2 * α + 1 - 2 * γ) +
            (n : ℝ) ^ (-(2 * α)) * R_T ^ (1 - 2 * γ))) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (C_mod : ℝ) * dt ^ γ := by
          rw [show (C_mod : ℝ) = C_mod_r from rfl]
          dsimp only [C_mod_r]
          ring
  obtain ⟨X, hX_pred, hX_cont, hX_mod⟩ := exists_stronglyPredictable_cont_mod_of_eLpNorm_sub_le
    hX_raw_adapt hk₀ hq₀ (fun t _ ↦ hX_raw_lp k₀ hk₀ t) hX_raw_inc
  have hX_raw_grid : ∀ j : ℕ, X_raw ((j : ℝ≥0) / n) =ᵐ[P] node j := by
    intro j
    induction j with
    | zero =>
      simp only [Nat.cast_zero, zero_div]
      filter_upwards [hW.itoIntegral_zero_ae_eq hc (hbi_t 0 1 le_rfl).1] with ω h0
      have hnode0 : node 0 ω = X₀ := rfl
      simp only [X_raw, NNReal.coe_zero, Pi.zero_apply] at h0 ⊢
      linarith [h0, hnode0]
    | succ j _ =>
      let tj : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) / n
      have hnode_succ : node (j + 1) = fun ω ↦ X₀ + hW.itoIntegral
          (eulerStepIntegrand n α σ j (recPrefix j) tj) tj ω := by
        ext ω
        change recPrefix (j + 1) (j + 1) ω = _
        change (if j + 1 ≤ j then recPrefix j (j + 1) ω else _) = _
        rw [ite_eq_right (by omega)]
      have hae_s : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
          eulerVolterraKernel n α (tj : ℝ) (s : ℝ) * σ (node (idxLeft n s) ω) =
          eulerStepIntegrand n α σ j (recPrefix j) tj s ω := by
        refine Eventually.of_forall fun ω s ↦ ?_
        by_cases hst : (s : ℝ) < (tj : ℝ)
        · have hs_le : s ≤ tj := by exact_mod_cast hst.le
          have hidx_le : idxLeft n s ≤ j := idxLeft_le_of_le hn hs_le
          dsimp only [eulerStepIntegrand]
          rw [min_eq_left hidx_le, hnode_eq j (idxLeft n s) hidx_le]
        · simp [eulerVolterraKernel_def, eulerStepIntegrand, hst]
      have hpred_step : IsStronglyPredictable ℱ (eulerStepIntegrand n α σ j (recPrefix j) tj) :=
        isStronglyPredictable_time_mul
          ((measurable_eulerVolterraKernel n α (tj : ℝ)).comp NNReal.continuous_coe.measurable)
          (isStronglyPredictable_comp_of_continuous hσ.continuous
            (isStronglyPredictable_eulerStepCoeff n hn j (recPrefix j) (hprops j).1))
      have hind := hW.itoIntegral_congr_indist hc (hbi_t tj 1 le_rfl).1 hpred_step
        (fun T' ↦ ae_prod_timeMeasure_of_forall_ae T' hae_s)
      filter_upwards [hind.ae_eq_eval tj] with ω hω
      rw [hnode_succ]
      change X₀ + hW.itoIntegral _ tj ω = X₀ + hW.itoIntegral _ tj ω
      rw [hω]
  have hX_lp : ∀ k : ℕ, 1 ≤ k → ∀ t ≤ T, MemLp (X t) (2 * k : ℕ) P :=
    fun k hk t ht ↦ (hX_raw_lp k hk t).ae_eq (hX_mod t ht).symm
  have hX_lp2 : ∀ t ≤ T, MemLp (X t) 2 P := fun t ht ↦ by
    have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
    exact h2_eq ▸ hX_lp 1 le_rfl t ht
  have hX_bdd2 : ∃ M : ℝ, ∀ t ≤ T, (eLpNorm (X t) 2 P).toReal ≤ M := by
    let M_raw : ℝ := |X₀| + Real.sqrt (1 * (2 * 1 - 1)) * M_σ_T *
      Real.sqrt ((T : ℝ) ^ (2 * α + 1) / (2 * α + 1) +
        if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * (T : ℝ) else 0)
    refine ⟨M_raw, fun t ht ↦ ?_⟩
    rw [eLpNorm_congr_ae (hX_mod t ht)]
    have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
    have hbi1 := (hbi_t t 1 le_rfl).1
    have hito_lp := hW.memLp_itoIntegral hc hbi1 t
    have htri := eLpNorm_add_toReal_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) (memLp_const X₀) hito_lp
    have hconst : (eLpNorm (fun _ : Ω ↦ X₀) 2 P).toReal ≤ |X₀| := eLpNorm_const_toReal_le' X₀ 2
    have hG_lp : ∀ r ∈ Ioc 0 t, MemLp (fun ω ↦ σ (node (idxLeft n r) ω)) (2 * 1 : ℕ) P :=
      fun r _ ↦ (memLp_sigma_comp_and_le hσ le_rfl hnode_coeff_pred
        (hnode_lp (idxLeft n r) 1 le_rfl)).1
    have hG_le : ∀ r ∈ Ioc 0 t,
        (eLpNorm (fun ω ↦ σ (node (idxLeft n r) ω)) (2 * 1 : ℕ) P).toReal ≤ M_σ_T := by
      intro r hr
      have hrT : r ∈ Ioc 0 T := ⟨hr.1, hr.2.trans ht⟩
      have hle_lp : (eLpNorm (fun ω ↦ σ (node (idxLeft n r) ω)) (2 * 1 : ℕ) P).toReal ≤
          (eLpNorm (fun ω ↦ σ (node (idxLeft n r) ω)) (2 * k₀ : ℕ) P).toReal :=
        ENNReal.toReal_mono (hG_lp_T r hrT).eLpNorm_ne_top
          (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast (by omega : 2 * 1 ≤ 2 * k₀)))
      exact hle_lp.trans (hG_le_T r hrT)
    have hito_bd := eLpNorm_kernel_itoIntegral_two_mul_le_const hW hc (k := 1) le_rfl
      (measurable_eulerVolterraKernel n α (t : ℝ))
      (fun s hs ↦ by simp [eulerVolterraKernel_def, not_lt.mpr hs])
      hσ_pred hG_lp hM_σ_T_nn hG_le
      (intervalIntegrable_eulerVolterraKernel_sq hn hα_lo t.coe_nonneg)
    have hker_int : ∫ s in (0 : ℝ)..(t : ℝ), (eulerVolterraKernel n α (t : ℝ) s) ^ 2 =
        ∫ s in (0 : ℝ)..(t : ℝ), ((t : ℝ) - etaGrid n s) ^ (2 * α) := by
      rw [intervalIntegral.integral_of_le t.coe_nonneg,
        intervalIntegral.integral_of_le t.coe_nonneg,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hte : 0 ≤ (t : ℝ) - etaGrid n s :=
        sub_nonneg.mpr ((etaGrid_le hn hs.1.le).trans hs.2.le)
      rw [eulerVolterraKernel_def, ite_eq_left hs.2, ← Real.rpow_two, ← Real.rpow_mul hte,
        mul_comm α 2]
    have hker_le := euler_kernel_tail_sq_le hn hα_lo hα_hi le_rfl t.coe_nonneg
    rw [sub_zero] at hker_le
    have htail_mono :
        (t : ℝ) ^ (2 * α + 1) / (2 * α + 1) +
          (if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * (t : ℝ) else 0) ≤
        (T : ℝ) ^ (2 * α + 1) / (2 * α + 1) +
          (if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * (T : ℝ) else 0) := by
      have h2α1 : 0 < 2 * α + 1 := by linarith
      have htT : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
      have h1 : (t : ℝ) ^ (2 * α + 1) / (2 * α + 1) ≤ (T : ℝ) ^ (2 * α + 1) / (2 * α + 1) :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow t.coe_nonneg htT h2α1.le) h2α1.le
      split_ifs with hα0
      · exact add_le_add h1 (mul_le_mul_of_nonneg_left htT (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      · exact add_le_add h1 le_rfl
    have hsqrt_le : Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (eulerVolterraKernel n α (t : ℝ) s) ^ 2) ≤
        Real.sqrt ((T : ℝ) ^ (2 * α + 1) / (2 * α + 1) +
          if 0 ≤ α then (n : ℝ) ^ (-(2 * α)) * (T : ℝ) else 0) :=
      Real.sqrt_le_sqrt (hker_int ▸ hker_le.trans htail_mono)
    rw [h2_eq] at hito_lp htri
    calc (eLpNorm (X_raw t) 2 P).toReal
        ≤ (eLpNorm (fun _ : Ω ↦ X₀) 2 P).toReal + (eLpNorm (hW.itoIntegral _ t) 2 P).toReal :=
          h2_eq ▸ htri
      _ ≤ |X₀| + Real.sqrt (1 * (2 * 1 - 1)) * M_σ_T *
            Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (eulerVolterraKernel n α (t : ℝ) s) ^ 2) :=
          add_le_add hconst (by rw [h2_eq]; simpa only [Nat.cast_one] using hito_bd)
      _ ≤ M_raw := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
  have hX_eq_ae : ∀ t ≤ T, X t =ᵐ[P] fun ω ↦ X₀ + hW.itoIntegral
      (fun s ω' ↦ eulerVolterraKernel n α (t : ℝ) (s : ℝ) * σ (X (etaLeft n s) ω')) t ω := by
    intro t ht
    let N_T : ℕ := Nat.ceil (T * n)
    have hall_j : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range (N_T + 1),
        ((j : ℝ≥0) / n) ≤ T → X ((j : ℝ≥0) / n) ω = node j ω := by
      rw [eventually_all_finset]
      intro j _
      by_cases hjT : ((j : ℝ≥0) / n) ≤ T
      · filter_upwards [hX_mod ((j : ℝ≥0) / n) hjT, hX_raw_grid j] with ω h1 h2 _
        exact h1.trans h2
      · exact Eventually.of_forall fun _ habs ↦ absurd habs hjT
    have hae_s : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        eulerVolterraKernel n α (t : ℝ) (s : ℝ) * σ (node (idxLeft n s) ω) =
        eulerVolterraKernel n α (t : ℝ) (s : ℝ) * σ (X (etaLeft n s) ω) := by
      filter_upwards [hall_j] with ω hω s
      by_cases hst : (s : ℝ) < (t : ℝ)
      · have hst_nn : s ≤ t := by exact_mod_cast hst.le
        have hidx_le : idxLeft n s ≤ N_T := idxLeft_le_nat_ceil hn (hst_nn.trans ht)
        have hetaT : ((idxLeft n s : ℝ≥0) / n) ≤ T := by
          rw [← etaLeft_eq_idxLeft_div]
          exact (etaLeft_le n s).trans (hst_nn.trans ht)
        have hX_eq := hω (idxLeft n s) (Finset.mem_range.mpr (Nat.lt_succ_of_le hidx_le)) hetaT
        rw [etaLeft_eq_idxLeft_div, hX_eq]
      · simp [eulerVolterraKernel_def, hst]
    have hpred_X : IsStronglyPredictable ℱ (fun s ω' ↦
        eulerVolterraKernel n α (t : ℝ) (s : ℝ) * σ (X (etaLeft n s) ω')) :=
      isStronglyPredictable_time_mul
        ((measurable_eulerVolterraKernel n α (t : ℝ)).comp NNReal.continuous_coe.measurable)
        (isStronglyPredictable_comp_of_continuous hσ.continuous
          (isStronglyPredictable_etaLeft_comp hX_pred.stronglyAdapted n))
    have hind := hW.itoIntegral_congr_indist hc (hbi_t t 1 le_rfl).1 hpred_X
      (fun T' ↦ ae_prod_timeMeasure_of_forall_ae T' hae_s)
    filter_upwards [hX_mod t ht, hind.ae_eq_eval t] with ω hmod hω
    rw [hmod]
    change X₀ + hW.itoIntegral _ t ω = X₀ + hW.itoIntegral _ t ω
    rw [hω]
  exact ⟨X, ⟨hX_pred, hX_lp2, hX_bdd2, hX_eq_ae⟩, hX_cont, hX_lp⟩

end

end

end Papers.arxiv_2203_02460
