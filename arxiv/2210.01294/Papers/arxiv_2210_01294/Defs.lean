module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Hall, Sean B. Andersson, Christos G.
   Cassandras, "Optimal Persistent Monitoring of Mobile Targets in One Dimension",
   arXiv:2210.01294, https://arxiv.org/abs/2210.01294. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.SkorokhodDifferential
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Problem Formulation for 1D Mobile-Target Persistent Monitoring

Defines the one-dimensional mission space, agent and target kinematics, individual and joint
monitoring functions, Skorokhod-reflected uncertainty dynamics, average uncertainty cost `J(u)`,
and standing assumptions for `arXiv:2210.01294v1`.

## Main declarations
- `Papers.arxiv_2210_01294.AdmissibleControl`: measurable controls `u : ℝ → ℝ` valued in
  `[-1, 1]` on `[0, T]`.
- `Papers.arxiv_2210_01294.agentTraj`: first-order agent trajectory `s_j(t) = s₀ j + ∫_0^t u_j`.
- `Papers.arxiv_2210_01294.monitoringFun`: individual sensing function `p_{ij}(ϑ_i, s_j)`.
- `Papers.arxiv_2210_01294.jointMonitoring`: joint sensing function `P(ϑ_i, s)`.
- `Papers.arxiv_2210_01294.uncertaintyTraj`: nonnegative uncertainty trajectory `R_i(t)` via
  Skorokhod reflection at `0`.
- `Papers.arxiv_2210_01294.cost`: finite-horizon average uncertainty objective `J(u)`.
- `Papers.arxiv_2210_01294.StandingAssumptions`: bounded target speeds and target separation.
- `Papers.arxiv_2210_01294.errata_lemma2_count_counterexample`: counterexample showing that up to
  `⌈2 * T / Δmin⌉ + 1` (rather than `⌈T / Δmin⌉`) target-sensing phases can occur.

## Source correspondence
- Section II, Eqs. (1)–(4b), Remark 1 (`sections/problem_formulation.tex:1-35`).
- Assumption 1 (`sections/optimal_control_characterization.tex:9-11`).

## Formalization notes
- Remark 1 states that the monitoring function is monotonically increasing with distance, whereas
  Eq. (1) is monotonically non-increasing with distance (`1 - |ϑ_i - s_j| / r_j`).
- Lemma 2 bounds the number of sensed-target phases by `⌈T / Δmin⌉`, whereas relative closing
  speed up to `2` allows `⌈2 * T / Δmin⌉ + 1` phases (`errata_lemma2_count_counterexample`).
-/

public section

namespace Papers.arxiv_2210_01294

open MeasureTheory Set

/-- Admissible single-agent velocity control on `[0, T]`: measurable and taking values in
`[-1, 1]` on `[0, T]`. -/
@[expose] def AdmissibleControl (T : ℝ) : Set (ℝ → ℝ) :=
  { u : ℝ → ℝ | Measurable u ∧ ∀ t ∈ Icc (0 : ℝ) T, u t ∈ Icc (-1 : ℝ) 1 }

lemma mem_admissibleControl_iff {T : ℝ} {u : ℝ → ℝ} :
    u ∈ AdmissibleControl T ↔ Measurable u ∧ ∀ t ∈ Icc (0 : ℝ) T, u t ∈ Icc (-1 : ℝ) 1 :=
  Iff.rfl

lemma admissibleControl_intervalIntegrable {T : ℝ} {u : ℝ → ℝ}
    (hu : u ∈ AdmissibleControl T) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable u volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ)) intervalIntegrable_const
    hu.1.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Real.norm_eq_abs, abs_le]
  exact hu.2 t (uIcc_subset_Icc ha hb (uIoc_subset_uIcc ht))

/-- First-order agent trajectory `s_j(t) = s₀ j + ∫_{0}^{t} u j σ dσ`. -/
@[expose] noncomputable def agentTraj {N : ℕ} (s₀ : Fin N → ℝ) (u : Fin N → ℝ → ℝ)
    (j : Fin N) (t : ℝ) : ℝ :=
  s₀ j + ∫ σ in (0 : ℝ)..t, u j σ

lemma agentTraj_def {N : ℕ} (s₀ : Fin N → ℝ) (u : Fin N → ℝ → ℝ) (j : Fin N) (t : ℝ) :
    agentTraj s₀ u j t = s₀ j + ∫ σ in (0 : ℝ)..t, u j σ :=
  rfl

@[simp]
lemma agentTraj_zero {N : ℕ} (s₀ : Fin N → ℝ) (u : Fin N → ℝ → ℝ) (j : Fin N) :
    agentTraj s₀ u j 0 = s₀ j := by
  simp [agentTraj]

lemma agentTraj_sub {N : ℕ} {T : ℝ} (s₀ : Fin N → ℝ) {u : Fin N → ℝ → ℝ} {j : Fin N}
    (hu : u j ∈ AdmissibleControl T) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) T) (ht₂ : t₂ ∈ Icc (0 : ℝ) T) :
    agentTraj s₀ u j t₂ - agentTraj s₀ u j t₁ = ∫ σ in t₁..t₂, u j σ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.2 (le_trans ht₁.1 ht₁.2)
  rw [agentTraj_def, agentTraj_def, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals
      (admissibleControl_intervalIntegrable hu h0 ht₁)
      (admissibleControl_intervalIntegrable hu ht₁ ht₂)]
  ring

lemma agentTraj_abs_sub_le {N : ℕ} {T : ℝ} (s₀ : Fin N → ℝ) {u : Fin N → ℝ → ℝ} {j : Fin N}
    (hu : u j ∈ AdmissibleControl T) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc (0 : ℝ) T) (ht₂ : t₂ ∈ Icc (0 : ℝ) T) :
    |agentTraj s₀ u j t₂ - agentTraj s₀ u j t₁| ≤ |t₂ - t₁| := by
  rw [agentTraj_sub s₀ hu ht₁ ht₂]
  have hbnd : ∀ σ ∈ uIoc t₁ t₂, ‖u j σ‖ ≤ (1 : ℝ) := by
    intro σ hσ
    rw [Real.norm_eq_abs, abs_le]
    exact hu.2 σ (uIcc_subset_Icc ht₁ ht₂ (uIoc_subset_uIcc hσ))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbnd

lemma agentTraj_continuousOn {N : ℕ} {T : ℝ} (s₀ : Fin N → ℝ) {u : Fin N → ℝ → ℝ} {j : Fin N}
    (hu : u j ∈ AdmissibleControl T) :
    ContinuousOn (agentTraj s₀ u j) (Icc (0 : ℝ) T) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  refine ⟨ε, hε, fun t' ht' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  exact lt_of_le_of_lt (agentTraj_abs_sub_le s₀ hu ht ht') hdist

lemma agentTraj_hasDerivAt_of_continuousAt {N : ℕ} {T : ℝ} (s₀ : Fin N → ℝ) {u : Fin N → ℝ → ℝ}
    {j : Fin N} (hu : u j ∈ AdmissibleControl T) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (hcont : ContinuousAt (u j) t) :
    HasDerivAt (agentTraj s₀ u j) (u j t) t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, le_of_lt (lt_trans ht.1 ht.2)⟩
  have hmeas : StronglyMeasurableAtFilter (u j) (nhds t) volume :=
    hu.1.stronglyMeasurable.stronglyMeasurableAtFilter
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (admissibleControl_intervalIntegrable hu h0 (Ioo_subset_Icc_self ht)) hmeas hcont
  exact hftc.const_add (s₀ j)

lemma agentTraj_eq_of_eq_on_compl_Ioo {N : ℕ} {T : ℝ} (s₀ : Fin N → ℝ) {u u' : Fin N → ℝ → ℝ}
    {j : Fin N} (hu : u j ∈ AdmissibleControl T) (hu' : u' j ∈ AdmissibleControl T)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T)
    (heq_out : ∀ t ∉ Ioo t₁ t₂, u' j t = u j t)
    (heq_t₂ : agentTraj s₀ u' j t₂ = agentTraj s₀ u j t₂) :
    ∀ t ∈ Icc (0 : ℝ) T, t ∉ Ioo t₁ t₂ → agentTraj s₀ u' j t = agentTraj s₀ u j t := by
  intro t ht ht_out
  have ht₂Icc : t₂ ∈ Icc (0 : ℝ) T := ⟨le_trans ht₁ ht₁₂, ht₂⟩
  rcases le_or_gt t t₁ with hle | hgt
  · rw [agentTraj_def, agentTraj_def]
    congr 1
    apply intervalIntegral.integral_congr
    intro σ hσ
    have hσ_le : σ ≤ t₁ := by
      rw [uIcc_of_le ht.1] at hσ
      exact le_trans hσ.2 hle
    exact heq_out σ (fun hmem ↦ not_lt_of_ge hσ_le hmem.1)
  · have hge : t₂ ≤ t := by
      by_contra hlt
      push Not at hlt
      exact ht_out ⟨hgt, hlt⟩
    have hdiff' := agentTraj_sub s₀ hu' ht₂Icc ht
    have hdiff := agentTraj_sub s₀ hu ht₂Icc ht
    have hint : ∫ σ in t₂..t, u' j σ = ∫ σ in t₂..t, u j σ := by
      apply intervalIntegral.integral_congr
      intro σ hσ
      rw [uIcc_of_le hge] at hσ
      exact heq_out σ (fun hmem ↦ not_lt_of_ge hσ.1 hmem.2)
    linarith

/-- Individual monitoring function `p_{ij}(ϑ_i, s_j) = max(0, 1 - |ϑ_i - s_j| / r_j)` (Eq. 1). -/
@[expose] noncomputable def monitoringFun {N : ℕ} (r : Fin N → ℝ) (j : Fin N) (ϑᵢ sⱼ : ℝ) : ℝ :=
  max 0 (1 - |ϑᵢ - sⱼ| / r j)

lemma monitoringFun_def {N : ℕ} (r : Fin N → ℝ) (j : Fin N) (ϑᵢ sⱼ : ℝ) :
    monitoringFun r j ϑᵢ sⱼ = max 0 (1 - |ϑᵢ - sⱼ| / r j) :=
  rfl

lemma monitoringFun_nonneg {N : ℕ} (r : Fin N → ℝ) (j : Fin N) (ϑᵢ sⱼ : ℝ) :
    0 ≤ monitoringFun r j ϑᵢ sⱼ :=
  le_max_left 0 _

lemma monitoringFun_le_one {N : ℕ} {r : Fin N → ℝ} {j : Fin N} (hr : 0 < r j) (ϑᵢ sⱼ : ℝ) :
    monitoringFun r j ϑᵢ sⱼ ≤ 1 := by
  rw [monitoringFun_def, max_le_iff]
  refine ⟨zero_le_one, ?_⟩
  have hdiv : 0 ≤ |ϑᵢ - sⱼ| / r j := div_nonneg (abs_nonneg _) hr.le
  linarith

lemma monitoringFun_eq_zero_of_le_abs {N : ℕ} {r : Fin N → ℝ} {j : Fin N} (hr : 0 < r j)
    {ϑᵢ sⱼ : ℝ} (h : r j ≤ |ϑᵢ - sⱼ|) : monitoringFun r j ϑᵢ sⱼ = 0 := by
  rw [monitoringFun_def, max_eq_left_iff]
  have h1 : 1 ≤ |ϑᵢ - sⱼ| / r j := (one_le_div hr).2 h
  linarith

lemma monitoringFun_anti_dist {N : ℕ} {r : Fin N → ℝ} {j : Fin N} (hr : 0 < r j)
    {ϑ₁ s₁ ϑ₂ s₂ : ℝ} (h : |ϑ₁ - s₁| ≤ |ϑ₂ - s₂|) :
    monitoringFun r j ϑ₂ s₂ ≤ monitoringFun r j ϑ₁ s₁ := by
  rw [monitoringFun_def, monitoringFun_def]
  apply max_le_max_left 0
  have hdiv : |ϑ₁ - s₁| / r j ≤ |ϑ₂ - s₂| / r j := div_le_div_of_nonneg_right h hr.le
  linarith

lemma monitoringFun_abs_sub_le {N : ℕ} {r : Fin N → ℝ} {j : Fin N} (hr : 0 < r j)
    (ϑ₁ s₁ ϑ₂ s₂ : ℝ) :
    |monitoringFun r j ϑ₁ s₁ - monitoringFun r j ϑ₂ s₂| ≤
      (|ϑ₁ - ϑ₂| + |s₁ - s₂|) / r j := by
  rw [monitoringFun_def, monitoringFun_def]
  have hmax : |max (0 : ℝ) (1 - |ϑ₁ - s₁| / r j) - max 0 (1 - |ϑ₂ - s₂| / r j)| ≤
      |(1 - |ϑ₁ - s₁| / r j) - (1 - |ϑ₂ - s₂| / r j)| := by
    rw [abs_sub_le_iff]
    constructor
    · simp only [max_le_iff, sub_le_iff_le_add]
      refine ⟨by linarith [abs_nonneg ((1 - |ϑ₁ - s₁| / r j) - (1 - |ϑ₂ - s₂| / r j)),
        le_max_left (0 : ℝ) (1 - |ϑ₂ - s₂| / r j)], ?_⟩
      linarith [le_max_right (0 : ℝ) (1 - |ϑ₂ - s₂| / r j),
        le_abs_self ((1 - |ϑ₁ - s₁| / r j) - (1 - |ϑ₂ - s₂| / r j))]
    · simp only [max_le_iff, sub_le_iff_le_add]
      refine ⟨by linarith [abs_nonneg ((1 - |ϑ₁ - s₁| / r j) - (1 - |ϑ₂ - s₂| / r j)),
        le_max_left (0 : ℝ) (1 - |ϑ₁ - s₁| / r j)], ?_⟩
      linarith [le_max_right (0 : ℝ) (1 - |ϑ₁ - s₁| / r j),
        neg_le_abs ((1 - |ϑ₁ - s₁| / r j) - (1 - |ϑ₂ - s₂| / r j))]
  have hsub : |(1 - |ϑ₁ - s₁| / r j) - (1 - |ϑ₂ - s₂| / r j)| =
      abs (|ϑ₁ - s₁| - |ϑ₂ - s₂|) / r j := by
    have hdiff : (1 - |ϑ₁ - s₁| / r j) - (1 - |ϑ₂ - s₂| / r j) =
        -(|ϑ₁ - s₁| - |ϑ₂ - s₂|) / r j := by ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos hr]
  have htri : abs (|ϑ₁ - s₁| - |ϑ₂ - s₂|) ≤ |ϑ₁ - ϑ₂| + |s₁ - s₂| := by
    calc abs (|ϑ₁ - s₁| - |ϑ₂ - s₂|)
        ≤ |(ϑ₁ - s₁) - (ϑ₂ - s₂)| := abs_abs_sub_abs_le _ _
      _ = |(ϑ₁ - ϑ₂) - (s₁ - s₂)| := by ring_nf
      _ ≤ |ϑ₁ - ϑ₂| + |s₁ - s₂| := abs_sub _ _
  exact le_trans hmax (by rw [hsub]; exact div_le_div_of_nonneg_right htri hr.le)

/-- Joint monitoring function `P(ϑ_i, s) = 1 - ∏_{j} (1 - p_{ij}(ϑ_i, s_j))` (Eq. 2). -/
@[expose] noncomputable def jointMonitoring {N : ℕ} (r : Fin N → ℝ) (ϑᵢ : ℝ)
    (s : Fin N → ℝ) : ℝ :=
  1 - ∏ j : Fin N, (1 - monitoringFun r j ϑᵢ (s j))

lemma jointMonitoring_def {N : ℕ} (r : Fin N → ℝ) (ϑᵢ : ℝ) (s : Fin N → ℝ) :
    jointMonitoring r ϑᵢ s = 1 - ∏ j : Fin N, (1 - monitoringFun r j ϑᵢ (s j)) :=
  rfl

private lemma finset_prod_le_one_of_Icc {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ j ∈ S, 0 ≤ f j ∧ f j ≤ 1) : ∏ j ∈ S, f j ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := (hf a (Finset.mem_insert_self a S)).1
    have ha1 := (hf a (Finset.mem_insert_self a S)).2
    have hS0 : 0 ≤ ∏ j ∈ S, f j :=
      Finset.prod_nonneg fun j hj ↦ (hf j (Finset.mem_insert_of_mem hj)).1
    have hS1 : ∏ j ∈ S, f j ≤ 1 :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    nlinarith

private lemma finset_prod_le_prod_of_Icc {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ j ∈ S, 0 ≤ f j) (hfg : ∀ j ∈ S, f j ≤ g j) :
    ∏ j ∈ S, f j ≤ ∏ j ∈ S, g j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a S)
    have hag := hfg a (Finset.mem_insert_self a S)
    have hS0 : 0 ≤ ∏ j ∈ S, f j :=
      Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hSg : ∏ j ∈ S, f j ≤ ∏ j ∈ S, g j :=
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
         (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj))
    nlinarith

lemma jointMonitoring_nonneg {N : ℕ} {r : Fin N → ℝ} (hr : ∀ j, 0 < r j)
    (ϑᵢ : ℝ) (s : Fin N → ℝ) : 0 ≤ jointMonitoring r ϑᵢ s := by
  rw [jointMonitoring_def, sub_nonneg]
  exact finset_prod_le_one_of_Icc Finset.univ _ fun j _ ↦
    ⟨sub_nonneg.2 (monitoringFun_le_one (hr j) ϑᵢ (s j)),
      sub_le_self 1 (monitoringFun_nonneg r j ϑᵢ (s j))⟩

lemma jointMonitoring_le_one {N : ℕ} {r : Fin N → ℝ} (hr : ∀ j, 0 < r j)
    (ϑᵢ : ℝ) (s : Fin N → ℝ) : jointMonitoring r ϑᵢ s ≤ 1 := by
  rw [jointMonitoring_def, sub_le_self_iff]
  exact Finset.prod_nonneg fun j _ ↦ sub_nonneg.2 (monitoringFun_le_one (hr j) ϑᵢ (s j))

lemma jointMonitoring_mono {N : ℕ} {r : Fin N → ℝ} (hr : ∀ j, 0 < r j)
    {ϑᵢ : ℝ} {s s' : Fin N → ℝ}
    (h : ∀ j, monitoringFun r j ϑᵢ (s j) ≤ monitoringFun r j ϑᵢ (s' j)) :
    jointMonitoring r ϑᵢ s ≤ jointMonitoring r ϑᵢ s' := by
  rw [jointMonitoring_def, jointMonitoring_def]
  have hprod : ∏ j : Fin N, (1 - monitoringFun r j ϑᵢ (s' j)) ≤
      ∏ j : Fin N, (1 - monitoringFun r j ϑᵢ (s j)) :=
    finset_prod_le_prod_of_Icc Finset.univ _ _
      (fun j _ ↦ sub_nonneg.2 (monitoringFun_le_one (hr j) ϑᵢ (s' j)))
      (fun j _ ↦ by linarith [h j])
  linarith

lemma jointMonitoring_eq_single_of_others_zero {N : ℕ} (r : Fin N → ℝ) (ϑᵢ : ℝ) (s : Fin N → ℝ)
    (j₀ : Fin N) (hothers : ∀ j, j ≠ j₀ → monitoringFun r j ϑᵢ (s j) = 0) :
    jointMonitoring r ϑᵢ s = monitoringFun r j₀ ϑᵢ (s j₀) := by
  rw [jointMonitoring_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hprod : ∏ j ∈ Finset.univ.erase j₀, (1 - monitoringFun r j ϑᵢ (s j)) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    rw [hothers j (Finset.ne_of_mem_erase hj), sub_zero]
  rw [hprod, mul_one]
  ring

/-- General joint monitoring monotonicity (Remark 1): any joint aggregation `Φ : (Fin N → ℝ) → ℝ`
that is coordinatewise monotone non-decreasing preserves order when individual monitoring values
increase. -/
theorem generalJointMonitoring_mono {N : ℕ} {Φ : (Fin N → ℝ) → ℝ}
    (hΦ : Monotone Φ) {p p' : Fin N → ℝ} (hp : ∀ j, p j ≤ p' j) :
    Φ p ≤ Φ p' :=
  hΦ hp

/-- Maximum joint monitoring aggregation `max_{j ∈ A} p_{ij}(ϑ_i, s_j)` (Remark 1). -/
noncomputable def maxJointMonitoring {N : ℕ} [NeZero N] (r : Fin N → ℝ) (ϑᵢ : ℝ)
    (s : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ monitoringFun r j ϑᵢ (s j)

/-- Monotonicity of the maximum joint monitoring aggregation (Remark 1). -/
theorem maxJointMonitoring_mono {N : ℕ} [NeZero N] {r : Fin N → ℝ} {ϑᵢ : ℝ} {s s' : Fin N → ℝ}
    (h : ∀ j, monitoringFun r j ϑᵢ (s j) ≤ monitoringFun r j ϑᵢ (s' j)) :
    maxJointMonitoring r ϑᵢ s ≤ maxJointMonitoring r ϑᵢ s' :=
  Finset.sup'_le (f := fun j ↦ monitoringFun r j ϑᵢ (s j)) Finset.univ_nonempty fun j hj ↦
    le_trans (h j) (Finset.le_sup' (fun k ↦ monitoringFun r k ϑᵢ (s' k)) hj)


/-- Set `Z(t) = { i | R_i(t) = 0 ∧ A_i < B_i P(ϑ_i(t), s(t)) }` of targets whose uncertainty is
clamped at zero (Section II). -/
@[expose] def activeZeroSet {N M : ℕ} (A B : Fin M → ℝ) (r : Fin N → ℝ)
    (ϑ : Fin M → ℝ → ℝ) (s : Fin N → ℝ → ℝ) (R : Fin M → ℝ → ℝ) (t : ℝ) : Set (Fin M) :=
  { i : Fin M | R i t = 0 ∧ A i < B i * jointMonitoring r (ϑ i t) (fun j ↦ s j t) }

/-- Right-hand side `f_{R_i}(t)` of the uncertainty dynamics (Eq. 3). -/
@[expose] noncomputable def uncertaintyRhs {N M : ℕ} (A B : Fin M → ℝ) (r : Fin N → ℝ)
    (ϑ : Fin M → ℝ → ℝ) (s : Fin N → ℝ → ℝ) (R : Fin M → ℝ → ℝ)
    (t : ℝ) (i : Fin M) : ℝ :=
  if R i t = 0 ∧ A i < B i * jointMonitoring r (ϑ i t) (fun j ↦ s j t) then
    0
  else
    A i - B i * jointMonitoring r (ϑ i t) (fun j ↦ s j t)

/-- Unconstrained uncertainty drift rate `c_i(t) = A_i - B_i P(ϑ_i(t), s(t))`. -/
@[expose] noncomputable def uncertaintyRate {N M : ℕ} (A B : Fin M → ℝ) (r : Fin N → ℝ)
    (ϑ : Fin M → ℝ → ℝ) (s : Fin N → ℝ → ℝ) (i : Fin M) (t : ℝ) : ℝ :=
  A i - B i * jointMonitoring r (ϑ i t) (fun j ↦ s j t)

lemma uncertaintyRate_def {N M : ℕ} (A B : Fin M → ℝ) (r : Fin N → ℝ)
    (ϑ : Fin M → ℝ → ℝ) (s : Fin N → ℝ → ℝ) (i : Fin M) (t : ℝ) :
    uncertaintyRate A B r ϑ s i t = A i - B i * jointMonitoring r (ϑ i t) (fun j ↦ s j t) :=
  rfl

lemma uncertaintyRate_abs_le {N M : ℕ} {A B : Fin M → ℝ} {r : Fin N → ℝ} {i : Fin M}
    (hr : ∀ j, 0 < r j) (hA : 0 < A i) (hAB : A i < B i)
    (ϑ : Fin M → ℝ → ℝ) (s : Fin N → ℝ → ℝ) (t : ℝ) :
    |uncertaintyRate A B r ϑ s i t| ≤ B i := by
  rw [uncertaintyRate_def, abs_le]
  have hP0 := jointMonitoring_nonneg hr (ϑ i t) (fun j ↦ s j t)
  have hP1 := jointMonitoring_le_one hr (ϑ i t) (fun j ↦ s j t)
  have hB0 : 0 < B i := lt_trans hA hAB
  constructor
  · nlinarith
  · nlinarith

private lemma continuousOn_finset_prod_aux {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    {s : Set ℝ} (hf : ∀ j ∈ S, ContinuousOn (f j) s) :
    ContinuousOn (fun t ↦ ∏ j ∈ S, f j t) s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using continuousOn_const
  | @insert a S ha ih =>
    have hmul : ContinuousOn (fun t ↦ f a t * ∏ j ∈ S, f j t) s :=
      (hf a (Finset.mem_insert_self a S)).mul
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    refine hmul.congr fun t _ ↦ ?_
    rw [Finset.prod_insert ha]

lemma uncertaintyRate_continuousOn {N M : ℕ} {T : ℝ} (A B : Fin M → ℝ) (r : Fin N → ℝ) {i : Fin M}
    {ϑ : Fin M → ℝ → ℝ} (hϑ : ContinuousOn (ϑ i) (Icc (0 : ℝ) T))
    {s : Fin N → ℝ → ℝ} (hs : ∀ j, ContinuousOn (s j) (Icc (0 : ℝ) T)) :
    ContinuousOn (uncertaintyRate A B r ϑ s i) (Icc (0 : ℝ) T) := by
  unfold uncertaintyRate jointMonitoring monitoringFun
  refine continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.sub ?_))
  refine continuousOn_finset_prod_aux Finset.univ _ fun j _ ↦ ?_
  refine continuousOn_const.sub (ContinuousOn.sup continuousOn_const (continuousOn_const.sub ?_))
  exact ((hϑ.sub (hs j)).abs).div_const (r j)

/-- Nonnegative uncertainty trajectory `R_i(t)` via Skorokhod reflection of
`R₀ i + ∫_0^t c_i(σ) dσ` at `0`:
`R_i(t) = max (R₀ i + ∫_0^t c_i) (sup_{τ ∈ [0, t]} ∫_τ^t c_i)`. -/
@[expose] noncomputable def uncertaintyTraj {N M : ℕ} (A B : Fin M → ℝ) (r : Fin N → ℝ)
    (R₀ : Fin M → ℝ) (ϑ : Fin M → ℝ → ℝ) (s : Fin N → ℝ → ℝ)
    (i : Fin M) (t : ℝ) : ℝ :=
  max (R₀ i + ∫ σ in (0 : ℝ)..t, uncertaintyRate A B r ϑ s i σ)
    (sSup ((fun τ ↦ ∫ σ in τ..t, uncertaintyRate A B r ϑ s i σ) '' Icc (0 : ℝ) t))

lemma uncertaintyTraj_def {N M : ℕ} (A B : Fin M → ℝ) (r : Fin N → ℝ)
    (R₀ : Fin M → ℝ) (ϑ : Fin M → ℝ → ℝ) (s : Fin N → ℝ → ℝ)
    (i : Fin M) (t : ℝ) :
    uncertaintyTraj A B r R₀ ϑ s i t =
      max (R₀ i + ∫ σ in (0 : ℝ)..t, uncertaintyRate A B r ϑ s i σ)
        (sSup ((fun τ ↦ ∫ σ in τ..t, uncertaintyRate A B r ϑ s i σ) '' Icc (0 : ℝ) t)) :=
  rfl

lemma uncertaintyTraj_zero {N M : ℕ} (A B : Fin M → ℝ) (r : Fin N → ℝ) {i : Fin M}
    {R₀ : Fin M → ℝ} (hR₀ : 0 ≤ R₀ i) (ϑ : Fin M → ℝ → ℝ) (s : Fin N → ℝ → ℝ) :
    uncertaintyTraj A B r R₀ ϑ s i 0 = R₀ i := by
  rw [uncertaintyTraj_def]
  simp only [intervalIntegral.integral_same, add_zero, Icc_self, image_singleton, csSup_singleton]
  exact max_eq_left hR₀

lemma uncertaintyTraj_bddAbove {N M : ℕ} {A B : Fin M → ℝ} {r : Fin N → ℝ} {i : Fin M}
    (hr : ∀ j, 0 < r j) (hA : 0 < A i) (hAB : A i < B i)
    (ϑ : Fin M → ℝ → ℝ) (s : Fin N → ℝ → ℝ) (t : ℝ) :
    BddAbove ((fun τ ↦ ∫ σ in τ..t, uncertaintyRate A B r ϑ s i σ) '' Icc (0 : ℝ) t) := by
  refine ⟨B i * t, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have hbnd : ∀ σ ∈ uIoc τ t, ‖uncertaintyRate A B r ϑ s i σ‖ ≤ B i := by
    intro σ _
    rw [Real.norm_eq_abs]
    exact uncertaintyRate_abs_le hr hA hAB ϑ s σ
  have hle : |∫ σ in τ..t, uncertaintyRate A B r ϑ s i σ| ≤ B i * |t - τ| := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := B i) hbnd
  have h1 : ∫ σ in τ..t, uncertaintyRate A B r ϑ s i σ ≤ B i * |t - τ| :=
    le_trans (le_abs_self _) hle
  rw [abs_of_nonneg (sub_nonneg.2 hτ.2)] at h1
  have hB0 : 0 ≤ B i := (lt_trans hA hAB).le
  nlinarith [hτ.1, le_trans hτ.1 hτ.2]

lemma uncertaintyTraj_nonneg {N M : ℕ} {A B : Fin M → ℝ} {r : Fin N → ℝ} {i : Fin M}
    (hr : ∀ j, 0 < r j) (hA : 0 < A i) (hAB : A i < B i)
    (R₀ : Fin M → ℝ) (ϑ : Fin M → ℝ → ℝ) (s : Fin N → ℝ → ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) :
    0 ≤ uncertaintyTraj A B r R₀ ϑ s i t := by
  rw [uncertaintyTraj_def]
  refine le_trans ?_ (le_max_right _ _)
  have hmem : (0 : ℝ) ∈ (fun τ ↦ ∫ σ in τ..t, uncertaintyRate A B r ϑ s i σ) '' Icc (0 : ℝ) t :=
    ⟨t, right_mem_Icc.2 ht0, intervalIntegral.integral_same⟩
  exact le_csSup (uncertaintyTraj_bddAbove hr hA hAB ϑ s t) hmem

/-- Comparison principle for uncertainty trajectories: higher joint monitoring yields lower or
equal uncertainty at every time `t ∈ [0, T]`. -/
theorem uncertaintyTraj_mono_of_jointMonitoring_le {N M : ℕ} {T : ℝ}
    {A B : Fin M → ℝ} {r : Fin N → ℝ} {i : Fin M}
    (hr : ∀ j, 0 < r j) (hA : 0 < A i) (hAB : A i < B i)
    (R₀ : Fin M → ℝ) {ϑ : Fin M → ℝ → ℝ} (hϑ : ContinuousOn (ϑ i) (Icc (0 : ℝ) T))
    {s s' : Fin N → ℝ → ℝ}
    (hs : ∀ j, ContinuousOn (s j) (Icc (0 : ℝ) T))
    (hs' : ∀ j, ContinuousOn (s' j) (Icc (0 : ℝ) T))
    (hP : ∀ t ∈ Icc (0 : ℝ) T, jointMonitoring r (ϑ i t) (fun j ↦ s j t) ≤
      jointMonitoring r (ϑ i t) (fun j ↦ s' j t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    uncertaintyTraj A B r R₀ ϑ s' i t ≤ uncertaintyTraj A B r R₀ ϑ s i t := by
  have hrate : ∀ σ ∈ Icc (0 : ℝ) T,
      uncertaintyRate A B r ϑ s' i σ ≤ uncertaintyRate A B r ϑ s i σ := by
    intro σ hσ
    rw [uncertaintyRate_def, uncertaintyRate_def]
    have hB0 : 0 ≤ B i := (lt_trans hA hAB).le
    nlinarith [hP σ hσ]
  have hint_le : ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T → a ≤ b →
      ∫ σ in a..b, uncertaintyRate A B r ϑ s' i σ ≤
        ∫ σ in a..b, uncertaintyRate A B r ϑ s i σ := by
    intro a b ha hb hab
    refine intervalIntegral.integral_mono_on hab
      (((uncertaintyRate_continuousOn A B r hϑ hs').mono
        (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab)
      (((uncertaintyRate_continuousOn A B r hϑ hs).mono
        (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab)
      fun σ hσ ↦ hrate σ ⟨le_trans ha.1 hσ.1, le_trans hσ.2 hb.2⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  rw [uncertaintyTraj_def, uncertaintyTraj_def]
  apply max_le_max
  · exact add_le_add_right (hint_le 0 t h0 ht ht.1) (R₀ i)
  · apply csSup_le
    · exact ⟨0, ⟨t, right_mem_Icc.2 ht.1, intervalIntegral.integral_same⟩⟩
    · rintro _ ⟨τ, hτ, rfl⟩
      have hτIcc : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, le_trans hτ.2 ht.2⟩
      refine le_trans (hint_le τ t hτIcc ht hτ.2) ?_
      exact le_csSup (uncertaintyTraj_bddAbove hr hA hAB ϑ s t) ⟨τ, hτ, rfl⟩

/-- Lipschitz bound on uncertainty trajectories in terms of the uniform drift-rate difference. -/
theorem uncertaintyTraj_abs_sub_le_of_rate_bound {N M : ℕ} {T : ℝ}
    {A B : Fin M → ℝ} {r : Fin N → ℝ} {i : Fin M}
    (hr : ∀ j, 0 < r j) (hA : 0 < A i) (hAB : A i < B i)
    (R₀ : Fin M → ℝ) {ϑ : Fin M → ℝ → ℝ} (hϑ : ContinuousOn (ϑ i) (Icc (0 : ℝ) T))
    {s s' : Fin N → ℝ → ℝ}
    (hs : ∀ j, ContinuousOn (s j) (Icc (0 : ℝ) T))
    (hs' : ∀ j, ContinuousOn (s' j) (Icc (0 : ℝ) T))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hrate : ∀ σ ∈ Icc (0 : ℝ) T,
      |uncertaintyRate A B r ϑ s' i σ - uncertaintyRate A B r ϑ s i σ| ≤ δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    |uncertaintyTraj A B r R₀ ϑ s' i t - uncertaintyTraj A B r R₀ ϑ s i t| ≤ δ * t := by
  have hint_diff : ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T → a ≤ b →
      |(∫ σ in a..b, uncertaintyRate A B r ϑ s' i σ) -
        (∫ σ in a..b, uncertaintyRate A B r ϑ s i σ)| ≤ δ * (b - a) := by
    intro a b ha hb hab
    have h1 : IntervalIntegrable (uncertaintyRate A B r ϑ s' i) volume a b :=
      ((uncertaintyRate_continuousOn A B r hϑ hs').mono
        (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
    have h2 : IntervalIntegrable (uncertaintyRate A B r ϑ s i) volume a b :=
      ((uncertaintyRate_continuousOn A B r hϑ hs).mono
        (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_sub h1 h2]
    have hbnd : ∀ σ ∈ uIoc a b,
        ‖uncertaintyRate A B r ϑ s' i σ - uncertaintyRate A B r ϑ s i σ‖ ≤ δ := by
      intro σ hσ
      rw [Real.norm_eq_abs]
      exact hrate σ (uIcc_subset_Icc ha hb (uIoc_subset_uIcc hσ))
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) hbnd
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] using hnorm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hmain : |(R₀ i + ∫ σ in (0 : ℝ)..t, uncertaintyRate A B r ϑ s' i σ) -
      (R₀ i + ∫ σ in (0 : ℝ)..t, uncertaintyRate A B r ϑ s i σ)| ≤ δ * t := by
    rw [add_sub_add_left_eq_sub]
    simpa using hint_diff 0 t h0 ht ht.1
  have hsup_one : ∀ u₁ u₂ : Fin N → ℝ → ℝ,
      (∀ j, ContinuousOn (u₁ j) (Icc (0 : ℝ) T)) →
      (∀ j, ContinuousOn (u₂ j) (Icc (0 : ℝ) T)) →
      (∀ σ ∈ Icc (0 : ℝ) T,
        |uncertaintyRate A B r ϑ u₁ i σ - uncertaintyRate A B r ϑ u₂ i σ| ≤ δ) →
      sSup ((fun τ ↦ ∫ σ in τ..t, uncertaintyRate A B r ϑ u₁ i σ) '' Icc (0 : ℝ) t) ≤
        sSup ((fun τ ↦ ∫ σ in τ..t, uncertaintyRate A B r ϑ u₂ i σ) '' Icc (0 : ℝ) t) +
          δ * t := by
    intro u₁ u₂ hu₁ hu₂ hru
    apply csSup_le
    · exact ⟨0, ⟨t, right_mem_Icc.2 ht.1, intervalIntegral.integral_same⟩⟩
    · rintro _ ⟨τ, hτ, rfl⟩
      have hτIcc : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, le_trans hτ.2 ht.2⟩
      have h1 : IntervalIntegrable (uncertaintyRate A B r ϑ u₁ i) volume τ t :=
        ((uncertaintyRate_continuousOn A B r hϑ hu₁).mono
          (Icc_subset_Icc hτIcc.1 ht.2)).intervalIntegrable_of_Icc hτ.2
      have h2 : IntervalIntegrable (uncertaintyRate A B r ϑ u₂ i) volume τ t :=
        ((uncertaintyRate_continuousOn A B r hϑ hu₂).mono
          (Icc_subset_Icc hτIcc.1 ht.2)).intervalIntegrable_of_Icc hτ.2
      have hdiff : |(∫ σ in τ..t, uncertaintyRate A B r ϑ u₁ i σ) -
          (∫ σ in τ..t, uncertaintyRate A B r ϑ u₂ i σ)| ≤ δ * (t - τ) := by
        rw [← intervalIntegral.integral_sub h1 h2]
        have hbnd : ∀ σ ∈ uIoc τ t,
            ‖uncertaintyRate A B r ϑ u₁ i σ - uncertaintyRate A B r ϑ u₂ i σ‖ ≤ δ := by
          intro σ hσ
          rw [Real.norm_eq_abs]
          exact hru σ (uIcc_subset_Icc hτIcc ht (uIoc_subset_uIcc hσ))
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hτ.2)] using
          intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) hbnd
      have hle_sup := le_csSup (uncertaintyTraj_bddAbove hr hA hAB ϑ u₂ t) ⟨τ, hτ, rfl⟩
      have hδt : δ * (t - τ) ≤ δ * t := by nlinarith [hτ.1]
      linarith [le_abs_self ((∫ σ in τ..t, uncertaintyRate A B r ϑ u₁ i σ) -
        (∫ σ in τ..t, uncertaintyRate A B r ϑ u₂ i σ))]
  rw [uncertaintyTraj_def, uncertaintyTraj_def, abs_le]
  constructor
  · have hsup1 := hsup_one s s' hs hs' (fun σ hσ ↦ by rw [abs_sub_comm]; exact hrate σ hσ)
    rw [neg_le_sub_iff_le_add, max_le_iff]
    refine ⟨?_, ?_⟩
    · linarith [le_max_left (R₀ i + ∫ σ in (0 : ℝ)..t, uncertaintyRate A B r ϑ s' i σ)
        (sSup ((fun τ ↦ ∫ σ in τ..t, uncertaintyRate A B r ϑ s' i σ) '' Icc (0 : ℝ) t)),
        neg_le_abs ((R₀ i + ∫ σ in (0 : ℝ)..t, uncertaintyRate A B r ϑ s' i σ) -
          (R₀ i + ∫ σ in (0 : ℝ)..t, uncertaintyRate A B r ϑ s i σ))]
    · linarith [le_max_right (R₀ i + ∫ σ in (0 : ℝ)..t, uncertaintyRate A B r ϑ s' i σ)
        (sSup ((fun τ ↦ ∫ σ in τ..t, uncertaintyRate A B r ϑ s' i σ) '' Icc (0 : ℝ) t))]
  · have hsup2 := hsup_one s' s hs' hs hrate
    rw [sub_le_iff_le_add, max_le_iff]
    refine ⟨?_, ?_⟩
    · linarith [le_max_left (R₀ i + ∫ σ in (0 : ℝ)..t, uncertaintyRate A B r ϑ s i σ)
        (sSup ((fun τ ↦ ∫ σ in τ..t, uncertaintyRate A B r ϑ s i σ) '' Icc (0 : ℝ) t)),
        le_abs_self ((R₀ i + ∫ σ in (0 : ℝ)..t, uncertaintyRate A B r ϑ s' i σ) -
          (R₀ i + ∫ σ in (0 : ℝ)..t, uncertaintyRate A B r ϑ s i σ))]
    · linarith [le_max_right (R₀ i + ∫ σ in (0 : ℝ)..t, uncertaintyRate A B r ϑ s i σ)
        (sSup ((fun τ ↦ ∫ σ in τ..t, uncertaintyRate A B r ϑ s i σ) '' Icc (0 : ℝ) t))]

/-- Continuity of the Skorokhod-reflected uncertainty trajectory `R_i` on `[0, T]`. -/
theorem uncertaintyTraj_continuousOn {N M : ℕ} {T : ℝ}
    {A B : Fin M → ℝ} {r : Fin N → ℝ} {i : Fin M}
    (hr : ∀ j, 0 < r j) (hA : 0 < A i) (hAB : A i < B i)
    (R₀ : Fin M → ℝ) {ϑ : Fin M → ℝ → ℝ} (hϑ : ContinuousOn (ϑ i) (Icc (0 : ℝ) T))
    {s : Fin N → ℝ → ℝ} (hs : ∀ j, ContinuousOn (s j) (Icc (0 : ℝ) T)) :
    ContinuousOn (uncertaintyTraj A B r R₀ ϑ s i) (Icc (0 : ℝ) T) := by
  have hint_ab : ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T → a ≤ b →
      IntervalIntegrable (uncertaintyRate A B r ϑ s i) volume a b :=
    fun a b ha hb hab ↦ ((uncertaintyRate_continuousOn A B r hϑ hs).mono
      (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
  have hdiff_int : ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T → a ≤ b →
      |∫ σ in a..b, uncertaintyRate A B r ϑ s i σ| ≤ B i * (b - a) := by
    intro a b ha hb hab
    have hbnd : ∀ σ ∈ uIoc a b, ‖uncertaintyRate A B r ϑ s i σ‖ ≤ B i := by
      intro σ hσ
      rw [Real.norm_eq_abs]
      exact uncertaintyRate_abs_le hr hA hAB ϑ s σ
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (C := B i) hbnd
  have hstep : ∀ x y, x ∈ Icc (0 : ℝ) T → y ∈ Icc (0 : ℝ) T → x ≤ y →
      |uncertaintyTraj A B r R₀ ϑ s i y - uncertaintyTraj A B r R₀ ϑ s i x| ≤ B i * (y - x) := by
    intro x y hx hy hxy
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, le_trans hx.1 hx.2⟩
    have h_add : ∫ σ in x..y, uncertaintyRate A B r ϑ s i σ ≤ B i * (y - x) :=
      le_trans (le_abs_self _) (hdiff_int x y hx hy hxy)
    have h_sub : -(B i * (y - x)) ≤ ∫ σ in x..y, uncertaintyRate A B r ϑ s i σ :=
      (abs_le.1 (hdiff_int x y hx hy hxy)).1
    have h_split0 : ∫ σ in (0 : ℝ)..y, uncertaintyRate A B r ϑ s i σ =
        (∫ σ in (0 : ℝ)..x, uncertaintyRate A B r ϑ s i σ) +
          ∫ σ in x..y, uncertaintyRate A B r ϑ s i σ :=
      (intervalIntegral.integral_add_adjacent_intervals (hint_ab 0 x h0 hx hx.1)
        (hint_ab x y hx hy hxy)).symm
    rw [uncertaintyTraj_def, uncertaintyTraj_def, abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, max_le_iff]
      refine ⟨?_, ?_⟩
      · linarith [le_max_left (R₀ i + ∫ σ in (0 : ℝ)..y, uncertaintyRate A B r ϑ s i σ)
          (sSup ((fun τ ↦ ∫ σ in τ..y, uncertaintyRate A B r ϑ s i σ) '' Icc (0 : ℝ) y))]
      · have hsup_le : sSup ((fun τ ↦ ∫ σ in τ..x, uncertaintyRate A B r ϑ s i σ) ''
            Icc (0 : ℝ) x) ≤
            sSup ((fun τ ↦ ∫ σ in τ..y, uncertaintyRate A B r ϑ s i σ) ''
              Icc (0 : ℝ) y) + B i * (y - x) := by
          have hne_x : ((fun τ ↦ ∫ σ in τ..x, uncertaintyRate A B r ϑ s i σ) ''
              Icc (0 : ℝ) x).Nonempty :=
            ⟨0, x, right_mem_Icc.2 hx.1, intervalIntegral.integral_same⟩
          apply csSup_le hne_x
          rintro _ ⟨τ, hτ, rfl⟩
          have hτy : τ ∈ Icc (0 : ℝ) y := ⟨hτ.1, le_trans hτ.2 hxy⟩
          have hτIcc : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, le_trans hτy.2 hy.2⟩
          have h_sp : ∫ σ in τ..y, uncertaintyRate A B r ϑ s i σ =
              (∫ σ in τ..x, uncertaintyRate A B r ϑ s i σ) +
                ∫ σ in x..y, uncertaintyRate A B r ϑ s i σ :=
            (intervalIntegral.integral_add_adjacent_intervals (hint_ab τ x hτIcc hx hτ.2)
              (hint_ab x y hx hy hxy)).symm
          have hmem := le_csSup (uncertaintyTraj_bddAbove hr hA hAB ϑ s y) ⟨τ, hτy, rfl⟩
          linarith
        linarith [le_max_right (R₀ i + ∫ σ in (0 : ℝ)..y, uncertaintyRate A B r ϑ s i σ)
          (sSup ((fun τ ↦ ∫ σ in τ..y, uncertaintyRate A B r ϑ s i σ) '' Icc (0 : ℝ) y))]
    · rw [sub_le_iff_le_add, max_le_iff]
      refine ⟨?_, ?_⟩
      · linarith [le_max_left (R₀ i + ∫ σ in (0 : ℝ)..x, uncertaintyRate A B r ϑ s i σ)
          (sSup ((fun τ ↦ ∫ σ in τ..x, uncertaintyRate A B r ϑ s i σ) '' Icc (0 : ℝ) x))]
      · have hsup_le : sSup ((fun τ ↦ ∫ σ in τ..y, uncertaintyRate A B r ϑ s i σ) ''
            Icc (0 : ℝ) y) ≤
            sSup ((fun τ ↦ ∫ σ in τ..x, uncertaintyRate A B r ϑ s i σ) ''
              Icc (0 : ℝ) x) + B i * (y - x) := by
          have hne_y : ((fun τ ↦ ∫ σ in τ..y, uncertaintyRate A B r ϑ s i σ) ''
              Icc (0 : ℝ) y).Nonempty :=
            ⟨0, y, right_mem_Icc.2 hy.1, intervalIntegral.integral_same⟩
          apply csSup_le hne_y
          rintro _ ⟨τ, hτ, rfl⟩
          rcases le_or_gt τ x with hτx | hxτ
          · have hτIcc : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, le_trans hτ.2 hy.2⟩
            have h_sp : ∫ σ in τ..y, uncertaintyRate A B r ϑ s i σ =
                (∫ σ in τ..x, uncertaintyRate A B r ϑ s i σ) +
                  ∫ σ in x..y, uncertaintyRate A B r ϑ s i σ :=
              (intervalIntegral.integral_add_adjacent_intervals (hint_ab τ x hτIcc hx hτx)
                (hint_ab x y hx hy hxy)).symm
            have hmem := le_csSup (uncertaintyTraj_bddAbove hr hA hAB ϑ s x)
              ⟨τ, ⟨hτ.1, hτx⟩, rfl⟩
            linarith
          · have hτIcc : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, le_trans hτ.2 hy.2⟩
            have h_ty : ∫ σ in τ..y, uncertaintyRate A B r ϑ s i σ ≤ B i * (y - τ) :=
              le_trans (le_abs_self _) (hdiff_int τ y hτIcc hy hτ.2)
            have h0_le := le_csSup (uncertaintyTraj_bddAbove hr hA hAB ϑ s x)
              ⟨x, right_mem_Icc.2 hx.1, intervalIntegral.integral_same⟩
            have hBy : B i * (y - τ) ≤ B i * (y - x) := by nlinarith
            linarith
        linarith [le_max_right (R₀ i + ∫ σ in (0 : ℝ)..x, uncertaintyRate A B r ϑ s i σ)
          (sSup ((fun τ ↦ ∫ σ in τ..x, uncertaintyRate A B r ϑ s i σ) '' Icc (0 : ℝ) x))]
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hB0 : 0 < B i := lt_trans hA hAB
  refine ⟨ε / (B i + 1), div_pos hε (by linarith), fun t' ht' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases le_or_gt t t' with htt' | ht't
  · rw [abs_of_nonneg (sub_nonneg.2 htt')] at hdist
    have hmul : (t' - t) * (B i + 1) < ε := (lt_div_iff₀ (by linarith)).1 hdist
    exact lt_of_le_of_lt (hstep t t' ht ht' htt') (by nlinarith)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht't.le)] at hdist
    have hmul : (t - t') * (B i + 1) < ε := (lt_div_iff₀ (by linarith)).1 hdist
    rw [abs_sub_comm]
    exact lt_of_le_of_lt (hstep t' t ht' ht ht't.le) (by nlinarith)

/-- Finite-horizon average uncertainty cost `J(u) = (1 / T) ∫_0^T ∑_i R_i(t) dt` (Eq. 4). -/
@[expose] noncomputable def cost {N M : ℕ} (T : ℝ) (A B : Fin M → ℝ) (r : Fin N → ℝ)
    (R₀ : Fin M → ℝ) (ϑ : Fin M → ℝ → ℝ) (s₀ : Fin N → ℝ)
    (u : Fin N → ℝ → ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, ∑ i : Fin M, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ u) i t

lemma cost_def {N M : ℕ} (T : ℝ) (A B : Fin M → ℝ) (r : Fin N → ℝ)
    (R₀ : Fin M → ℝ) (ϑ : Fin M → ℝ → ℝ) (s₀ : Fin N → ℝ) (u : Fin N → ℝ → ℝ) :
    cost T A B r R₀ ϑ s₀ u =
      (1 / T) * ∫ t in (0 : ℝ)..T, ∑ i : Fin M, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ u) i t :=
  rfl

/-- Cost comparison theorem: if control `u'` yields pointwise at least as much joint monitoring as
`u` for every target on `[0, T]`, then `J(u') ≤ J(u)`. -/
theorem cost_mono_of_jointMonitoring_le {N M : ℕ} {T : ℝ}
    {A B : Fin M → ℝ} {r : Fin N → ℝ}
    (hT : 0 < T) (hr : ∀ j, 0 < r j) (hA : ∀ i, 0 < A i) (hAB : ∀ i, A i < B i)
    (R₀ : Fin M → ℝ) {ϑ : Fin M → ℝ → ℝ} (hϑ : ∀ i, ContinuousOn (ϑ i) (Icc (0 : ℝ) T))
    (s₀ : Fin N → ℝ) {u u' : Fin N → ℝ → ℝ}
    (hu : ∀ j, u j ∈ AdmissibleControl T) (hu' : ∀ j, u' j ∈ AdmissibleControl T)
    (hP : ∀ i, ∀ t ∈ Icc (0 : ℝ) T,
      jointMonitoring r (ϑ i t) (fun j ↦ agentTraj s₀ u j t) ≤
        jointMonitoring r (ϑ i t) (fun j ↦ agentTraj s₀ u' j t)) :
    cost T A B r R₀ ϑ s₀ u' ≤ cost T A B r R₀ ϑ s₀ u := by
  rw [cost_def, cost_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint_sum : ∀ w : Fin N → ℝ → ℝ, (∀ j, w j ∈ AdmissibleControl T) →
      IntervalIntegrable
        (fun t ↦ ∑ i : Fin M, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ w) i t)
        volume 0 T := by
    intro w hw
    have h_each : ∀ i : Fin M, IntervalIntegrable
        (uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ w) i) volume 0 T := fun i ↦
      (uncertaintyTraj_continuousOn hr (hA i) (hAB i) R₀ (hϑ i)
        (fun j ↦ agentTraj_continuousOn s₀ (hw j))).intervalIntegrable_of_Icc hT.le
    induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have heq : (fun t ↦ ∑ i ∈ insert a S, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ w) i t) =
          fun t ↦ uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ w) a t +
            ∑ i ∈ S, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ w) i t := by
        ext t
        exact Finset.sum_insert ha
      rw [heq]
      exact (h_each a).add ih
  refine intervalIntegral.integral_mono_on hT.le (hint_sum u' hu') (hint_sum u hu) fun t ht ↦ ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact uncertaintyTraj_mono_of_jointMonitoring_le hr (hA i) (hAB i) R₀ (hϑ i)
    (fun j ↦ agentTraj_continuousOn s₀ (hu j))
    (fun j ↦ agentTraj_continuousOn s₀ (hu' j))
    (hP i) ht

/-- Equivalent `if-then-else` / `max` representation of the Eq. (3) right-hand side
`uncertaintyRhs` for nonnegative uncertainty `R i t ≥ 0`. -/
theorem uncertaintyRhs_eq_ite_max {N M : ℕ} (A B : Fin M → ℝ) (r : Fin N → ℝ)
    (ϑ : Fin M → ℝ → ℝ) (s : Fin N → ℝ → ℝ) (R : Fin M → ℝ → ℝ)
    {t : ℝ} {i : Fin M} (hR : 0 ≤ R i t) :
    uncertaintyRhs A B r ϑ s R t i =
      if 0 < R i t then uncertaintyRate A B r ϑ s i t
      else max (uncertaintyRate A B r ϑ s i t) 0 := by
  unfold uncertaintyRhs uncertaintyRate
  by_cases h0 : R i t = 0
  · by_cases hlt : A i < B i * jointMonitoring r (ϑ i t) (fun j ↦ s j t)
    · simp [h0, hlt, le_of_lt hlt]
    · simp [h0, hlt, not_lt.1 hlt]
  · have hpos : 0 < R i t := lt_of_le_of_ne hR (Ne.symm h0)
    simp [h0, hpos]

private lemma uncertaintyRate_integral_bddBelow {N M : ℕ} {A B : Fin M → ℝ} {r : Fin N → ℝ}
    {i : Fin M} (hr : ∀ j, 0 < r j) (hA : 0 < A i) (hAB : A i < B i)
    (ϑ : Fin M → ℝ → ℝ) (s : Fin N → ℝ → ℝ) {t : ℝ} (_ht0 : 0 ≤ t) :
    BddBelow ((fun τ ↦ ∫ σ in (0 : ℝ)..τ, uncertaintyRate A B r ϑ s i σ) '' Icc (0 : ℝ) t) := by
  refine ⟨-(B i * t), ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have hle : |∫ σ in (0 : ℝ)..τ, uncertaintyRate A B r ϑ s i σ| ≤ B i * |τ - 0| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
      (C := B i) fun σ _ ↦ by rw [Real.norm_eq_abs]; exact uncertaintyRate_abs_le hr hA hAB ϑ s σ
    simpa only [Real.norm_eq_abs] using h
  have h1 := (abs_le.1 hle).1
  rw [sub_zero, abs_of_nonneg hτ.1] at h1
  have hB0 : 0 ≤ B i := (lt_trans hA hAB).le
  nlinarith [hτ.2]

private lemma uncertaintyRate_integral_hasDerivWithinAt_Ici {N M : ℕ} {T : ℝ}
    (A B : Fin M → ℝ) (r : Fin N → ℝ) {i : Fin M}
    {ϑ : Fin M → ℝ → ℝ} (hϑ : ContinuousOn (ϑ i) (Icc (0 : ℝ) T))
    {s : Fin N → ℝ → ℝ} (hs : ∀ j, ContinuousOn (s j) (Icc (0 : ℝ) T))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) T) :
    HasDerivWithinAt (fun τ ↦ ∫ σ in (0 : ℝ)..τ, uncertaintyRate A B r ϑ s i σ)
      (uncertaintyRate A B r ϑ s i t) (Ici t) t := by
  have hc := uncertaintyRate_continuousOn A B r hϑ hs
  have hint : IntervalIntegrable (uncertaintyRate A B r ϑ s i) volume 0 t :=
    (hc.mono (Icc_subset_Icc le_rfl (le_of_lt ht.2))).intervalIntegrable_of_Icc ht.1
  have hsub : Ico t T ⊆ Icc (0 : ℝ) T := fun x hx ↦ ⟨le_trans ht.1 hx.1, le_of_lt hx.2⟩
  have hmeas : StronglyMeasurableAtFilter (uncertaintyRate A B r ϑ s i) (nhdsWithin t (Ioi t))
      volume :=
    ((hc.mono (fun x (hx : x ∈ Ioo t T) ↦
      ⟨le_trans ht.1 (le_of_lt hx.1), le_of_lt hx.2⟩)).stronglyMeasurableAtFilter_nhdsWithin
      isOpen_Ioo.measurableSet t).filter_mono
      (nhdsWithin_le_iff.2 (Ioo_mem_nhdsGT ht.2))
  have hcont : ContinuousWithinAt (uncertaintyRate A B r ϑ s i) (Ioi t) t :=
    (((hc t (Ico_subset_Icc_self ht)).mono hsub).mono_of_mem_nhdsWithin
      (Ico_mem_nhdsGE ht.2)).mono Ioi_subset_Ici_self
  exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont

/-- Identification of `uncertaintyTraj` with `ProbabilityTheory.skorokhodReflect` applied to the
cumulative unconstrained drift integral `τ ↦ ∫ σ in 0..τ, c_i(σ) dσ` on `[0, T]`. -/
theorem uncertaintyTraj_eq_skorokhodReflect {N M : ℕ} {T : ℝ}
    {A B : Fin M → ℝ} {r : Fin N → ℝ} {i : Fin M}
    (hr : ∀ j, 0 < r j) (hA : 0 < A i) (hAB : A i < B i)
    (R₀ : Fin M → ℝ) {ϑ : Fin M → ℝ → ℝ} (hϑ : ContinuousOn (ϑ i) (Icc (0 : ℝ) T))
    {s : Fin N → ℝ → ℝ} (hs : ∀ j, ContinuousOn (s j) (Icc (0 : ℝ) T))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    uncertaintyTraj A B r R₀ ϑ s i t =
      ProbabilityTheory.skorokhodReflect (R₀ i)
        (fun τ ↦ ∫ σ in (0 : ℝ)..τ, uncertaintyRate A B r ϑ s i σ) t := by
  have hc := uncertaintyRate_continuousOn A B r hϑ hs
  have hbdd := uncertaintyRate_integral_bddBelow hr hA hAB ϑ s ht.1
  rw [uncertaintyTraj_def, ProbabilityTheory.skorokhodReflect_eq_max_sSup (R₀ i) ht.1 hbdd]
  congr 2
  refine Set.image_congr fun τ hτ ↦ ?_
  have h0τ : IntervalIntegrable (uncertaintyRate A B r ϑ s i) volume 0 τ :=
    (hc.mono (Icc_subset_Icc le_rfl (le_trans hτ.2 ht.2))).intervalIntegrable_of_Icc hτ.1
  have hτt : IntervalIntegrable (uncertaintyRate A B r ϑ s i) volume τ t :=
    (hc.mono (Icc_subset_Icc hτ.1 ht.2)).intervalIntegrable_of_Icc hτ.2
  rw [← intervalIntegral.integral_add_adjacent_intervals h0τ hτt]
  ring

/-- Forward right-differential equation (Eq. 3) satisfied by `uncertaintyTraj` on `[0, T)`. -/
theorem uncertaintyTraj_hasDerivWithinAt_Ici {N M : ℕ} {T : ℝ}
    {A B : Fin M → ℝ} {r : Fin N → ℝ} {i : Fin M}
    (hr : ∀ j, 0 < r j) (hA : 0 < A i) (hAB : A i < B i)
    (R₀ : Fin M → ℝ)
    {ϑ : Fin M → ℝ → ℝ} (hϑ : ContinuousOn (ϑ i) (Icc (0 : ℝ) T))
    {s : Fin N → ℝ → ℝ} (hs : ∀ j, ContinuousOn (s j) (Icc (0 : ℝ) T))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) T) :
    HasDerivWithinAt (uncertaintyTraj A B r R₀ ϑ s i)
      (uncertaintyRhs A B r ϑ s (uncertaintyTraj A B r R₀ ϑ s) t i) (Ici t) t := by
  have hsk := ProbabilityTheory.hasDerivWithinAt_skorokhodReflect_Ici (z₀ := R₀ i) ht.1
    (uncertaintyRate_integral_bddBelow hr hA hAB ϑ s ht.1)
    (uncertaintyRate_integral_hasDerivWithinAt_Ici A B r hϑ hs ht)
  have heq_t := uncertaintyTraj_eq_skorokhodReflect hr hA hAB R₀ hϑ hs (Ico_subset_Icc_self ht)
  have hev : uncertaintyTraj A B r R₀ ϑ s i =ᶠ[nhdsWithin t (Ici t)]
      ProbabilityTheory.skorokhodReflect (R₀ i)
        (fun τ ↦ ∫ σ in (0 : ℝ)..τ, uncertaintyRate A B r ϑ s i σ) := by
    filter_upwards [Ico_mem_nhdsGE ht.2] with u hu
    exact uncertaintyTraj_eq_skorokhodReflect hr hA hAB R₀ hϑ hs
      ⟨le_trans ht.1 hu.1, le_of_lt hu.2⟩
  have hderiv := hsk.congr_of_eventuallyEq hev heq_t
  rw [← heq_t, ← uncertaintyRhs_eq_ite_max A B r ϑ s (uncertaintyTraj A B r R₀ ϑ s)
    (uncertaintyTraj_nonneg hr hA hAB R₀ ϑ s ht.1)] at hderiv
  exact hderiv

/-- Two-sided differentiability of `uncertaintyTraj` at interior times `t ∈ (0, T)` where
`R_i(t) > 0`. -/
theorem uncertaintyTraj_hasDerivAt_of_pos {N M : ℕ} {T : ℝ}
    {A B : Fin M → ℝ} {r : Fin N → ℝ} {i : Fin M}
    (hr : ∀ j, 0 < r j) (hA : 0 < A i) (hAB : A i < B i)
    (R₀ : Fin M → ℝ) {ϑ : Fin M → ℝ → ℝ} (hϑ : ContinuousOn (ϑ i) (Icc (0 : ℝ) T))
    {s : Fin N → ℝ → ℝ} (hs : ∀ j, ContinuousOn (s j) (Icc (0 : ℝ) T))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (hpos : 0 < uncertaintyTraj A B r R₀ ϑ s i t) :
    HasDerivAt (uncertaintyTraj A B r R₀ ϑ s i)
      (uncertaintyRhs A B r ϑ s (uncertaintyTraj A B r R₀ ϑ s) t i) t := by
  have hc := uncertaintyRate_continuousOn A B r hϑ hs
  have hint : IntervalIntegrable (uncertaintyRate A B r ϑ s i) volume 0 t :=
    (hc.mono (Icc_subset_Icc le_rfl (le_of_lt ht.2))).intervalIntegrable_of_Icc (le_of_lt ht.1)
  have hy := intervalIntegral.integral_hasDerivAt_right hint
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hc.mono Ioo_subset_Icc_self) t ht)
    ((hc t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2))
  have heq_t := uncertaintyTraj_eq_skorokhodReflect hr hA hAB R₀ hϑ hs (Ioo_subset_Icc_self ht)
  have hsk := ProbabilityTheory.hasDerivAt_skorokhodReflect_of_pos ht.1
    (uncertaintyRate_integral_bddBelow hr hA hAB ϑ s (le_of_lt ht.1)) hy (heq_t ▸ hpos)
  have hev : uncertaintyTraj A B r R₀ ϑ s i =ᶠ[nhds t]
      ProbabilityTheory.skorokhodReflect (R₀ i)
        (fun τ ↦ ∫ σ in (0 : ℝ)..τ, uncertaintyRate A B r ϑ s i σ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact uncertaintyTraj_eq_skorokhodReflect hr hA hAB R₀ hϑ hs (Ioo_subset_Icc_self hu)
  have hrhs : uncertaintyRhs A B r ϑ s (uncertaintyTraj A B r R₀ ϑ s) t i =
      uncertaintyRate A B r ϑ s i t := by
    rw [uncertaintyRhs_eq_ite_max A B r ϑ s (uncertaintyTraj A B r R₀ ϑ s) (le_of_lt hpos),
      ite_eq_left_iff.2 fun hnot ↦ absurd hpos hnot]
  exact hrhs ▸ hsk.congr_of_eventuallyEq hev

/-- Uniqueness of nonnegative continuous solutions to the Eq. (3) right-differential equation on
`[0, T]`. -/
theorem eqOn_uncertaintyTraj_of_hasDerivWithinAt {N M : ℕ} {T : ℝ}
    {A B : Fin M → ℝ} {r : Fin N → ℝ} {i : Fin M}
    (hr : ∀ j, 0 < r j) (hA : 0 < A i) (hAB : A i < B i)
    {R₀ : Fin M → ℝ} (hR₀ : 0 ≤ R₀ i)
    {ϑ : Fin M → ℝ → ℝ} (hϑ : ContinuousOn (ϑ i) (Icc (0 : ℝ) T))
    {s : Fin N → ℝ → ℝ} (hs : ∀ j, ContinuousOn (s j) (Icc (0 : ℝ) T))
    {R : Fin M → ℝ → ℝ} (hR0 : R i 0 = R₀ i)
    (hR_nn : ∀ t ∈ Ico (0 : ℝ) T, 0 ≤ R i t)
    (hR_cont : ContinuousOn (R i) (Icc (0 : ℝ) T))
    (hR_deriv : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt (R i) (uncertaintyRhs A B r ϑ s R t i) (Ici t) t) :
    EqOn (R i) (uncertaintyTraj A B r R₀ ϑ s i) (Icc (0 : ℝ) T) := by
  have hy_cont : ContinuousOn (fun τ ↦ ∫ σ in (0 : ℝ)..τ, uncertaintyRate A B r ϑ s i σ)
      (Icc (0 : ℝ) T) := by
    have hc := uncertaintyRate_continuousOn A B r hϑ hs
    have hB0 : 0 < B i := lt_trans hA hAB
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    refine ⟨ε / (B i + 1), div_pos hε (by linarith), fun t' ht' hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hdiff : (∫ σ in (0 : ℝ)..t', uncertaintyRate A B r ϑ s i σ) -
        (∫ σ in (0 : ℝ)..t, uncertaintyRate A B r ϑ s i σ) =
        ∫ σ in t..t', uncertaintyRate A B r ϑ s i σ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
        ((hc.mono (uIcc_subset_Icc ht ht')).intervalIntegrable)]
      ring
    rw [hdiff]
    have hle : |∫ σ in t..t', uncertaintyRate A B r ϑ s i σ| ≤ B i * |t' - t| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t')
        (C := B i) fun σ _ ↦ by rw [Real.norm_eq_abs]; exact uncertaintyRate_abs_le hr hA hAB ϑ s σ
      simpa only [Real.norm_eq_abs] using h
    have hmul : |t' - t| * (B i + 1) < ε := (lt_div_iff₀ (by linarith)).1 hdist
    nlinarith [abs_nonneg (t' - t)]
  have hR_deriv' : ∀ t ∈ Ico (0 : ℝ) T,
      HasDerivWithinAt (R i)
        (if 0 < R i t then uncertaintyRate A B r ϑ s i t
         else max (uncertaintyRate A B r ϑ s i t) 0) (Ici t) t := fun t ht ↦ by
    have hd := hR_deriv t ht
    rwa [uncertaintyRhs_eq_ite_max A B r ϑ s R (hR_nn t ht)] at hd
  have heq := ProbabilityTheory.eqOn_skorokhodReflect_of_hasDerivWithinAt
    hR₀ intervalIntegral.integral_same hR0 hR_cont hR_nn hy_cont
    (fun t ht ↦ uncertaintyRate_integral_hasDerivWithinAt_Ici A B r hϑ hs ht) hR_deriv'
  intro t ht
  rw [heq ht, uncertaintyTraj_eq_skorokhodReflect hr hA hAB R₀ hϑ hs ht]


/-- Standing Assumption 1 (`sections/optimal_control_characterization.tex:9-11`): target speeds
bounded by `1` and minimum separation `2 max_j r_j + Δmin` between distinct targets. -/
structure StandingAssumptions {N M : ℕ} (T : ℝ) (r : Fin N → ℝ)
    (dϑ ϑ : Fin M → ℝ → ℝ) (Δmin : ℝ) : Prop where
  pos_T : 0 < T
  pos_Δmin : 0 < Δmin
  pos_r : ∀ j, 0 < r j
  target_hasDerivAt : ∀ i t, HasDerivAt (ϑ i) (dϑ i t) t
  target_vel_bound : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, |dϑ i t| ≤ 1
  target_sep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i₁ i₂, i₁ ≠ i₂ → ∀ j,
    2 * r j + Δmin ≤ |ϑ i₁ t - ϑ i₂ t|

/-- Every target velocity `dϑ i` under `StandingAssumptions` is Borel measurable, as the pointwise
limit of continuous difference quotients of the differentiable trajectory `ϑ i`. -/
lemma StandingAssumptions.measurable_dϑ {N M : ℕ} {T : ℝ} {r : Fin N → ℝ}
    {dϑ ϑ : Fin M → ℝ → ℝ} {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) (i : Fin M) :
    Measurable (dϑ i) := by
  have hcont : Continuous (ϑ i) :=
    continuous_iff_continuousAt.2 fun t ↦ (hSA.target_hasDerivAt i t).continuousAt
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (t : ℝ) ↦ ((n : ℝ) + 1) * (ϑ i (t + ((n : ℝ) + 1)⁻¹) - ϑ i t))
    (fun n ↦ (continuous_const.mul
      ((hcont.comp (continuous_id.add continuous_const)).sub hcont)).measurable)
    (tendsto_pi_nhds.2 fun t ↦ ?_)
  have hslope := (hSA.target_hasDerivAt i t).tendsto_slope_zero_right
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
      (Filter.Eventually.of_forall fun n ↦ inv_pos.2 (by positivity))
  exact (hslope.comp hinv).congr fun n ↦ by simp [Function.comp_apply, smul_eq_mul]


/-- Counterexample showing that under `StandingAssumptions`, an agent moving at unit speed in the
opposite direction of targets moving at unit speed can cross the separation gap `Δmin` in time
`Δmin / 2`, sensing `2 > ⌈T / Δmin⌉ = 1` distinct targets on `[0, T]` (`T = 3/5`, `Δmin = 1`). -/
theorem errata_lemma2_count_counterexample :
    let T : ℝ := 3 / 5
    let Δmin : ℝ := 1
    let r : Fin 1 → ℝ := fun _ ↦ 1
    let ϑ : Fin 2 → ℝ → ℝ := fun i t ↦ if i = 0 then -t else 3 - t
    let dϑ : Fin 2 → ℝ → ℝ := fun _ _ ↦ -1
    let s₀ : Fin 1 → ℝ := fun _ ↦ 9 / 10
    let u : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
    StandingAssumptions T r dϑ ϑ Δmin ∧
      (∀ j, u j ∈ AdmissibleControl T) ∧
      Nat.ceil (T / Δmin) = 1 ∧
      |ϑ 0 0 - agentTraj s₀ u 0 0| < r 0 ∧
      |ϑ 1 T - agentTraj s₀ u 0 T| < r 0 := by
  intro T Δmin r ϑ dϑ s₀ u
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num [T], by norm_num [Δmin], fun _ ↦ by norm_num [r], ?_, ?_, ?_⟩
    · intro i t
      fin_cases i
      · exact (hasDerivAt_id' t).neg
      · exact (hasDerivAt_id' t).const_sub (3 : ℝ)
    · intro t _ i
      norm_num [dϑ]
    · intro t _ i₁ i₂ hne j
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j
      · exact absurd rfl hne
      · dsimp [ϑ, r, Δmin]
        have h3 : (3 - t) - -t = 3 := by ring
        rw [abs_sub_comm, h3]
        norm_num
      · dsimp [ϑ, r, Δmin]
        have h3 : (3 - t) - -t = 3 := by ring
        rw [h3]
        norm_num
      · exact absurd rfl hne
  · intro j
    exact ⟨measurable_const, fun _ _ ↦ by norm_num [u]⟩
  · dsimp [T, Δmin]
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  · dsimp [ϑ, s₀, r]
    rw [agentTraj_zero]
    norm_num
  · dsimp [ϑ, T, s₀, r, agentTraj, u]
    rw [intervalIntegral.integral_const]
    norm_num

/-- Counterexample showing that Eq. (1)'s monitoring function `monitoringFun` is strictly
decreasing (not increasing) with distance on `(0, r j)`, clarifying the wording of Remark 1
(`sections/problem_formulation.tex:30-33`). -/
theorem remark1_monotone_dist_counterexample :
    let r : Fin 1 → ℝ := fun _ ↦ 1
    0 < r 0 ∧
      |(0 : ℝ) - 0| < |(0 : ℝ) - (1 / 2)| ∧
      monitoringFun r 0 0 (1 / 2) < monitoringFun r 0 0 0 := by
  intro r
  refine ⟨by norm_num [r], by norm_num, ?_⟩
  simp only [monitoringFun_def, r]
  norm_num

end Papers.arxiv_2210_01294
