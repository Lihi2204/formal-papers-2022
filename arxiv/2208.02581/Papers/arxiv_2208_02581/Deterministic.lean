module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Lassalle, "A mass transport approach
   to the optimization of adapted couplings of real valued random variables", arXiv:2208.02581,
   https://arxiv.org/abs/2208.02581. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02581.CausalPlan
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Deterministic Causal Transport Plans

This module formalizes Section 3.2, Figure 3 (`AOTFig2`–`AOTFig5`), Corollary 3.1, and Example 3.1
of Rémi Lassalle, *"A mass transport approach to the optimization of adapted couplings of real
valued random variables"* (`arXiv:2208.02581`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2208.02581».deterministicPlan`, `Papers.«arxiv-2208.02581».detPlanFiltration`,
  `Papers.«arxiv-2208.02581».IsAdaptedMap`:
  the deterministic transport plan $\gamma_T = (I_{\mathbb{R}}, T)_\star \eta$, the pullback
  completed filtration $\mathcal{G}_t^T = (T^{-1}(\mathcal{B}_t(\mathbb{R})))^\eta$, and the
  adaptedness predicate for Borel maps $T : \mathbb{R} \to \mathbb{R}$.
- `Papers.«arxiv-2208.02581».planFiltration_deterministicPlan_eq`,
  `Papers.«arxiv-2208.02581».isAdaptedMap_iff_isCausalPlan`:
  identification $\mathcal{G}_t(\gamma_T) = \mathcal{G}_t^T$ (`\ref{GTDEF}`) and equivalence
  between adaptedness of $T$ and causality of $\gamma_T$.
- `Papers.«arxiv-2208.02581».lemma243_part1`, `Papers.«arxiv-2208.02581».lemma243_part2`,
  `Papers.«arxiv-2208.02581».lemma243_part3`, `Papers.«arxiv-2208.02581».lemma243_part4`:
  the four structural assertions of Lemma 3.2 (`\ref{Lemma243}`) governing adapted maps when
  $\eta(\{x \mid T(x) < x\}) > 0$.
- `Papers.«arxiv-2208.02581».isAdaptedMap_iff_or`,
  `Papers.«arxiv-2208.02581».isAdaptedMap_case2_iff_exists_nonneg`:
  Theorem 3.1 (`\ref{Theoremlk}`) characterizing deterministic causal transport plans and Remark 3.1
  recasting the threshold branch via a non-negative delay map $g_T$.
- `Papers.«arxiv-2208.02581».isAdaptedMap_const_700`,
  `Papers.«arxiv-2208.02581».isAdaptedMap_fig2_piecewise`,
  `Papers.«arxiv-2208.02581».isAdaptedMap_fig3_quadratic`,
  `Papers.«arxiv-2208.02581».isAdaptedMap_fig5_cos`,
  `Papers.«arxiv-2208.02581».isAdaptedMap_iff_ae_le_of_noAtoms`,
  `Papers.«arxiv-2208.02581».isAdaptedMap_affine_gaussian`,
  `Papers.«arxiv-2208.02581».isAdaptedMap_affine_exp`:
  the four Figure 3 examples, Corollary 3.1 for diffuse measures with unbounded support, and
  Example 3.1 classifying adapted affine maps under $\mathcal{N}(0, 1)$ and $\mathcal{E}(1)$.

## Source correspondence

Source file: `AdaptedCouplArxivV2.tex` (`arXiv:2208.02581`)

- Section 3.2 (`\label{GTDEF}`, `\label{Lemma243}`, `\label{hyptinf1}`, `\label{Theoremlk}`,
  Remark 3.1, Figure 3 `AOTFig2`–`AOTFig5`, Corollary 3.1, Example 3.1):
  `deterministicPlan`, `detPlanFiltration`, `IsAdaptedMap`, `planFiltration_deterministicPlan_eq`,
  `isAdaptedMap_iff_isCausalPlan`, `lemma243_part1`, `lemma243_part2`, `lemma243_part3`,
  `lemma243_part4`, `isAdaptedMap_iff_or`, `isAdaptedMap_case2_iff_exists_nonneg`,
  `isAdaptedMap_const_700`, `isAdaptedMap_fig2_piecewise`, `isAdaptedMap_fig3_quadratic`,
  `isAdaptedMap_fig5_cos`, `isAdaptedMap_iff_ae_le_of_noAtoms`, `isAdaptedMap_affine_gaussian`,
  `isAdaptedMap_affine_exp`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory MeasurableSpace ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2208_02581

/-! ### Section 3.2.1: Deterministic transport plans and generated filtration (`\ref{GTDEF}`) -/

section DeterministicPlans

/-- The deterministic transport plan $\gamma_T = (I_{\mathbb{R}}, T)_\star \eta$ pushing a Borel
measure $\eta$ forward along $x \mapsto (x, T(x))$. -/
def deterministicPlan (η : Measure ℝ) (T : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  η.map (fun x ↦ (x, T x))

/-- Definitional unfolding of `deterministicPlan`. -/
theorem deterministicPlan_def (η : Measure ℝ) (T : ℝ → ℝ) :
    deterministicPlan η T = η.map (fun x ↦ (x, T x)) :=
  rfl

/-- Evaluation of `deterministicPlan η T` on measurable subsets of
$\mathbb{R} \times \mathbb{R}$. -/
@[simp, grind =]
theorem deterministicPlan_apply {η : Measure ℝ} {T : ℝ → ℝ} (hT : Measurable T)
    {C : Set (ℝ × ℝ)} (hC : MeasurableSet C) :
    deterministicPlan η T C = η {x : ℝ | (x, T x) ∈ C} := by
  have hm : Measurable (fun x : ℝ ↦ (x, T x)) := by fun_prop
  rw [deterministicPlan_def, Measure.map_apply hm hC]
  rfl

/-- Evaluation of `deterministicPlan η T` on measurable rectangles $A \times B$. -/
theorem deterministicPlan_apply_prod {η : Measure ℝ} {T : ℝ → ℝ} (hT : Measurable T)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    deterministicPlan η T (A ×ˢ B) = η (A ∩ T ⁻¹' B) := by
  rw [deterministicPlan_apply hT (hA.prod hB)]
  rfl

/-- The Dirac kernel $x \mapsto \delta_{T(x)}$ is a transport kernel for `deterministicPlan η T`. -/
theorem isTransportKernel_dirac {η : Measure ℝ} {T : ℝ → ℝ} (hT : Measurable T) :
    IsTransportKernel η (deterministicPlan η T) (fun x ↦ Measure.dirac (T x)) where
  isProbabilityMeasure _ := inferInstance
  measurable_real B hB := by
    have heq : (fun x : ℝ ↦ (Measure.dirac (T x)).real B) =
        fun x : ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ)) (T x) := by
      ext x
      rw [measureReal_def, Measure.dirac_apply' _ hB]
      by_cases hx : T x ∈ B <;> simp [hx]
    rw [heq]
    exact (measurable_const.indicator hB).comp hT
  apply_prod A B hA hB := by
    rw [deterministicPlan_apply_prod hT hA hB]
    have heq : ∀ x : ℝ, Measure.dirac (T x) B = (T ⁻¹' B).indicator (1 : ℝ → ℝ≥0∞) x := by
      intro x
      rw [Measure.dirac_apply' _ hB]
      by_cases hx : T x ∈ B <;> simp [hx]
    simp_rw [heq]
    rw [lintegral_indicator_one (hT hB), Measure.restrict_apply (hT hB), inter_comm]

/-- For any Borel measure $\eta$ and Borel map $T$, `deterministicPlan η T` is a coupling of
$\eta$ and $T_\star \eta$. -/
theorem isCoupling_deterministicPlan (η : Measure ℝ) {T : ℝ → ℝ} (hT : Measurable T) :
    TauCeti.IsCoupling (deterministicPlan η T) η (η.map T) where
  fst_eq := by
    have hm : Measurable (fun x : ℝ ↦ (x, T x)) := by fun_prop
    rw [Measure.fst, deterministicPlan_def, Measure.map_map measurable_fst hm]
    exact Measure.map_id
  snd_eq := by
    have hm : Measurable (fun x : ℝ ↦ (x, T x)) := by fun_prop
    rw [Measure.snd, deterministicPlan_def, Measure.map_map measurable_snd hm]
    rfl

private lemma isProbabilityMeasure_map_of_measurable (η : Measure ℝ) [IsProbabilityMeasure η]
    {T : ℝ → ℝ} (hT : Measurable T) :
    IsProbabilityMeasure (η.map T) :=
  ⟨by rw [Measure.map_apply hT MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma exists_mem_of_measure_pos {η : Measure ℝ} {S : Set ℝ} {P : ℝ → Prop}
    (hpos : 0 < η S) (hae : ∀ᵐ x ∂η, P x) :
    ∃ x ∈ S, P x := by
  by_contra hno
  push Not at hno
  have hnull : ∀ᵐ x ∂η, x ∉ S := by
    filter_upwards [hae] with x hx hxS
    exact hno x hxS hx
  rw [ae_iff] at hnull
  simp only [not_not] at hnull
  exact hpos.ne' hnull

/-- The filtration $\mathcal{G}_t^T = (T^{-1}(\mathcal{B}_t(\mathbb{R})))^\eta$ induced by a
deterministic map $T : \mathbb{R} \to \mathbb{R}$ and reference measure $\eta$. -/
@[instance_reducible]
def detPlanFiltration (η : Measure ℝ) (T : ℝ → ℝ) (t : ℝ) : MeasurableSpace ℝ :=
  nullCompletion (MeasurableSpace.comap T (stoppedSigma t)) η

/-- Definitional unfolding of `detPlanFiltration`. -/
theorem detPlanFiltration_def (η : Measure ℝ) (T : ℝ → ℝ) (t : ℝ) :
    detPlanFiltration η T t = nullCompletion (MeasurableSpace.comap T (stoppedSigma t)) η :=
  rfl

/-- A Borel measurable map $T : \mathbb{R} \to \mathbb{R}$ is **adapted** (or **causal**) with
respect to $\eta$ if $\mathcal{G}_t^T \subseteq \mathcal{B}_t(\mathbb{R})^\eta$ for every
$t \in \mathbb{R}$. -/
def IsAdaptedMap (η : Measure ℝ) (T : ℝ → ℝ) : Prop :=
  Measurable T ∧ ∀ t : ℝ, detPlanFiltration η T t ≤ nullCompletion (stoppedSigma t) η

/-- Definitional unfolding of `IsAdaptedMap`. -/
theorem isAdaptedMap_def (η : Measure ℝ) (T : ℝ → ℝ) :
    IsAdaptedMap η T ↔
      Measurable T ∧ ∀ t : ℝ, detPlanFiltration η T t ≤ nullCompletion (stoppedSigma t) η :=
  Iff.rfl

/-- Equation `(\ref{GTDEF})`: the plan filtration $\mathcal{G}_t(\gamma_T)$ generated by the
Dirac transport kernel of $\gamma_T = (I_{\mathbb{R}}, T)_\star \eta$ coincides with
$\mathcal{G}_t^T = (T^{-1}(\mathcal{B}_t(\mathbb{R})))^\eta$. -/
theorem planFiltration_deterministicPlan_eq (η : Measure ℝ) [IsProbabilityMeasure η]
    {T : ℝ → ℝ} (hT : Measurable T) (t : ℝ) :
    planFiltration η (η.map T) (fun x ↦ Measure.dirac (T x)) t = detPlanFiltration η T t := by
  have _ : IsProbabilityMeasure (η.map T) := isProbabilityMeasure_map_of_measurable η hT
  rw [planFiltration_eq_iSup_stoppedSigma (isTransportKernel_dirac hT) t, detPlanFiltration_def]
  congr 1
  refine le_antisymm (iSup₂_le fun A hA ↦ ?_) ?_
  · have hphi : kernelPhi (fun x ↦ Measure.dirac (T x)) A =
        (fun y : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) y) ∘ T := by
      ext x
      rw [kernelPhi_apply, measureReal_def, Measure.dirac_apply' _ hA.1, Function.comp_apply]
      by_cases hx : T x ∈ A <;> simp [hx]
    have hmeas_ind : @Measurable ℝ ℝ (stoppedSigma t) Real.measurableSpace
        (fun y : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) y) := by
      classical
      intro U _
      have hpre : (fun y : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) y) ⁻¹' U =
          if (1 : ℝ) ∈ U then (if (0 : ℝ) ∈ U then univ else A)
          else (if (0 : ℝ) ∈ U then Aᶜ else ∅) := by
        ext y
        by_cases hyA : y ∈ A <;> by_cases h1 : (1 : ℝ) ∈ U <;> by_cases h0 : (0 : ℝ) ∈ U <;>
          simp [hyA, h1, h0]
      rw [hpre]
      split_ifs
      · exact @MeasurableSet.univ ℝ (stoppedSigma t)
      · exact hA
      · exact @MeasurableSet.compl ℝ A (stoppedSigma t) hA
      · exact @MeasurableSet.empty ℝ (stoppedSigma t)
    rw [hphi]
    exact (hmeas_ind.comp (comap_measurable T)).comap_le
  · rintro _ ⟨A, hA, rfl⟩
    have hpre : T ⁻¹' A = (kernelPhi (fun x ↦ Measure.dirac (T x)) A) ⁻¹' {(1 : ℝ)} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, kernelPhi_apply, measureReal_def,
        Measure.dirac_apply' _ hA.1]
      by_cases hx : T x ∈ A <;> simp [hx]
    rw [hpre]
    have hle_sup :
        MeasurableSpace.comap (kernelPhi (fun x ↦ Measure.dirac (T x)) A) inferInstance ≤
          ⨆ (B : Set ℝ) (_ : MeasurableSet[stoppedSigma t] B),
            MeasurableSpace.comap (kernelPhi (fun x ↦ Measure.dirac (T x)) B) inferInstance :=
      le_iSup₂_of_le A hA
        (le_rfl (a :=
          MeasurableSpace.comap (kernelPhi (fun x ↦ Measure.dirac (T x)) A) inferInstance))
    exact hle_sup _ ⟨{(1 : ℝ)}, measurableSet_singleton 1, rfl⟩

/-- A Borel measurable map $T : \mathbb{R} \to \mathbb{R}$ is adapted with respect to $\eta$ if and
only if $\gamma_T = (I_{\mathbb{R}}, T)_\star \eta \in \Pi_c(\eta, T_\star \eta)$. -/
theorem isAdaptedMap_iff_isCausalPlan (η : Measure ℝ) [IsProbabilityMeasure η]
    {T : ℝ → ℝ} (hT : Measurable T) :
    IsAdaptedMap η T ↔ IsCausalPlan η (η.map T) (deterministicPlan η T) := by
  have _ : IsProbabilityMeasure (η.map T) := isProbabilityMeasure_map_of_measurable η hT
  have hQ : IsTransportKernel η (deterministicPlan η T) (fun x ↦ Measure.dirac (T x)) :=
    isTransportKernel_dirac hT
  have hγ : TauCeti.IsCoupling (deterministicPlan η T) η (η.map T) :=
    isCoupling_deterministicPlan η hT
  constructor
  · intro hadapt
    refine ⟨hγ, fun Q' hQ' t ↦ ?_⟩
    rw [planFiltration_congr_ae (hQ'.ae_eq hγ hQ) t, planFiltration_deterministicPlan_eq η hT t]
    exact hadapt.2 t
  · intro hcausal
    refine ⟨hT, fun t ↦ ?_⟩
    rw [← planFiltration_deterministicPlan_eq η hT t]
    exact hcausal.2 _ hQ t

end DeterministicPlans

/-! ### Section 3.2.2: Lemma 3.2 (`\ref{Lemma243}`) -/

section Lemma243

/-- Lemma 3.2 `(i)` (almost-everywhere form): if $T$ is adapted with respect to $\eta$ and
$A \in \mathcal{B}_t(\mathbb{R})$ satisfies $\eta(\{x \ge t \mid T(x) \in A\}) > 0$, then
$T(x) \in A$ for $\eta$-almost every $x \ge t$. -/
theorem lemma243_part1_ae {η : Measure ℝ} [IsProbabilityMeasure η] {T : ℝ → ℝ}
    (hT : IsAdaptedMap η T) (t : ℝ) {A : Set ℝ} (hA : MeasurableSet[stoppedSigma t] A)
    (hpos : 0 < η {x : ℝ | t ≤ x ∧ T x ∈ A}) :
    ∀ᵐ x ∂η, t ≤ x → T x ∈ A := by
  have _ : IsProbabilityMeasure (η.map T) := isProbabilityMeasure_map_of_measurable η hT.1
  have hcausal : IsCausalPlan η (η.map T) (deterministicPlan η T) :=
    (isAdaptedMap_iff_isCausalPlan η hT.1).mp hT
  have hγ : TauCeti.IsCoupling (deterministicPlan η T) η (η.map T) :=
    isCoupling_deterministicPlan η hT.1
  have hQ : IsTransportKernel η (deterministicPlan η T) (fun x ↦ Measure.dirac (T x)) :=
    isTransportKernel_dirac hT.1
  have ht_pos : 0 < η.real (Ici t) := by
    rw [measureReal_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top η _)
    exact (hpos.trans_le (measure_mono (s := {x : ℝ | t ≤ x ∧ T x ∈ A}) fun _ hx ↦ hx.1)).ne'
  have h12 : IsCausalPlan η (η.map T) (deterministicPlan η T) ↔
      ∀ s : ℝ, 0 < η.real (Ici s) →
        ∀ B : Set ℝ, MeasurableSet[stoppedSigma s] B →
          ∀ᵐ x ∂η, s ≤ x →
            (Measure.dirac (T x)).real B =
              (deterministicPlan η T).real (Ici s ×ˢ B) / η.real (Ici s) :=
    (isCausalPlan_tfae hγ hQ).out 1 2
  have h2 := h12.mp hcausal t ht_pos A hA
  set c : ℝ := (deterministicPlan η T).real (Ici t ×ˢ A) / η.real (Ici t)
  obtain ⟨x₀, ⟨htx₀, hTx₀⟩, hc_eq⟩ := exists_mem_of_measure_pos hpos h2
  have hc1 : c = 1 := by
    have hdir := hc_eq htx₀
    rw [measureReal_def, Measure.dirac_apply' _ hA.1, Set.indicator_of_mem hTx₀] at hdir
    simpa using hdir.symm
  filter_upwards [h2] with x hx htx
  have hdir := hx htx
  rw [hc1, measureReal_def, Measure.dirac_apply' _ hA.1] at hdir
  by_contra hnotA
  simp [hnotA] at hdir

/-- Lemma 3.2 `(i)` (`\ref{Lemma243}`): for every $t \in \mathbb{R}$ and every
$A \in \mathcal{B}_t(\mathbb{R})$, if $\eta(\{x \ge t \mid T(x) \in A\}) > 0$, then
$\eta(\{x \mid T(x) \in A\} \mid [t, +\infty)) = 1$. -/
theorem lemma243_part1 {η : Measure ℝ} [IsProbabilityMeasure η] {T : ℝ → ℝ}
    (hT : IsAdaptedMap η T) (t : ℝ) {A : Set ℝ} (hA : MeasurableSet[stoppedSigma t] A)
    (hpos : 0 < η {x : ℝ | t ≤ x ∧ T x ∈ A}) :
    η.real {x : ℝ | t ≤ x ∧ T x ∈ A} / η.real (Ici t) = 1 := by
  have hae := lemma243_part1_ae hT t hA hpos
  have ht_pos : 0 < η.real (Ici t) := by
    rw [measureReal_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top η _)
    exact (hpos.trans_le (measure_mono (s := {x : ℝ | t ≤ x ∧ T x ∈ A}) fun _ hx ↦ hx.1)).ne'
  have hset_eq : {x : ℝ | t ≤ x ∧ T x ∈ A} =ᵐ[η] Ici t := by
    filter_upwards [hae] with x hx
    simp only [mem_Ici]
    exact ⟨And.left, fun htx ↦ ⟨htx, hx htx⟩⟩
  rw [measureReal_congr hset_eq, div_self ht_pos.ne']

private lemma nonempty_upperThresholdSet {η : Measure ℝ} {T : ℝ → ℝ}
    (hlt : 0 < η {x | T x < x}) :
    ({t : ℝ | 0 < η {x | t ≤ x ∧ T x < t}}).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hsub : {x : ℝ | T x < x} ⊆ ⋃ q : ℚ, {x : ℝ | (q : ℝ) ≤ x ∧ T x < (q : ℝ)} := by
    intro x hx
    have hx' : T x < x := hx
    obtain ⟨q, hTq, hqx⟩ := exists_rat_btwn hx'
    exact mem_iUnion.mpr ⟨q, hqx.le, hTq⟩
  have hzero : η {x : ℝ | T x < x} = 0 := by
    refine measure_mono_null hsub (measure_iUnion_null fun q ↦ ?_)
    have hq_not : (q : ℝ) ∉ {t : ℝ | 0 < η {x | t ≤ x ∧ T x < t}} := by
      rw [hempty]
      exact notMem_empty _
    simp only [mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hq_not
    exact hq_not
  exact hlt.ne' hzero

private lemma exists_seq_tendsto_sInf_of_bddBelow {S : Set ℝ}
    (hne : S.Nonempty) (hbdd : BddBelow S) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 (sInf S)) := by
  have hex : ∀ n : ℕ, ∃ y ∈ S, y < sInf S + 1 / ((n : ℝ) + 1) := by
    intro n
    refine exists_lt_of_csInf_lt hne ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose u huS hult using hex
  refine ⟨u, huS, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n : ℕ ↦ sInf S + 1 / ((n : ℝ) + 1)) ?_ (fun n ↦ csInf_le hbdd (huS n))
    (fun n ↦ (hult n).le)⟩
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma exists_lt_pos_of_pos {η : Measure ℝ} {T : ℝ → ℝ} {t r : ℝ}
    (hpos : 0 < η {x : ℝ | t ≤ x ∧ T x < r}) :
    ∃ y < r, 0 < η {x : ℝ | t ≤ x ∧ T x < y} := by
  have hunion : {x : ℝ | t ≤ x ∧ T x < r} =
      ⋃ n : ℕ, {x : ℝ | t ≤ x ∧ T x < r - 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨htx, hTxr⟩ ↦ ?_, fun ⟨n, htx, hTxn⟩ ↦ ⟨htx, by
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hTxr)
    exact ⟨n, htx, by linarith⟩
  have hex_n : ∃ n : ℕ, 0 < η {x : ℝ | t ≤ x ∧ T x < r - 1 / ((n : ℝ) + 1)} := by
    by_contra hall
    push Not at hall
    have h0 : η {x : ℝ | t ≤ x ∧ T x < r} = 0 := by
      rw [hunion]
      exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hall n)
    exact hpos.ne' h0
  obtain ⟨n, hn⟩ := hex_n
  refine ⟨r - 1 / ((n : ℝ) + 1), ?_, hn⟩
  have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

private lemma exists_below_upperThreshold {η : Measure ℝ} [IsProbabilityMeasure η] {T : ℝ → ℝ}
    (hT : IsAdaptedMap η T) {t : ℝ} (htD : 0 < η {x | t ≤ x ∧ T x < t}) :
    ∃ t₀ < t, ∀ᵐ x ∂η, t ≤ x → T x = t₀ := by
  let S : Set ℝ := {y : ℝ | η {x | t ≤ x ∧ T x < t} ≤ η {x | t ≤ x ∧ T x < y}}
  have hS_ne : S.Nonempty := ⟨t, by simp [S]⟩
  have hS_bdd : BddBelow S := by
    by_contra hnbdd
    rw [not_bddBelow_iff] at hnbdd
    have hlim : Tendsto (fun n : ℕ ↦ η (T ⁻¹' Iic (-(n : ℝ)))) atTop (𝓝 0) := by
      have hinter : (⋂ n : ℕ, T ⁻¹' Iic (-(n : ℝ))) = ∅ := by
        ext x
        simp only [mem_iInter, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_forall,
          not_le]
        obtain ⟨n, hn⟩ := exists_nat_gt (-T x)
        exact ⟨n, by linarith⟩
      rw [← measure_empty (μ := η), ← hinter]
      refine tendsto_measure_iInter_atTop (fun n ↦ (hT.1 measurableSet_Iic).nullMeasurableSet)
        (fun m n hmn x hx ↦ ?_) ⟨0, measure_ne_top η _⟩
      simp only [mem_preimage, mem_Iic] at hx ⊢
      have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    have hle_n : ∀ n : ℕ, η {x | t ≤ x ∧ T x < t} ≤ η (T ⁻¹' Iic (-(n : ℝ))) := by
      intro n
      obtain ⟨y, hyS, hyn⟩ := hnbdd (-(n : ℝ))
      refine hyS.trans (measure_mono (s := {x | t ≤ x ∧ T x < y}) fun x hx ↦ ?_)
      simp only [mem_preimage, mem_Iic]
      linarith [hx.2]
    exact not_lt_of_ge (ge_of_tendsto' hlim hle_n) htD
  have hmem_S_of_lt : ∀ y < t, 0 < η {x | t ≤ x ∧ T x < y} → y ∈ S := by
    intro y hyt hposy
    have hA : MeasurableSet[stoppedSigma t] (Iio y) :=
      ⟨measurableSet_Iio, Or.inl (Iio_subset_Iio hyt.le)⟩
    have hae_y := lemma243_part1_ae hT t hA hposy
    change η {x | t ≤ x ∧ T x < t} ≤ η {x | t ≤ x ∧ T x < y}
    have heq_ici : η {x : ℝ | t ≤ x ∧ T x < y} = η (Ici t) := by
      refine measure_congr ?_
      filter_upwards [hae_y] with x hx
      simp only [mem_Ici]
      exact ⟨And.left, fun htx ↦ ⟨htx, hx htx⟩⟩
    rw [heq_ici]
    exact measure_mono (s := {x | t ≤ x ∧ T x < t}) fun _ hx ↦ hx.1
  let t₀ : ℝ := sInf S
  have ht₀_lt : t₀ < t := by
    obtain ⟨y, hyt, hposy⟩ := exists_lt_pos_of_pos htD
    exact (csInf_le hS_bdd (hmem_S_of_lt y hyt hposy)).trans_lt hyt
  have hae_le : ∀ᵐ x ∂η, t ≤ x → T x ≤ t₀ := by
    obtain ⟨u, huS, hulim⟩ := exists_seq_tendsto_sInf_of_bddBelow hS_ne hS_bdd
    have hev : ∀ᶠ n in atTop, u n < t := hulim.eventually (Iio_mem_nhds ht₀_lt)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let v : ℕ → ℝ := fun n ↦ u (n + N)
    have hvlim : Tendsto v atTop (𝓝 t₀) := hulim.comp (tendsto_add_atTop_nat N)
    have hall_v : ∀ n : ℕ, ∀ᵐ x ∂η, t ≤ x → T x < v n := by
      intro n
      have hpos_n : 0 < η {x : ℝ | t ≤ x ∧ T x < v n} := htD.trans_le (huS (n + N))
      have hA_n : MeasurableSet[stoppedSigma t] (Iio (v n)) :=
        ⟨measurableSet_Iio, Or.inl (Iio_subset_Iio (hN (n + N) (Nat.le_add_left N n)).le)⟩
      exact lemma243_part1_ae hT t hA_n hpos_n
    rw [← ae_all_iff] at hall_v
    filter_upwards [hall_v] with x hx htx
    exact ge_of_tendsto' hvlim fun n ↦ (hx n htx).le
  have hae_ge : ∀ᵐ x ∂η, t ≤ x → t₀ ≤ T x := by
    by_contra hnot
    have hpos_lt : 0 < η {x : ℝ | t ≤ x ∧ T x < t₀} := by
      by_contra h0
      rw [not_lt, nonpos_iff_eq_zero] at h0
      refine hnot ?_
      have hnull : ∀ᵐ x ∂η, ¬ (t ≤ x ∧ T x < t₀) := ae_iff.mpr (by simpa using h0)
      filter_upwards [hnull] with x hx htx
      by_contra hlt_x
      exact hx ⟨htx, not_le.mp hlt_x⟩
    obtain ⟨y, hyt₀, hposy⟩ := exists_lt_pos_of_pos hpos_lt
    exact not_lt_of_ge (csInf_le hS_bdd (hmem_S_of_lt y (hyt₀.trans ht₀_lt) hposy)) hyt₀
  refine ⟨t₀, ht₀_lt, ?_⟩
  filter_upwards [hae_le, hae_ge] with x hle hge htx
  exact le_antisymm (hle htx) (hge htx)

/-- Lemma 3.2 `(ii)` (`\ref{Lemma243}`): under $\eta(\{x \mid T(x) < x\}) > 0$, the threshold set
$D = \{t \in \mathbb{R} \mid \eta(\{x \ge t \mid T(x) < t\}) > 0\}$ is nonempty and there exists a
unique $t_0 \in \mathbb{R}$ with $t_0 < t$ and $T(x) = t_0$ for $\eta$-almost every $x \ge t$, for
all $t \in D$. -/
theorem lemma243_part2 {η : Measure ℝ} [IsProbabilityMeasure η] {T : ℝ → ℝ}
    (hT : IsAdaptedMap η T) (hlt : 0 < η {x | T x < x}) :
    let D : Set ℝ := {t : ℝ | 0 < η {x | t ≤ x ∧ T x < t}}
    D.Nonempty ∧ ∃! t₀ : ℝ, (∀ t ∈ D, t₀ < t) ∧ (∀ t ∈ D, ∀ᵐ x ∂η, t ≤ x → T x = t₀) := by
  intro D
  have hD_ne : D.Nonempty := nonempty_upperThresholdSet hlt
  rcases hD_ne with ⟨t₁, ht₁D⟩
  obtain ⟨t₀, ht₀_lt₁, hae₁⟩ := exists_below_upperThreshold hT ht₁D
  have ht₀_all : (∀ t ∈ D, t₀ < t) ∧ (∀ t ∈ D, ∀ᵐ x ∂η, t ≤ x → T x = t₀) := by
    have hconst : ∀ t ∈ D, ∃ c < t, (∀ᵐ x ∂η, t ≤ x → T x = c) ∧ c = t₀ := by
      intro t htD
      obtain ⟨c, hct, haec⟩ := exists_below_upperThreshold hT htD
      have hu_pos : 0 < η (Ici (max t₁ t)) := by
        rcases le_total t₁ t with hle | hle
        · rw [max_eq_right hle]
          exact htD.trans_le (measure_mono (s := {x | t ≤ x ∧ T x < t}) fun _ hx ↦ hx.1)
        · rw [max_eq_left hle]
          exact ht₁D.trans_le (measure_mono (s := {x | t₁ ≤ x ∧ T x < t₁}) fun _ hx ↦ hx.1)
      obtain ⟨x₀, hx₀, hx₀₁, hx₀c⟩ := exists_mem_of_measure_pos hu_pos (hae₁.and haec)
      have hle_max := mem_Ici.mp hx₀
      have hceq : c = t₀ :=
        (hx₀c ((le_max_right t₁ t).trans hle_max)).symm.trans
          (hx₀₁ ((le_max_left t₁ t).trans hle_max))
      exact ⟨c, hct, haec, hceq⟩
    refine ⟨fun t htD ↦ ?_, fun t htD ↦ ?_⟩
    · obtain ⟨c, hct, _, rfl⟩ := hconst t htD
      exact hct
    · obtain ⟨c, _, haec, rfl⟩ := hconst t htD
      exact haec
  refine ⟨⟨t₁, ht₁D⟩, t₀, ht₀_all, fun t₀' ⟨_, hae'⟩ ↦ ?_⟩
  have ht₁_pos : 0 < η (Ici t₁) :=
    ht₁D.trans_le (measure_mono (s := {x | t₁ ≤ x ∧ T x < t₁}) fun _ hx ↦ hx.1)
  obtain ⟨x₀, hx₀, hx₀₁, hx₀'⟩ := exists_mem_of_measure_pos ht₁_pos (hae₁.and (hae' t₁ ht₁D))
  exact (hx₀' hx₀).symm.trans (hx₀₁ hx₀)

/-- Lemma 3.2 `(iii)` (`\ref{Lemma243}`): the infimum $\inf D$ is not attained in $D$,
$\eta((\inf D, +\infty)) > 0$, and $T(x) = \inf D$ for $\eta$-almost every $x > \inf D$. -/
theorem lemma243_part3 {η : Measure ℝ} [IsProbabilityMeasure η] {T : ℝ → ℝ}
    (hT : IsAdaptedMap η T) (hlt : 0 < η {x | T x < x}) :
    let D : Set ℝ := {t : ℝ | 0 < η {x | t ≤ x ∧ T x < t}}
    sInf D ∉ D ∧ 0 < η (Ioi (sInf D)) ∧ ∀ᵐ x ∂η, sInf D < x → T x = sInf D := by
  intro D
  obtain ⟨hD_ne, t₀, ⟨ht₀_lt, ht₀_ae⟩, _⟩ := lemma243_part2 hT hlt
  have hD_bdd : BddBelow D := ⟨t₀, fun t htD ↦ (ht₀_lt t htD).le⟩
  have hsInf_eq : sInf D = t₀ := by
    refine le_antisymm ?_ (le_csInf hD_ne fun t htD ↦ (ht₀_lt t htD).le)
    by_contra hnot
    push Not at hnot
    set u : ℝ := (t₀ + sInf D) / 2
    have ht₀u : t₀ < u := by dsimp only [u]; linarith
    have husInf : u < sInf D := by dsimp only [u]; linarith
    have hu_notD : u ∉ D := notMem_of_lt_csInf husInf hD_bdd
    have hu_zero : η {x | u ≤ x ∧ T x < u} = 0 := by
      simp only [D, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hu_notD
      exact hu_notD
    have ⟨t, htD⟩ := hD_ne
    have hut : u < t := husInf.trans_le (csInf_le hD_bdd htD)
    have ht_pos : 0 < η (Ici t) :=
      htD.trans_le (measure_mono (s := {x | t ≤ x ∧ T x < t}) fun _ hx ↦ hx.1)
    have hnull_u : ∀ᵐ x ∂η, ¬ (u ≤ x ∧ T x < u) := ae_iff.mpr (by simpa using hu_zero)
    obtain ⟨x₀, htx₀, hxt, hxu⟩ := exists_mem_of_measure_pos ht_pos ((ht₀_ae t htD).and hnull_u)
    exact hxu ⟨hut.le.trans htx₀, by rw [hxt htx₀]; exact ht₀u⟩
  have hsInf_notD : sInf D ∉ D := by
    intro hmem
    exact (lt_irrefl t₀) (hsInf_eq ▸ ht₀_lt (sInf D) hmem)
  have ⟨t₁, ht₁D⟩ := hD_ne
  have hsInf_lt₁ : sInf D < t₁ := hsInf_eq.symm ▸ ht₀_lt t₁ ht₁D
  have hIoi_pos : 0 < η (Ioi (sInf D)) := by
    have ht₁_pos : 0 < η (Ici t₁) :=
      ht₁D.trans_le (measure_mono (s := {x | t₁ ≤ x ∧ T x < t₁}) fun _ hx ↦ hx.1)
    exact ht₁_pos.trans_le (measure_mono fun _ hx ↦ hsInf_lt₁.trans_le hx)
  obtain ⟨u, huD, hulim⟩ := exists_seq_tendsto_sInf_of_bddBelow hD_ne hD_bdd
  have hall_u : ∀ n : ℕ, ∀ᵐ x ∂η, u n ≤ x → T x = sInf D := by
    intro n
    filter_upwards [ht₀_ae (u n) (huD n)] with x hx hux
    exact (hx hux).trans hsInf_eq.symm
  rw [← ae_all_iff] at hall_u
  refine ⟨hsInf_notD, hIoi_pos, ?_⟩
  filter_upwards [hall_u] with x hx hgt
  obtain ⟨n, hn⟩ := (hulim.eventually (Iio_mem_nhds hgt)).exists
  exact hx n hn.le

/-- Lemma 3.2 `(iv)` (`\ref{Lemma243}`): setting $t_0 = \inf D$, we have
$\eta(\{x \le t_0 \mid T(x) \ge x\}) = \eta((-\infty, t_0])$, $\eta((t_0, +\infty)) > 0$, and
$T(x) = t_0$ for $\eta$-almost every $x > t_0$. -/
theorem lemma243_part4 {η : Measure ℝ} [IsProbabilityMeasure η] {T : ℝ → ℝ}
    (hT : IsAdaptedMap η T) (hlt : 0 < η {x | T x < x}) :
    let D : Set ℝ := {t : ℝ | 0 < η {x | t ≤ x ∧ T x < t}}
    let t₀ : ℝ := sInf D
    η {x | x ≤ t₀ ∧ x ≤ T x} = η (Iic t₀) ∧ 0 < η (Ioi t₀) ∧
      ∀ᵐ x ∂η, t₀ < x → T x = t₀ := by
  intro D t₀
  obtain ⟨_, c, ⟨hc_lt, _⟩, _⟩ := lemma243_part2 hT hlt
  have hD_bdd : BddBelow D := ⟨c, fun t htD ↦ (hc_lt t htD).le⟩
  obtain ⟨ht₀_notD, hIoi_pos, hae_gt⟩ := lemma243_part3 hT hlt
  have hnull_le : η {x | x ≤ t₀ ∧ T x < x} = 0 := by
    have hsub : {x : ℝ | x ≤ t₀ ∧ T x < x} ⊆
        {x : ℝ | t₀ ≤ x ∧ T x < t₀} ∪
          ⋃ (q : ℚ) (_ : (q : ℝ) < t₀), {x : ℝ | (q : ℝ) ≤ x ∧ T x < (q : ℝ)} := by
      intro x ⟨hxt₀, hTxt⟩
      rcases lt_or_eq_of_le hxt₀ with hlt₀ | rfl
      · obtain ⟨q, hTq, hqx⟩ := exists_rat_btwn hTxt
        refine Or.inr (mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hqx.trans hlt₀, hqx.le, hTq⟩⟩)
      · exact Or.inl ⟨le_rfl, hTxt⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · simp only [mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at ht₀_notD
      exact ht₀_notD
    · refine measure_iUnion_null fun q ↦ measure_iUnion_null fun hqt₀ ↦ ?_
      have hq_notD : (q : ℝ) ∉ D := notMem_of_lt_csInf hqt₀ hD_bdd
      simp only [D, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hq_notD
      exact hq_notD
  have hsplit : Iic t₀ = {x : ℝ | x ≤ t₀ ∧ x ≤ T x} ∪ {x : ℝ | x ≤ t₀ ∧ T x < x} := by
    ext x
    simp only [mem_Iic, mem_union, mem_ofPred_eq]
    constructor
    · intro hxt₀
      rcases le_or_gt x (T x) with hle | hlt_x
      · exact Or.inl ⟨hxt₀, hle⟩
      · exact Or.inr ⟨hxt₀, hlt_x⟩
    · rintro (⟨hxt₀, _⟩ | ⟨hxt₀, _⟩) <;> exact hxt₀
  have hdisj : Disjoint {x : ℝ | x ≤ t₀ ∧ x ≤ T x} {x : ℝ | x ≤ t₀ ∧ T x < x} :=
    disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2 h₂.2
  have hmeas_lt : MeasurableSet {x : ℝ | x ≤ t₀ ∧ T x < x} :=
    measurableSet_Iic.inter (measurableSet_lt hT.1 measurable_id)
  refine ⟨?_, hIoi_pos, hae_gt⟩
  rw [hsplit, measure_union hdisj hmeas_lt, hnull_le, add_zero]

end Lemma243

/-! ### Section 3.2.3: Characterization of deterministic causal plans (`\ref{Theoremlk}`) -/

section Characterization

private lemma isAdaptedMap_of_ae_le {η : Measure ℝ} {T : ℝ → ℝ} (hT : Measurable T)
    (hle : ∀ᵐ x ∂η, x ≤ T x) :
    IsAdaptedMap η T := by
  refine ⟨hT, fun t ↦ generateFrom_le ?_⟩
  rintro s (⟨A, hA, rfl⟩ | hN)
  · rw [measurableSet_nullCompletion_iff]
    rcases hA.2 with hsub | hsup
    · refine ⟨T ⁻¹' A ∩ Iio t,
        ⟨(hT hA.1).inter measurableSet_Iio, Or.inl inter_subset_right⟩, ?_⟩
      filter_upwards [hle] with x hx
      simp only [mem_preimage, mem_inter_iff, mem_Iio]
      exact ⟨fun hTA ↦ ⟨hTA, hx.trans_lt (hsub hTA)⟩, And.left⟩
    · refine ⟨T ⁻¹' A ∪ Ici t,
        ⟨(hT hA.1).union measurableSet_Ici, Or.inr subset_union_right⟩, ?_⟩
      filter_upwards [hle] with x hx
      simp only [mem_preimage, mem_union, mem_Ici]
      exact ⟨Or.inl, fun h ↦ h.elim id fun htx ↦ hsup (htx.trans hx)⟩
  · exact measurableSet_generateFrom (Or.inr hN)

private lemma isAdaptedMap_of_threshold {η : Measure ℝ} {T : ℝ → ℝ} (hT : Measurable T)
    (t₀ : ℝ) (hle : ∀ᵐ x ∂η, x ≤ t₀ → x ≤ T x) (heq : ∀ᵐ x ∂η, t₀ < x → T x = t₀) :
    IsAdaptedMap η T := by
  refine ⟨hT, fun t ↦ generateFrom_le ?_⟩
  rintro s (⟨A, hA, rfl⟩ | hN)
  · rw [measurableSet_nullCompletion_iff]
    rcases lt_or_ge t₀ t with ht₀t | htt₀
    · by_cases ht₀A : t₀ ∈ A
      · refine ⟨T ⁻¹' A ∪ Ioi t₀, ⟨(hT hA.1).union measurableSet_Ioi, Or.inr ?_⟩, ?_⟩
        · exact (Ici_subset_Ioi.mpr ht₀t).trans subset_union_right
        · filter_upwards [heq] with x hx
          simp only [mem_preimage, mem_union, mem_Ioi]
          refine ⟨Or.inl, fun h ↦ h.elim id fun hgt ↦ ?_⟩
          rw [hx hgt]
          exact ht₀A
      · refine ⟨T ⁻¹' A ∩ Iic t₀, ⟨(hT hA.1).inter measurableSet_Iic, Or.inl ?_⟩, ?_⟩
        · exact inter_subset_right.trans (Iic_subset_Iio.mpr ht₀t)
        · filter_upwards [heq] with x hx
          simp only [mem_preimage, mem_inter_iff, mem_Iic]
          refine ⟨fun hTA ↦ ⟨hTA, ?_⟩, And.left⟩
          by_contra hnot
          rw [not_le] at hnot
          rw [hx hnot] at hTA
          exact ht₀A hTA
    · rcases hA.2 with hsub | hsup
      · refine ⟨T ⁻¹' A ∩ Iio t,
          ⟨(hT hA.1).inter measurableSet_Iio, Or.inl inter_subset_right⟩, ?_⟩
        filter_upwards [hle, heq] with x hxle hxeq
        simp only [mem_preimage, mem_inter_iff, mem_Iio]
        refine ⟨fun hTA ↦ ⟨hTA, ?_⟩, And.left⟩
        rcases le_or_gt x t₀ with hxt₀ | hgt
        · exact (hxle hxt₀).trans_lt (hsub hTA)
        · exfalso
          have hlt_t : T x < t := hsub hTA
          rw [hxeq hgt] at hlt_t
          exact not_lt_of_ge htt₀ hlt_t
      · refine ⟨T ⁻¹' A ∪ Ici t,
          ⟨(hT hA.1).union measurableSet_Ici, Or.inr subset_union_right⟩, ?_⟩
        filter_upwards [hle, heq] with x hxle hxeq
        simp only [mem_preimage, mem_union, mem_Ici]
        refine ⟨Or.inl, fun h ↦ h.elim id fun htx ↦ ?_⟩
        rcases le_or_gt x t₀ with hxt₀ | hgt
        · exact hsup (htx.trans (hxle hxt₀))
        · rw [hxeq hgt]
          exact hsup htt₀
  · exact measurableSet_generateFrom (Or.inr hN)

/-- Theorem 3.1 (`\ref{Theoremlk}`): for a probability measure $\eta \in M_1(\mathbb{R})$ and a
Borel measurable map $T : \mathbb{R} \to \mathbb{R}$, $\gamma_T = (I_{\mathbb{R}}, T)_\star \eta$
is a causal transport plan if and only if either $T(x) \ge x$ $\eta$-almost surely, or there exists
$t_0 \in \mathbb{R}$ such that $T(x) \ge x$ for $\eta$-almost every $x \le t_0$ and $T(x) = t_0$
for $\eta$-almost every $x > t_0$. -/
theorem isAdaptedMap_iff_or (η : Measure ℝ) [IsProbabilityMeasure η]
    {T : ℝ → ℝ} (hT : Measurable T) :
    IsAdaptedMap η T ↔
      (∀ᵐ x ∂η, x ≤ T x) ∨
        ∃ t₀ : ℝ, (∀ᵐ x ∂η, x ≤ t₀ → x ≤ T x) ∧ (∀ᵐ x ∂η, t₀ < x → T x = t₀) := by
  constructor
  · intro hadapt
    rcases eq_zero_or_pos (η {x : ℝ | T x < x}) with h0 | hpos
    · refine Or.inl ?_
      rw [ae_iff]
      convert h0 using 2
      ext x
      simp [not_le]
    · set D : Set ℝ := {t : ℝ | 0 < η {x | t ≤ x ∧ T x < t}}
      set t₀ : ℝ := sInf D
      obtain ⟨heq_iic, _, hae_gt⟩ := lemma243_part4 hadapt hpos
      have hsplit : Iic t₀ = {x : ℝ | x ≤ t₀ ∧ x ≤ T x} ∪ {x : ℝ | x ≤ t₀ ∧ T x < x} := by
        ext x
        simp only [mem_Iic, mem_union, mem_ofPred_eq]
        constructor
        · intro hxt₀
          rcases le_or_gt x (T x) with hle | hlt_x
          · exact Or.inl ⟨hxt₀, hle⟩
          · exact Or.inr ⟨hxt₀, hlt_x⟩
        · rintro (⟨hxt₀, _⟩ | ⟨hxt₀, _⟩) <;> exact hxt₀
      have hdisj : Disjoint {x : ℝ | x ≤ t₀ ∧ x ≤ T x} {x : ℝ | x ≤ t₀ ∧ T x < x} :=
        disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2 h₂.2
      have hmeas_lt : MeasurableSet {x : ℝ | x ≤ t₀ ∧ T x < x} :=
        measurableSet_Iic.inter (measurableSet_lt hT measurable_id)
      have hunion_eq : η {x : ℝ | x ≤ t₀ ∧ x ≤ T x} + η {x : ℝ | x ≤ t₀ ∧ T x < x} =
          η {x : ℝ | x ≤ t₀ ∧ x ≤ T x} + 0 := by
        rw [← measure_union hdisj hmeas_lt, ← hsplit, heq_iic, add_zero]
      have hnull_le : η {x : ℝ | x ≤ t₀ ∧ T x < x} = 0 :=
        (ENNReal.add_right_inj (measure_ne_top η _)).mp hunion_eq
      refine Or.inr ⟨t₀, ?_, hae_gt⟩
      have hnull_ae : ∀ᵐ x ∂η, ¬ (x ≤ t₀ ∧ T x < x) := ae_iff.mpr (by simpa using hnull_le)
      filter_upwards [hnull_ae] with x hx hxt₀
      by_contra hlt_x
      exact hx ⟨hxt₀, not_le.mp hlt_x⟩
  · rintro (hle | ⟨t₀, hle, heq⟩)
    · exact isAdaptedMap_of_ae_le hT hle
    · exact isAdaptedMap_of_threshold hT t₀ hle heq

/-- Remark 3.1: the threshold branch `(2)` of Theorem 3.1 is equivalent to the existence of
$t_0 \in \mathbb{R}$ and a non-negative Borel measurable function
$g_T : \mathbb{R} \to [0, +\infty)$ such that
$T(x) = (x + g_T(x))\mathbf{1}_{(-\infty, t_0]}(x) + t_0 \mathbf{1}_{(t_0, +\infty)}(x)$
$\eta$-almost everywhere. -/
theorem isAdaptedMap_case2_iff_exists_nonneg (η : Measure ℝ) {T : ℝ → ℝ} (hT : Measurable T) :
    (∃ t₀ : ℝ, (∀ᵐ x ∂η, x ≤ t₀ → x ≤ T x) ∧ (∀ᵐ x ∂η, t₀ < x → T x = t₀)) ↔
      ∃ (t₀ : ℝ) (g_T : ℝ → ℝ), Measurable g_T ∧ (∀ x : ℝ, 0 ≤ g_T x) ∧
        ∀ᵐ x ∂η,
          T x = (x + g_T x) * (Iic t₀).indicator 1 x + t₀ * (Ioi t₀).indicator 1 x := by
  constructor
  · rintro ⟨t₀, hle, heq⟩
    refine ⟨t₀, fun x ↦ max 0 (T x - x), measurable_const.max (hT.sub measurable_id),
      fun _ ↦ le_max_left 0 _, ?_⟩
    filter_upwards [hle, heq] with x hxle hxgt
    rcases le_or_gt x t₀ with hxt₀ | hgt
    · have hnot : x ∉ Ioi t₀ := notMem_Ioi.mpr hxt₀
      have hmax : max 0 (T x - x) = T x - x := max_eq_right (sub_nonneg.mpr (hxle hxt₀))
      simp [mem_Iic.mpr hxt₀, hnot, hmax]
    · have hnot : x ∉ Iic t₀ := notMem_Iic.mpr hgt
      simp [mem_Ioi.mpr hgt, hnot, hxgt hgt]
  · rintro ⟨t₀, g_T, _, hg_nonneg, hae⟩
    refine ⟨t₀, ?_, ?_⟩
    · filter_upwards [hae] with x hx hxt₀
      have hnot : x ∉ Ioi t₀ := notMem_Ioi.mpr hxt₀
      simp only [Set.indicator_of_mem (mem_Iic.mpr hxt₀), Pi.one_apply, mul_one,
        Set.indicator_of_notMem hnot, mul_zero, add_zero] at hx
      linarith [hg_nonneg x]
    · filter_upwards [hae] with x hx hgt
      have hnot : x ∉ Iic t₀ := notMem_Iic.mpr hgt
      simp only [Set.indicator_of_notMem hnot, mul_zero,
        Set.indicator_of_mem (mem_Ioi.mpr hgt), Pi.one_apply, mul_one, zero_add] at hx
      exact hx

end Characterization

/-! ### Section 3.2.4: Figure 3, Corollary 3.1, and Example 3.1 -/

section ExamplesAndCorollaries

/-- Figure 3 (`AOTFig4`): for any $\eta \in M_1(\mathbb{R})$, the constant map $T(x) = 700$ is
adapted. -/
theorem isAdaptedMap_const_700 (η : Measure ℝ) [IsProbabilityMeasure η] :
    IsAdaptedMap η (fun _ : ℝ ↦ (700 : ℝ)) := by
  rw [isAdaptedMap_iff_or η measurable_const]
  exact Or.inr ⟨700, Eventually.of_forall fun _ h ↦ h, Eventually.of_forall fun _ _ ↦ rfl⟩

/-- Figure 3 (`AOTFig2`): for any $\eta \in M_1(\mathbb{R})$, the piecewise linear map
$T(x) = (x + 200)\mathbf{1}_{(-\infty, 30]}(x) + 30\mathbf{1}_{(30, +\infty)}(x)$ is adapted. -/
theorem isAdaptedMap_fig2_piecewise (η : Measure ℝ) [IsProbabilityMeasure η] :
    IsAdaptedMap η (fun x : ℝ ↦ if x ≤ 30 then x + 200 else 30) := by
  have hm : Measurable (fun x : ℝ ↦ if x ≤ 30 then x + 200 else (30 : ℝ)) :=
    Measurable.ite measurableSet_Iic (measurable_id.add measurable_const) measurable_const
  rw [isAdaptedMap_iff_or η hm]
  refine Or.inr ⟨30, Eventually.of_forall fun x hx ↦ ?_, Eventually.of_forall fun x hx ↦ ?_⟩
  · simp only [hx, ↓reduceIte]
    linarith
  · simp [not_le.mpr hx]

/-- Figure 3 (`AOTFig3`): for any $\eta \in M_1(\mathbb{R})$, the piecewise quadratic map
$T(x) = (x^2 / 1500 + x + 300)\mathbf{1}_{(-\infty, 250]}(x) + 250\mathbf{1}_{(250, +\infty)}(x)$
is adapted. -/
theorem isAdaptedMap_fig3_quadratic (η : Measure ℝ) [IsProbabilityMeasure η] :
    IsAdaptedMap η (fun x : ℝ ↦ if x ≤ 250 then x ^ 2 / 1500 + x + 300 else 250) := by
  have hm : Measurable (fun x : ℝ ↦ if x ≤ 250 then x ^ 2 / 1500 + x + 300 else (250 : ℝ)) :=
    Measurable.ite measurableSet_Iic
      (((measurable_id.pow_const 2).div_const 1500).add measurable_id |>.add measurable_const)
      measurable_const
  rw [isAdaptedMap_iff_or η hm]
  refine Or.inr ⟨250, Eventually.of_forall fun x hx ↦ ?_, Eventually.of_forall fun x hx ↦ ?_⟩
  · simp only [hx, ↓reduceIte]
    have hsq : 0 ≤ x ^ 2 / 1500 := by positivity
    linarith
  · simp [not_le.mpr hx]

/-- Figure 3 (`AOTFig5`): for any $\eta \in M_1(\mathbb{R})$, the oscillatory map
$T(x) = x + 10\cos(x / 5) + 220$ is adapted. -/
theorem isAdaptedMap_fig5_cos (η : Measure ℝ) [IsProbabilityMeasure η] :
    IsAdaptedMap η (fun x : ℝ ↦ x + 10 * Real.cos (x / 5) + 220) := by
  have hm : Measurable (fun x : ℝ ↦ x + 10 * Real.cos (x / 5) + 220) :=
    (measurable_id.add
      ((Real.continuous_cos.measurable.comp (measurable_id.div_const 5)).const_mul 10)).add
      measurable_const
  rw [isAdaptedMap_iff_or η hm]
  refine Or.inl (Eventually.of_forall fun x ↦ ?_)
  linarith [Real.neg_one_le_cos (x / 5)]

/-- Corollary 3.1: if $\eta \in M_1(\mathbb{R})$ and $T : \mathbb{R} \to \mathbb{R}$ is Borel
measurable with $T_\star \eta$ diffuse (which also forces $\eta$ to be diffuse) and
$\eta((t, +\infty)) > 0$ for every $t \in \mathbb{R}$, then $T$ is adapted if and only if
$T(x) \ge x$ $\eta$-almost surely. -/
theorem isAdaptedMap_iff_ae_le_of_noAtoms (η : Measure ℝ) [IsProbabilityMeasure η]
    {T : ℝ → ℝ} (hT : Measurable T) [NullSingletonClass (η.map T)]
    (hpos : ∀ t : ℝ, 0 < η (Ioi t)) :
    IsAdaptedMap η T ↔ ∀ᵐ x ∂η, x ≤ T x := by
  rw [isAdaptedMap_iff_or η hT]
  refine ⟨fun h ↦ h.elim id fun ⟨t₀, _, heq⟩ ↦ False.elim ?_, Or.inl⟩
  have hsub : Ioi t₀ ⊆ (T ⁻¹' {t₀}) ∪ {x : ℝ | t₀ < x ∧ T x ≠ t₀} := by
    intro x hx
    by_cases hTx : T x = t₀
    · exact Or.inl hTx
    · exact Or.inr ⟨hx, hTx⟩
  have hnull_pre : η (T ⁻¹' {t₀}) = 0 := by
    rw [← Measure.map_apply hT (measurableSet_singleton t₀)]
    exact measure_singleton t₀
  have hnull_err : η {x : ℝ | t₀ < x ∧ T x ≠ t₀} = 0 := by
    rw [ae_iff] at heq
    convert heq using 2
    ext x
    simp [not_imp]
  exact (hpos t₀).ne' (measure_mono_null hsub (measure_union_null hnull_pre hnull_err))

private lemma gaussianReal_Ioo_pos {u v : ℝ} (huv : u < v) :
    0 < (gaussianReal 0 1) (Ioo u v) := by
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  have hvol : volume (Ioo u v) = 0 :=
    gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol
  linarith

private lemma expMeasure_one_Ioi_pos (t : ℝ) :
    0 < (expMeasure 1) (Ioi t) := by
  rw [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one t, ENNReal.ofReal_pos]
  split_ifs <;> positivity

private lemma expMeasure_one_Ioo_pos {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    0 < (expMeasure 1) (Ioo u v) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hv : 0 ≤ v := hu.trans huv.le
  have hsplit : Ioi u = Ioo u v ∪ Ici v := by
    ext x
    simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro hux
      rcases lt_or_ge x v with hxv | hvx
      · exact Or.inl ⟨hux, hxv⟩
      · exact Or.inr hvx
    · rintro (⟨hux, _⟩ | hvx)
      · exact hux
      · exact huv.trans_le hvx
  have hdisj : Disjoint (Ioo u v) (Ici v) := disjoint_left.mpr fun _ hx hxv ↦ not_lt_of_ge hxv hx.2
  have hici_eq : (expMeasure 1) (Ici v) = (expMeasure 1) (Ioi v) := by
    have hici_u : Ici v = {v} ∪ Ioi v := by
      ext x
      simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi]
      rw [le_iff_eq_or_lt, eq_comm]
    have hdisj_v : Disjoint ({v} : Set ℝ) (Ioi v) :=
      disjoint_singleton_left.mpr (by simp)
    rw [hici_u, measure_union hdisj_v measurableSet_Ioi, measure_singleton v, zero_add]
  have hlt : (expMeasure 1) (Ioi v) < (expMeasure 1) (Ioi u) := by
    simp only [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one, hu, hv, ↓reduceIte]
    rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hunion : (expMeasure 1) (Ioi u) = (expMeasure 1) (Ioo u v) + (expMeasure 1) (Ioi v) := by
    rw [hsplit, measure_union hdisj measurableSet_Ici, hici_eq]
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  rw [h0, zero_add] at hunion
  exact hlt.ne hunion.symm

private lemma eq_zero_of_affine_ae_eq_on_Ioo {η : Measure ℝ} [NullSingletonClass η]
    {u v : ℝ} (a b c : ℝ) (hpos : 0 < η (Ioo u v))
    (heq : ∀ᵐ x ∂η, x ∈ Ioo u v → a * x + b = c) :
    a = 0 := by
  by_contra ha0
  obtain ⟨x₁, hx₁mem, hx₁eq⟩ := exists_mem_of_measure_pos hpos heq
  have hpos₂ : 0 < η (Ioo u v \ {x₁}) := by
    rw [measure_sdiff_null (measure_singleton x₁)]
    exact hpos
  obtain ⟨x₂, ⟨hx₂mem, hx₂ne⟩, hx₂eq⟩ := exists_mem_of_measure_pos hpos₂ heq
  have h1 : a * x₁ + b = c := hx₁eq hx₁mem
  have h2 : a * x₂ + b = c := hx₂eq hx₂mem
  have hdiff : a * (x₁ - x₂) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with rfl | hsub0
  · exact ha0 rfl
  · exact hx₂ne (sub_eq_zero.mp hsub0).symm

/-- Example 3.1 (Gaussian case): under $\eta = \mathcal{N}(0, 1)$, an affine map
$T(x) = a x + b$ is adapted if and only if $a = 0$, or $a = 1$ and $b \ge 0$. -/
theorem isAdaptedMap_affine_gaussian (a b : ℝ) :
    IsAdaptedMap (gaussianReal 0 1) (fun x : ℝ ↦ a * x + b) ↔ a = 0 ∨ (a = 1 ∧ 0 ≤ b) := by
  have hm : Measurable (fun x : ℝ ↦ a * x + b) :=
    (measurable_const.mul measurable_id).add measurable_const
  rw [isAdaptedMap_iff_or (gaussianReal 0 1) hm]
  constructor
  · rintro (hae | ⟨t₀, _, heq⟩)
    · have ha1 : a = 1 := by
        rcases lt_trichotomy a 1 with ha_lt | rfl | ha_gt
        · exfalso
          set x₀ : ℝ := b / (1 - a) + 1
          have h1a : 0 < 1 - a := sub_pos.mpr ha_lt
          have hx₀ : a * x₀ + b < x₀ := by
            have hmul : b < (1 - a) * x₀ := by
              dsimp only [x₀]
              rw [mul_add, mul_div_cancel₀ _ h1a.ne', mul_one]
              linarith
            linarith
          obtain ⟨x, hxmem, hx⟩ := exists_mem_of_measure_pos
            (gaussianReal_Ioo_pos (lt_add_one x₀)) hae
          have hstep : (1 - a) * x₀ < (1 - a) * x := mul_lt_mul_of_pos_left hxmem.1 h1a
          linarith
        · rfl
        · exfalso
          set x₀ : ℝ := b / (1 - a) - 1
          have ha1 : 0 < a - 1 := sub_pos.mpr ha_gt
          have hx₀ : a * x₀ + b < x₀ := by
            have hneg : 1 - a < 0 := sub_neg.mpr ha_gt
            have hmul : (1 - a) * x₀ > b := by
              dsimp only [x₀]
              rw [mul_sub, mul_div_cancel₀ _ hneg.ne, mul_one]
              linarith
            linarith
          obtain ⟨x, hxmem, hx⟩ := exists_mem_of_measure_pos
            (gaussianReal_Ioo_pos (sub_one_lt x₀)) hae
          have hstep : (a - 1) * x < (a - 1) * x₀ := mul_lt_mul_of_pos_left hxmem.2 ha1
          linarith
      refine Or.inr ⟨ha1, ?_⟩
      obtain ⟨x, hx⟩ := hae.exists
      rw [ha1] at hx
      linarith
    · refine Or.inl ?_
      have _ : NullSingletonClass (gaussianReal 0 1) :=
        nullSingletonClass_gaussianReal one_ne_zero
      refine eq_zero_of_affine_ae_eq_on_Ioo a b t₀ (gaussianReal_Ioo_pos (lt_add_one t₀)) ?_
      filter_upwards [heq] with x hx hmem
      exact hx hmem.1
  · rintro (rfl | ⟨rfl, hb⟩)
    · refine Or.inr ⟨b, Eventually.of_forall fun x hx ↦ ?_, Eventually.of_forall fun x _ ↦ ?_⟩
      · simpa using hx
      · simp
    · refine Or.inl (Eventually.of_forall fun x ↦ ?_)
      linarith

/-- Example 3.1 (exponential case): under $\eta = \mathcal{E}(1)$, an affine map
$T(x) = a x + b$ is adapted if and only if $a = 0$, or $a \ge 1$ and $b \ge 0$. -/
theorem isAdaptedMap_affine_exp (a b : ℝ) :
    IsAdaptedMap (expMeasure 1) (fun x : ℝ ↦ a * x + b) ↔ a = 0 ∨ (1 ≤ a ∧ 0 ≤ b) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hm : Measurable (fun x : ℝ ↦ a * x + b) :=
    (measurable_const.mul measurable_id).add measurable_const
  rw [isAdaptedMap_iff_or (expMeasure 1) hm]
  constructor
  · rintro (hae | ⟨t₀, _, heq⟩)
    · have ha_ge : 1 ≤ a := by
        by_contra hlt1
        rw [not_le] at hlt1
        set x₀ : ℝ := max 1 (|b| / (1 - a) + 1)
        have h1a : 0 < 1 - a := sub_pos.mpr hlt1
        have hx₀ : a * x₀ + b < x₀ := by
          have hmul : (1 - a) * (|b| / (1 - a) + 1) ≤ (1 - a) * x₀ :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) h1a.le
          rw [mul_add, mul_div_cancel₀ _ h1a.ne', mul_one] at hmul
          have hring : (1 - a) * x₀ = x₀ - a * x₀ := by ring
          rw [hring] at hmul
          have h1 : b + (1 - a) ≤ x₀ - a * x₀ :=
            (add_le_add_left (le_abs_self b) (1 - a)).trans hmul
          linarith
        obtain ⟨x, hgt, hx⟩ := exists_mem_of_measure_pos (expMeasure_one_Ioi_pos x₀) hae
        have hstep : (1 - a) * x₀ < (1 - a) * x := mul_lt_mul_of_pos_left hgt h1a
        linarith
      refine Or.inr ⟨ha_ge, ?_⟩
      by_contra hb_neg
      rw [not_le] at hb_neg
      have ha_pos : 0 < a := zero_lt_one.trans_le ha_ge
      set δ : ℝ := (-b) / (2 * a)
      have hδ_pos : 0 < δ := div_pos (neg_pos.mpr hb_neg) (by positivity)
      obtain ⟨x, hxmem, hx⟩ := exists_mem_of_measure_pos (expMeasure_one_Ioo_pos le_rfl hδ_pos) hae
      have hmul : a * x < a * δ := mul_lt_mul_of_pos_left hxmem.2 ha_pos
      have haδ : a * δ = (-b) / 2 := by
        dsimp only [δ]
        field_simp [ha_pos.ne']
      linarith [hxmem.1]
    · refine Or.inl ?_
      set u : ℝ := max 0 t₀
      refine eq_zero_of_affine_ae_eq_on_Ioo a b t₀
        (expMeasure_one_Ioo_pos (le_max_left 0 t₀) (lt_add_one u)) ?_
      filter_upwards [heq] with x hx hmem
      exact hx ((le_max_right 0 t₀).trans_lt hmem.1)
  · rintro (rfl | ⟨ha, hb⟩)
    · refine Or.inr ⟨b, Eventually.of_forall fun x hx ↦ ?_, Eventually.of_forall fun x _ ↦ ?_⟩
      · simpa using hx
      · simp
    · refine Or.inl ?_
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
      have hax : x ≤ a * x := by
        calc x = 1 * x := (one_mul x).symm
          _ ≤ a * x := mul_le_mul_of_nonneg_right ha hx.le
      linarith

end ExamplesAndCorollaries

end Papers.arxiv_2208_02581
