module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Aydin, Nazim I. Mahmudov, "The
   $\mu$-neutral fractional multi-delayed differential equations", arXiv:2206.10002,
   https://arxiv.org/abs/2206.10002. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10002.VariationOfConstants
public import Papers.arxiv_2206_10002.SystemDefs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Repaired Variation-of-Constants Formula and Kernel Solution Definitions (Section 2.2)

Formalizes the repaired positive forms of the Section 2.2 solution definitions and kernel
identities from Mustafa Aydin and Nazim I. Mahmudov, *The $\mu$-neutral fractional multi-delayed
differential equations* (`arXiv:2206.10002v1`, `main.tex`, lines
305–463):

- `constHistoryKernelSol`: initial-value kernel trajectory
  $[\mathcal{X}_\mu^{\alpha,1}(t,0)
  - \sum_{m=1}^d \mathcal{X}_\mu^{\alpha,1}(t,r_m) A_m]\varphi(0)$
  extended by $\varphi(t)$ on $(-\infty, 0]$ (repaired **Corollary 5**, `main.tex:305-311`).
- `historyForcing` & `homHistoryKernelSol`: homogeneous multi-delay history representation
  combining `constHistoryKernelSol` with
  $\sum_{m=1}^d \int_{-r_m}^0 \mathcal{X}_\mu^{\alpha,\alpha}(t, s+r_m)
  [F_m \varphi(s) + A_m ({}_{(-r_m)^+}^C \beth_\mu^\alpha \varphi)(s)]\,d\mu(s)$
  (repaired **Theorem 8**, `main.tex:410-416`).
- `variationOfConstantsSol`: full three-term variation-of-constants representation
  (repaired **Corollary 9**, `main.tex:456-463`).
- `homHistoryKernelSol_eq_constHistory_add_inhom` & `inhomNeutralSol_series_pos`:
  change-of-variables and outer series expansion identities used in `RepresentationTheorems.lean`
  to establish **Theorem 7**, **Theorem 8**, **Corollary 5**, and **Corollary 9**.
-/

namespace Papers.arxiv_2206_10002

public section

open Filter FractionalCalculus MeasureTheory Set
open scoped ContDiff Topology

section KernelRepresentations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Initial-value kernel trajectory
$[\mathcal{X}_\mu^{\alpha,1}(t,0) - \sum_{m=1}^d \mathcal{X}_\mu^{\alpha,1}(t,r_m) A_m]\varphi(0)$
for $t > 0$, extended by $\varphi(t)$ on $(-\infty, 0]$ (repaired **Corollary 5**,
`main.tex:305-311`). -/
@[expose] noncomputable def constHistoryKernelSol {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ : ℝ → E)
    (t : ℝ) : E :=
  if t ≤ 0 then φ t else
    (delayedMittagLeffler A B F r μ α 1 t 0 -
      ∑ m : Fin d, delayedMittagLeffler A B F r μ α 1 t (r m) * A m) (φ 0)

omit [CompleteSpace E] in
lemma constHistoryKernelSol_def {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ : ℝ → E) (t : ℝ) :
    constHistoryKernelSol A B F r μ α φ t =
      if t ≤ 0 then φ t else
        (delayedMittagLeffler A B F r μ α 1 t 0 -
          ∑ m : Fin d, delayedMittagLeffler A B F r μ α 1 t (r m) * A m) (φ 0) := rfl

/-- Equivalent forcing function $u \mapsto \sum_{m=1}^d \mathbf{1}_{u < r_m}
[F_m \varphi(u - r_m) + A_m ({}_{(-r_m)^+}^C \beth_\mu^\alpha \varphi)(u - r_m)]$ on $(0, \infty)$
representing the multi-delay initial-history integral under $u = s + r_m$. -/
@[expose] noncomputable def historyForcing {d : ℕ} (A : Fin d → (E →L[ℝ] E))
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ : ℝ → E)
    (u : ℝ) : E :=
  ∑ m : Fin d, if u < r m then
    F m (φ (u - r m)) + A m (psiCaputoDeriv α (-r m) μ φ (u - r m))
  else 0

omit [CompleteSpace E] in
lemma historyForcing_def {d : ℕ} (A : Fin d → (E →L[ℝ] E))
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ : ℝ → E) (u : ℝ) :
    historyForcing A F r μ α φ u =
      ∑ m : Fin d, if u < r m then
        F m (φ (u - r m)) + A m (psiCaputoDeriv α (-r m) μ φ (u - r m))
      else 0 := rfl

/-- Homogeneous solution representation from **Theorem 8** (`\label{thmessential2}`,
`main.tex:410-416`), repaired with the $\varphi(0)$ initial-value term `constHistoryKernelSol`
and left-endpoint $\mu$-Caputo anchor $-r_m$:
$$w(t) = \left[\mathcal{X}_\mu^{\alpha,1}(t,0)
  - \sum_{m=1}^d \mathcal{X}_\mu^{\alpha,1}(t,r_m) A_m\right]\varphi(0)
  + \sum_{m=1}^d \int_{-r_m}^0 \mathcal{X}_\mu^{\alpha,\alpha}(t, s+r_m)
    \left[F_m \varphi(s) + A_m ({}_{(-r_m)^+}^C \beth_\mu^\alpha \varphi)(s)\right] d\mu(s)$$
for $t > 0$, extended by $\varphi(t)$ on $(-\infty, 0]$. -/
@[expose] noncomputable def homHistoryKernelSol {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ : ℝ → E)
    (t : ℝ) : E :=
  constHistoryKernelSol A B F r μ α φ t +
    if t ≤ 0 then 0 else
      ∑ m : Fin d, ∫ s in Ioo (-r m) 0,
        deriv μ s • (delayedMittagLeffler A B F r μ α α t (s + r m)
          (F m (φ s) + A m (psiCaputoDeriv α (-r m) μ φ s)))

omit [CompleteSpace E] in
lemma homHistoryKernelSol_def {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ : ℝ → E) (t : ℝ) :
    homHistoryKernelSol A B F r μ α φ t =
      constHistoryKernelSol A B F r μ α φ t +
        if t ≤ 0 then 0 else
          ∑ m : Fin d, ∫ s in Ioo (-r m) 0,
            deriv μ s • (delayedMittagLeffler A B F r μ α α t (s + r m)
              (F m (φ s) + A m (psiCaputoDeriv α (-r m) μ φ s))) := rfl

/-- Full three-term variation-of-constants solution formula from **Corollary 9** (`\label{soncor}`,
`main.tex:456-463`): sum of the homogeneous history representation `homHistoryKernelSol` and the
inhomogeneous zero-history $\mu$-Volterra integral `inhomNeutralSol`. -/
@[expose]
noncomputable def variationOfConstantsSol {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ g : ℝ → E)
    (t : ℝ) : E :=
  homHistoryKernelSol A B F r μ α φ t + inhomNeutralSol A B F r μ α g t

omit [CompleteSpace E] in
lemma variationOfConstantsSol_def {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ g : ℝ → E) (t : ℝ) :
    variationOfConstantsSol A B F r μ α φ g t =
      homHistoryKernelSol A B F r μ α φ t + inhomNeutralSol A B F r μ α g t := rfl

omit [CompleteSpace E] in
@[simp] theorem constHistoryKernelSol_of_nonpos {d : ℕ} (A : Fin d → (E →L[ℝ] E))
    (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ : ℝ → E)
    {t : ℝ} (ht : t ≤ 0) : constHistoryKernelSol A B F r μ α φ t = φ t :=
  ite_eq_left ht

omit [CompleteSpace E] in
@[simp] theorem inhomNeutralSol_of_nonpos {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (g : ℝ → E)
    {t : ℝ} (ht : t ≤ 0) : inhomNeutralSol A B F r μ α g t = 0 :=
  ite_eq_left ht

omit [CompleteSpace E] in
@[simp] theorem homHistoryKernelSol_of_nonpos {d : ℕ} (A : Fin d → (E →L[ℝ] E))
    (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ : ℝ → E)
    {t : ℝ} (ht : t ≤ 0) : homHistoryKernelSol A B F r μ α φ t = φ t := by
  simp [homHistoryKernelSol, ht]

omit [CompleteSpace E] in
@[simp] theorem variationOfConstantsSol_of_nonpos {d : ℕ} (A : Fin d → (E →L[ℝ] E))
    (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (φ g : ℝ → E)
    {t : ℝ} (ht : t ≤ 0) : variationOfConstantsSol A B F r μ α φ g t = φ t := by
  simp [variationOfConstantsSol, ht]

private lemma integrableOn_finset_sum_loc {ι α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] (s : Finset ι) {f : ι → α → F} {t : Set α}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_loc {ι α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {f : ι → α → F} {t : Set α}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t μ) :
    (∫ x in t, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x in t, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_loc s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma aestronglyMeasurable_delayedMittagLeffler_Ioo {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (hα0 : 0 < α) (_hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    AEStronglyMeasurable (fun s ↦ delayedMittagLeffler A B F r μ α α t s)
      (volume.restrict (Ioo 0 t)) := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  simp_rw [delayedMittagLeffler_def]
  let part : ℕ → ℝ → (E →L[ℝ] E) := fun N s ↦
    ∑ k ∈ Finset.range N, ∑ ι ∈ delayBox r T, delayedMittagLefflerTerm A B F r μ α α t s k ι
  have hmeas_p : ∀ N : ℕ, AEStronglyMeasurable (part N) (volume.restrict (Ioo 0 t)) := by
    intro N
    refine Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
      Finset.aestronglyMeasurable_fun_sum (delayBox r T) fun ι _ ↦ ?_
    have hcont : ContinuousOn (fun s ↦
        ((μ t - μ (s + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
          Real.Gamma ((k : ℝ) * α + α)) • delayedMatrixCoeff A B F (k + 1) ι)
        (Ioo 0 (t - delaySum r ι)) := by
      have hbase : ContinuousOn (fun s : ℝ ↦ μ t - μ (s + delaySum r ι))
          (Ioo 0 (t - delaySum r ι)) :=
        continuousOn_const.sub (hμ.continuousOn.comp
          (continuous_id.add continuous_const :
            Continuous (fun s : ℝ ↦ s + delaySum r ι)).continuousOn
          fun s hs ↦ ⟨add_nonneg hs.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι),
            by linarith [hs.2, htT]⟩)
      have hrpow : ContinuousOn (fun s : ℝ ↦
          ((μ t - μ (s + delaySum r ι)) ^ ((k : ℝ) * α + α - 1)) /
            Real.Gamma ((k : ℝ) * α + α)) (Ioo 0 (t - delaySum r ι)) :=
        (hbase.rpow_const fun s hs ↦ Or.inl (sub_ne_zero.mpr (hμ.strictMonoOn
          ⟨add_nonneg hs.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι),
            by linarith [hs.2, htT]⟩ ⟨ht0.le, htT⟩ (by linarith [hs.2])).ne')).div_const _
      exact hrpow.smul continuousOn_const
    refine (((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      (hcont.aestronglyMeasurable measurableSet_Ioo) :
      AEStronglyMeasurable ((Ioo 0 (t - delaySum r ι)).indicator _) volume).restrict).congr ?_
    have hne : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) t), s ≠ t - delaySum r ι :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with s hs hs_ne
    rw [delayedMittagLefflerTerm_def]
    by_cases hlt : s < t - delaySum r ι
    · rw [indicator_of_mem (s := Ioo 0 (t - delaySum r ι)) ⟨hs.1, hlt⟩, ite_eq_left (by linarith)]
    · rw [indicator_of_notMem (s := Ioo 0 (t - delaySum r ι)) fun h ↦ hlt h.2,
        ite_eq_right (fun hle : s + delaySum r ι ≤ t ↦ hs_ne (by linarith))]
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_p ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  simp only [ht0.le, hs.1.le, and_self, ↓reduceIte]
  have hsum_k : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
      delayedMittagLefflerTerm A B F r μ α α t s k ι := by
    have h1 := summable_norm_delayedMittagLefflerTerm_coord A B F (fun m ↦ (hr m).le)
      hα0 ht0.le hs.1.le
      (hμ_mono.mono (Icc_subset_Icc_right (max_le htT (hs.2.le.trans htT)))) (β := α)
    exact Summable.of_norm_bounded (summable_sum fun ι _ ↦ h1 ι) fun _ ↦ norm_sum_le _ _
  have heq_box : (∑' k : ℕ, ∑ ι ∈ delayBox r (t - s),
      delayedMittagLefflerTerm A B F r μ α α t s k ι) =
      ∑' k : ℕ, ∑ ι ∈ delayBox r T,
        delayedMittagLefflerTerm A B F r μ α α t s k ι := by
    refine tsum_congr fun k ↦ Finset.sum_subset
      (delayBox_subset_of_le (fun m ↦ (hr m).le) (sub_le_self t hs.1.le |>.trans htT))
      fun ι _ hnot ↦ delayedMittagLefflerTerm_eq_zero_of_lt A B F r μ α α
        (t := t) (s := s) (k := k) (ι := ι)
        (by have h := (mem_delayBox_iff hr).not.mp hnot; linarith [hs.2])
  rw [heq_box]; exact hsum_k.hasSum.tendsto_sum_nat

private lemma integrableOn_delayedMittagLeffler_norm_mul_deriv {α T : ℝ} {μ : ℝ → ℝ}
    {d : ℕ} {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (hα0 : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 < r m) {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    IntegrableOn (fun x ↦ ‖delayedMittagLeffler A B F r μ α α t x‖ * deriv μ x) (Ioo 0 t) := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  obtain ⟨C₀, hC₀, hbound⟩ := norm_delayedMittagLeffler_le A B F hr hα0 hα0 hT hμ_mono
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hT) hμ.continuousOn_deriv
  obtain ⟨s_max, hs_max_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hT) hμ.continuousOn_deriv
  have hm_pos : 0 < deriv μ s_min := hμ.deriv_pos s_min hs_min_mem
  let ratio : ℝ := deriv μ s_max / deriv μ s_min
  have hratio_nn : 0 ≤ ratio := div_nonneg (hμ.deriv_pos s_max hs_max_mem).le hm_pos.le
  let g_ι : (Fin d → ℕ) → ℝ → ℝ := fun ι x ↦
    if x < t - delaySum r ι then
      C₀ * ratio * ((μ t - μ (x + delaySum r ι)) ^ (α - 1) * deriv μ (x + delaySum r ι))
    else 0
  have hint_g : ∀ ι ∈ delayBox r T, IntegrableOn (g_ι ι) (Ioo 0 t) := by
    intro ι _
    have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
    by_cases hct : delaySum r ι < t
    · have hsplit : Ioo 0 t = Ioo 0 (t - delaySum r ι) ∪ Ico (t - delaySum r ι) t := by
        ext s; simp only [mem_Ioo, mem_union, mem_Ico]; constructor
        · rintro ⟨h0, hxt⟩; rcases lt_or_ge s (t - delaySum r ι) with hlt | hge
          · exact Or.inl ⟨h0, hlt⟩
          · exact Or.inr ⟨hge, hxt⟩
        · rintro (⟨h0, hlt⟩ | ⟨hge, hxt⟩)
          · exact ⟨h0, by linarith⟩
          · exact ⟨by linarith, hxt⟩
      have hψ_shift : IsFractionalScale (fun x ↦ μ (x + delaySum r ι)) 0 (t - delaySum r ι) := by
        refine ⟨fun x hx ↦
            (hμ.differentiableAt ⟨by linarith [hx.1], by linarith [hx.2, htT]⟩).comp
            x (differentiableAt_id.add_const _), ?_, fun x hx ↦ ?_⟩
        · have hder : deriv (fun x ↦ μ (x + delaySum r ι)) =
              fun x ↦ deriv μ (x + delaySum r ι) :=
            funext fun x ↦ deriv_comp_add_const μ (delaySum r ι) x
          rw [hder]
          exact hμ.continuousOn_deriv.comp (continuous_id.add continuous_const).continuousOn
            fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2, htT]⟩
        · rw [deriv_comp_add_const]
          exact hμ.deriv_pos _ ⟨by linarith [hx.1], by linarith [hx.2, htT]⟩
      have hci := psiRiemannLiouvilleIntegrable_of_continuousOn (E := ℝ) hα0 hψ_shift
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 (t - delaySum r ι)))
      rw [psiRiemannLiouvilleIntegrable_iff] at hci
      have hleft : IntegrableOn (g_ι ι) (Ioo 0 (t - delaySum r ι)) := by
        refine IntegrableOn.congr_fun ((hci.mul_const (Real.Gamma α)).const_mul (C₀ * ratio))
          (fun s hs ↦ ?_) measurableSet_Ioo
        simp only [g_ι, ite_eq_left hs.2, sub_add_cancel, deriv_comp_add_const,
          smul_eq_mul, mul_one]
        have hG_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
        field_simp [hG_ne]
      rw [hsplit]
      refine IntegrableOn.union hleft ?_
      refine (integrableOn_zero (μ := volume) (s := Ico (t - delaySum r ι) t)).congr_fun
        (fun s hs ↦ ?_) measurableSet_Ico
      simp [g_ι, not_lt.mpr hs.1]
    · refine (integrableOn_zero (μ := volume) (s := Ioo 0 t)).congr_fun (fun s hs ↦ ?_)
        measurableSet_Ioo
      simp only [g_ι, ite_eq_right (show ¬ s < t - delaySum r ι by linarith [hs.1, not_lt.mp hct])]
  have hmeas_ml := aestronglyMeasurable_delayedMittagLeffler_Ioo A B F hα0 hT hμ hr ht0 htT
  refine (integrableOn_finset_sum_loc (delayBox r T) hint_g).mono'
    (hmeas_ml.norm.mul ((hμ.continuousOn_deriv.mono (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc_right htT))).aestronglyMeasurable measurableSet_Ioo)) ?_
  have hae_no_lat : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) t),
      ∀ ι ∈ delayBox r T, s ≠ t - delaySum r ι := by
    simp_rw [← Finset.mem_coe]
    rw [ae_ball_iff (delayBox r T).countable_toSet]
    exact fun _ _ ↦ ae_restrict_of_ae (ae_iff.mpr (by simp))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_no_lat] with x hx hno_lat
  have hder_nn := (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans htT⟩).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hder_nn)]
  calc ‖delayedMittagLeffler A B F r μ α α t x‖ * deriv μ x
      ≤ (C₀ * ∑ ι ∈ delayBox r (t - x),
          if 0 < μ t - μ (x + delaySum r ι) then (μ t - μ (x + delaySum r ι)) ^ (α - 1) else 1) *
        deriv μ x := mul_le_mul_of_nonneg_right (hbound x t hx.1.le hx.2.le htT) hder_nn
    _ ≤ ∑ ι ∈ delayBox r T, g_ι ι x := by
        rw [Finset.mul_sum, Finset.sum_mul]
        have hsub := delayBox_subset_of_le (fun m ↦ (hr m).le) (sub_le_self t hx.1.le |>.trans htT)
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ι _ _ ↦ by
          dsimp only [g_ι]; split_ifs with hlt
          · have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
            exact mul_nonneg (mul_nonneg hC₀ hratio_nn) (mul_nonneg
              (Real.rpow_nonneg (sub_nonneg.mpr (hμ_mono ⟨by linarith [hx.1, hc0],
                by linarith [hlt, htT]⟩ ⟨ht0.le, htT⟩ (by linarith))) _)
              (hμ.deriv_pos _ ⟨by linarith [hx.1, hc0], by linarith [hlt, htT]⟩).le)
          · exact le_rfl).trans' (Finset.sum_le_sum fun ι hι ↦ ?_)
        have hle_ts : x + delaySum r ι ≤ t := le_sub_iff_add_le'.mp ((mem_delayBox_iff hr).mp hι)
        have hne_ts : x ≠ t - delaySum r ι := hno_lat ι (hsub hι)
        have hlt_ts : x + delaySum r ι < t := lt_of_le_of_ne hle_ts fun heq ↦ hne_ts (by linarith)
        have hδ_pos : 0 < μ t - μ (x + delaySum r ι) := sub_pos.mpr
          (hμ.strictMonoOn ⟨add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι),
            hlt_ts.le.trans htT⟩ ⟨ht0.le, htT⟩ hlt_ts)
        dsimp only [g_ι]
        rw [ite_eq_left hδ_pos, ite_eq_left (by linarith : x < t - delaySum r ι)]
        have hder_b : deriv μ x ≤ ratio * deriv μ (x + delaySum r ι) := by
          have h1 : deriv μ x ≤ deriv μ s_max := hs_max ⟨hx.1.le, hx.2.le.trans htT⟩
          have h2 : deriv μ s_min ≤ deriv μ (x + delaySum r ι) :=
            hs_min ⟨add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι), hlt_ts.le.trans htT⟩
          dsimp only [ratio]; rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]; nlinarith
        calc C₀ * (μ t - μ (x + delaySum r ι)) ^ (α - 1) * deriv μ x
            = (C₀ * (μ t - μ (x + delaySum r ι)) ^ (α - 1)) * deriv μ x := by ring
          _ ≤ (C₀ * (μ t - μ (x + delaySum r ι)) ^ (α - 1)) *
                (ratio * deriv μ (x + delaySum r ι)) :=
              mul_le_mul_of_nonneg_left hder_b
                (mul_nonneg hC₀ (Real.rpow_nonneg hδ_pos.le _))
          _ = C₀ * ratio * ((μ t - μ (x + delaySum r ι)) ^ (α - 1) * deriv μ (x + delaySum r ι)) :=
              by ring

private lemma integrableOn_inhom_ker_smul {α T Mh : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {h : ℝ → E}
    (hα0 : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 T)))
    (hh_bound : ∀ x ∈ Ioo 0 T, ‖h x‖ ≤ Mh) {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    IntegrableOn (fun x ↦ deriv μ x • (delayedMittagLeffler A B F r μ α α t x (h x)))
      (Ioo 0 t) := by
  have hint_ker := integrableOn_delayedMittagLeffler_norm_mul_deriv A B F hα0 hT hμ hr ht0 htT
  have hmeas_ml := aestronglyMeasurable_delayedMittagLeffler_Ioo A B F hα0 hT hμ hr ht0 htT
  have hmeas_eval : AEStronglyMeasurable
      (fun x ↦ delayedMittagLeffler A B F r μ α α t x (h x)) (volume.restrict (Ioo 0 t)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable
      (hmeas_ml.prodMk (hh_meas.mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right htT) le_rfl)))
  have hmeas_all : AEStronglyMeasurable
      (fun x ↦ deriv μ x • (delayedMittagLeffler A B F r μ α α t x (h x)))
      (volume.restrict (Ioo 0 t)) :=
    ((hμ.continuousOn_deriv.mono (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc_right htT))).aestronglyMeasurable measurableSet_Ioo).smul hmeas_eval
  refine (hint_ker.mul_const (max 0 Mh)).mono' hmeas_all ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hder_nn := (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans htT⟩).le
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hder_nn]
  have h1 := (delayedMittagLeffler A B F r μ α α t x).le_opNorm (h x)
  have h2 := (hh_bound x ⟨hx.1, hx.2.trans_le htT⟩).trans (le_max_right 0 Mh)
  have h3 := norm_nonneg (delayedMittagLeffler A B F r μ α α t x)
  calc deriv μ x * ‖delayedMittagLeffler A B F r μ α α t x (h x)‖
      ≤ deriv μ x * (‖delayedMittagLeffler A B F r μ α α t x‖ * ‖h x‖) :=
        mul_le_mul_of_nonneg_left h1 hder_nn
    _ ≤ deriv μ x * (‖delayedMittagLeffler A B F r μ α α t x‖ * max 0 Mh) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h3) hder_nn
    _ = (‖delayedMittagLeffler A B F r μ α α t x‖ * deriv μ x) * max 0 Mh := by ring

/-- Uniform norm bound on `[-r, T]` for `inhomNeutralSol A B F r μ α h` when `h` is
`AEStronglyMeasurable` and bounded by `Mh` on `(0, T)`. -/
theorem norm_inhomNeutralSol_le {α T Mh : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {h : ℝ → E}
    (hα0 : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 T)))
    (hh_bound : ∀ x ∈ Ioo 0 T, ‖h x‖ ≤ Mh) :
    ∃ Mw ≥ 0, ∀ t ∈ Icc (-delayRadius r) T, ‖inhomNeutralSol A B F r μ α h t‖ ≤ Mw := by
  obtain ⟨C, hC, hker⟩ := norm_psiIntegral_delayedMittagLeffler_le A B F hr hα0 hα0 hT hμ
  have hΔ : 0 ≤ μ T - μ 0 :=
    sub_nonneg.mpr (hμ.strictMonoOn.monotoneOn (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)
  let Mw := C * (μ T - μ 0) ^ α * max 0 Mh
  refine ⟨Mw, mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hΔ _)) (le_max_left 0 Mh), fun t ht ↦ ?_⟩
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [inhomNeutralSol_of_nonpos A B F r μ α h ht0, norm_zero]
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hΔ _)) (le_max_left 0 Mh)
  · rw [inhomNeutralSol_def, ite_eq_right (not_le.mpr ht0)]
    have hint_k := integrableOn_delayedMittagLeffler_norm_mul_deriv A B F hα0 hT hμ hr ht0 ht.2
    have hint_f := integrableOn_inhom_ker_smul A B F hα0 hT hμ hr hh_meas hh_bound ht0 ht.2
    have hμ_le : (μ t - μ 0) ^ α ≤ (μ T - μ 0) ^ α :=
      Real.rpow_le_rpow (sub_nonneg.mpr (hμ.strictMonoOn.monotoneOn
        (left_mem_Icc.mpr hT) ⟨ht0.le, ht.2⟩ ht0.le))
        (sub_le_sub_right (hμ.strictMonoOn.monotoneOn
          ⟨ht0.le, ht.2⟩ (right_mem_Icc.mpr hT) ht.2) _) hα0.le
    calc ‖∫ x in Ioo 0 t, deriv μ x • delayedMittagLeffler A B F r μ α α t x (h x)‖
        ≤ ∫ x in Ioo 0 t, ‖deriv μ x • delayedMittagLeffler A B F r μ α α t x (h x)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioo 0 t,
            (‖delayedMittagLeffler A B F r μ α α t x‖ * deriv μ x) * max 0 Mh := by
          refine setIntegral_mono_on hint_f.norm (hint_k.mul_const _)
            measurableSet_Ioo fun x hx ↦ ?_
          have hder_nn := (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans ht.2⟩).le
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hder_nn]
          have h1 := (delayedMittagLeffler A B F r μ α α t x).le_opNorm (h x)
          have h2 := (hh_bound x ⟨hx.1, hx.2.trans_le ht.2⟩).trans (le_max_right 0 Mh)
          have h3 := norm_nonneg (delayedMittagLeffler A B F r μ α α t x)
          calc deriv μ x * ‖delayedMittagLeffler A B F r μ α α t x (h x)‖
              ≤ deriv μ x * (‖delayedMittagLeffler A B F r μ α α t x‖ * ‖h x‖) :=
                mul_le_mul_of_nonneg_left h1 hder_nn
            _ ≤ deriv μ x * (‖delayedMittagLeffler A B F r μ α α t x‖ * max 0 Mh) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h3) hder_nn
            _ = (‖delayedMittagLeffler A B F r μ α α t x‖ * deriv μ x) * max 0 Mh := by ring
      _ = (∫ x in Ioo 0 t, ‖delayedMittagLeffler A B F r μ α α t x‖ * deriv μ x) * max 0 Mh :=
          integral_mul_const _ _
      _ ≤ (C * (μ t - μ 0) ^ α) * max 0 Mh :=
          mul_le_mul_of_nonneg_right (hker t ⟨ht0.le, ht.2⟩) (le_max_left 0 Mh)
      _ ≤ Mw := by dsimp only [Mw]; gcongr

omit [CompleteSpace E] in
/-- Continuity of each branch of `historyForcing` on `[-r_m, 0]`, together with
`AEStronglyMeasurable` and uniform boundedness of `historyForcing A F r μ α φ` on `(0, T)`. -/
theorem historyForcing_continuousOn_and_bounded {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (F : Fin d → (E →L[ℝ] E)) {φ : ℝ → E}
    (hα1 : α < 1) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m) (hφ : ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0)) :
    (∀ m : Fin d, ContinuousOn
      (fun s ↦ F m (φ s) + A m (psiCaputoDeriv α (-r m) μ φ s)) (Icc (-r m) 0)) ∧
    AEStronglyMeasurable (historyForcing A F r μ α φ) (volume.restrict (Ioo 0 T)) ∧
    ∃ Mh ≥ 0, ∀ u ∈ Ioo 0 T, ‖historyForcing A F r μ α φ u‖ ≤ Mh := by
  have h1α : 0 < 1 - α := by linarith
  have hcont_m : ∀ m : Fin d, ContinuousOn
      (fun s ↦ F m (φ s) + A m (psiCaputoDeriv α (-r m) μ φ s)) (Icc (-r m) 0) := by
    intro m
    have hsub : Icc (-r m) 0 ⊆ Icc (-delayRadius r) 0 :=
      Icc_subset_Icc_left (neg_le_neg (le_delayRadius r m))
    have hφ_m : ContinuousOn φ (Icc (-r m) 0) := hφ.continuousOn.mono hsub
    have hμ_m : IsFractionalScale μ (-r m) 0 := hμ.isFractionalScale (-r m) 0
    let dφ_w : ℝ → E := derivWithin φ (Icc (-delayRadius r) 0)
    have hdφ_w : ContinuousOn dφ_w (Icc (-r m) 0) :=
      (hφ.continuousOn_derivWithin (uniqueDiffOn_Icc (neg_lt_zero.mpr
        (delayRadius_pos ⟨m, hr m⟩))) le_rfl).mono hsub
    have hinv_cont : ContinuousOn (fun y ↦ (deriv μ y)⁻¹ • dφ_w y) (Icc (-r m) 0) :=
      (hμ_m.continuousOn_deriv.inv₀ fun y hy ↦ hμ_m.deriv_ne_zero hy).smul hdφ_w
    have hcap_cont : ContinuousOn (psiCaputoDeriv α (-r m) μ φ) (Icc (-r m) 0) := by
      have hc := continuousOn_psiRiemannLiouvilleIntegral h1α (neg_nonpos.mpr (hr m).le)
        hμ_m hinv_cont
      refine hc.congr fun s hs ↦ ?_
      rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
      · simp
      · rw [psiCaputoDeriv_def]
        refine psiRiemannLiouvilleIntegral_congr fun y hy ↦ ?_
        dsimp only [dφ_w]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds
          (lt_of_le_of_lt (neg_le_neg (le_delayRadius r m)) hy.1) (hy.2.trans_le hs.2))]
    exact ((F m).continuous.comp_continuousOn hφ_m).add
      ((A m).continuous.comp_continuousOn hcap_cont)
  have hmeas_m : ∀ m : Fin d, AEStronglyMeasurable
      (fun u ↦ if u < r m then
        F m (φ (u - r m)) + A m (psiCaputoDeriv α (-r m) μ φ (u - r m)) else 0)
      (volume.restrict (Ioo 0 T)) := by
    intro m
    have hcont_shift : ContinuousOn
        (fun u ↦ F m (φ (u - r m)) + A m (psiCaputoDeriv α (-r m) μ φ (u - r m)))
        (Ioo 0 (r m)) :=
      (hcont_m m).comp (continuous_id.sub continuous_const).continuousOn
        fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hind_meas : AEStronglyMeasurable
        ((Ioo 0 (r m)).indicator
          (fun u ↦ F m (φ (u - r m)) + A m (psiCaputoDeriv α (-r m) μ φ (u - r m))))
        (volume.restrict (Ioo 0 T)) :=
      ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (hcont_shift.aestronglyMeasurable measurableSet_Ioo) :
        AEStronglyMeasurable ((Ioo 0 (r m)).indicator _) volume).restrict
    refine hind_meas.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    by_cases hlt : u < r m
    · rw [indicator_of_mem (show u ∈ Ioo 0 (r m) from ⟨hu.1, hlt⟩), ite_eq_left hlt]
    · rw [indicator_of_notMem (show u ∉ Ioo 0 (r m) from fun h ↦ hlt h.2), ite_eq_right hlt]
  have hmeas : AEStronglyMeasurable (historyForcing A F r μ α φ) (volume.restrict (Ioo 0 T)) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦ hmeas_m m
  have hex_m : ∀ m : Fin d, ∃ Mm ≥ 0, ∀ s ∈ Icc (-r m) 0,
      ‖F m (φ s) + A m (psiCaputoDeriv α (-r m) μ φ s)‖ ≤ Mm := by
    intro m
    obtain ⟨s₀, _, hmax⟩ := (isCompact_Icc (a := -r m) (b := 0)).exists_isMaxOn
      (nonempty_Icc.mpr (neg_nonpos.mpr (hr m).le)) (hcont_m m).norm
    exact ⟨‖F m (φ s₀) + A m (psiCaputoDeriv α (-r m) μ φ s₀)‖, norm_nonneg _,
      fun s hs ↦ hmax hs⟩
  let Mh : ℝ := ∑ m : Fin d, Classical.choose (hex_m m)
  have hMh : 0 ≤ Mh := Finset.sum_nonneg fun m _ ↦ (Classical.choose_spec (hex_m m)).1
  refine ⟨hcont_m, hmeas, Mh, hMh, fun u hu ↦ ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  split_ifs with hlt
  · exact (Classical.choose_spec (hex_m m)).2 (u - r m)
      ⟨by linarith [hu.1], by linarith⟩
  · rw [norm_zero]; exact (Classical.choose_spec (hex_m m)).1

/-- Change-of-variables equivalence $u = s + r_m$ identifying `homHistoryKernelSol` with
`constHistoryKernelSol + inhomNeutralSol ... (historyForcing ...)` for affine scales $\mu$. -/
theorem homHistoryKernelSol_eq_constHistory_add_inhom {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {φ : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m) (hφ : ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    homHistoryKernelSol A B F r μ α φ t =
      constHistoryKernelSol A B F r μ α φ t +
        inhomNeutralSol A B F r μ α (historyForcing A F r μ α φ) t := by
  have hμ_scale : IsFractionalScale μ 0 T := hμ.isFractionalScale 0 T
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [homHistoryKernelSol]
  · obtain ⟨hcont_m, _, _, _, _⟩ :=
      historyForcing_continuousOn_and_bounded A F (T := T) hα1 hμ hr hφ
    obtain ⟨c, c₀, _, hμ_eq⟩ := hμ
    have hμ_der : ∀ x : ℝ, deriv μ x = c := fun x ↦ by
      have heq : μ = fun y ↦ c * y + c₀ := funext hμ_eq
      rw [heq]; simp
    rw [homHistoryKernelSol, inhomNeutralSol_def, ite_eq_right (not_le.mpr ht0),
      ite_eq_right (not_le.mpr ht0)]
    congr 1
    let h_m : Fin d → ℝ → E := fun m u ↦
      if u < r m then F m (φ (u - r m)) + A m (psiCaputoDeriv α (-r m) μ φ (u - r m)) else 0
    have hint_m : ∀ m : Fin d, IntegrableOn
        (fun u ↦ deriv μ u • (delayedMittagLeffler A B F r μ α α t u (h_m m u))) (Ioo 0 t) := by
      intro m
      obtain ⟨s₀, _, hmax⟩ := (isCompact_Icc (a := -r m) (b := 0)).exists_isMaxOn
        (nonempty_Icc.mpr (neg_nonpos.mpr (hr m).le)) (hcont_m m).norm
      have hmeas_m : AEStronglyMeasurable (h_m m) (volume.restrict (Ioo 0 T)) := by
        have hcont_s : ContinuousOn
            (fun u ↦ F m (φ (u - r m)) + A m (psiCaputoDeriv α (-r m) μ φ (u - r m)))
            (Ioo 0 (r m)) :=
          (hcont_m m).comp (continuous_id.sub continuous_const).continuousOn
            fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
        refine (((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
          (hcont_s.aestronglyMeasurable measurableSet_Ioo) :
          AEStronglyMeasurable ((Ioo 0 (r m)).indicator _) volume).restrict).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        by_cases hlt : u < r m
        · rw [indicator_of_mem (show u ∈ Ioo 0 (r m) from ⟨hu.1, hlt⟩)]; simp [h_m, hlt]
        · rw [indicator_of_notMem (show u ∉ Ioo 0 (r m) from fun h ↦ hlt h.2)]; simp [h_m, hlt]
      refine integrableOn_inhom_ker_smul (Mh := ‖F m (φ s₀) + A m (psiCaputoDeriv α (-r m) μ φ s₀)‖)
        A B F hα0 hT hμ_scale hr hmeas_m (fun u hu ↦ ?_) ht0 ht.2
      dsimp only [h_m]; split_ifs with hlt
      · exact hmax ⟨by linarith [hu.1], by linarith⟩
      · rw [norm_zero]; exact norm_nonneg _
    have hcongr_sum : (∫ u in Ioo 0 t,
        deriv μ u • delayedMittagLeffler A B F r μ α α t u (historyForcing A F r μ α φ u)) =
        ∫ u in Ioo 0 t, ∑ m : Fin d,
          deriv μ u • delayedMittagLeffler A B F r μ α α t u (h_m m u) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      simp only [historyForcing, h_m, map_sum, Finset.smul_sum]
    rw [hcongr_sum, setIntegral_finset_sum_loc Finset.univ fun m _ ↦ hint_m m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    let G_m : ℝ → E := fun s ↦
      deriv μ s • delayedMittagLeffler A B F r μ α α t (s + r m)
        (F m (φ s) + A m (psiCaputoDeriv α (-r m) μ φ s))
    have hG_shift : ∀ u : ℝ, deriv μ u • delayedMittagLeffler A B F r μ α α t u
        (F m (φ (u - r m)) + A m (psiCaputoDeriv α (-r m) μ φ (u - r m))) = G_m (u - r m) := by
      intro u; dsimp only [G_m]; rw [hμ_der u, hμ_der (u - r m), sub_add_cancel]
    have hrm_eq : (∫ u in Ioo 0 t,
        deriv μ u • delayedMittagLeffler A B F r μ α α t u (h_m m u)) =
        ∫ u in Ioo 0 (r m), G_m (u - r m) := by
      rcases le_or_gt t (r m) with htr | hrt
      · have hsplit : Ioo 0 (r m) = Ioo 0 t ∪ Ico t (r m) := by
          ext u; simp only [mem_Ioo, mem_union, mem_Ico]; constructor
          · rintro ⟨h0, hur⟩; rcases lt_or_ge u t with hut | htu
            · exact Or.inl ⟨h0, hut⟩
            · exact Or.inr ⟨htu, hur⟩
          · rintro (⟨h0, hut⟩ | ⟨htu, hur⟩)
            · exact ⟨h0, hut.trans_le htr⟩
            · exact ⟨ht0.trans_le htu, hur⟩
        have hint_left : IntegrableOn (fun u ↦ G_m (u - r m)) (Ioo 0 t) :=
          (hint_m m).congr_fun (fun u hu ↦ by
            simp only [h_m, ite_eq_left (hu.2.trans_le htr), hG_shift]) measurableSet_Ioo
        have hint_right : IntegrableOn (fun u ↦ G_m (u - r m)) (Ico t (r m)) := by
          rw [← integrableOn_congr_set_ae Ioo_ae_eq_Ico]
          refine (integrableOn_zero (μ := volume) (s := Ioo t (r m))).congr_fun
            (fun u hu ↦ ?_) measurableSet_Ioo
          dsimp only [G_m]; rw [sub_add_cancel, delayedMittagLeffler_def,
            ite_eq_left ⟨ht0.le, ht0.le.trans hu.1.le⟩,
            delayBox_empty_of_neg r (sub_neg.mpr hu.1)]
          simp only [Finset.sum_empty, tsum_zero, zero_apply, smul_zero]
        rw [hsplit, setIntegral_union
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 t) (h2 : _ ∈ Ico t (r m)) ↦
            not_lt.mpr h2.1 h1.2) measurableSet_Ico hint_left hint_right]
        have hzero_r : ∫ u in Ico t (r m), G_m (u - r m) = 0 := by
          rw [← setIntegral_congr_set Ioo_ae_eq_Ico]
          exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
            dsimp only [G_m]; rw [sub_add_cancel, delayedMittagLeffler_def,
              ite_eq_left ⟨ht0.le, ht0.le.trans hu.1.le⟩,
              delayBox_empty_of_neg r (sub_neg.mpr hu.1)]
            simp only [Finset.sum_empty, tsum_zero, zero_apply, smul_zero]
        rw [hzero_r, add_zero]
        exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          simp only [h_m, ite_eq_left (hu.2.trans_le htr), hG_shift]
      · have hsplit : Ioo 0 t = Ioo 0 (r m) ∪ Ico (r m) t := by
          ext u; simp only [mem_Ioo, mem_union, mem_Ico]; constructor
          · rintro ⟨h0, hut⟩; rcases lt_or_ge u (r m) with hur | hru
            · exact Or.inl ⟨h0, hur⟩
            · exact Or.inr ⟨hru, hut⟩
          · rintro (⟨h0, hur⟩ | ⟨hru, hut⟩)
            · exact ⟨h0, hur.trans hrt⟩
            · exact ⟨(hr m).trans_le hru, hut⟩
        have hint_all := hint_m m
        rw [hsplit] at hint_all
        rw [hsplit, setIntegral_union
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 (r m)) (h2 : _ ∈ Ico (r m) t) ↦
            not_lt.mpr h2.1 h1.2) measurableSet_Ico
          (hint_all.mono_set subset_union_left) (hint_all.mono_set subset_union_right)]
        have hzero_r : ∫ u in Ico (r m) t,
            deriv μ u • delayedMittagLeffler A B F r μ α α t u (h_m m u) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by simp [h_m, not_lt.mpr hu.1]
        rw [hzero_r, add_zero]
        exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          simp only [h_m, ite_eq_left hu.2, hG_shift]
    rw [hrm_eq]
    have hind_shift : (Ioo 0 (r m)).indicator (fun u ↦ G_m (u - r m)) =
        fun u ↦ (Ioo (-r m) 0).indicator G_m (u - r m) := by
      ext u; simp [indicator, mem_Ioo, sub_lt_iff_lt_add, lt_sub_iff_add_lt]
    have h1 : (∫ u in Ioo 0 (r m), G_m (u - r m)) =
        ∫ u, (Ioo (-r m) 0).indicator G_m (u - r m) := by
      rw [← integral_indicator measurableSet_Ioo, hind_shift]
    exact (h1.trans ((MeasureTheory.integral_sub_right_eq_self
      (fun u ↦ (Ioo (-r m) 0).indicator G_m u) (r m)).trans
      (integral_indicator measurableSet_Ioo))).symm

end KernelRepresentations

section RepresentationTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Joint product measurability implies `s ↦ inhomNeutralSol A B F r μ α h (s - δ)` is
`AEStronglyMeasurable` on `(0, T)` for any `δ ≥ 0`. -/
theorem aestronglyMeasurable_inhomNeutralSol_sub {α T Mh : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {h : ℝ → E} (hα0 : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 < r m) (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 T)))
    (hh_bound : ∀ x ∈ Ioo 0 T, ‖h x‖ ≤ Mh) {δ : ℝ} (hδ : 0 ≤ δ) :
    AEStronglyMeasurable (fun s ↦ inhomNeutralSol A B F r μ α h (s - δ))
      (volume.restrict (Ioo 0 T)) := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  let F_δ : ℝ × ℝ → E := fun p ↦
    if δ < p.1 ∧ p.2 < p.1 - δ then
      deriv μ p.2 • delayedMittagLeffler A B F r μ α α (p.1 - δ) p.2 (h p.2)
    else 0
  have heq_int : ∀ s ∈ Ioo 0 T,
      inhomNeutralSol A B F r μ α h (s - δ) = ∫ x in Ioo 0 T, F_δ (s, x) := by
    intro s hs
    rcases le_or_gt s δ with hsδ | hδs
    · rw [inhomNeutralSol_of_nonpos A B F r μ α h (sub_nonpos.mpr hsδ)]
      symm
      exact setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by simp [F_δ, not_lt.mpr hsδ]
    · rw [inhomNeutralSol_def, ite_eq_right (not_le.mpr (sub_pos.mpr hδs))]
      have hsplit : Ioo 0 T = Ioo 0 (s - δ) ∪ Ico (s - δ) T := by
        ext x; simp only [mem_Ioo, mem_union, mem_Ico]; constructor
        · rintro ⟨h0, hxT⟩; rcases lt_or_ge x (s - δ) with hlt | hge
          · exact Or.inl ⟨h0, hlt⟩
          · exact Or.inr ⟨hge, hxT⟩
        · rintro (⟨h0, hlt⟩ | ⟨hge, hxT⟩)
          · exact ⟨h0, by linarith [hs.2]⟩
          · exact ⟨by linarith, hxT⟩
      have hint_l : IntegrableOn (fun x ↦ F_δ (s, x)) (Ioo 0 (s - δ)) := by
        have hint0 := integrableOn_inhom_ker_smul A B F hα0 hT hμ hr hh_meas hh_bound
          (sub_pos.mpr hδs) (by linarith [hs.2])
        refine hint0.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
        dsimp only [F_δ]; rw [ite_eq_left (⟨hδs, hx.2⟩ : δ < s ∧ x < s - δ)]
      have hint_r : IntegrableOn (fun x ↦ F_δ (s, x)) (Ico (s - δ) T) := by
        refine (integrableOn_zero (μ := volume) (s := Ico (s - δ) T)).congr_fun
          (fun x hx ↦ ?_) measurableSet_Ico
        simp [F_δ, not_lt.mpr hx.1]
      rw [hsplit, setIntegral_union
        (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 (s - δ)) (h2 : _ ∈ Ico (s - δ) T) ↦
          not_lt.mpr h2.1 h1.2) measurableSet_Ico hint_l hint_r]
      have hz : ∫ x in Ico (s - δ) T, F_δ (s, x) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [F_δ, not_lt.mpr hx.1]
      rw [hz, add_zero]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      dsimp only [F_δ]; rw [ite_eq_left (⟨hδs, hx.2⟩ : δ < s ∧ x < s - δ)]
  have hF_prod_meas : AEStronglyMeasurable F_δ
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
    let part_p : ℕ → ℝ × ℝ → E := fun N p ↦
      ∑ k ∈ Finset.range N, ∑ ι ∈ delayBox r T,
        if δ < p.1 ∧ p.2 + delaySum r ι < p.1 - δ then
          (((μ (p.1 - δ) - μ (p.2 + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
            Real.Gamma ((k : ℝ) * α + α)) * deriv μ p.2) •
            delayedMatrixCoeff A B F (k + 1) ι (h p.2)
        else 0
    have hmeas_part : ∀ N : ℕ, AEStronglyMeasurable (part_p N)
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
      intro N
      refine Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
        Finset.aestronglyMeasurable_fun_sum (delayBox r T) fun ι _ ↦ ?_
      let U_p : Set (ℝ × ℝ) := (Ioo 0 T ×ˢ Ioo 0 T) ∩
        ({p : ℝ × ℝ | δ < p.1} ∩ {p : ℝ × ℝ | p.2 + delaySum r ι < p.1 - δ})
      have hU_meas : MeasurableSet U_p :=
        (measurableSet_Ioo.prod measurableSet_Ioo).inter
          ((measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_lt (measurable_snd.add measurable_const)
              (measurable_fst.sub measurable_const)))
      have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
          ((μ (p.1 - δ) - μ (p.2 + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
            Real.Gamma ((k : ℝ) * α + α)) * deriv μ p.2) U_p := by
        rintro ⟨s, x⟩ ⟨⟨hs, hx⟩, hδs', hlt⟩
        have hδs'' : δ < s := hδs'
        have hlt' : x + delaySum r ι < s - δ := hlt
        have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
        have hf1 : ContinuousWithinAt (fun p : ℝ × ℝ ↦ μ (p.1 - δ)) U_p (s, x) :=
          (hμ.continuousOn.continuousWithinAt ⟨by linarith, by linarith [hs.2]⟩).comp
            (continuous_fst.sub continuous_const).continuousWithinAt
            fun q hq ↦ by
              have hq1 : δ < q.1 := hq.2.1
              exact ⟨by linarith, by linarith [hq.1.1.2]⟩
        have hf2 : ContinuousWithinAt (fun p : ℝ × ℝ ↦ μ (p.2 + delaySum r ι)) U_p (s, x) :=
          ContinuousWithinAt.comp (f := fun p : ℝ × ℝ ↦ p.2 + delaySum r ι) (g := μ)
            (hμ.continuousOn.continuousWithinAt ⟨add_nonneg hx.1.le hc0,
              by linarith [hs.2]⟩)
            (continuous_snd.add continuous_const).continuousWithinAt
            fun q (hq : q ∈ U_p) ↦ by
              have hq2 : q.2 + delaySum r ι < q.1 - δ := hq.2.2
              exact ⟨add_nonneg hq.1.2.1.le hc0, by linarith [hq.1.1.2]⟩
        refine ContinuousWithinAt.mul
          (ContinuousWithinAt.div_const (ContinuousWithinAt.rpow_const (hf1.sub hf2)
            (Or.inl (sub_ne_zero.mpr (hμ.strictMonoOn
              ⟨add_nonneg hx.1.le hc0, by linarith [hs.2]⟩
              ⟨by linarith, by linarith [hs.2]⟩ (by linarith)).ne'))) _)
          ((hμ.continuousOn_deriv.continuousWithinAt ⟨hx.1.le, hx.2.le⟩).comp
            continuous_snd.continuousWithinAt fun q hq ↦ ⟨hq.1.2.1.le, hq.1.2.2.le⟩)
      have hmeas_sc : AEStronglyMeasurable (U_p.indicator (fun p : ℝ × ℝ ↦
          ((μ (p.1 - δ) - μ (p.2 + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
            Real.Gamma ((k : ℝ) * α + α)) * deriv μ p.2))
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) :=
        ((aestronglyMeasurable_indicator_iff hU_meas).mpr
          (hcont.aestronglyMeasurable hU_meas)).mono_measure
          (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
      have hae_prod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))),
          p ∈ Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) T := by
        rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact ⟨hs, hx⟩
      refine (hmeas_sc.smul
        ((delayedMatrixCoeff A B F (k + 1) ι).continuous.comp_aestronglyMeasurable
          hh_meas.comp_snd)).congr ?_
      filter_upwards [hae_prod] with ⟨s, x⟩ ⟨hs, hx⟩
      change U_p.indicator (fun p : ℝ × ℝ ↦
          ((μ (p.1 - δ) - μ (p.2 + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
            Real.Gamma ((k : ℝ) * α + α)) * deriv μ p.2) (s, x) •
        delayedMatrixCoeff A B F (k + 1) ι (h x) = _
      by_cases hcond : δ < s ∧ x + delaySum r ι < s - δ
      · have hmem : (s, x) ∈ U_p := ⟨⟨hs, hx⟩, hcond.1, hcond.2⟩
        rw [indicator_of_mem hmem, ite_eq_left hcond]
      · have hnmem : (s, x) ∉ U_p := fun h ↦ hcond ⟨h.2.1, h.2.2⟩
        rw [indicator_of_notMem hnmem, ite_eq_right hcond, zero_smul]
    refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_part ?_
    · let S_good : Set (ℝ × ℝ) := (Ioo 0 T ×ˢ Ioo 0 T) ∩
          ⋂ ι ∈ delayBox r T, {p : ℝ × ℝ | p.2 + delaySum r ι ≠ p.1 - δ}
      have hS_meas : MeasurableSet S_good :=
        (measurableSet_Ioo.prod measurableSet_Ioo).inter
          (MeasurableSet.biInter (delayBox r T).countable_toSet fun ι _ ↦
            (isClosed_eq
              (continuous_snd.add continuous_const :
                Continuous (fun p : ℝ × ℝ ↦ p.2 + delaySum r ι))
              (continuous_fst.sub continuous_const :
                Continuous (fun p : ℝ × ℝ ↦ p.1 - δ))).measurableSet.compl)
      have hae_S : ∀ᵐ p ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))),
          p ∈ S_good := by
        rw [Measure.ae_prod_mem_iff_ae_ae_mem hS_meas]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hae_x : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) T),
            ∀ ι ∈ delayBox r T, x + delaySum r ι ≠ s - δ := by
          simp_rw [← Finset.mem_coe]
          rw [ae_ball_iff (delayBox r T).countable_toSet]
          intro ι _
          refine ae_restrict_of_ae (ae_iff.mpr ?_)
          refine measure_mono_null (fun x (hx_not : ¬ x + delaySum r ι ≠ s - δ) ↦ ?_)
            (measure_singleton (s - δ - delaySum r ι))
          simp only [not_not, mem_singleton_iff] at hx_not ⊢
          linarith
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_x] with x hx hno_lat
        exact ⟨⟨hs, hx⟩, mem_iInter₂.mpr fun ι hι ↦ hno_lat ι hι⟩
      filter_upwards [hae_S] with ⟨s, x⟩ ⟨⟨hs, hx⟩, hno_lat⟩
      rw [mem_iInter₂] at hno_lat
      dsimp only [F_δ, part_p]
      by_cases hxs : δ < s ∧ x < s - δ
      · rw [ite_eq_left hxs, delayedMittagLeffler_def,
          ite_eq_left ⟨by linarith [hxs.1], hx.1.le⟩]
        have hbox_eq : (∑' k : ℕ, ∑ ι ∈ delayBox r (s - δ - x),
            delayedMittagLefflerTerm A B F r μ α α (s - δ) x k ι) =
            ∑' k : ℕ, ∑ ι ∈ delayBox r T,
              delayedMittagLefflerTerm A B F r μ α α (s - δ) x k ι := by
          refine tsum_congr fun k ↦ Finset.sum_subset
            (delayBox_subset_of_le (fun m ↦ (hr m).le) (by linarith [hx.1, hs.2]))
            fun ι _ hnot ↦ delayedMittagLefflerTerm_eq_zero_of_lt A B F r μ α α
              (t := s - δ) (s := x)
              (by have h := (mem_delayBox_iff hr).not.mp hnot; linarith)
        rw [hbox_eq]
        have hsum_k : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
            delayedMittagLefflerTerm A B F r μ α α (s - δ) x k ι := by
          have h1 := summable_norm_delayedMittagLefflerTerm_coord A B F (fun m ↦ (hr m).le)
            (t := s - δ) (s := x) (β := α) hα0 (by linarith [hxs.1]) hx.1.le
            (hμ_mono.mono (Icc_subset_Icc_right (max_le (by linarith [hs.2]) hx.2.le)))
          exact Summable.of_norm_bounded
            (summable_sum (s := delayBox r T)
              (f := fun ι k ↦ ‖delayedMittagLefflerTerm A B F r μ α α (s - δ) x k ι‖)
              fun ι _ ↦ h1 ι)
            fun _ ↦ norm_sum_le _ _
        have hsum_app := (hsum_k.hasSum.map (ContinuousLinearMap.apply ℝ E (h x))
          (ContinuousLinearMap.apply ℝ E (h x)).continuous).const_smul (deriv μ x)
        have hterm_eq : ∀ k : ℕ,
            (∑ ι ∈ delayBox r T,
              if δ < s ∧ x + delaySum r ι < s - δ then
                (((μ (s - δ) - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                  Real.Gamma ((k : ℝ) * α + α)) * deriv μ x) •
                  delayedMatrixCoeff A B F (k + 1) ι (h x)
              else 0) =
            deriv μ x •
              ((ContinuousLinearMap.apply ℝ E (h x))
                (∑ ι ∈ delayBox r T, delayedMittagLefflerTerm A B F r μ α α (s - δ) x k ι)) := by
          intro k
          dsimp only [ContinuousLinearMap.apply_apply]
          rw [sum_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun ι hι ↦ ?_
          rw [delayedMittagLefflerTerm_def]
          by_cases hlt : x + delaySum r ι < s - δ
          · rw [ite_eq_left hlt.le, ite_eq_left ⟨hxs.1, hlt⟩, smul_apply, smul_smul, mul_comm]
          · rw [ite_eq_right (fun h : δ < s ∧ x + delaySum r ι < s - δ ↦ hlt h.2),
              ite_eq_right (fun hle ↦ hlt (lt_of_le_of_ne hle (hno_lat ι hι)))]
            simp
        have hhas : HasSum (fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
            if δ < s ∧ x + delaySum r ι < s - δ then
              (((μ (s - δ) - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                Real.Gamma ((k : ℝ) * α + α)) * deriv μ x) •
                delayedMatrixCoeff A B F (k + 1) ι (h x)
            else 0)
            (deriv μ x • (∑' k : ℕ, ∑ ι ∈ delayBox r T,
              delayedMittagLefflerTerm A B F r μ α α (s - δ) x k ι) (h x)) :=
          hsum_app.congr_fun fun k ↦ by
            dsimp only [Function.comp_apply]
            exact hterm_eq k
        exact hhas.tendsto_sum_nat
      · rw [ite_eq_right hxs]
        have hp0 : (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ∑ ι ∈ delayBox r T,
            if δ < s ∧ x + delaySum r ι < s - δ then
              (((μ (s - δ) - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                Real.Gamma ((k : ℝ) * α + α)) * deriv μ x) •
                delayedMatrixCoeff A B F (k + 1) ι (h x)
            else 0) = fun _ ↦ 0 := funext fun n ↦
          Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun ι _ ↦ by
            have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
            rw [ite_eq_right (fun h : δ < s ∧ x + delaySum r ι < s - δ ↦
              hxs ⟨h.1, by linarith [h.2]⟩)]
        rw [hp0]; exact tendsto_const_nhds
  exact hF_prod_meas.integral_prod_right'.congr
    (Filter.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioo) fun s hs ↦ (heq_int s hs).symm)

/-- Series expansion of `inhomNeutralSol A B F r μ α h t` for `0 < t ≤ T` together with
summability of the outer `k`-series. -/
theorem inhomNeutralSol_series_pos {α T Mh : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {h : ℝ → E}
    (hα0 : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 T)))
    (hh_bound : ∀ x ∈ Ioo 0 T, ‖h x‖ ≤ Mh) {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    inhomNeutralSol A B F r μ α h t =
      ∑' k : ℕ, ∑ ι ∈ delayBox r T,
        delayedMatrixCoeff A B F (k + 1) ι
          (∫ x in Ioo 0 t,
            ((if x + delaySum r ι < t then
                (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                  Real.Gamma ((k : ℝ) * α + α)
              else 0) * deriv μ x) • h x) ∧
    Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
      delayedMatrixCoeff A B F (k + 1) ι
        (∫ x in Ioo 0 t,
          ((if x + delaySum r ι < t then
              (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                Real.Gamma ((k : ℝ) * α + α)
            else 0) * deriv μ x) • h x) := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  have hMh0 : 0 ≤ Mh :=
    (norm_nonneg (h (t / 2))).trans (hh_bound (t / 2) ⟨by linarith, by linarith⟩)
  obtain ⟨s_max, hs_max_mem, hs_max⟩ :=
    (isCompact_Icc (a := 0) (b := T)).exists_isMaxOn (nonempty_Icc.mpr hT) hμ.continuousOn_deriv
  obtain ⟨s_min, hs_min_mem, hs_min⟩ :=
    (isCompact_Icc (a := 0) (b := T)).exists_isMinOn (nonempty_Icc.mpr hT) hμ.continuousOn_deriv
  have hm_pos : 0 < deriv μ s_min := hμ.deriv_pos s_min hs_min_mem
  let ratio : ℝ := deriv μ s_max / deriv μ s_min
  have hratio_nn : 0 ≤ ratio := div_nonneg (hμ.deriv_pos s_max hs_max_mem).le hm_pos.le
  rw [inhomNeutralSol_def, ite_eq_right (not_le.mpr ht0)]
  let C_coeff : ℕ → ℝ := fun k ↦
    (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) *
      (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ k
  have hnorm_coeff : ∀ (k : ℕ) {ι : Fin d → ℕ},
      ι ∈ delayBox r T → ‖delayedMatrixCoeff A B F (k + 1) ι‖ ≤ C_coeff k := by
    intro k ι hι
    have h1 := norm_delayedMatrixCoeff_le_two_pow A B F ContinuousLinearMap.norm_id_le k ι
    have hS : (∑ m : Fin d, ι m) ≤ ∑ m : Fin d, Nat.floor (T / r m) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hm_le := (Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr j).le)
        (Finset.mem_univ m)).trans ((mem_delayBox_iff hr).mp hι)
      exact Nat.le_floor ((le_div_iff₀ (hr m)).mpr hm_le)
    have hpow_A : (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, ι m) ≤
        (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) :=
      pow_le_pow_right₀ (by have := le_max_left 1 (∑ m : Fin d, ‖A m‖); linarith) hS
    exact h1.trans (by dsimp only [C_coeff]; gcongr)
  have hint_ker : ∀ (k : ℕ) (ι : Fin d → ℕ),
      IntegrableOn (fun x ↦
        (if x + delaySum r ι < t then
            (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
              Real.Gamma ((k : ℝ) * α + α)
          else 0) * deriv μ x) (Ioo 0 t) ∧
      (∫ x in Ioo 0 t,
        (if x + delaySum r ι < t then
            (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
              Real.Gamma ((k : ℝ) * α + α)
          else 0) * deriv μ x) ≤
        ratio * ((μ T - μ 0) ^ ((k : ℝ) * α + α) / Real.Gamma ((k : ℝ) * α + α + 1)) := by
    intro k ι
    set c := delaySum r ι
    have hc0 : 0 ≤ c := delaySum_nonneg (fun m ↦ (hr m).le) ι
    have hkα : 0 ≤ (k : ℝ) * α := by positivity
    have hγ : 0 < (k : ℝ) * α + α := by linarith
    have hG1 : 0 < Real.Gamma ((k : ℝ) * α + α) := Real.Gamma_pos_of_pos hγ
    have hG2 : 0 < Real.Gamma ((k : ℝ) * α + α + 1) := Real.Gamma_pos_of_pos (by linarith)
    by_cases hct : c < t
    · have hsplit : Ioo 0 t = Ioo 0 (t - c) ∪ Ico (t - c) t := by
        ext x; simp only [mem_Ioo, mem_union, mem_Ico]; constructor
        · rintro ⟨h0, hxt⟩; rcases lt_or_ge x (t - c) with hlt | hge
          · exact Or.inl ⟨h0, hlt⟩
          · exact Or.inr ⟨hge, hxt⟩
        · rintro (⟨h0, hlt⟩ | ⟨hge, hxt⟩)
          · exact ⟨h0, by linarith⟩
          · exact ⟨by linarith, hxt⟩
      have hψ_shift : IsFractionalScale (fun x ↦ μ (x + c)) 0 (t - c) := by
        refine ⟨fun x hx ↦
            (hμ.differentiableAt ⟨by linarith [hx.1], by linarith [hx.2, htT]⟩).comp
            x (differentiableAt_id.add_const _), ?_, fun x hx ↦ ?_⟩
        · have hder : deriv (fun x ↦ μ (x + c)) = fun x ↦ deriv μ (x + c) :=
            funext fun x ↦ deriv_comp_add_const μ c x
          rw [hder]
          exact hμ.continuousOn_deriv.comp (continuous_id.add continuous_const).continuousOn
            fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2, htT]⟩
        · rw [deriv_comp_add_const]
          exact hμ.deriv_pos _ ⟨by linarith [hx.1], by linarith [hx.2, htT]⟩
      have hbeta := psiRiemannLiouvilleIntegrable_of_continuousOn (E := ℝ) hγ hψ_shift
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 (t - c)))
      rw [psiRiemannLiouvilleIntegrable_iff] at hbeta
      have hmajor_l : IntegrableOn (fun x ↦ ratio *
          ((if x + c < t then (μ t - μ (x + c)) ^ ((k : ℝ) * α + α - 1) /
              Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ (x + c))) (Ioo 0 (t - c)) := by
        refine IntegrableOn.congr_fun (hbeta.const_mul ratio) (fun x hx ↦ ?_) measurableSet_Ioo
        simp only [ite_eq_left (show x + c < t by linarith [hx.2]), deriv_comp_add_const,
          sub_add_cancel, smul_eq_mul, mul_one]
      have hmeas_l : AEStronglyMeasurable (fun x ↦
          (if x + c < t then (μ t - μ (x + c)) ^ ((k : ℝ) * α + α - 1) /
              Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x)
          (volume.restrict (Ioo 0 (t - c))) := by
        have hcont : ContinuousOn (fun x ↦
            ((μ t - μ (x + c)) ^ ((k : ℝ) * α + α - 1) / Real.Gamma ((k : ℝ) * α + α)) *
              deriv μ x) (Ioo 0 (t - c)) := by
          refine (ContinuousOn.div_const (ContinuousOn.rpow_const
            (continuousOn_const.sub (hμ.continuousOn.comp
              (continuous_id.add continuous_const).continuousOn
              fun x hx ↦ by
                dsimp only [Pi.add_apply, id_eq]
                exact ⟨by linarith [hx.1], by linarith [hx.2, htT]⟩))
            fun x hx ↦ Or.inl (sub_ne_zero.mpr (hμ.strictMonoOn
              (by
                dsimp only [Pi.add_apply, id_eq]
                exact ⟨by linarith [hx.1], by linarith [hx.2, htT]⟩)
              ⟨ht0.le, htT⟩ (by dsimp only [Pi.add_apply, id_eq]; linarith [hx.2])).ne'))
            _).mul (hμ.continuousOn_deriv.mono fun x hx ↦ ⟨hx.1.le, by linarith [hx.2, htT]⟩)
        refine (hcont.aestronglyMeasurable measurableSet_Ioo).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        simp [ite_eq_left (show x + c < t by linarith [hx.2])]
      have hder_le : ∀ x : ℝ, 0 ≤ x → x + c ≤ T → deriv μ x ≤ ratio * deriv μ (x + c) := by
        intro x hx0 hxcT
        have h1 : deriv μ x ≤ deriv μ s_max := hs_max ⟨hx0, by linarith⟩
        have h2 : deriv μ s_min ≤ deriv μ (x + c) := hs_min ⟨add_nonneg hx0 hc0, hxcT⟩
        have h3 := (hμ.deriv_pos x ⟨hx0, by linarith⟩).le
        dsimp only [ratio]; rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]; nlinarith
      have hint_l : IntegrableOn (fun x ↦
          (if x + c < t then (μ t - μ (x + c)) ^ ((k : ℝ) * α + α - 1) /
              Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) (Ioo 0 (t - c)) := by
        refine hmajor_l.mono' hmeas_l ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hfac_nn : 0 ≤ (μ t - μ (x + c)) ^ ((k : ℝ) * α + α - 1) /
            Real.Gamma ((k : ℝ) * α + α) :=
          div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
            (hμ_mono ⟨by linarith [hx.1], by linarith [hx.2, htT]⟩ ⟨ht0.le, htT⟩
              (by linarith [hx.2]))) _) hG1.le
        have hnn := mul_nonneg hfac_nn (hμ.deriv_pos x ⟨hx.1.le, by linarith [hx.2, htT]⟩).le
        rw [ite_eq_left (show x + c < t by linarith [hx.2]), Real.norm_eq_abs, abs_of_nonneg hnn]
        exact (mul_le_mul_of_nonneg_left (hder_le x hx.1.le (by linarith [hx.2, htT]))
          hfac_nn).trans_eq (by ring)
      have hint_r : IntegrableOn (fun x ↦
          (if x + c < t then (μ t - μ (x + c)) ^ ((k : ℝ) * α + α - 1) /
              Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) (Ico (t - c) t) := by
        refine (integrableOn_zero (μ := volume) (s := Ico (t - c) t)).congr_fun
          (fun x hx ↦ ?_) measurableSet_Ico
        simp [not_lt.mpr (show t ≤ x + c by linarith [hx.1])]
      refine ⟨by rw [hsplit]; exact hint_l.union hint_r, ?_⟩
      rw [hsplit, setIntegral_union
        (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 (t - c)) (h2 : _ ∈ Ico (t - c) t) ↦
          not_lt.mpr h2.1 h1.2) measurableSet_Ico hint_l hint_r]
      have hz : ∫ x in Ico (t - c) t,
          (if x + c < t then (μ t - μ (x + c)) ^ ((k : ℝ) * α + α - 1) /
              Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          simp [not_lt.mpr (show t ≤ x + c by linarith [hx.1])]
      rw [hz, add_zero]
      have hconst_rl :=
        psiRiemannLiouvilleIntegral_const hγ (sub_nonneg.mpr hct.le) hψ_shift (1 : ℝ)
      rw [psiRiemannLiouvilleIntegral_def] at hconst_rl
      have hle_l : (∫ x in Ioo 0 (t - c),
          (if x + c < t then (μ t - μ (x + c)) ^ ((k : ℝ) * α + α - 1) /
              Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) ≤
          ∫ x in Ioo 0 (t - c), ratio *
            ((if x + c < t then (μ t - μ (x + c)) ^ ((k : ℝ) * α + α - 1) /
                Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ (x + c)) := by
        refine setIntegral_mono_on hint_l hmajor_l measurableSet_Ioo fun x hx ↦ ?_
        have hfac_nn : 0 ≤ (μ t - μ (x + c)) ^ ((k : ℝ) * α + α - 1) /
            Real.Gamma ((k : ℝ) * α + α) :=
          div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
            (hμ_mono ⟨by linarith [hx.1], by linarith [hx.2, htT]⟩ ⟨ht0.le, htT⟩
              (by linarith [hx.2]))) _) hG1.le
        exact (mul_le_mul_of_nonneg_left (hder_le x hx.1.le (by linarith [hx.2, htT]))
          (by rw [ite_eq_left (show x + c < t by linarith [hx.2])]; exact hfac_nn)).trans_eq
          (by ring)
      have hcongr : Set.EqOn
          (fun x ↦ ratio * ((if x + c < t then (μ t - μ (x + c)) ^ ((k : ℝ) * α + α - 1) /
              Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ (x + c)))
          (fun x ↦ ratio *
            (((((fun y ↦ μ (y + c)) (t - c) - (fun y ↦ μ (y + c)) x) ^
                (((k : ℝ) * α + α) - 1) / Real.Gamma ((k : ℝ) * α + α)) *
              deriv (fun y ↦ μ (y + c)) x) • (1 : ℝ))) (Ioo 0 (t - c)) := fun x hx ↦ by
        simp only [ite_eq_left (show x + c < t by linarith [hx.2]), sub_add_cancel,
          deriv_comp_add_const, smul_eq_mul, mul_one]
      refine hle_l.trans ?_
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, hconst_rl]
      simp only [sub_add_cancel, zero_add, smul_eq_mul, mul_one]
      have hdiff_le : (μ t - μ c) ^ ((k : ℝ) * α + α) ≤ (μ T - μ 0) ^ ((k : ℝ) * α + α) :=
        Real.rpow_le_rpow
          (sub_nonneg.mpr (hμ_mono ⟨hc0, hct.le.trans htT⟩ ⟨ht0.le, htT⟩ hct.le))
          (sub_le_sub (hμ_mono ⟨ht0.le, htT⟩ (right_mem_Icc.mpr hT) htT)
            (hμ_mono (left_mem_Icc.mpr hT) ⟨hc0, hct.le.trans htT⟩ hc0)) hγ.le
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiff_le hG2.le) hratio_nn
    · have hint0 : IntegrableOn (fun x ↦
          (if x + c < t then (μ t - μ (x + c)) ^ ((k : ℝ) * α + α - 1) /
              Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) (Ioo 0 t) := by
        refine (integrableOn_zero (μ := volume) (s := Ioo 0 t)).congr_fun
          (fun x hx ↦ ?_) measurableSet_Ioo
        simp [not_lt.mpr (show t ≤ x + c by linarith [hx.1, not_lt.mp hct])]
      refine ⟨hint0, ?_⟩
      rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        simp [not_lt.mpr (show t ≤ x + c by linarith [hx.1, not_lt.mp hct])]]
      exact mul_nonneg hratio_nn (div_nonneg (Real.rpow_nonneg
        (sub_nonneg.mpr (hμ_mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)) _) hG2.le)
  have hae_x : (fun x ↦ deriv μ x • delayedMittagLeffler A B F r μ α α t x (h x)) =ᵐ[
      volume.restrict (Ioo 0 t)]
      fun x ↦ ∑' k : ℕ, ∑ ι ∈ delayBox r T,
        ((if x + delaySum r ι < t then
            (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
              Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) •
          delayedMatrixCoeff A B F (k + 1) ι (h x) := by
    have hae_no_lat : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) t),
        ∀ ι ∈ delayBox r T, x + delaySum r ι ≠ t := by
      simp_rw [← Finset.mem_coe]
      rw [ae_ball_iff (delayBox r T).countable_toSet]
      intro ι _
      refine ae_restrict_of_ae (ae_iff.mpr ?_)
      refine measure_mono_null (fun x (hx_not : ¬ x + delaySum r ι ≠ t) ↦ ?_)
        (measure_singleton (t - delaySum r ι))
      simp only [not_not, mem_singleton_iff] at hx_not ⊢
      linarith
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_no_lat] with x hx hno_lat
    rw [delayedMittagLeffler_def, ite_eq_left ⟨ht0.le, hx.1.le⟩]
    have hbox_eq : (∑' k : ℕ, ∑ ι ∈ delayBox r (t - x),
        delayedMittagLefflerTerm A B F r μ α α t x k ι) =
        ∑' k : ℕ, ∑ ι ∈ delayBox r T,
          delayedMittagLefflerTerm A B F r μ α α t x k ι := by
      refine tsum_congr fun k ↦ Finset.sum_subset
        (delayBox_subset_of_le (fun m ↦ (hr m).le) (by linarith [hx.1, htT]))
        fun ι _ hnot ↦ delayedMittagLefflerTerm_eq_zero_of_lt A B F r μ α α
          (by have h := (mem_delayBox_iff hr).not.mp hnot; linarith [hx.2])
    rw [hbox_eq]
    have hsum_k : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
        delayedMittagLefflerTerm A B F r μ α α t x k ι := by
      have h1 := summable_norm_delayedMittagLefflerTerm_coord A B F (fun m ↦ (hr m).le)
        hα0 ht0.le hx.1.le
        (hμ_mono.mono (Icc_subset_Icc_right (max_le htT (hx.2.le.trans htT)))) (β := α)
      exact Summable.of_norm_bounded (summable_sum fun ι _ ↦ h1 ι) fun _ ↦ norm_sum_le _ _
    have happ := ((hsum_k.hasSum.map (ContinuousLinearMap.apply ℝ E (h x))
      (ContinuousLinearMap.apply ℝ E (h x)).continuous).const_smul (deriv μ x)).tsum_eq.symm
    dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply] at happ
    rw [happ]
    refine tsum_congr fun k ↦ ?_
    rw [sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ι hι ↦ ?_
    rw [delayedMittagLefflerTerm_def]
    by_cases hlt : x + delaySum r ι < t
    · rw [ite_eq_left hlt.le, ite_eq_left hlt, smul_apply, smul_smul, mul_comm]
    · rw [ite_eq_right hlt, ite_eq_right (fun hle ↦ hlt (lt_of_le_of_ne hle (hno_lat ι hι))),
        zero_apply, smul_zero, zero_mul, zero_smul]
  rw [integral_congr_ae hae_x]
  let subTerm : ℕ → ℝ → E := fun k x ↦
    ∑ ι ∈ delayBox r T,
      ((if x + delaySum r ι < t then
          (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
            Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) •
        delayedMatrixCoeff A B F (k + 1) ι (h x)
  let subMaj : ℕ → ℝ → ℝ := fun k x ↦
    ∑ ι ∈ delayBox r T,
      ((if x + delaySum r ι < t then
          (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
            Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) * (C_coeff k * Mh)
  have hint_h : ∀ (k : ℕ) (ι : Fin d → ℕ),
      IntegrableOn (fun x ↦
        ((if x + delaySum r ι < t then
            (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
              Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) • h x) (Ioo 0 t) := by
    intro k ι
    have hk := (hint_ker k ι).1
    refine (hk.mul_const Mh).mono'
      (hk.aestronglyMeasurable.smul
        (hh_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right htT) le_rfl))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hnn : 0 ≤ (if x + delaySum r ι < t then
        (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
          Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x := by
      split_ifs with hlt
      · have hkα : 0 ≤ (k : ℝ) * α := by positivity
        exact mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
          (hμ_mono ⟨add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι),
            hlt.le.trans htT⟩ ⟨ht0.le, htT⟩ hlt.le)) _)
          (Real.Gamma_pos_of_pos (by linarith)).le)
          (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans htT⟩).le
      · simp
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hh_bound x ⟨hx.1, hx.2.trans_le htT⟩) hnn
  have hsingle_int : ∀ (k : ℕ) (ι : Fin d → ℕ),
      IntegrableOn (fun x ↦
        ((if x + delaySum r ι < t then
            (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
              Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) •
          delayedMatrixCoeff A B F (k + 1) ι (h x)) (Ioo 0 t) := fun k ι ↦ by
    rw [IntegrableOn]
    simpa only [← (delayedMatrixCoeff A B F (k + 1) ι).map_smul] using
      (delayedMatrixCoeff A B F (k + 1) ι).integrable_comp (hint_h k ι)
  have hsub_int : ∀ k : ℕ, IntegrableOn (subTerm k) (Ioo 0 t) := fun k ↦
    integrableOn_finset_sum_loc (delayBox r T) fun ι _ ↦ hsingle_int k ι
  have hmaj_int : ∀ k : ℕ, IntegrableOn (subMaj k) (Ioo 0 t) := fun k ↦
    integrableOn_finset_sum_loc (delayBox r T) fun ι _ ↦ (hint_ker k ι).1.mul_const _
  have hsub_dom : ∀ k : ℕ, ∀ᵐ x ∂volume.restrict (Ioo 0 t), ‖subTerm k x‖ ≤ subMaj k x := by
    intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    dsimp only [subTerm, subMaj]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ι hι ↦ ?_)
    have hnn : 0 ≤ (if x + delaySum r ι < t then
        (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
          Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x := by
      split_ifs with hlt
      · have hkα : 0 ≤ (k : ℝ) * α := by positivity
        exact mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
          (hμ_mono ⟨add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι),
            hlt.le.trans htT⟩ ⟨ht0.le, htT⟩ hlt.le)) _)
          (Real.Gamma_pos_of_pos (by linarith)).le)
          (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans htT⟩).le
      · simp
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left
      (((delayedMatrixCoeff A B F (k + 1) ι).le_opNorm _).trans
        (mul_le_mul (hnorm_coeff k hι) (hh_bound x ⟨hx.1, hx.2.trans_le htT⟩)
          (norm_nonneg _) (by dsimp only [C_coeff]; positivity))) hnn
  have hsub_sum : Summable fun k : ℕ ↦ ∫ x in Ioo 0 t, subMaj k x := by
    have hΔ : 0 ≤ μ T - μ 0 :=
      sub_nonneg.mpr (hμ_mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)
    let P0 := ((delayBox r T).card : ℝ) * ratio * Mh *
      ((2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m))) *
      (μ T - μ 0) ^ α
    have hbase := (Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα0)
      (α + 1 : ℂ) (R := 2 * (‖B‖ + ∑ m : Fin d, ‖F m‖) * (μ T - μ 0) ^ α)
      (by positivity)).mul_left P0
    refine hbase.of_nonneg_of_le
      (fun k ↦ setIntegral_nonneg measurableSet_Ioo fun x hx ↦ Finset.sum_nonneg fun ι _ ↦ by
        have hkα : 0 ≤ (k : ℝ) * α := by positivity
        refine mul_nonneg (mul_nonneg ?_
          (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans htT⟩).le)
          (by dsimp only [C_coeff]; positivity)
        split_ifs with hlt
        · exact div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
            (hμ_mono ⟨add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι),
              hlt.le.trans htT⟩ ⟨ht0.le, htT⟩ hlt.le)) _)
            (Real.Gamma_pos_of_pos (by linarith)).le
        · exact le_rfl)
      fun k ↦ ?_
    have hle_k : (∫ x in Ioo 0 t, subMaj k x) ≤
        ((delayBox r T).card : ℝ) * ratio * (C_coeff k * Mh) *
          ((μ T - μ 0) ^ ((k : ℝ) * α + α) / Real.Gamma ((k : ℝ) * α + α + 1)) := by
      dsimp only [subMaj]
      rw [setIntegral_finset_sum_loc (delayBox r T) fun ι _ ↦ (hint_ker k ι).1.mul_const _]
      refine ((Finset.sum_le_sum fun ι _ ↦ ?_).trans
        (Finset.sum_const (ratio * ((μ T - μ 0) ^ ((k : ℝ) * α + α) /
          Real.Gamma ((k : ℝ) * α + α + 1)) * (C_coeff k * Mh))).le).trans_eq
        (by simp only [nsmul_eq_mul]; ring)
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hint_ker k ι).2 (by dsimp only [C_coeff]; positivity)
    refine hle_k.trans_eq ?_
    dsimp only [P0, C_coeff]
    have hgam : ‖Complex.Gamma ((α : ℂ) * (k : ℕ) + (α + 1 : ℂ))‖ =
        Real.Gamma ((k : ℝ) * α + α + 1) := by
      have heq : (α : ℂ) * (k : ℕ) + (α + 1 : ℂ) = (((k : ℝ) * α + α + 1 : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
    rw [hgam, mul_pow (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ((μ T - μ 0) ^ α) k,
      ← Real.rpow_natCast ((μ T - μ 0) ^ α) k, ← Real.rpow_mul hΔ,
      show (k : ℝ) * α + α = α + α * (k : ℝ) by ring, Real.rpow_add' hΔ (by positivity)]
    ring
  refine ⟨?_, ?_⟩
  · change (∫ x in Ioo 0 t, ∑' k : ℕ, subTerm k x) = _
    rw [← integral_tsum_of_summable_integral_norm hsub_int
      (hsub_sum.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        fun k ↦ integral_mono_ae (hsub_int k).norm (hmaj_int k) (hsub_dom k))]
    refine tsum_congr fun k ↦ ?_
    dsimp only [subTerm]
    rw [setIntegral_finset_sum_loc (delayBox r T) fun ι _ ↦ hsingle_int k ι]
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    rw [← (delayedMatrixCoeff A B F (k + 1) ι).integral_comp_comm (hint_h k ι)]
    refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
    exact ((delayedMatrixCoeff A B F (k + 1) ι).map_smul _ _).symm
  · refine hsub_sum.of_norm_bounded fun k ↦ ?_
    calc ‖∑ ι ∈ delayBox r T, delayedMatrixCoeff A B F (k + 1) ι
            (∫ x in Ioo 0 t,
              ((if x + delaySum r ι < t then
                  (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                    Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) • h x)‖
        ≤ ∑ ι ∈ delayBox r T, ‖delayedMatrixCoeff A B F (k + 1) ι
            (∫ x in Ioo 0 t,
              ((if x + delaySum r ι < t then
                  (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                    Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) • h x)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ι ∈ delayBox r T, ∫ x in Ioo 0 t,
            ((if x + delaySum r ι < t then
                (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                  Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) * (C_coeff k * Mh) := by
          refine Finset.sum_le_sum fun ι hι ↦ ?_
          refine ((delayedMatrixCoeff A B F (k + 1) ι).le_opNorm _).trans ?_
          refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
            (norm_nonneg _)).trans ?_
          have hle_i : (∫ x in Ioo 0 t,
                ‖((if x + delaySum r ι < t then
                    (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                      Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) • h x‖) ≤
              ∫ x in Ioo 0 t,
                ((if x + delaySum r ι < t then
                    (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                      Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) * Mh := by
            refine setIntegral_mono_on (hint_h k ι).norm ((hint_ker k ι).1.mul_const Mh)
              measurableSet_Ioo fun x hx ↦ ?_
            have hnn : 0 ≤ (if x + delaySum r ι < t then
                (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                  Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x := by
              split_ifs with hlt
              · have hkα : 0 ≤ (k : ℝ) * α := by positivity
                exact mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
                  (hμ_mono ⟨add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι),
                    hlt.le.trans htT⟩ ⟨ht0.le, htT⟩ hlt.le)) _)
                  (Real.Gamma_pos_of_pos (by linarith)).le)
                  (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans htT⟩).le
              · simp
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left
              (hh_bound x ⟨hx.1, hx.2.trans_le htT⟩) hnn
          calc ‖delayedMatrixCoeff A B F (k + 1) ι‖ *
                ∫ x in Ioo 0 t,
                  ‖((if x + delaySum r ι < t then
                      (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                        Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) • h x‖
              ≤ C_coeff k *
                  (∫ x in Ioo 0 t,
                    ((if x + delaySum r ι < t then
                        (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                          Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) * Mh) :=
                mul_le_mul (hnorm_coeff k hι) hle_i (integral_nonneg fun _ ↦ norm_nonneg _)
                  (by dsimp only [C_coeff]; positivity)
            _ = ∫ x in Ioo 0 t,
                  ((if x + delaySum r ι < t then
                      (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                        Real.Gamma ((k : ℝ) * α + α) else 0) * deriv μ x) *
                    (C_coeff k * Mh) := by
                rw [← integral_const_mul]
                refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
      _ = ∫ x in Ioo 0 t, subMaj k x :=
          (setIntegral_finset_sum_loc (delayBox r T) fun ι _ ↦
            (hint_ker k ι).1.mul_const _).symm

end RepresentationTheorems

end

end Papers.arxiv_2206_10002
