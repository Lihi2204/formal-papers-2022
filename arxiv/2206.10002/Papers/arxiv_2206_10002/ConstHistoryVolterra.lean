module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Aydin, Nazim I. Mahmudov, "The
   $\mu$-neutral fractional multi-delayed differential equations", arXiv:2206.10002v1,
   https://arxiv.org/abs/2206.10002. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10002.FullRepresentation
import Papers.arxiv_2206_10002.ConstHistoryContinuity

/-!
# Volterra Integral Identity for Constant-History Kernel Trajectories (Section 2.2)

Proves the Volterra integral identity satisfied by `constHistoryKernelSol A B F r μ α (fun _ ↦ v)`
on strictly increasing affine scales $\mu$ and **arbitrary noncommutative** operators $A_m, B, F_m$
from Mustafa Aydin and Nazim I. Mahmudov, *The $\mu$-neutral fractional multi-delayed differential
equations* (`arXiv:2206.10002v1`, `main.tex`, lines 305–463):

- `lemmaEssential_volterra_apply`: pointwise application of the fundamental Volterra identity for
  `lemmaEssentialLhs` / `lemmaEssentialRhs`.
- `psiRL_shift_Ioo`: affine-scale shift identity on $(0, t)$ for $\mu$-Riemann–Liouville
  integrals.
- `constHistoryKernelSol_volterra`: Volterra integral equation satisfied by
  `constHistoryKernelSol A B F r μ α (fun _ ↦ v)` on $[0, T]$.
-/

namespace Papers.arxiv_2206_10002

public section

open Filter FractionalCalculus MeasureTheory Set
open scoped ContDiff Topology

section ConstHistoryVolterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompleteSpace E]

private lemma aestronglyMeasurable_delayedMittagLeffler_one_right {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (hα0 : 0 < α) (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    {c : ℝ} (hc : 0 ≤ c) :
    AEStronglyMeasurable (fun s ↦ delayedMittagLeffler A B F r μ α 1 s c)
      (volume.restrict (Ioo 0 T)) := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  let part (N : ℕ) (s : ℝ) : E →L[ℝ] E := if c ≤ s then
    ∑ k ∈ Finset.range N, ∑ ι ∈ delayBox r T, delayedMittagLefflerTerm A B F r μ α 1 s c k ι else 0
  have hmeas_sum (N : ℕ) : AEStronglyMeasurable (fun s ↦ ∑ k ∈ Finset.range N,
      ∑ ι ∈ delayBox r T, delayedMittagLefflerTerm A B F r μ α 1 s c k ι)
      (volume.restrict (Ioo 0 T)) :=
    Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
      Finset.aestronglyMeasurable_fun_sum (delayBox r T) fun ι _ ↦ by
    by_cases hct : c + delaySum r ι ≤ T
    · have hcont : ContinuousOn (fun s ↦
          ((max 0 (μ s - μ (c + delaySum r ι))) ^ ((k : ℝ) * α) /
            Real.Gamma ((k : ℝ) * α + 1)) • delayedMatrixCoeff A B F (k + 1) ι) (Icc 0 T) := by
        cases k with
        | zero => simp [continuousOn_const]
        | succ j =>
          have hjα : 0 < ((j + 1 : ℕ) : ℝ) * α := by positivity
          exact (ContinuousOn.div_const (ContinuousOn.rpow_const
            (continuousOn_const.sup (hμ.continuousOn.sub continuousOn_const))
            fun _ _ ↦ Or.inr hjα.le) _).smul continuousOn_const
      refine (((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).indicator
        (measurableSet_Ici (a := c + delaySum r ι))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [delayedMittagLefflerTerm_def]
      by_cases hle : c + delaySum r ι ≤ s
      · have hnn := sub_nonneg.mpr (hμ_mono ⟨add_nonneg hc (delaySum_nonneg (fun m ↦ (hr m).le)
          ι), hct⟩ ⟨hs.1.le, hs.2.le⟩ hle)
        simp only [indicator_of_mem (mem_Ici.mpr hle), hle, ↓reduceIte, max_eq_right hnn,
          show (k : ℝ) * α + 1 - 1 = (k : ℝ) * α by ring]
      · simp only [indicator_of_notMem (mt mem_Ici.mp hle), hle, ↓reduceIte]
    · refine aestronglyMeasurable_zero.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simp [delayedMittagLefflerTerm_def,
        show ¬ c + delaySum r ι ≤ s from fun h ↦ hct (h.trans hs.2.le)]
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := part) (fun N ↦ ((hmeas_sum N).indicator
    (measurableSet_Ici (a := c))).congr (ae_of_all _ fun s ↦ by simp [indicator, mem_Ici, part])) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  dsimp only [part]
  by_cases hcs : c ≤ s
  · have hMT : s - c ≤ T := by linarith [hs.2]
    simp only [hcs, ↓reduceIte,
      delayedMittagLeffler_eq_tsum_delayBox_of_le A B F hr μ α 1 hs.1.le hc hMT]
    exact ((summable_delayedMittagLeffler_sum A B F (fun m ↦ (hr m).le) hα0 hs.1.le hc
      (hμ_mono.mono (Icc_subset_Icc_right (max_le hs.2.le (hcs.trans hs.2.le))))
      (β := 1)).congr fun k ↦ Finset.sum_subset (delayBox_subset_of_le (fun m ↦ (hr m).le)
        (by linarith [hs.2])) fun ι _ hnot ↦ delayedMittagLefflerTerm_eq_zero_of_lt A B F r μ α 1
        (by have h1 := (mem_delayBox_iff hr).not.mp hnot; linarith)).hasSum.tendsto_sum_nat
  · simp only [hcs, ↓reduceIte, delayedMittagLeffler_of_lt A B F r μ α 1 (not_le.mp hcs)]
    exact tendsto_const_nhds

lemma lemmaEssential_volterra_apply {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (hα0 : 0 < α) (hT : 0 ≤ T) (hμ_scale : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    (v : E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (lemmaEssentialLhs A B F r μ α t v - lemmaEssentialLhs A B F r μ α 0 v =
      psiRiemannLiouvilleIntegral α 0 μ (fun s ↦ lemmaEssentialRhs A B F r μ α s v) t) ∧
    PsiRiemannLiouvilleIntegrable α 0 μ (fun s ↦ lemmaEssentialRhs A B F r μ α s v) t := by
  have hmeas_ml0 :=
    aestronglyMeasurable_delayedMittagLeffler_one_right A B F hα0 hμ_scale hr le_rfl
  obtain ⟨C_ml, hC_ml, hml_bound⟩ :=
    norm_delayedMittagLeffler_one_le A B F hr hα0 hT hμ_scale.strictMonoOn.monotoneOn
  have hmeas_rhs : AEStronglyMeasurable (lemmaEssentialRhs A B F r μ α)
      (volume.restrict (Ioo 0 T)) := by
    rw [show lemmaEssentialRhs A B F r μ α = fun s ↦ B * delayedMittagLeffler A B F r μ α 1 s 0 +
        ∑ m : Fin d, F m * delayedMittagLeffler A B F r μ α 1 s (r m) from funext fun _ ↦ rfl]
    exact ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E) B).continuous.comp_aestronglyMeasurable
      hmeas_ml0).add (Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦
        (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (F m)).continuous.comp_aestronglyMeasurable
          (aestronglyMeasurable_delayedMittagLeffler_one_right A B F hα0 hμ_scale hr (hr m).le))
  let M_rhs := (‖B‖ + ∑ m : Fin d, ‖F m‖) * C_ml
  have hbound_rhs : ∀ s ∈ Ioo 0 T, ‖lemmaEssentialRhs A B F r μ α s‖ ≤ M_rhs := by
    intro s hs; rw [lemmaEssentialRhs_def]
    have h0 := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (hml_bound 0 s le_rfl hs.1.le hs.2.le) (norm_nonneg B))
    have hdel : ‖∑ m : Fin d, F m * delayedMittagLeffler A B F r μ α 1 s (r m)‖ ≤
        (∑ m : Fin d, ‖F m‖) * C_ml :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ ↦ (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (by
          by_cases hle : r m ≤ s
          · exact hml_bound (r m) s (hr m).le hle hs.2.le
          · rw [delayedMittagLeffler_of_lt A B F r μ α 1 (not_le.mp hle), norm_zero]; exact hC_ml)
        (norm_nonneg _))).trans_eq (Finset.sum_mul _ _ _).symm)
    exact (norm_add_le _ _).trans (by dsimp only [M_rhs]; linarith [h0, hdel])
  refine ⟨?_, psiRiemannLiouvilleIntegrable_of_bounded_hom hα0 hμ_scale
    ((ContinuousLinearMap.apply ℝ E v).continuous.comp_aestronglyMeasurable hmeas_rhs)
    (fun s hs ↦ ((lemmaEssentialRhs A B F r μ α s).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hbound_rhs s hs) (norm_nonneg v))) ht⟩
  have hvol := congrArg (fun L : E →L[ℝ] E ↦ L v)
    (lemmaEssential_volterra A B F hα0 hT hμ_scale hr ht)
  rw [sub_apply] at hvol
  rw [hvol, psiRiemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_def]
  rcases ht.1.eq_or_lt with rfl | _
  · simp
  · have hint_op :=
      psiRiemannLiouvilleIntegrable_of_bounded_hom hα0 hμ_scale hmeas_rhs hbound_rhs ht
    rw [psiRiemannLiouvilleIntegrable_iff] at hint_op
    change (ContinuousLinearMap.apply ℝ E v) (∫ s in Ioo 0 t,
      (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) •
        lemmaEssentialRhs A B F r μ α s) = _
    rw [← (ContinuousLinearMap.apply ℝ E v).integral_comp_comm hint_op]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      simp [ContinuousLinearMap.apply_apply]

private lemma isAffineScale_deriv_and_shift {μ : ℝ → ℝ} (hμ : IsAffineScale μ) :
    (∃ c : ℝ, ∀ x : ℝ, deriv μ x = c) ∧
      (∀ a b x : ℝ, μ (a - b) - μ x = μ a - μ (x + b)) := by
  obtain ⟨c, c₀, _, hμ_eq⟩ := id hμ
  exact ⟨⟨c, fun x ↦ by have heq : μ = fun y ↦ c * y + c₀ := funext hμ_eq; rw [heq]; simp⟩,
    fun a b x ↦ by rw [hμ_eq, hμ_eq, hμ_eq, hμ_eq]; ring⟩

omit [CompleteSpace E] in
lemma psiRL_shift_Ioo {α t c : ℝ} {μ : ℝ → ℝ} (hμ : IsAffineScale μ) (f : ℝ → E) :
    (∫ s in Ioo 0 t, (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f (s - c)) =
      ∫ u in Ioo (-c) (t - c),
        (((μ (t - c) - μ u) ^ (α - 1) / Real.Gamma α) * deriv μ u) • f u := by
  obtain ⟨⟨k, hk⟩, hsub⟩ := isAffineScale_deriv_and_shift hμ
  have hind : (Ioo 0 t).indicator
      (fun s ↦ (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f (s - c)) =
      fun s ↦ (Ioo (-c) (t - c)).indicator
        (fun u ↦ (((μ (t - c) - μ u) ^ (α - 1) / Real.Gamma α) * deriv μ u) • f u) (s - c) := by
    ext s; by_cases hs : s ∈ Ioo 0 t
    · rw [indicator_of_mem hs, indicator_of_mem (⟨by linarith [hs.1], by linarith [hs.2]⟩ :
        s - c ∈ Ioo (-c) (t - c)), hk s, hk (s - c), hsub t c (s - c), sub_add_cancel]
    · rw [indicator_of_notMem hs,
        indicator_of_notMem fun h ↦ hs ⟨by linarith [h.1], by linarith [h.2]⟩]
  rw [← integral_indicator measurableSet_Ioo, hind, MeasureTheory.integral_sub_right_eq_self,
    integral_indicator measurableSet_Ioo]

omit [CompleteSpace E] in
private lemma psiRL_shift_nonneg_of_eq_zero_of_neg {α a t : ℝ} {μ : ℝ → ℝ} (hμ : IsAffineScale μ)
    (ha : 0 < a) {f : ℝ → E} (hf0 : ∀ u < 0, f u = 0)
    (hint : PsiRiemannLiouvilleIntegrable α 0 μ (fun s ↦ f (s - a)) t) :
    (if a ≤ t then psiRiemannLiouvilleIntegral α 0 μ f (t - a) else 0) =
      psiRiemannLiouvilleIntegral α 0 μ (fun s ↦ f (s - a)) t := by
  by_cases hat : a ≤ t
  · simp only [hat, ↓reduceIte]
    rcases hat.eq_or_lt with rfl | hlt
    · rw [sub_self, psiRiemannLiouvilleIntegral_same]
      refine ((psiRiemannLiouvilleIntegral_congr (g := 0) fun s hs ↦ ?_).trans
        (psiRiemannLiouvilleIntegral_zero α 0 μ _)).symm
      simp [hf0 (s - a) (sub_neg.mpr hs.2)]
    · have hsplit : Ioo 0 t = Ioo 0 a ∪ Ico a t := by
        ext s; simp only [mem_Ioo, mem_union, mem_Ico]
        exact ⟨fun ⟨h0, hst⟩ ↦ (lt_or_ge s a).imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, hst⟩),
          by rintro (⟨h0, h⟩ | ⟨h, hst⟩); exacts [⟨h0, h.trans hlt⟩, ⟨ha.trans_le h, hst⟩]⟩
      rw [psiRiemannLiouvilleIntegrable_iff, hsplit] at hint
      have hz_left : (∫ s in Ioo 0 a,
          (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f (s - a)) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [hf0 (s - a) (sub_neg.mpr hs.2)]
      rw [psiRiemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_def, hsplit,
        setIntegral_union (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 a) (h2 : _ ∈ Ico a t) ↦
          not_lt.mpr h2.1 h1.2) measurableSet_Ico
          (hint.mono_set subset_union_left) (hint.mono_set subset_union_right),
        hz_left, zero_add]
      obtain ⟨⟨k, hk⟩, hsub⟩ := isAffineScale_deriv_and_shift hμ
      have hind : (Ico a t).indicator
          (fun s ↦ (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • f (s - a)) =
          fun s ↦ (Ico 0 (t - a)).indicator
            (fun u ↦ (((μ (t - a) - μ u) ^ (α - 1) / Real.Gamma α) * deriv μ u) • f u) (s - a) := by
        ext s; by_cases hs : s ∈ Ico a t
        · rw [indicator_of_mem hs, indicator_of_mem (⟨by linarith [hs.1], by linarith [hs.2]⟩ :
            s - a ∈ Ico 0 (t - a)), hk s, hk (s - a), hsub t a (s - a), sub_add_cancel]
        · rw [indicator_of_notMem hs,
            indicator_of_notMem fun h ↦ hs ⟨by linarith [h.1], by linarith [h.2]⟩]
      symm
      rw [← integral_indicator measurableSet_Ico, hind, MeasureTheory.integral_sub_right_eq_self,
        integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioo]
  · simp only [hat, ↓reduceIte]
    exact ((psiRiemannLiouvilleIntegral_congr (g := 0) fun s hs ↦ by
      simp [hf0 (s - a) (by linarith [hs.2, not_le.mp hat])]).trans
      (psiRiemannLiouvilleIntegral_zero α 0 μ t)).symm

omit [CompleteSpace E] in
private lemma delayedMittagLeffler_shift_pair {α : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (hμ : IsAffineScale μ) (hr : ∀ m : Fin d, 0 < r m) (s : ℝ) :
    (∀ m : Fin d, delayedMittagLeffler A B F r μ α 1 (s - r m) 0 =
      delayedMittagLeffler A B F r μ α 1 s (r m)) ∧
    (∀ m j : Fin d, delayedMittagLeffler A B F r μ α 1 (s - r m) (r j) =
      delayedMittagLeffler A B F r μ α 1 s (r j + r m)) := by
  refine ⟨fun m ↦ ?_, fun m j ↦ ?_⟩ <;> by_cases hrm : r m ≤ s
  · exact (hμ.delayedMittagLeffler_shift_zero A B F r α 1 (hr m).le).symm
  · rw [delayedMittagLeffler_of_neg_left A B F r μ α 1 (sub_neg.mpr (not_le.mp hrm)),
      delayedMittagLeffler_of_lt A B F r μ α 1 (not_le.mp hrm)]
  · exact (hμ.delayedMittagLeffler_shift A B F r α 1 (hr j).le (hr m).le).symm
  · rw [delayedMittagLeffler_of_neg_left A B F r μ α 1 (sub_neg.mpr (not_le.mp hrm)),
      delayedMittagLeffler_of_lt A B F r μ α 1 (by linarith [not_le.mp hrm, hr j])]

omit [CompleteSpace E] in
lemma constHistoryKernelSol_volterra_lhs {α : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) (v : E)
    (hα0 : 0 < α) (hμ : IsAffineScale μ) (hr : ∀ m : Fin d, 0 < r m) {t : ℝ} (ht0 : 0 ≤ t) :
    neutralDiff r A (constHistoryKernelSol A B F r μ α (fun _ ↦ v)) t -
      neutralDiff r A (constHistoryKernelSol A B F r μ α (fun _ ↦ v)) 0 =
      (lemmaEssentialLhs A B F r μ α t v - lemmaEssentialLhs A B F r μ α 0 v) -
        ∑ m : Fin d, if r m ≤ t then
          (lemmaEssentialLhs A B F r μ α (t - r m) (A m v) -
            lemmaEssentialLhs A B F r μ α 0 (A m v)) else 0 := by
  let x₀ := constHistoryKernelSol A B F r μ α (fun _ ↦ v)
  have hx₀_nn {s : ℝ} (hs : 0 ≤ s) :=
    constHistoryKernelSol_of_nonneg A B F r μ hα0 hr (fun _ ↦ v) hs
  obtain ⟨hsh0, hsh_del⟩ := delayedMittagLeffler_shift_pair A B F hμ hr t
  have hsh_comm (m j : Fin d) :
      delayedMittagLeffler A B F r μ α 1 (t - r m) (r j) =
        delayedMittagLeffler A B F r μ α 1 (t - r j) (r m) := by
    rw [hsh_del m j, hsh_del j m, add_comm]
  have hx₀_0 : neutralDiff r A x₀ 0 = v - ∑ j : Fin d, A j v := by
    simp only [neutralDiff_def, x₀, constHistoryKernelSol_of_nonpos A B F r μ α _ le_rfl, zero_sub]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [constHistoryKernelSol_of_nonpos A B F r μ α _ (neg_nonpos.mpr (hr j).le)]
  have hnd_diff : neutralDiff r A x₀ t - neutralDiff r A x₀ 0 =
      (x₀ t - v) - ∑ j : Fin d, if r j ≤ t then (A j (x₀ (t - r j)) - A j v) else 0 := by
    rw [neutralDiff_def, hx₀_0, sub_sub_sub_comm]; congr 1; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hrj : r j ≤ t
    · simp [hrj]
    · simp [hrj, x₀,
        constHistoryKernelSol_of_nonpos A B F r μ α _ (sub_nonpos.mpr (not_le.mp hrj).le)]
  have hML_ite (m : Fin d) (u : E) : delayedMittagLeffler A B F r μ α 1 t (r m) u =
      if r m ≤ t then delayedMittagLeffler A B F r μ α 1 (t - r m) 0 u else 0 := by
    by_cases hrm : r m ≤ t
    · simp only [hrm, ↓reduceIte, hsh0 m]
    · simp [hrm, delayedMittagLeffler_of_lt A B F r μ α 1 (not_le.mp hrm)]
  have hA_ite (j : Fin d) :
      A j (if r j ≤ t then delayedMittagLeffler A B F r μ α 1 (t - r j) 0 v else 0) =
        if r j ≤ t then A j (delayedMittagLeffler A B F r μ α 1 (t - r j) 0 v) else 0 := by
    split_ifs <;> simp
  have hsum_j : (∑ j : Fin d, if r j ≤ t then (A j (x₀ (t - r j)) - A j v) else 0) =
      (∑ j : Fin d, if r j ≤ t then
        A j (delayedMittagLeffler A B F r μ α 1 (t - r j) 0 v) else 0) -
      (∑ j : Fin d, if r j ≤ t then ∑ m : Fin d,
        A j (delayedMittagLeffler A B F r μ α 1 (t - r j) (r m) (A m v)) else 0) -
      ∑ j : Fin d, if r j ≤ t then A j v else 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hrj : r j ≤ t
    · simp only [hrj, ↓reduceIte, show x₀ (t - r j) = _ from hx₀_nn (sub_nonneg.mpr hrj),
        map_sub, map_sum]
    · simp [hrj]
  have hdbl : (∑ j : Fin d, if r j ≤ t then ∑ m : Fin d,
        A j (delayedMittagLeffler A B F r μ α 1 (t - r j) (r m) (A m v)) else 0) =
      ∑ m : Fin d, if r m ≤ t then ∑ j : Fin d,
        A j (delayedMittagLeffler A B F r μ α 1 (t - r m) (r j) (A m v)) else 0 := by
    have hZ {a : ℝ} (ha : ¬ a ≤ t) (c : ℝ) (k : Fin d) (u : E) :
        A k (delayedMittagLeffler A B F r μ α 1 (t - a) c u) = 0 := by
      rw [delayedMittagLeffler_of_neg_left A B F r μ α 1 (sub_neg.mpr (not_le.mp ha)),
        zero_apply, map_zero]
    have hL (j : Fin d) : (if r j ≤ t then ∑ m : Fin d,
          A j (delayedMittagLeffler A B F r μ α 1 (t - r j) (r m) (A m v)) else 0) =
        ∑ m : Fin d, A j (delayedMittagLeffler A B F r μ α 1 (t - r j) (r m) (A m v)) := by
      split_ifs with h <;> [rfl; exact (Finset.sum_eq_zero fun _ _ ↦ hZ h _ _ _).symm]
    have hR (m : Fin d) : (if r m ≤ t then ∑ j : Fin d,
          A j (delayedMittagLeffler A B F r μ α 1 (t - r m) (r j) (A m v)) else 0) =
        ∑ j : Fin d, A j (delayedMittagLeffler A B F r μ α 1 (t - r m) (r j) (A m v)) := by
      split_ifs with h <;> [rfl; exact (Finset.sum_eq_zero fun _ _ ↦ hZ h _ _ _).symm]
    simp_rw [hL, hR]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsh_comm j m]
  have hL_sub (s : ℝ) (u : E) :
      lemmaEssentialLhs A B F r μ α s u - lemmaEssentialLhs A B F r μ α 0 u =
        delayedMittagLeffler A B F r μ α 1 s 0 u -
          (∑ j : Fin d, A j (delayedMittagLeffler A B F r μ α 1 s (r j) u)) - u := by
    rw [lemmaEssentialLhs_zero A B F hr μ hα0, one_apply_eq_self, lemmaEssentialLhs_def,
      sub_apply, sum_apply]
    rfl
  have hL_m : (∑ m : Fin d, if r m ≤ t then
        (lemmaEssentialLhs A B F r μ α (t - r m) (A m v) -
          lemmaEssentialLhs A B F r μ α 0 (A m v)) else 0) =
      (∑ m : Fin d, if r m ≤ t then
        delayedMittagLeffler A B F r μ α 1 (t - r m) 0 (A m v) else 0) -
      (∑ m : Fin d, if r m ≤ t then ∑ j : Fin d,
        A j (delayedMittagLeffler A B F r μ α 1 (t - r m) (r j) (A m v)) else 0) -
      ∑ m : Fin d, if r m ≤ t then A m v else 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hrm : r m ≤ t <;> simp [hrm, hL_sub]
  dsimp only [x₀] at hnd_diff hsum_j
  rw [hnd_diff, hx₀_nn ht0, hL_sub t v, hL_m, hsum_j, hdbl]
  simp_rw [hML_ite, hA_ite]; abel

private lemma psiRL_integrable_lemmaEssential_shift {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (hα0 : 0 < α) (hT : 0 ≤ T) (hμ : IsAffineScale μ) (hr : ∀ m : Fin d, 0 < r m)
    (u : E) {t : ℝ} (ht : t ∈ Icc 0 T) (m : Fin d) :
    PsiRiemannLiouvilleIntegrable α 0 μ (fun s ↦ lemmaEssentialRhs A B F r μ α (s - r m) u) t := by
  have hμ_scale := hμ.isFractionalScale 0 T
  obtain ⟨C_ml, hC_ml, hml_bound⟩ :=
    norm_delayedMittagLeffler_one_le A B F hr hα0 hT hμ_scale.strictMonoOn.monotoneOn
  have hmeas : AEStronglyMeasurable (fun s ↦ lemmaEssentialRhs A B F r μ α (s - r m) u)
      (volume.restrict (Ioo 0 T)) := by
    have heq : EqOn (fun s ↦ lemmaEssentialRhs A B F r μ α (s - r m) u) (fun s ↦
        B (delayedMittagLeffler A B F r μ α 1 s (r m) u) +
          ∑ j : Fin d, F j (delayedMittagLeffler A B F r μ α 1 s (r j + r m) u)) (Ioo 0 T) :=
      fun s _ ↦ by
        obtain ⟨hsh0, hsh_del⟩ := delayedMittagLeffler_shift_pair A B F (α := α) hμ hr s
        simp only [lemmaEssentialRhs_def, add_apply, sum_apply, mul_apply_eq_comp, hsh0, hsh_del]
    have hmain : AEStronglyMeasurable (fun s ↦
        B (delayedMittagLeffler A B F r μ α 1 s (r m) u) +
          ∑ j : Fin d, F j (delayedMittagLeffler A B F r μ α 1 s (r j + r m) u))
        (volume.restrict (Ioo 0 T)) :=
      ((B.comp (ContinuousLinearMap.apply ℝ E u)).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_delayedMittagLeffler_one_right A B F hα0 hμ_scale hr
          (hr m).le)).add
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          ((F j).comp (ContinuousLinearMap.apply ℝ E u)).continuous.comp_aestronglyMeasurable
            (aestronglyMeasurable_delayedMittagLeffler_one_right A B F hα0 hμ_scale hr
              (add_nonneg (hr j).le (hr m).le)))
    exact hmain.congr
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ (heq hs).symm))
  have hker (L : E →L[ℝ] E) {c s : ℝ} (hc : 0 ≤ c) (hs : s ∈ Ioo 0 T) :
      ‖L (delayedMittagLeffler A B F r μ α 1 s c u)‖ ≤ ‖L‖ * C_ml * ‖u‖ := by
    have hk : ‖delayedMittagLeffler A B F r μ α 1 s c‖ ≤ C_ml := by
      by_cases hle : c ≤ s
      · exact hml_bound c s hc hle hs.2.le
      · rw [delayedMittagLeffler_of_lt A B F r μ α 1 (not_le.mp hle), norm_zero]; exact hC_ml
    exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      ((delayedMittagLeffler A B F r μ α 1 s c).le_opNorm u) (norm_nonneg L)).trans
      (by rw [mul_assoc]; gcongr))
  refine psiRiemannLiouvilleIntegrable_of_bounded_hom hα0 hμ_scale hmeas
    (Mf := (‖B‖ + ∑ j : Fin d, ‖F j‖) * C_ml * ‖u‖) (fun s hs ↦ ?_) ht
  obtain ⟨hsh0, hsh_del⟩ := delayedMittagLeffler_shift_pair A B F (α := α) hμ hr s
  rw [lemmaEssentialRhs_def, add_apply, sum_apply, mul_apply_eq_comp, hsh0 m]
  have hB := hker B (hr m).le hs
  have hF : ‖∑ j : Fin d, (F j * delayedMittagLeffler A B F r μ α 1 (s - r m) (r j)) u‖ ≤
      (∑ j : Fin d, ‖F j‖) * C_ml * ‖u‖ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j ↦ ‖F j‖ * C_ml * ‖u‖) fun j _ ↦ by
      rw [mul_apply_eq_comp, hsh_del m j]
      exact hker (F j) (add_nonneg (hr j).le (hr m).le) hs).trans_eq
      (by rw [← Finset.sum_mul, ← Finset.sum_mul]))
  exact (norm_add_le _ _).trans (by linarith)

lemma constHistoryKernelSol_volterra {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) (v : E)
    (hα0 : 0 < α) (hT : 0 ≤ T) (hμ : IsAffineScale μ) (hr : ∀ m : Fin d, 0 < r m)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    neutralDiff r A (constHistoryKernelSol A B F r μ α (fun _ ↦ v)) t -
      neutralDiff r A (constHistoryKernelSol A B F r μ α (fun _ ↦ v)) 0 =
      psiRiemannLiouvilleIntegral α 0 μ
        (fun s ↦ B (constHistoryKernelSol A B F r μ α (fun _ ↦ v) s) +
          ∑ m : Fin d, if r m ≤ s then
            F m (constHistoryKernelSol A B F r μ α (fun _ ↦ v) (s - r m)) else 0) t := by
  have hμ_scale : IsFractionalScale μ 0 T := hμ.isFractionalScale 0 T
  let x₀ := constHistoryKernelSol A B F r μ α (fun _ ↦ v)
  obtain ⟨hl_v, hint_v⟩ := lemmaEssential_volterra_apply A B F hα0 hT hμ_scale hr v ht
  let R_m_shift (m : Fin d) (s : ℝ) : E := lemmaEssentialRhs A B F r μ α (s - r m) (A m v)
  have hint_shift (m : Fin d) :=
    psiRL_integrable_lemmaEssential_shift A B F hα0 hT hμ hr (A m v) ht m
  have hshift_vol (m : Fin d) :
      (if r m ≤ t then
        lemmaEssentialLhs A B F r μ α (t - r m) (A m v) -
          lemmaEssentialLhs A B F r μ α 0 (A m v)
      else 0) = psiRiemannLiouvilleIntegral α 0 μ (R_m_shift m) t := by
    have hvol_eq : (if r m ≤ t then
        lemmaEssentialLhs A B F r μ α (t - r m) (A m v) -
          lemmaEssentialLhs A B F r μ α 0 (A m v) else 0) =
        if r m ≤ t then psiRiemannLiouvilleIntegral α 0 μ
          (fun u ↦ lemmaEssentialRhs A B F r μ α u (A m v)) (t - r m) else 0 := by
      split_ifs with hrm
      · exact (lemmaEssential_volterra_apply A B F hα0 hT hμ_scale hr (A m v)
          ⟨sub_nonneg.mpr hrm, by linarith [ht.2, hr m]⟩).1
      · rfl
    rw [hvol_eq]
    exact psiRL_shift_nonneg_of_eq_zero_of_neg hμ (hr m) (fun u hu ↦ by
      simp [lemmaEssentialRhs_def, delayedMittagLeffler_of_neg_left A B F r μ α 1 hu])
      (hint_shift m)
  rw [constHistoryKernelSol_volterra_lhs A B F v hα0 hμ hr ht.1, hl_v]
  simp_rw [hshift_vol]
  obtain ⟨hsum_int, hsum_eq⟩ := psiRiemannLiouvilleIntegral_finset_sum_hom Finset.univ R_m_shift
    fun m _ ↦ hint_shift m
  rw [← hsum_eq, ← psiRiemannLiouvilleIntegral_sub hint_v hsum_int]
  refine psiRiemannLiouvilleIntegral_congr fun s hs ↦ ?_
  obtain ⟨hsh0, hsh_del⟩ := delayedMittagLeffler_shift_pair A B F hμ hr s
  have hsh_comm (m j : Fin d) :
      delayedMittagLeffler A B F r μ α 1 (s - r m) (r j) =
        delayedMittagLeffler A B F r μ α 1 (s - r j) (r m) := by
    rw [hsh_del m j, hsh_del j m, add_comm]
  simp only [Pi.sub_apply, lemmaEssentialRhs_def, R_m_shift, add_apply, sum_apply,
    mul_apply_eq_comp]
  have hB_eq : B (delayedMittagLeffler A B F r μ α 1 s 0 v) -
      ∑ m : Fin d, B (delayedMittagLeffler A B F r μ α 1 (s - r m) 0 (A m v)) = B (x₀ s) := by
    rw [← map_sum, ← map_sub]
    dsimp only [x₀]
    rw [constHistoryKernelSol_of_nonneg A B F r μ hα0 hr _ hs.1.le]
    congr 2; exact Finset.sum_congr rfl fun m _ ↦ by rw [hsh0 m]
  have hF_eq : (∑ j : Fin d, F j (delayedMittagLeffler A B F r μ α 1 s (r j) v)) -
      ∑ m : Fin d, ∑ j : Fin d, F j (delayedMittagLeffler A B F r μ α 1 (s - r m) (r j) (A m v)) =
      ∑ j : Fin d, if r j ≤ s then F j (x₀ (s - r j)) else 0 := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← map_sum, ← map_sub]
    by_cases hrj : r j ≤ s
    · simp only [hrj, ↓reduceIte,
        show x₀ (s - r j) = _ from
          constHistoryKernelSol_of_nonneg A B F r μ hα0 hr _ (sub_nonneg.mpr hrj)]
      congr 2; · rw [hsh0 j]
      · exact Finset.sum_congr rfl fun m _ ↦ by rw [hsh_comm m j]
    · simp only [hrj, ↓reduceIte, delayedMittagLeffler_of_lt A B F r μ α 1 (not_le.mp hrj),
        zero_apply]
      rw [Finset.sum_eq_zero fun m _ ↦ by
        rw [delayedMittagLeffler_of_lt A B F r μ α 1 (by linarith [not_le.mp hrj, hr m]),
          zero_apply], sub_zero, map_zero]
  rw [Finset.sum_add_distrib, ← sub_add_sub_comm, hB_eq, hF_eq]

end ConstHistoryVolterra

end

end Papers.arxiv_2206_10002
