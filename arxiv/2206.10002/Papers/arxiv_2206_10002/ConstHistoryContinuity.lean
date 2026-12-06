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

/-!
# Continuity of the Constant-History Kernel Trajectory (Section 2.2)

Proves continuity on $[-r, T]$ of `constHistoryKernelSol A B F r μ α φ` (together with its
underlying coefficient-difference bounds and bounded $\mu$-Riemann–Liouville integrability
helpers) for any continuous history $\varphi \in C([-r, 0], E)$, any $T \ge 0$, any admissible
fractional scale $\mu$, and **arbitrary noncommutative** operators $A_m, B, F_m$, extracted from
Mustafa Aydin and Nazim I. Mahmudov, *The $\mu$-neutral fractional multi-delayed differential
equations* (`arXiv:2206.10002v1`, `main.tex`, lines 305–463):

- `psiRiemannLiouvilleIntegrable_of_bounded_hom` & `psiRiemannLiouvilleIntegral_finset_sum_hom`:
  boundedness integrability and finite-sum linearity helpers for $\mu$-Riemann–Liouville
  integrals.
- `constHistoryKernelSol_of_nonneg`: non-negative-time expansion of `constHistoryKernelSol`.
- `continuousOn_constHistoryKernelSol_aux`: continuity of `constHistoryKernelSol A B F r μ α φ`
  on $[-r, T]$.
-/

namespace Papers.arxiv_2206_10002

public section

open Filter FractionalCalculus MeasureTheory Set
open scoped ContDiff Topology

section ConstHistoryContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma psiRiemannLiouvilleIntegrable_of_bounded_hom {α T Mf : ℝ} {μ : ℝ → ℝ} {f : ℝ → E}
    (hα0 : 0 < α) (hμ : IsFractionalScale μ 0 T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_bound : ∀ s ∈ Ioo 0 T, ‖f s‖ ≤ Mf) {t : ℝ} (ht : t ∈ Icc 0 T) :
    PsiRiemannLiouvilleIntegrable α 0 μ f t := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  have hμ_t := hμ.mono (Icc_subset_Icc_right ht.2)
  rw [psiRiemannLiouvilleIntegrable_iff]
  have hc1 := psiRiemannLiouvilleIntegrable_of_continuousOn (E := ℝ) hα0 hμ_t
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 t))
  rw [psiRiemannLiouvilleIntegrable_iff] at hc1
  refine (hc1.mul_const (max 0 Mf)).mono' ?_ ?_
  · have hcont : ContinuousOn (fun s ↦
        ((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) (Ioo 0 t) :=
      (ContinuousOn.div_const (ContinuousOn.rpow_const (continuousOn_const.sub
        (hμ_t.continuousOn.mono Ioo_subset_Icc_self)) fun s hs ↦ Or.inl (sub_ne_zero.mpr
        (hμ_t.strictMonoOn ⟨hs.1.le, hs.2.le⟩ (right_mem_Icc.mpr ht.1) hs.2).ne')) _).mul
        (hμ_t.continuousOn_deriv.mono Ioo_subset_Icc_self)
    exact (hcont.aestronglyMeasurable measurableSet_Ioo).smul
      (hf_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hnn := mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
      (hμ_mono ⟨hs.1.le, hs.2.le.trans ht.2⟩ ht hs.2.le)) (α - 1))
      (Real.Gamma_pos_of_pos hα0).le) (hμ.deriv_pos s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn, smul_eq_mul, mul_one]
    exact mul_le_mul_of_nonneg_left
      ((hf_bound s ⟨hs.1, hs.2.trans_le ht.2⟩).trans (le_max_right 0 Mf)) hnn

lemma psiRiemannLiouvilleIntegral_finset_sum_hom {ι : Type*} {α : ℝ} {μ : ℝ → ℝ}
    (S : Finset ι) (f : ι → ℝ → E) {t : ℝ}
    (hf : ∀ i ∈ S, PsiRiemannLiouvilleIntegrable α 0 μ (f i) t) :
    PsiRiemannLiouvilleIntegrable α 0 μ (fun s ↦ ∑ i ∈ S, f i s) t ∧
      psiRiemannLiouvilleIntegral α 0 μ (fun s ↦ ∑ i ∈ S, f i s) t =
        ∑ i ∈ S, psiRiemannLiouvilleIntegral α 0 μ (f i) t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨psiRiemannLiouvilleIntegrable_zero α 0 μ t, psiRiemannLiouvilleIntegral_zero α 0 μ t⟩
  | @insert a S ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a S)
    obtain ⟨hS_int, hS_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun s ↦ ∑ i ∈ insert a S, f i s) = f a + fun s ↦ ∑ i ∈ S, f i s := by
      ext s; simp [Finset.sum_insert ha]
    rw [hfun]
    exact ⟨ha_int.add hS_int,
      by rw [psiRiemannLiouvilleIntegral_add ha_int hS_int, Finset.sum_insert ha, hS_eq]⟩

private lemma sum_update_sub_one_add_one_hom {d : ℕ} {ι : Fin d → ℕ} {m : Fin d}
    (hm : 0 < ι m) :
    (∑ j : Fin d, Function.update ι m (ι m - 1) j) + 1 = ∑ j : Fin d, ι j := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ (Function.update ι m (ι m - 1)) (Finset.mem_univ m)
  have h2 := Finset.add_sum_erase Finset.univ ι (Finset.mem_univ m)
  have h_eq : ∑ j ∈ Finset.univ.erase m, Function.update ι m (ι m - 1) j =
      ∑ j ∈ Finset.univ.erase m, ι j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [← h1, ← h2, h_eq, Function.update_self]; omega

private lemma delayedMatrixCoeff_one_neutral_sub_right {d : ℕ} {R : Type*} [Ring R]
    (A : Fin d → R) (B : R) (F : Fin d → R) (ι : Fin d → ℕ) :
    delayedMatrixCoeff A B F 1 ι - (∑ m : Fin d, if 0 < ι m then
      delayedMatrixCoeff A B F 1 (Function.update ι m (ι m - 1)) * A m else 0) =
      if ι = 0 then 1 else 0 := by
  classical
  let δ : (Fin d → ℕ) → R := fun ι' ↦ if ι' = 0 then 1 else 0
  suffices h : ∀ n (ι' : Fin d → ℕ), ∑ m : Fin d, ι' m = n →
      delayedMatrixCoeff A B F 1 ι' = δ ι' + ∑ m : Fin d,
        if 0 < ι' m then
          delayedMatrixCoeff A B F 1 (Function.update ι' m (ι' m - 1)) * A m
        else 0 by
    rw [h _ ι rfl, add_sub_cancel_right]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι' hn
    have hX : ∀ j : Fin d, 0 < ι' j →
        delayedMatrixCoeff A B F 1 (Function.update ι' j (ι' j - 1)) =
        δ (Function.update ι' j (ι' j - 1)) + ∑ m : Fin d,
          if 0 < Function.update ι' j (ι' j - 1) m then
            delayedMatrixCoeff A B F 1 (Function.update (Function.update ι' j (ι' j - 1)) m
              (Function.update ι' j (ι' j - 1) m - 1)) * A m
          else 0 := fun j hj ↦
      ih _ (by have := sum_update_sub_one_add_one_hom hj; omega) _ rfl
    have hL_split (j : Fin d) :
        (if 0 < ι' j then
          A j * delayedMatrixCoeff A B F 1 (Function.update ι' j (ι' j - 1)) else 0) =
        (if 0 < ι' j then A j * δ (Function.update ι' j (ι' j - 1)) else 0) +
        ∑ m : Fin d, if 0 < ι' j ∧ 0 < Function.update ι' j (ι' j - 1) m then
          A j * delayedMatrixCoeff A B F 1 (Function.update (Function.update ι' j (ι' j - 1)) m
            (Function.update ι' j (ι' j - 1) m - 1)) * A m else 0 := by
      by_cases hj : 0 < ι' j
      · simp only [hj, ↓reduceIte, hX j hj, mul_add, Finset.mul_sum, true_and]
        congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> simp [mul_assoc]
      · simp [hj]
    have hR_split (m : Fin d) :
        (if 0 < ι' m then
          delayedMatrixCoeff A B F 1 (Function.update ι' m (ι' m - 1)) * A m else 0) =
        (if 0 < ι' m then δ (Function.update ι' m (ι' m - 1)) * A m else 0) +
        ∑ j : Fin d, if 0 < ι' m ∧ 0 < Function.update ι' m (ι' m - 1) j then
          A j * delayedMatrixCoeff A B F 1 (Function.update (Function.update ι' m (ι' m - 1)) j
            (Function.update ι' m (ι' m - 1) j - 1)) * A m else 0 := by
      by_cases hm : 0 < ι' m
      · simp only [hm, ↓reduceIte]
        rw [delayedMatrixCoeff_one_eq_sum, add_mul, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : 0 < Function.update ι' m (ι' m - 1) j <;> simp [hj]
      · simp [hm]
    rw [delayedMatrixCoeff_one_eq_sum]
    simp_rw [hL_split, hR_split, Finset.sum_add_distrib]
    congr 2
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : 0 < ι' m
      · simp only [hm, ↓reduceIte, δ]; split_ifs <;> simp
      · simp [hm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjm : j = m
      · subst hjm; simp only [Function.update_self, Function.update_idem]
      · rw [Function.update_of_ne hjm, Function.update_of_ne (Ne.symm hjm),
          Function.update_comm hjm]
        exact if_congr and_comm rfl rfl

private lemma sum_delayBox_shift_hom {d : ℕ} {M : Type*} [AddCommMonoid M]
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) (b : ℝ) (m : Fin d) (G : (Fin d → ℕ) → M) :
    (∑ ι ∈ delayBox r (b + r m),
      if 0 < ι m then G (Function.update ι m (ι m - 1)) else 0) =
      ∑ ι ∈ delayBox r b, G ι := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun ι _ ↦ Function.update ι m (ι m - 1))
    (fun ι hι ↦ (mem_delayBox_iff hr).mpr (by
      obtain ⟨hmem, hm⟩ := Finset.mem_filter.mp hι
      linarith [(mem_delayBox_iff hr).mp hmem, delaySum_update_sub_one r hm]))
    (fun ι₁ hι₁ ι₂ hι₂ heq ↦ by
      have hm₁ := (Finset.mem_filter.mp hι₁).2; have hm₂ := (Finset.mem_filter.mp hι₂).2
      ext j; by_cases hj : j = m
      · subst hj; have hval := congrFun heq j; simp only [Function.update_self] at hval; omega
      · simpa [Function.update_of_ne hj] using congrFun heq j)
    (fun ι' hι' ↦ ⟨Function.update ι' m (ι' m + 1),
      Finset.mem_filter.mpr ⟨(mem_delayBox_iff hr).mpr (by
        rw [delaySum_update_add_one]
        linarith [(mem_delayBox_iff hr).mp hι']), by simp⟩,
      by ext j; by_cases hj : j = m; · subst hj; simp only [Function.update_self]; omega
         · simp [Function.update_of_ne hj]⟩)
    (fun _ _ ↦ rfl)

private lemma single_delay_le_delaySum_hom {d : ℕ} {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m)
    {ι : Fin d → ℕ} {m : Fin d} (hm : 0 < ι m) : r m ≤ delaySum r ι := by
  rw [delaySum_def]
  have h1 : r m ≤ (ι m : ℝ) * r m := by
    have : (1 : ℝ) ≤ (ι m : ℝ) := by exact_mod_cast hm
    nlinarith [hr m]
  exact h1.trans (Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr j).le)
    (Finset.mem_univ m))

private noncomputable def delayedRightTerm {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ)
    (m : Fin d) (s : ℝ) (k : ℕ) (ι : Fin d → ℕ) : E →L[ℝ] E :=
  if delaySum r ι ≤ s then
    ((μ s - μ (delaySum r ι)) ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) •
      (if 0 < ι m then
        delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) * A m else 0)
  else 0

variable [CompleteSpace E]

private lemma delayedMittagLeffler_mul_right_series {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (hα0 : 0 < α) (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) (m : Fin d) :
    delayedMittagLeffler A B F r μ α 1 s (r m) * A m =
      ∑' k : ℕ, ∑ ι ∈ delayBox r T, delayedRightTerm A B F r μ α m s k ι ∧
    Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T, delayedRightTerm A B F r μ α m s k ι := by
  have hr_nn : 0 ≤ r m := (hr m).le
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  have hterm_simp (k : ℕ) (ι : Fin d → ℕ) :
      (if 0 < ι m then
        delayedMittagLefflerTerm A B F r μ α 1 s (r m) k (Function.update ι m (ι m - 1)) * A m
      else 0) = delayedRightTerm A B F r μ α m s k ι := by
    dsimp only [delayedRightTerm]
    by_cases hm : 0 < ι m
    · simp only [hm, ↓reduceIte, delayedMittagLefflerTerm_def, delaySum_update_sub_one r hm,
        show r m + (delaySum r ι - r m) = delaySum r ι by ring]
      split_ifs with hle <;> simp [show (k : ℝ) * α + 1 - 1 = (k : ℝ) * α by ring]
    · simp [hm]
  by_cases hrm : r m ≤ s
  · have hsum_mT : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
        delayedMittagLefflerTerm A B F r μ α 1 s (r m) k ι :=
      (summable_delayedMittagLeffler_sum A B F (fun j ↦ (hr j).le) hα0 hs0 hr_nn
        (hμ_mono.mono (Icc_subset_Icc_right (max_le hsT (hrm.trans hsT)))) (β := 1)).congr fun k ↦
          Finset.sum_subset (delayBox_subset_of_le (fun j ↦ (hr j).le) (by linarith))
            fun ι _ hnot ↦ delayedMittagLefflerTerm_eq_zero_of_lt A B F r μ α 1
              (by have h1 := (mem_delayBox_iff hr).not.mp hnot; linarith)
    let mulR : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).flip (A m)
    have hterm_eq (k : ℕ) : mulR (∑ ι ∈ delayBox r T,
        delayedMittagLefflerTerm A B F r μ α 1 s (r m) k ι) =
        ∑ ι ∈ delayBox r T, delayedRightTerm A B F r μ α m s k ι := by
      rw [map_sum]; change ∑ ι ∈ delayBox r T, _ * A m = _
      have hshift := sum_delayBox_shift_hom hr T m
        (fun ι ↦ delayedMittagLefflerTerm A B F r μ α 1 s (r m) k ι * A m)
      have htrunc : ∑ ι ∈ delayBox r (T + r m),
          (if 0 < ι m then delayedMittagLefflerTerm A B F r μ α 1 s (r m) k
            (Function.update ι m (ι m - 1)) * A m else 0) = ∑ ι ∈ delayBox r T,
          (if 0 < ι m then delayedMittagLefflerTerm A B F r μ α 1 s (r m) k
            (Function.update ι m (ι m - 1)) * A m else 0) := by
        symm
        refine Finset.sum_subset (delayBox_subset_of_le (fun j ↦ (hr j).le)
          (by linarith [hr_nn] : T ≤ T + r m)) fun ι _ hnot ↦ ?_
        split_ifs with hm
        · have hlt : s < r m + delaySum r (Function.update ι m (ι m - 1)) := by
            linarith [delaySum_update_sub_one r hm, hsT,
              not_le.mp ((mem_delayBox_iff hr).not.mp hnot)]
          rw [delayedMittagLefflerTerm_eq_zero_of_lt A B F r μ α 1 hlt, zero_mul]
        · rfl
      rw [← hshift, htrunc]; exact Finset.sum_congr rfl fun ι _ ↦ hterm_simp k ι
    refine ⟨?_, (mulR.summable hsum_mT).congr hterm_eq⟩
    rw [delayedMittagLeffler_eq_tsum_delayBox_of_le A B F hr μ α 1 (M := T) hs0 hr_nn
      (by linarith)]
    change mulR (∑' k : ℕ, _) = _; rw [mulR.map_tsum hsum_mT]; exact tsum_congr hterm_eq
  · have hzero (k : ℕ) : (∑ ι ∈ delayBox r T, delayedRightTerm A B F r μ α m s k ι) = 0 :=
      Finset.sum_eq_zero fun ι _ ↦ by
        dsimp only [delayedRightTerm]
        by_cases hm : 0 < ι m
        · simp only [show ¬ delaySum r ι ≤ s by linarith [single_delay_le_delaySum_hom hr hm],
            ↓reduceIte]
        · simp [hm]
    refine ⟨?_, (summable_zero (α := E →L[ℝ] E)).congr fun k ↦ (hzero k).symm⟩
    rw [delayedMittagLeffler_of_lt A B F r μ α 1 (not_le.mp hrm), zero_mul]
    exact ((tsum_congr hzero).trans tsum_zero).symm

omit [CompleteSpace E] in
lemma constHistoryKernelSol_of_nonneg {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) {α : ℝ} (hα0 : 0 < α)
    (hr : ∀ m : Fin d, 0 < r m) (φ : ℝ → E) {s : ℝ} (hs : 0 ≤ s) :
    constHistoryKernelSol A B F r μ α φ s =
      delayedMittagLeffler A B F r μ α 1 s 0 (φ 0) -
        ∑ m : Fin d, delayedMittagLeffler A B F r μ α 1 s (r m) (A m (φ 0)) := by
  rcases hs.eq_or_lt with rfl | hs0
  · rw [constHistoryKernelSol_of_nonpos A B F r μ α φ le_rfl,
      delayedMittagLeffler_zero_zero A B F r μ hα0, one_apply_eq_self,
      Finset.sum_eq_zero fun m _ ↦ by
        rw [delayedMittagLeffler_zero_pos A B F r μ α (hr m), zero_apply], sub_zero]
  · simp only [constHistoryKernelSol_def, not_le.mpr hs0, ↓reduceIte,
      sub_apply, sum_apply, mul_apply_eq_comp]

omit [CompleteSpace E] in
private lemma constHistory_coeffDiff_norm_le {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) {S₀ : ℕ} (k : ℕ) {ι : Fin d → ℕ} (hS : (∑ m : Fin d, ι m) ≤ S₀) :
    ‖delayedMatrixCoeff A B F (k + 1) ι - ∑ m : Fin d, if 0 < ι m then
      delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) * A m else 0‖ ≤
      (1 + ∑ m : Fin d, ‖A m‖) * (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ S₀ *
        (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ k := by
  let M₀ := (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ S₀
  have hpow (ι' : Fin d → ℕ) (hS' : (∑ m : Fin d, ι' m) ≤ S₀) :
      ‖delayedMatrixCoeff A B F (k + 1) ι'‖ ≤ M₀ * (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ k := by
    have hA : (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, ι' m) ≤ M₀ :=
      pow_le_pow_right₀ (by have := le_max_left 1 (∑ m : Fin d, ‖A m‖); linarith) hS'
    exact (norm_delayedMatrixCoeff_le_two_pow A B F
      ContinuousLinearMap.norm_id_le k ι').trans (by gcongr)
  have h2 : ‖∑ m : Fin d, if 0 < ι m then
        delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) * A m else 0‖ ≤
      (∑ m : Fin d, ‖A m‖) * (M₀ * (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ k) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ ↦ ?_).trans_eq
      (Finset.sum_mul _ _ _).symm)
    split_ifs with hm
    · rw [mul_comm (‖A m‖)]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (hpow _ (by have := sum_update_sub_one_add_one_hom hm; omega)) (norm_nonneg (A m)))
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg (A m)) (by positivity)
  exact (norm_sub_le _ _).trans ((add_le_add (hpow ι hS) h2).trans_eq (by ring))

/-- Continuity on $[-r, T]$ of `constHistoryKernelSol A B F r μ α φ` for any continuous history
$\varphi \in C([-r, 0], E)$, any $T \ge 0$, any admissible fractional scale $\mu$, and **arbitrary
noncommutative** operators $A_m, B, F_m$. -/
theorem continuousOn_constHistoryKernelSol_aux {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {φ : ℝ → E}
    (hα0 : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    (hφ : ContinuousOn φ (Icc (-delayRadius r) 0)) :
    ContinuousOn (constHistoryKernelSol A B F r μ α φ) (Icc (-delayRadius r) T) := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  let coeffDiff (k : ℕ) (ι : Fin d → ℕ) : E →L[ℝ] E :=
    delayedMatrixCoeff A B F (k + 1) ι - ∑ m : Fin d, if 0 < ι m then
      delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) * A m else 0
  let term (k : ℕ) (t : ℝ) (ι : Fin d → ℕ) : E →L[ℝ] E := if delaySum r ι ≤ t then
    ((μ t - μ (delaySum r ι)) ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) • coeffDiff k ι
    else 0
  let K (t : ℝ) : E →L[ℝ] E := delayedMittagLeffler A B F r μ α 1 t 0 -
    ∑ m : Fin d, delayedMittagLeffler A B F r μ α 1 t (r m) * A m
  have hser : ∀ t ∈ Icc 0 T, K t = ∑' k : ℕ, ∑ ι ∈ delayBox r T, term k t ι := by
    intro t ht
    have h0 := delayedMittagLeffler_eq_tsum_delayBox_of_le A B F hr μ α 1 ht.1 le_rfl
      (by linarith [ht.2])
    have hsum0 := (summable_delayedMittagLeffler_sum A B F (fun m ↦ (hr m).le) hα0 ht.1 le_rfl
      (hμ_mono.mono (Icc_subset_Icc_right (by simp [hT, ht.2]))) (β := 1)).congr fun k ↦
        Finset.sum_subset (delayBox_subset_of_le (fun j ↦ (hr j).le) (by linarith [ht.2]))
          fun ι _ hnot ↦ delayedMittagLefflerTerm_eq_zero_of_lt A B F r μ α 1
            (by have h1 := (mem_delayBox_iff hr).not.mp hnot; linarith)
    have hm := fun m ↦ delayedMittagLeffler_mul_right_series A B F hα0 hμ hr ht.1 ht.2 m
    dsimp only [K]; rw [h0]; simp_rw [fun m ↦ (hm m).1]
    rw [← Summable.tsum_finsetSum fun m _ ↦ (hm m).2,
      ← Summable.tsum_sub hsum0 (summable_sum (s := Finset.univ) fun m _ ↦ (hm m).2)]
    refine tsum_congr fun k ↦ ?_; rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ι _ ↦ ?_; rw [delayedMittagLefflerTerm_def, zero_add]
    dsimp only [delayedRightTerm, term, coeffDiff]
    by_cases hle : delaySum r ι ≤ t
    · simp only [hle, ↓reduceIte, show (k : ℝ) * α + 1 - 1 = (k : ℝ) * α by ring,
        ← Finset.smul_sum, ← smul_sub]
    · simp [hle]
  let Δ := max 1 (μ T - μ 0)
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let S₀ := ∑ m : Fin d, Nat.floor (T / r m)
  let M₀ := (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ S₀
  let C₀ := ((delayBox r T).card : ℝ) * (1 + ∑ m : Fin d, ‖A m‖) * M₀
  let R₀ := 2 * (‖B‖ + ∑ m : Fin d, ‖F m‖) * Δ ^ α
  have hsum_u : Summable fun k : ℕ ↦ C₀ * (R₀ ^ k / Real.Gamma ((k : ℝ) * α + 1)) := by
    have hb0 : 0 ≤ ‖B‖ + ∑ m : Fin d, ‖F m‖ :=
      add_nonneg (norm_nonneg B) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have ha0 : 0 ≤ ∑ m : Fin d, ‖A m‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hbase := (Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα0)
      (1 : ℂ) (R := R₀) (by positivity)).mul_left C₀
    refine hbase.congr fun k ↦ ?_
    rw [show (α : ℂ) * (k : ℕ) + (1 : ℂ) = (((k : ℝ) * α + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
  have hcont_term : ∀ k : ℕ, ContinuousOn (fun t ↦ ∑ ι ∈ delayBox r T, term k t ι) (Icc 0 T) := by
    intro k; cases k with
    | zero =>
      refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : E →L[ℝ] E)) (Icc 0 T)).congr
        fun t ht ↦ ?_
      have h0_mem : (0 : Fin d → ℕ) ∈ delayBox r T := (mem_delayBox_iff hr).mpr (by simp [hT])
      refine (Finset.sum_eq_single (0 : Fin d → ℕ) (fun ι _ hne ↦ by
        simp [term, coeffDiff, delayedMatrixCoeff_one_neutral_sub_right, hne])
        (fun hnot ↦ absurd h0_mem hnot)).trans ?_
      simp [term, coeffDiff, ht.1]
    | succ j =>
      have hjα : 0 < ((j + 1 : ℕ) : ℝ) * α := by positivity
      refine continuousOn_finsetSum (delayBox r T) fun ι _ ↦ ?_
      by_cases hct : delaySum r ι ≤ T
      · have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
        refine ((ContinuousOn.div_const (ContinuousOn.rpow_const
          ((continuousOn_const (c := (0 : ℝ))).sup
            (hμ.continuousOn.sub (continuousOn_const (c := μ (delaySum r ι)))))
          fun _ _ ↦ Or.inr hjα.le) (Real.Gamma (((j + 1 : ℕ) : ℝ) * α + 1))).smul
            (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ coeffDiff (j + 1) ι)
              (Icc 0 T))).congr fun t ht ↦ ?_
        dsimp only [term]
        by_cases hle : delaySum r ι ≤ t
        · simp [hle, max_eq_right (sub_nonneg.mpr (hμ_mono ⟨hc0, hct⟩ ht hle))]
        · simp [hle, max_eq_left (sub_nonpos.mpr (hμ_mono ht ⟨hc0, hct⟩ (not_le.mp hle).le)),
            Real.zero_rpow (by positivity : ((j : ℝ) + 1) * α ≠ 0)]
      · exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : E →L[ℝ] E)) (Icc 0 T)).congr
          fun t ht ↦ by simp [term, show ¬ delaySum r ι ≤ t from fun h ↦ hct (h.trans ht.2)]
  have hbound_term (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
      ‖∑ ι ∈ delayBox r T, term k t ι‖ ≤ C₀ * (R₀ ^ k / Real.Gamma ((k : ℝ) * α + 1)) := by
    let B₀ := (1 + ∑ m : Fin d, ‖A m‖) * M₀ * (R₀ ^ k / Real.Gamma ((k : ℝ) * α + 1))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul (delayBox r T) _ B₀
      fun ι hι ↦ ?_).trans_eq (by rw [nsmul_eq_mul]; dsimp only [B₀, C₀]; ring))
    have hS : (∑ m : Fin d, ι m) ≤ S₀ := Finset.sum_le_sum fun m _ ↦ Nat.le_floor
      ((le_div_iff₀ (hr m)).mpr ((Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (hr j).le) (Finset.mem_univ m)).trans ((mem_delayBox_iff hr).mp hι)))
    have hG_pos : 0 < Real.Gamma ((k : ℝ) * α + 1) := Real.Gamma_pos_of_pos (by positivity)
    have ha0 : 0 ≤ ∑ m : Fin d, ‖A m‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [term]
    split_ifs with hle
    · have hδ_nn : 0 ≤ μ t - μ (delaySum r ι) :=
        sub_nonneg.mpr (hμ_mono ⟨delaySum_nonneg (fun m ↦ (hr m).le) ι, hle.trans ht.2⟩ ht hle)
      have hδ_le : μ t - μ (delaySum r ι) ≤ Δ := (sub_le_sub (hμ_mono ht (right_mem_Icc.mpr hT)
        ht.2) (hμ_mono (left_mem_Icc.mpr hT) ⟨delaySum_nonneg (fun m ↦ (hr m).le) ι,
          hle.trans ht.2⟩ (delaySum_nonneg (fun m ↦ (hr m).le) ι))).trans (le_max_right 1 _)
      have hrpow : (μ t - μ (delaySum r ι)) ^ ((k : ℝ) * α) ≤ (Δ ^ α) ^ k := by
        rw [← Real.rpow_natCast (Δ ^ α), ← Real.rpow_mul hΔ_pos.le, mul_comm α (k : ℝ)]
        exact Real.rpow_le_rpow hδ_nn hδ_le (by positivity)
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hδ_nn _),
        abs_of_pos hG_pos]
      refine (mul_le_mul (div_le_div_of_nonneg_right hrpow hG_pos.le)
        (constHistory_coeffDiff_norm_le A B F k hS) (norm_nonneg _)
        (div_nonneg (pow_nonneg (Real.rpow_nonneg hΔ_pos.le _) _) hG_pos.le)).trans_eq ?_
      dsimp only [B₀, R₀]; simp only [mul_pow]; ring
    · rw [norm_zero]; dsimp only [B₀]; positivity
  have hK_cont : ContinuousOn K (Icc 0 T) :=
    (continuousOn_tsum hcont_term hsum_u fun k t ht ↦ hbound_term k ht).congr hser
  have hpos_cont : ContinuousOn (constHistoryKernelSol A B F r μ α φ) (Icc 0 T) := by
    refine ((ContinuousLinearMap.apply ℝ E (φ 0)).continuous.comp_continuousOn hK_cont).congr
      fun t ht ↦ ?_
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [constHistoryKernelSol_of_nonpos A B F r μ α φ le_rfl]
      dsimp only [K, Function.comp_apply, ContinuousLinearMap.apply_apply]
      rw [delayedMittagLeffler_zero_zero A B F r μ hα0,
        Finset.sum_eq_zero fun m _ ↦ by
          rw [delayedMittagLeffler_zero_pos A B F r μ α (hr m), zero_mul],
        sub_zero, one_apply_eq_self]
    · simp only [constHistoryKernelSol_def, not_le.mpr ht0, ↓reduceIte]; rfl
  rw [← Icc_union_Icc_eq_Icc (neg_nonpos.mpr (delayRadius_nonneg r)) hT]
  exact (hφ.congr fun t ht ↦ constHistoryKernelSol_of_nonpos A B F r μ α φ ht.2).union_of_isClosed
    hpos_cont isClosed_Icc isClosed_Icc

end ConstHistoryContinuity

end

end Papers.arxiv_2206_10002
