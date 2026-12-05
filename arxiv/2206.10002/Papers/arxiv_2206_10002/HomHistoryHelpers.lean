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

public import Papers.arxiv_2206_10002.RepresentationTheorems
import Papers.arxiv_2206_10002.ConstHistoryContinuity
import Papers.arxiv_2206_10002.ConstHistoryVolterra

/-!
# Homogeneous History-Representation Helpers (Section 2.2, Theorem 8)

Proves the auxiliary continuity, piecewise Volterra reduction, and small-delay ($T \le r_m$)
solution machinery for `homHistoryKernelSol` on affine scales $\mu$ and **arbitrary
noncommutative** operators $A_m, B, F_m$ from Mustafa Aydin and Nazim I. Mahmudov, *The
$\mu$-neutral fractional multi-delayed differential equations* (`arXiv:2206.10002v1`,
`main.tex`, lines 410–416):

- `isLinearNeutralSol_hom_history_of_const_equiv`: general criterion reducing `homHistoryKernelSol`
  solving the homogeneous system to constant-history equivalence of `constHistoryKernelSol` and
  annihilation of $A_m ({}_{(-r_m)^+}^C \beth_\mu^\alpha \varphi)(s - r_m)$.
- `isLinearNeutralSol_hom_history_of_le_delay_aux`: repaired **Theorem 8**
  on $[0, T]$ with $T \le r_m$ for any $C^1([-r, 0], E)$ history $\varphi$.
-/

namespace Papers.arxiv_2206_10002

public section

open Filter FractionalCalculus MeasureTheory Set
open scoped ContDiff Topology

section HomHistoryHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompleteSpace E]

private lemma homHistoryKernelSol_continuousOn_and_eq {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {φ : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m) (hφ : ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0)) :
    AEStronglyMeasurable (historyForcing A F r μ α φ) (volume.restrict (Ioo 0 T)) ∧
    (∃ Mh ≥ 0, ∀ u ∈ Ioo 0 T, ‖historyForcing A F r μ α φ u‖ ≤ Mh) ∧
    ContinuousOn (constHistoryKernelSol A B F r μ α φ) (Icc (-delayRadius r) T) ∧
    ContinuousOn (inhomNeutralSol A B F r μ α (historyForcing A F r μ α φ))
      (Icc (-delayRadius r) T) ∧
    EqOn (homHistoryKernelSol A B F r μ α φ)
      (constHistoryKernelSol A B F r μ α φ +
        inhomNeutralSol A B F r μ α (historyForcing A F r μ α φ)) (Icc (-delayRadius r) T) ∧
    ContinuousOn (homHistoryKernelSol A B F r μ α φ) (Icc (-delayRadius r) T) := by
  have hμ_scale : IsFractionalScale μ 0 T := hμ.isFractionalScale 0 T
  obtain ⟨_, hf_meas, Mh, hMh, hf_bound⟩ :=
    historyForcing_continuousOn_and_bounded A F (T := T) hα1 hμ hr hφ
  have hx₀_cont := continuousOn_constHistoryKernelSol_aux A B F hα0 hT hμ_scale hr hφ.continuousOn
  have hy_cont := continuousOn_inhomNeutralSol A B F hα0 hα1 hT hμ hr hf_meas hf_bound
  have hw_eq : EqOn (homHistoryKernelSol A B F r μ α φ)
      (constHistoryKernelSol A B F r μ α φ +
        inhomNeutralSol A B F r μ α (historyForcing A F r μ α φ))
      (Icc (-delayRadius r) T) := fun t ht ↦ by
    rcases le_or_gt t 0 with ht0 | ht0
    · simp [Pi.add_apply, homHistoryKernelSol_of_nonpos A B F r μ α φ ht0,
        constHistoryKernelSol_of_nonpos A B F r μ α φ ht0,
        inhomNeutralSol_of_nonpos A B F r μ α _ ht0]
    · exact homHistoryKernelSol_eq_constHistory_add_inhom A B F hα0 hα1 hT hμ hr hφ
        ⟨ht0.le, ht.2⟩
  exact ⟨hf_meas, ⟨Mh, hMh, hf_bound⟩, hx₀_cont, hy_cont, hw_eq,
    (hx₀_cont.add hy_cont).congr hw_eq⟩

omit [CompleteSpace E] in
private lemma psiRiemannLiouvilleIntegrable_neutralLinearRhs_inhom {α T Mh : ℝ} {μ : ℝ → ℝ}
    {d : ℕ} {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) {h : ℝ → E} (hα0 : 0 < α)
    (hμ_scale : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    (hy_cont : ContinuousOn (inhomNeutralSol A B F r μ α h) (Icc (-delayRadius r) T))
    (hf_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 T)))
    (hf_bound : ∀ u ∈ Ioo 0 T, ‖h u‖ ≤ Mh) {t : ℝ} (ht : t ∈ Icc 0 T) :
    PsiRiemannLiouvilleIntegrable α 0 μ
      (neutralLinearRhs r B F h (inhomNeutralSol A B F r μ α h)) t := by
  let y := inhomNeutralSol A B F r μ α h
  have hy_Icc : ContinuousOn y (Icc 0 T) :=
    hy_cont.mono (Icc_subset_Icc_left (neg_nonpos.mpr (delayRadius_nonneg r)))
  have hy_del (m : Fin d) : ContinuousOn (fun s ↦ y (s - r m)) (Icc 0 T) :=
    hy_cont.comp (continuousOn_id.sub continuousOn_const)
      fun s hs ↦ ⟨by linarith [hs.1, le_delayRadius r m], by linarith [hs.2, hr m]⟩
  have hcont : ContinuousOn (fun s ↦ B (y s) + ∑ m : Fin d, F m (y (s - r m))) (Icc 0 t) :=
    ((B.continuous.comp_continuousOn hy_Icc).add (continuousOn_finsetSum Finset.univ
      fun m _ ↦ (F m).continuous.comp_continuousOn (hy_del m))).mono (Icc_subset_Icc_right ht.2)
  have hsum := (psiRiemannLiouvilleIntegrable_of_continuousOn hα0
    (hμ_scale.mono (Icc_subset_Icc_right ht.2)) hcont).add
    (psiRiemannLiouvilleIntegrable_of_bounded_hom hα0 hμ_scale hf_meas hf_bound ht)
  rw [show neutralLinearRhs r B F h y =
    (fun s ↦ B (y s) + ∑ m : Fin d, F m (y (s - r m))) + h from
      funext fun s ↦ neutralLinearRhs_def r B F h y s]
  exact hsum

omit [CompleteSpace E] in
private lemma psiRiemannLiouvilleIntegrable_delayed_piecewise {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {z : ℝ → E}
    (hα0 : 0 < α) (hT : 0 ≤ T) (hμ_scale : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    (hz_cont : ContinuousOn z (Icc (-delayRadius r) T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    PsiRiemannLiouvilleIntegrable α 0 μ
      (fun s ↦ B (z s) + ∑ m : Fin d, if r m ≤ s then F m (z (s - r m)) else 0) t := by
  obtain ⟨sz, _, hz_max⟩ := (isCompact_Icc (a := -delayRadius r) (b := T)).exists_isMaxOn
    (nonempty_Icc.mpr ((neg_nonpos.mpr (delayRadius_nonneg r)).trans hT)) hz_cont.norm
  have hz_meas : AEStronglyMeasurable z (volume.restrict (Ioo 0 T)) :=
    (hz_cont.mono (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc_left (neg_nonpos.mpr (delayRadius_nonneg r))))).aestronglyMeasurable
      measurableSet_Ioo
  have hdel_meas (m : Fin d) :
      AEStronglyMeasurable (fun s ↦ if r m ≤ s then F m (z (s - r m)) else 0)
        (volume.restrict (Ioo 0 T)) := by
    have hsub : ContinuousOn (fun s ↦ F m (z (s - r m))) (Ioo 0 T ∩ Ici (r m)) :=
      (F m).continuous.comp_continuousOn (hz_cont.comp (continuousOn_id.sub continuousOn_const)
        fun s hs ↦ ⟨by linarith [hs.1.1, le_delayRadius r m], by linarith [hs.1.2, hr m]⟩)
    have hind : AEStronglyMeasurable
        ((Ici (r m)).indicator (fun s ↦ F m (z (s - r m)))) (volume.restrict (Ioo 0 T)) := by
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, inter_comm]
      exact hsub.aestronglyMeasurable (measurableSet_Ioo.inter measurableSet_Ici)
    exact hind.congr (ae_of_all _ fun s ↦ by simp [indicator, mem_Ici])
  refine psiRiemannLiouvilleIntegrable_of_bounded_hom hα0 hμ_scale
    ((B.continuous.comp_aestronglyMeasurable hz_meas).add
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦ hdel_meas m))
    (Mf := (‖B‖ + ∑ m : Fin d, ‖F m‖) * ‖z sz‖) (fun s hs ↦ ?_) ht
  have hB := (B.le_opNorm (z s)).trans (mul_le_mul_of_nonneg_left
    (hz_max ⟨(neg_nonpos.mpr (delayRadius_nonneg r)).trans hs.1.le, hs.2.le⟩) (norm_nonneg B))
  have hF : ‖∑ m : Fin d, if r m ≤ s then F m (z (s - r m)) else 0‖ ≤
      (∑ m : Fin d, ‖F m‖) * ‖z sz‖ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ ↦ by
      split_ifs with hrm
      · exact ((F m).le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (hz_max ⟨by linarith [hs.1, le_delayRadius r m], by linarith [hs.2, hr m]⟩)
          (norm_nonneg _))
      · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans_eq
      (Finset.sum_mul _ _ _).symm)
  exact (norm_add_le _ _).trans (by linarith [hB, hF])

omit [CompleteSpace E] in
private lemma homHistory_piecewise_rhs_congr {d : ℕ} {T s t : ℝ} {r : Fin d → ℝ}
    (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {x₀ xc y w φ : ℝ → E}
    (hr : ∀ m : Fin d, 0 < r m) (ht : t ∈ Icc 0 T) (hs : s ∈ Ioo 0 t)
    (hxc_eq : ∀ {u : ℝ}, 0 ≤ u → x₀ u = xc u) (hw_eq : EqOn w (x₀ + y) (Icc (-delayRadius r) T))
    (hy_np : ∀ {u : ℝ}, u ≤ 0 → y u = 0) (hw_np : ∀ {u : ℝ}, u ≤ 0 → w u = φ u) :
    (B (xc s) + ∑ m : Fin d, if r m ≤ s then F m (xc (s - r m)) else 0) +
      (B (y s) + ∑ m : Fin d, F m (y (s - r m)) +
        ∑ m : Fin d, if s < r m then F m (φ (s - r m)) else 0) =
      B (w s) + ∑ m : Fin d, F m (w (s - r m)) := by
  have hs_mem : s ∈ Icc (-delayRadius r) T :=
    ⟨(neg_nonpos.mpr (delayRadius_nonneg r)).trans hs.1.le, hs.2.le.trans ht.2⟩
  have hB : B (xc s) + B (y s) = B (w s) := by
    rw [← hxc_eq hs.1.le, ← map_add, ← Pi.add_apply, ← hw_eq hs_mem]
  have hsum_F : (∑ m : Fin d, if r m ≤ s then F m (xc (s - r m)) else 0) +
      (∑ m : Fin d, F m (y (s - r m)) + ∑ m : Fin d, if s < r m then F m (φ (s - r m)) else 0) =
      ∑ m : Fin d, F m (w (s - r m)) := by
    rw [← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hrm : r m ≤ s
    · have hsm : s - r m ∈ Icc (-delayRadius r) T :=
        ⟨by linarith [hs.1, le_delayRadius r m], by linarith [hs.2, ht.2, hr m]⟩
      simp only [hrm, not_lt.mpr hrm, ↓reduceIte, add_zero, ← hxc_eq (sub_nonneg.mpr hrm),
        ← map_add, hw_eq hsm, Pi.add_apply]
    · have hlt : s < r m := not_le.mp hrm
      have hnp : s - r m ≤ 0 := sub_nonpos.mpr hlt.le
      simp only [hrm, hlt, ↓reduceIte, zero_add, hy_np hnp, map_zero, hw_np hnp]
  rw [show (B (xc s) + ∑ m : Fin d, if r m ≤ s then F m (xc (s - r m)) else 0) +
      (B (y s) + ∑ m : Fin d, F m (y (s - r m)) +
        ∑ m : Fin d, if s < r m then F m (φ (s - r m)) else 0) =
      (B (xc s) + B (y s)) + ((∑ m : Fin d, if r m ≤ s then F m (xc (s - r m)) else 0) +
        (∑ m : Fin d, F m (y (s - r m)) +
          ∑ m : Fin d, if s < r m then F m (φ (s - r m)) else 0)) by abel, hB, hsum_F]

lemma isLinearNeutralSol_hom_history_of_const_equiv {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {φ : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m) (hφ : ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0))
    (hxc_eq : ∀ {u : ℝ}, 0 ≤ u →
      constHistoryKernelSol A B F r μ α φ u =
        constHistoryKernelSol A B F r μ α (fun _ ↦ φ 0) u)
    (hnd_xc : ∀ t ∈ Icc 0 T,
      neutralDiff r A (constHistoryKernelSol A B F r μ α φ) t -
        neutralDiff r A (constHistoryKernelSol A B F r μ α φ) 0 =
      neutralDiff r A (constHistoryKernelSol A B F r μ α (fun _ ↦ φ 0)) t -
        neutralDiff r A (constHistoryKernelSol A B F r μ α (fun _ ↦ φ 0)) 0)
    (hA_cap : ∀ m : Fin d, ∀ s ∈ Ioo 0 T, A m (psiCaputoDeriv α (-r m) μ φ (s - r m)) = 0) :
    IsLinearNeutralSol α T μ r A B F φ 0 (homHistoryKernelSol A B F r μ α φ) := by
  have hμ_scale : IsFractionalScale μ 0 T := hμ.isFractionalScale 0 T
  have hr_nn : ∀ m : Fin d, 0 ≤ r m := fun m ↦ (hr m).le
  obtain ⟨hf_meas, ⟨Mh, _, hf_bound⟩, _, hy_cont, hw_eq, hw_cont⟩ :=
    homHistoryKernelSol_continuousOn_and_eq A B F hα0 hα1 hT hμ hr hφ
  let x₀ := constHistoryKernelSol A B F r μ α φ
  let xc := constHistoryKernelSol A B F r μ α (fun _ ↦ φ 0)
  let y := inhomNeutralSol A B F r μ α (historyForcing A F r μ α φ)
  let w := homHistoryKernelSol A B F r μ α φ
  have hxc_cont : ContinuousOn xc (Icc (-delayRadius r) T) :=
    continuousOn_constHistoryKernelSol_aux A B F hα0 hT hμ_scale hr continuousOn_const
  rw [isLinearNeutralSol_iff_volterra hα0 hα1 hμ_scale hr_nn (g := 0) continuousOn_const]
  refine ⟨hw_cont, fun t ht ↦ homHistoryKernelSol_of_nonpos A B F r μ α φ ht.2, fun t ht ↦ ?_⟩
  have hnd_w : neutralDiff r A w t - neutralDiff r A w 0 =
      (neutralDiff r A xc t - neutralDiff r A xc 0) + neutralDiff r A y t := by
    have hy0 : neutralDiff r A y 0 = 0 := by
      simp only [neutralDiff_def, y, inhomNeutralSol_of_nonpos A B F r μ α _ le_rfl, zero_sub]
      rw [Finset.sum_eq_zero fun m _ ↦ by
        rw [inhomNeutralSol_of_nonpos A B F r μ α _ (neg_nonpos.mpr (hr m).le), map_zero],
        neg_zero]
    dsimp only [y] at hy0
    dsimp only [w, x₀, y]
    rw [neutralDiff_congr_on A hr_nn hw_eq ht,
      neutralDiff_congr_on A hr_nn hw_eq (left_mem_Icc.mpr hT), neutralDiff_add]
    simp only [Pi.add_apply]
    rw [hy0, add_zero, ← hnd_xc t ht]; abel
  have hrhs₁_int :=
    psiRiemannLiouvilleIntegrable_delayed_piecewise B F hα0 hT hμ_scale hr hxc_cont ht
  have hrhs₂_int := psiRiemannLiouvilleIntegrable_neutralLinearRhs_inhom A B F hα0 hμ_scale hr
    hy_cont hf_meas hf_bound ht
  rw [← sub_eq_iff_eq_add', hnd_w, constHistoryKernelSol_volterra A B F (φ 0) hα0 hT hμ hr ht,
    inhomNeutralSol_volterra A B F hα0 hα1 hT hμ hr hf_meas hf_bound ht,
    ← psiRiemannLiouvilleIntegral_add hrhs₁_int hrhs₂_int]
  refine psiRiemannLiouvilleIntegral_congr fun s hs ↦ ?_
  have hzero_cap : (∑ m : Fin d, if s < r m then
      F m (φ (s - r m)) + A m (psiCaputoDeriv α (-r m) μ φ (s - r m)) else 0) =
      ∑ m : Fin d, if s < r m then F m (φ (s - r m)) else 0 :=
    Finset.sum_congr rfl fun m _ ↦ by
      split_ifs <;> [simp [hA_cap m s ⟨hs.1, hs.2.trans_le ht.2⟩]; rfl]
  simp only [Pi.add_apply, neutralLinearRhs_def, historyForcing_def, hzero_cap, Pi.zero_apply,
    add_zero]
  exact homHistory_piecewise_rhs_congr B F hr ht hs hxc_eq hw_eq
    (fun h ↦ inhomNeutralSol_of_nonpos A B F r μ α _ h)
    (fun h ↦ homHistoryKernelSol_of_nonpos A B F r μ α φ h)

omit [CompleteSpace E] in
private lemma continuousOn_psiCaputoDeriv_shift_sub {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} {φ : ℝ → E} (hα1 : α < 1) (hμ : IsAffineScale μ) (hr : ∀ m : Fin d, 0 < r m)
    (hφ : ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hTr : ∀ m : Fin d, T ≤ r m) (m : Fin d) :
    ContinuousOn (fun s ↦ psiCaputoDeriv α (-r m) μ φ (s - r m)) (Icc 0 t) := by
  have hμ_m := hμ.isFractionalScale (-r m) 0
  let dφ_w := derivWithin φ (Icc (-delayRadius r) 0)
  have hdφ_w : ContinuousOn dφ_w (Icc (-r m) 0) :=
    (hφ.continuousOn_derivWithin (uniqueDiffOn_Icc (neg_lt_zero.mpr (delayRadius_pos ⟨m, hr m⟩)))
      le_rfl).mono (Icc_subset_Icc_left (neg_le_neg (le_delayRadius r m)))
  have hcap : ContinuousOn (fun u ↦ psiCaputoDeriv α (-r m) μ φ u) (Icc (-r m) 0) :=
    (continuousOn_psiRiemannLiouvilleIntegral (sub_pos.mpr hα1) (neg_nonpos.mpr (hr m).le) hμ_m
      ((hμ_m.continuousOn_deriv.inv₀ fun z hz ↦ hμ_m.deriv_ne_zero hz).smul hdφ_w)).congr
      fun u hu ↦ by
        rcases eq_or_lt_of_le hu.1 with rfl | _
        · simp only [psiCaputoDeriv_def, psiRiemannLiouvilleIntegral_same]
        · rw [psiCaputoDeriv_def]
          exact psiRiemannLiouvilleIntegral_congr fun z hz ↦ by
            dsimp only [dφ_w, Pi.smul_apply, Pi.inv_apply]; congr 1
            exact (derivWithin_of_mem_nhds (Icc_mem_nhds
              (lt_of_le_of_lt (neg_le_neg (le_delayRadius r m)) hz.1)
              (hz.2.trans_le hu.2))).symm
  exact hcap.comp (continuousOn_id.sub continuousOn_const)
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2, ht.2, hTr m]⟩

omit [CompleteSpace E] in
private lemma continuousOn_le_delay_g1 {T t : ℝ} {d : ℕ} {r : Fin d → ℝ}
    (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {y φ : ℝ → E}
    (hTr : ∀ m : Fin d, T ≤ r m) (ht : t ∈ Icc 0 T)
    (hy_cont : ContinuousOn y (Icc (-delayRadius r) T))
    (hφ_cont : ContinuousOn φ (Icc (-delayRadius r) 0)) :
    ContinuousOn (fun s ↦ B (y s) + ∑ m : Fin d, F m (φ (s - r m))) (Icc 0 t) :=
  (B.continuous.comp_continuousOn
    (hy_cont.mono (Icc_subset_Icc (neg_nonpos.mpr (delayRadius_nonneg r)) ht.2))).add
    (continuousOn_finsetSum Finset.univ fun m _ ↦
      (F m).continuous.comp_continuousOn (hφ_cont.comp (continuousOn_id.sub continuousOn_const)
        fun s hs ↦ ⟨by linarith [hs.1, le_delayRadius r m], by linarith [hs.2, ht.2, hTr m]⟩))

private lemma homHistory_le_delay_rhs_y {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {φ : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m) (hTr : ∀ m : Fin d, T ≤ r m)
    (hφ : ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    psiRiemannLiouvilleIntegral α 0 μ
        (neutralLinearRhs r B F (historyForcing A F r μ α φ)
          (inhomNeutralSol A B F r μ α (historyForcing A F r μ α φ))) t =
      psiRiemannLiouvilleIntegral α 0 μ (fun s ↦
        B (inhomNeutralSol A B F r μ α (historyForcing A F r μ α φ) s) +
          ∑ m : Fin d, F m (φ (s - r m))) t +
      ∑ m : Fin d, A m (φ (t - r m) - φ (-r m)) := by
  have hμ_t := (hμ.isFractionalScale 0 T).mono (Icc_subset_Icc_right ht.2)
  obtain ⟨_, hf_meas, Mh, _, hf_bound⟩ :=
    historyForcing_continuousOn_and_bounded A F (T := T) hα1 hμ hr hφ
  have hy_cont := continuousOn_inhomNeutralSol A B F hα0 hα1 hT hμ hr hf_meas hf_bound
  let y := inhomNeutralSol A B F r μ α (historyForcing A F r μ α φ)
  let g₁ (s : ℝ) : E := B (y s) + ∑ m : Fin d, F m (φ (s - r m))
  let g₂ (s : ℝ) : E := ∑ m : Fin d, A m (psiCaputoDeriv α (-r m) μ φ (s - r m))
  have hg₁_cont := continuousOn_le_delay_g1 B F hTr ht hy_cont hφ.continuousOn
  have hcongr : EqOn (neutralLinearRhs r B F (historyForcing A F r μ α φ) y)
      (g₁ + g₂) (Ioo 0 t) := fun s hs ↦ by
    have hst : s < T := hs.2.trans_le ht.2
    simp only [neutralLinearRhs_def, historyForcing_def, g₁, g₂, Pi.add_apply]
    have hydel : ∑ m : Fin d, F m (y (s - r m)) = 0 := Finset.sum_eq_zero fun m _ ↦ by
      dsimp only [y]; rw [inhomNeutralSol_of_nonpos A B F r μ α _ (by linarith [hst, hTr m]),
        map_zero]
    have hite : (∑ m : Fin d, if s < r m then
        F m (φ (s - r m)) + A m (psiCaputoDeriv α (-r m) μ φ (s - r m)) else 0) =
        (∑ m : Fin d, F m (φ (s - r m))) +
          ∑ m : Fin d, A m (psiCaputoDeriv α (-r m) μ φ (s - r m)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by simp only [hst.trans_le (hTr m), ↓reduceIte]
    rw [hydel, add_zero, hite]; abel
  have hcap_cont := continuousOn_psiCaputoDeriv_shift_sub hα1 hμ hr hφ ht hTr
  have hg₂_cont (m : Fin d) :
      ContinuousOn (fun s ↦ A m (psiCaputoDeriv α (-r m) μ φ (s - r m))) (Icc 0 t) :=
    (A m).continuous.comp_continuousOn (hcap_cont m)
  rw [psiRiemannLiouvilleIntegral_congr hcongr,
    psiRiemannLiouvilleIntegral_add
      (psiRiemannLiouvilleIntegrable_of_continuousOn hα0 hμ_t hg₁_cont)
      (psiRiemannLiouvilleIntegrable_of_continuousOn hα0 hμ_t
        (continuousOn_finsetSum Finset.univ fun m _ ↦ hg₂_cont m))]
  congr 1
  rw [(psiRiemannLiouvilleIntegral_finset_sum_hom Finset.univ
    (fun m s ↦ A m (psiCaputoDeriv α (-r m) μ φ (s - r m))) fun m _ ↦
      psiRiemannLiouvilleIntegrable_of_continuousOn hα0 hμ_t (hg₂_cont m)).2]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hint_m : IntegrableOn (fun s ↦
      (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) •
        psiCaputoDeriv α (-r m) μ φ (s - r m)) (Ioo 0 t) := by
    have hi := psiRiemannLiouvilleIntegrable_of_continuousOn hα0 hμ_t (hcap_cont m)
    rwa [psiRiemannLiouvilleIntegrable_iff] at hi
  rw [psiRiemannLiouvilleIntegral_def]
  have hpull : (∫ s in Ioo 0 t, (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) •
        A m (psiCaputoDeriv α (-r m) μ φ (s - r m))) = A m (∫ s in Ioo 0 t,
        (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) •
          psiCaputoDeriv α (-r m) μ φ (s - r m)) := by
    rw [← (A m).integral_comp_comm hint_m]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ((A m).map_smul _ _).symm
  rw [hpull, psiRL_shift_Ioo hμ, ← psiRiemannLiouvilleIntegral_def]
  congr 1
  exact psiRiemannLiouvilleIntegral_psiCaputoDeriv hα0 hα1 (hμ.isFractionalScale (-r m) 0)
    (hφ.mono (Icc_subset_Icc_left (neg_le_neg (le_delayRadius r m))))
    ⟨by linarith [ht.1], by linarith [ht.2, hTr m]⟩

/-- **Theorem 8** (`\label{thmessential2}`, `main.tex:410-416`, repaired on `[0, T]` with
$T \le r_m$): for any $C^1([-r, 0], E)$ initial history $\varphi$ (including $\varphi(0) \ne 0$),
any strictly increasing affine scale $\mu$, and **arbitrary noncommutative** operators
$A_m, B, F_m$, `homHistoryKernelSol` is an exact solution of the homogeneous linear $\mu$-neutral
fractional multi-delayed system whenever $T \le r_m$ for all $m$. -/
theorem isLinearNeutralSol_hom_history_of_le_delay_aux {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {φ : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m) (hTr : ∀ m : Fin d, T ≤ r m)
    (hφ : ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0)) :
    IsLinearNeutralSol α T μ r A B F φ 0 (homHistoryKernelSol A B F r μ α φ) := by
  have hμ_scale : IsFractionalScale μ 0 T := hμ.isFractionalScale 0 T
  obtain ⟨hf_meas, ⟨Mh, _, hf_bound⟩, hx₀_cont, hy_cont, hw_eq, hw_cont⟩ :=
    homHistoryKernelSol_continuousOn_and_eq A B F hα0 hα1 hT hμ hr hφ
  let x₀ := constHistoryKernelSol A B F r μ α φ
  let y := inhomNeutralSol A B F r μ α (historyForcing A F r μ α φ)
  let w := homHistoryKernelSol A B F r μ α φ
  rw [isLinearNeutralSol_iff_volterra hα0 hα1 hμ_scale (fun m ↦ (hr m).le)
    (g := 0) continuousOn_const]
  refine ⟨hw_cont, fun t ht ↦ homHistoryKernelSol_of_nonpos A B F r μ α φ ht.2, fun t ht ↦ ?_⟩
  have hdiff_w : neutralDiff r A w t - neutralDiff r A w 0 =
      (x₀ t - φ 0) + neutralDiff r A y t - ∑ m : Fin d, A m (φ (t - r m) - φ (-r m)) := by
    have hsum_w : (∑ m : Fin d, A m (w (t - r m))) - ∑ m : Fin d, A m (w (0 - r m)) =
        ∑ m : Fin d, A m (φ (t - r m) - φ (-r m)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [w]
      rw [homHistoryKernelSol_of_nonpos A B F r μ α φ (by linarith [ht.2, hTr m]),
        zero_sub, homHistoryKernelSol_of_nonpos A B F r μ α φ (neg_nonpos.mpr (hr m).le), map_sub]
    have hy_del : ∑ m : Fin d, A m (y (t - r m)) = 0 := Finset.sum_eq_zero fun m _ ↦ by
      dsimp only [y]; rw [inhomNeutralSol_of_nonpos A B F r μ α _ (by linarith [ht.2, hTr m]),
        map_zero]
    have h0_eq : w 0 = φ 0 := homHistoryKernelSol_of_nonpos A B F r μ α φ le_rfl
    have ht_eq : w t = x₀ t + y t :=
      hw_eq ⟨(neg_nonpos.mpr (delayRadius_nonneg r)).trans ht.1, ht.2⟩
    rw [neutralDiff_def, neutralDiff_def, neutralDiff_def, ht_eq, h0_eq, hy_del, sub_zero,
      ← hsum_w]; abel
  have hless_x₀ : x₀ t - φ 0 = psiRiemannLiouvilleIntegral α 0 μ (fun s ↦ B (x₀ s)) t := by
    have hl := (lemmaEssential_volterra_apply A B F hα0 hT hμ_scale hr (φ 0) ht).1
    have hL_t : lemmaEssentialLhs A B F r μ α t (φ 0) = x₀ t := by
      rcases ht.1.eq_or_lt with rfl | ht0
      · dsimp only [x₀]
        rw [lemmaEssentialLhs_zero A B F hr μ hα0, one_apply_eq_self,
          constHistoryKernelSol_of_nonpos A B F r μ α φ le_rfl]
      · dsimp only [x₀]
        simp only [lemmaEssentialLhs_def, constHistoryKernelSol_def, not_le.mpr ht0, ↓reduceIte,
          sub_apply, sum_apply]
        congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rcases lt_or_eq_of_le (ht.2.trans (hTr m)) with hlt | heq
        · rw [delayedMittagLeffler_of_lt A B F r μ α 1 hlt, mul_zero, zero_mul]
        · have h1 : delayedMittagLeffler A B F r μ α 1 t (r m) = 1 := by
            rw [heq, hμ.delayedMittagLeffler_shift_zero A B F r α 1 (hr m).le, sub_self,
              delayedMittagLeffler_zero_zero A B F r μ hα0]
          rw [h1, mul_one, one_mul]
    rw [hL_t, lemmaEssentialLhs_zero A B F hr μ hα0, one_apply_eq_self] at hl; rw [hl]
    refine psiRiemannLiouvilleIntegral_congr fun s hs ↦ ?_
    have hlt_s (m : Fin d) : s < r m := hs.2.trans_le (ht.2.trans (hTr m))
    have hz : ∑ m : Fin d, F m * delayedMittagLeffler A B F r μ α 1 s (r m) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        rw [delayedMittagLeffler_of_lt A B F r μ α 1 (hlt_s m), mul_zero]
    have hx₀_s : x₀ s = delayedMittagLeffler A B F r μ α 1 s 0 (φ 0) := by
      dsimp only [x₀]
      rw [constHistoryKernelSol_of_nonneg A B F r μ hα0 hr φ hs.1.le,
        Finset.sum_eq_zero fun m _ ↦ by
          rw [delayedMittagLeffler_of_lt A B F r μ α 1 (hlt_s m), zero_apply], sub_zero]
    rw [lemmaEssentialRhs_def, hz, add_zero, mul_apply_eq_comp, ← hx₀_s]
  let g₁ (s : ℝ) : E := B (y s) + ∑ m : Fin d, F m (φ (s - r m))
  have hg₁_cont := continuousOn_le_delay_g1 B F hTr ht hy_cont hφ.continuousOn
  rw [← sub_eq_iff_eq_add', hdiff_w, hless_x₀,
    inhomNeutralSol_volterra A B F hα0 hα1 hT hμ hr hf_meas hf_bound ht,
    homHistory_le_delay_rhs_y A B F hα0 hα1 hT hμ hr hTr hφ ht, ← add_assoc, add_sub_cancel_right]
  have hμ_t := hμ_scale.mono (Icc_subset_Icc_right ht.2)
  have hBx₀ : PsiRiemannLiouvilleIntegrable α 0 μ (fun s ↦ B (x₀ s)) t :=
    psiRiemannLiouvilleIntegrable_of_continuousOn hα0 hμ_t (B.continuous.comp_continuousOn
      (hx₀_cont.mono (Icc_subset_Icc (neg_nonpos.mpr (delayRadius_nonneg r)) ht.2)))
  rw [← psiRiemannLiouvilleIntegral_add hBx₀
    (psiRiemannLiouvilleIntegrable_of_continuousOn hα0 hμ_t hg₁_cont)]
  refine psiRiemannLiouvilleIntegral_congr fun s hs ↦ ?_
  have hst : s < T := hs.2.trans_le ht.2
  have hs_mem : s ∈ Icc (-delayRadius r) T :=
    ⟨(neg_nonpos.mpr (delayRadius_nonneg r)).trans hs.1.le, hst.le⟩
  have hw_del (m : Fin d) : homHistoryKernelSol A B F r μ α φ (s - r m) = φ (s - r m) :=
    homHistoryKernelSol_of_nonpos A B F r μ α φ (by linarith [hst, hTr m])
  simp only [Pi.add_apply, neutralLinearRhs_def, Pi.zero_apply, add_zero]
  dsimp only [g₁, x₀, y]
  rw [hw_eq hs_mem, Pi.add_apply, map_add, add_assoc]
  simp_rw [hw_del]

end HomHistoryHelpers

end

end Papers.arxiv_2206_10002
