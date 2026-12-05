module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, Martin Stynes, "A
   Posteriori Error Analysis for Variable-Coefficient Multiterm Time-Fractional Subdiffusion
   Equations", arXiv:2202.13357, https://arxiv.org/abs/2202.13357, DOI:
   https://doi.org/10.1007/s10915-022-01936-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13357.IVPComparison

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Section 2.2: Mittag-Leffler Lower Bounds and Small-Time Slope Asymptotics

Formalizes Theorem 2.3 (`\label{thm:wlowerbound}`) and Remark 2.4 (`\label{rem:w'(t)}`) of Kopteva
and Stynes (`arXiv:2202.13357`, DOI `10.1007/s10915-022-01936-2`): the sharp barrier lower bound
$w(t) \ge w_0 \max_{1 \le j \le \ell} E_{\alpha_j, 1}(-\lambda t^{\alpha_j} / \underline{q}_j)$
for multiterm fractional initial-value problems and the small-time asymptotics of
$(w(t) - w(0)) / t^{\alpha_1}$ as $t \to 0^+$.

## Main declarations

- `Papers.«arxiv-2202.13357».qMin`, `Papers.«arxiv-2202.13357».thm_wlowerbound_term`,
  `Papers.«arxiv-2202.13357».thm_wlowerbound`,
  `Papers.«arxiv-2202.13357».thm_wlowerbound_sharp_singleTerm`
- `Papers.«arxiv-2202.13357».rpowPhi`, `Papers.«arxiv-2202.13357».multitermCaputoDeriv_rpowPhi`,
  `Papers.«arxiv-2202.13357».tendsto_multitermCaputoDeriv_rpowPhi`,
  `Papers.«arxiv-2202.13357».rem_w_deriv_sandwich`,
  `Papers.«arxiv-2202.13357».rem_w_deriv_tendsto`,
  `Papers.«arxiv-2202.13357».rem_w_deriv_slope_bigO`

## Source correspondence

* `MultitermL1_apostR3.tex` (`arXiv:2202.13357v2`, `L239–300`):
  Theorem 2.5 (`qMin`, `thm_wlowerbound_term`, `thm_wlowerbound`,
  `thm_wlowerbound_sharp_singleTerm`) and Remark 2.6 (`rpowPhi`, `multitermCaputoDeriv_rpowPhi`,
  `tendsto_multitermCaputoDeriv_rpowPhi`, `rem_w_deriv_sandwich`, `rem_w_deriv_tendsto`,
  `rem_w_deriv_slope_bigO`).
-/

public section

namespace Papers.arxiv_2202_13357

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

section LowerBoundAndSlope

/-- Minimum coefficient $\underline{q}_j := \inf_{t \in [0, T]} q_j(t)$ on $[0, T]$. -/
@[expose] noncomputable def qMin {m : ℕ} (T : ℝ) (q : Fin m → ℝ → ℝ) (j : Fin m) : ℝ :=
  sInf (q j '' Icc 0 T)

/-- Definitional unfolding of `qMin`. -/
lemma qMin_def {m : ℕ} (T : ℝ) (q : Fin m → ℝ → ℝ) :
    qMin T q = fun j ↦ sInf (q j '' Icc 0 T) := rfl

@[simp, grind =] theorem qMin_apply {m : ℕ} (T : ℝ) (q : Fin m → ℝ → ℝ) (j : Fin m) :
    qMin T q j = sInf (q j '' Icc 0 T) := rfl

/-- When $0 \le T$ and $q_j$ is continuous on $[0, T]$, `qMin T q j` is the attained minimum
of $q_j$ on $[0, T]$. -/
theorem isLeast_qMin {m : ℕ} {T : ℝ} (hT : 0 ≤ T) {q : Fin m → ℝ → ℝ} {j : Fin m}
    (hq : ContinuousOn (q j) (Icc 0 T)) : IsLeast (q j '' Icc 0 T) (qMin T q j) := by
  have hcomp : IsCompact (q j '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hq
  exact ⟨hcomp.isClosed.csInf_mem ((nonempty_Icc.mpr hT).image (q j)) hcomp.bddBelow,
    fun _ hx ↦ csInf_le hcomp.bddBelow hx⟩

/-- Nonnegativity of `qMin T q j` when $0 \le T$, $q_j \in C[0, T]$, and $q_j \ge 0$ on
$[0, T]$. -/
theorem qMin_nonneg {m : ℕ} {T : ℝ} (hT : 0 ≤ T) {q : Fin m → ℝ → ℝ} {j : Fin m}
    (hq : ContinuousOn (q j) (Icc 0 T)) (hq_nn : ∀ t ∈ Icc 0 T, 0 ≤ q j t) : 0 ≤ qMin T q j := by
  obtain ⟨⟨t, ht, heq⟩, _⟩ := isLeast_qMin hT hq; exact heq ▸ hq_nn t ht

/-- Pointwise lower bound `qMin T q j ≤ q j t` for $t \in [0, T]$. -/
theorem qMin_le {m : ℕ} {T : ℝ} (hT : 0 ≤ T) {q : Fin m → ℝ → ℝ} {j : Fin m}
    (hq : ContinuousOn (q j) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) : qMin T q j ≤ q j t :=
  (isLeast_qMin hT hq).2 ⟨t, ht, rfl⟩

private lemma barrier_timeContLipOn (T α₁ : ℝ) {αj : ℝ} (hαj : 0 < αj) (w₀ c : ℝ) :
    TimeContLipOn T α₁ (fun s ↦ w₀ * Real.mittagLefflerOne αj (-c * (max s 0) ^ αj)) := by
  let B : ℝ → ℝ := fun s ↦ w₀ * Real.mittagLefflerOne αj (-c * (max s 0) ^ αj)
  have hcont : ContinuousOn B (Icc 0 T) := continuousOn_const.mul
    ((Real.contDiff_mittagLefflerOne hαj).continuous.comp_continuousOn (continuousOn_const.mul
      ((continuous_id.max continuous_const).continuousOn.rpow_const fun _ _ ↦ Or.inr hαj.le)))
  have hpow : ContDiffOn ℝ 1 (fun s : ℝ ↦ s ^ αj) (Ioc 0 T) := fun s hs ↦
    (Real.contDiffAt_rpow_const_of_ne hs.1.ne').contDiffWithinAt
  have hml : ContDiffOn ℝ 1 (fun s : ℝ ↦ Real.mittagLefflerOne αj (-c * s ^ αj)) (Ioc 0 T) :=
    ((Real.contDiff_mittagLefflerOne hαj).of_le (by simp)).contDiffOn.comp
      (contDiffOn_const.mul hpow) (mapsTo_univ _ _)
  exact timeContLipOn_of_continuousOn_of_contDiffOn hcont
    (((contDiffOn_const (c := w₀)).mul hml).congr fun s hs ↦ by rw [max_eq_left hs.1.le])

/-- **Termwise Mittag-Leffler lower bound**: for each $j \in \{1, \dots, \ell\}$ and
$t \in [0, T]$, $w(t) \ge w_0 E_{\alpha_j, 1}(-\lambda t^{\alpha_j} / \underline{q}_j)$
(interpreted as $0$ when $\underline{q}_j = 0$). -/
theorem thm_wlowerbound_term {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_cont : ∀ i, ContinuousOn (q i) (Icc 0 T))
    (hq_nn : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t) {lam w₀ : ℝ} (hlam : 0 ≤ lam) (hw₀ : 0 ≤ w₀)
    {w v : ℝ → ℝ} (hw : TimeContLipOn T (α 0) w) (hw_init : w 0 = w₀)
    (hv_nn : ∀ t ∈ Ioc 0 T, 0 ≤ v t)
    (hivp : ∀ t ∈ Ioc 0 T, multitermCaputoDeriv α q w t + lam * w t = v t)
    (j : Fin (n + 1)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    w₀ * (if qMin T q j = 0 then 0
      else Real.mittagLeffler (α j) 1 (-lam * t ^ α j / qMin T q j)) ≤ w t := by
  by_cases hqj0 : qMin T q j = 0
  · simp only [hqj0, ↓reduceIte, mul_zero]; exact lem_v0w0 hα_anti hα_pos hα_le
      (fun i s hs ↦ hq_nn i s (Ioc_subset_Icc_self hs)) hq_sum hlam hw₀ hw hw_init hv_nn hivp t ht
  · simp only [hqj0, ↓reduceIte]
    have hqj_pos : 0 < qMin T q j := (qMin_nonneg hT (hq_cont j) (hq_nn j)).lt_of_ne' hqj0
    let c : ℝ := lam / qMin T q j; have hc : 0 ≤ c := div_nonneg hlam hqj_pos.le
    have hαj_le : α j ≤ 1 := (hα_anti.antitone (Fin.zero_le j)).trans hα_le
    let B : ℝ → ℝ := fun s ↦ w₀ * Real.mittagLefflerOne (α j) (-c * (max s 0) ^ α j)
    have hB_reg : TimeContLipOn T (α 0) B := barrier_timeContLipOn T (α 0) (hα_pos j) w₀ c
    have hB_anti : AntitoneOn B (Ici 0) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
      dsimp only [B]; refine mul_le_mul_of_nonneg_left ?_ hw₀
      rw [max_eq_left (mem_Ici.mp hs₁), max_eq_left (mem_Ici.mp hs₂), Real.mittagLefflerOne_def,
        neg_mul, neg_mul]
      exact Real.antitoneOn_mittagLeffler_neg (hα_pos j) hαj_le (by linarith)
        (mul_nonneg hc (Real.rpow_nonneg (mem_Ici.mp hs₁) _))
        (mul_nonneg hc (Real.rpow_nonneg (mem_Ici.mp hs₂) _))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mem_Ici.mp hs₁) h12 (hα_pos j).le) hc)
    have hB_deriv_at : ∀ s > 0, HasDerivAt B
        (w₀ * (-c * s ^ (α j - 1) * Real.mittagLeffler (α j) (α j) (-c * s ^ α j))) s :=
      fun s hs ↦ ((Real.hasDerivAt_mittagLefflerOne_mul_rpow (hα_pos j) (-c) hs).const_mul
        w₀).congr_of_eventuallyEq (eventuallyEq_of_mem (Ioi_mem_nhds hs)
        fun z hz ↦ by simp only [B, max_eq_left (mem_Ioi.mp hz).le])
    have hB_j : ∀ s > 0, timeFracDeriv (α j) B s = -c * B s := fun s hs ↦ by
      by_cases h1 : α j = 1
      · rw [h1, timeFracDeriv_one,
          (h1 ▸ (hB_deriv_at s hs).hasDerivWithinAt : HasDerivWithinAt B _ (Iic s) s).derivWithin
            (uniqueDiffWithinAt_Iic s)]
        dsimp only [B]; rw [h1, max_eq_left hs.le, sub_self, Real.rpow_zero, mul_one,
          ← Real.mittagLefflerOne_def]; ring
      · have hlt : α j < 1 := lt_of_le_of_ne hαj_le h1
        change timeFracDeriv (α j)
          (w₀ • fun u ↦ Real.mittagLefflerOne (α j) (-c * (max u 0) ^ α j)) s = -c * B s
        rw [timeFracDeriv_smul, timeFracDeriv_of_ne_one h1,
          marchaudCaputoZeroDeriv_mittagLefflerOne (hα_pos j) hlt hs]
        dsimp only [B, smul_eq_mul]; rw [max_eq_left hs.le]; ring
    have hB_nonpos : ∀ i : Fin (n + 1), ∀ s ∈ Ioc 0 T,
        timeFracDeriv (α i) B s ≤ 0 := fun i s hs ↦ by
      by_cases h1 : α i = 1
      · rw [h1, timeFracDeriv_one,
          ((hB_deriv_at s hs.1).hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Iic s)]
        have hml_pos : 0 < Real.mittagLeffler (α j) (α j) (-c * s ^ α j) := by
          rw [neg_mul]; exact Real.mittagLeffler_neg_pos (hα_pos j) hαj_le le_rfl
            (mul_nonneg hc (Real.rpow_nonneg hs.1.le _))
        exact mul_nonpos_of_nonneg_of_nonpos hw₀ (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (Real.rpow_nonneg hs.1.le _))
            hml_pos.le)
      · have hlt : α i < 1 := lt_of_le_of_ne ((hα_anti.antitone (Fin.zero_le i)).trans hα_le) h1
        rw [timeFracDeriv_of_ne_one h1]
        exact marchaudCaputoZeroDeriv_nonpos_of_antitoneOn (hα_pos i) hlt hs.1.le
          (hB_anti.mono Icc_subset_Ici_self)
          (hB_reg.marchaudCaputoZeroIntegrable (hs.1.trans_le hs.2) (hα_pos i) hlt hs)
    have hsub_ge : ∀ s ∈ Icc 0 T, 0 ≤ (w - B) s := by
      refine lem_v0w0_le hα_anti hα_pos hα_le
        (fun i s hs ↦ hq_nn i s (Ioc_subset_Icc_self hs)) hq_sum hlam (hw.sub hB_reg)
        (by simp [B, hw_init, Real.zero_rpow (hα_pos j).ne']) fun s hs ↦ ?_
      have hTs : 0 < T := hs.1.trans_le hs.2
      rw [(hw.toTimeBoundedLipOn hTs).multitermCaputoDeriv_sub hα_anti hα_pos hα_le q
        (hB_reg.toTimeBoundedLipOn hTs) hs]; dsimp only [Pi.sub_apply]
      have hw_eq := hivp s hs
      rw [multitermCaputoDeriv_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hw_eq
      rw [multitermCaputoDeriv_apply, multitermCaputoDeriv_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hB_j s hs.1]
      have hBs_nn : 0 ≤ B s := by
        dsimp only [B]; rw [max_eq_left hs.1.le, Real.mittagLefflerOne_def, neg_mul]
        exact mul_nonneg hw₀ (Real.mittagLeffler_neg_pos (hα_pos j) hαj_le (by linarith)
          (mul_nonneg hc (Real.rpow_nonneg hs.1.le _))).le
      have hlam_eq : lam * B s = qMin T q j * (c * B s) := by
        dsimp only [c]; field_simp [hqj_pos.ne']
      have hqj_diff : 0 ≤ (q j s - qMin T q j) * (c * B s) :=
        mul_nonneg (sub_nonneg.mpr (qMin_le hT (hq_cont j) (Ioc_subset_Icc_self hs)))
          (mul_nonneg hc hBs_nn)
      have herase_le : ∑ i ∈ Finset.univ.erase j, q i s • timeFracDeriv (α i) B s ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ by
          simpa [smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos
            (hq_nn i s (Ioc_subset_Icc_self hs)) (hB_nonpos i s hs)
      simp only [smul_eq_mul] at hw_eq herase_le ⊢; linarith [hv_nn s hs, hw_eq]
    have hBt := hsub_ge t ht
    dsimp only [Pi.sub_apply, B] at hBt; rw [max_eq_left ht.1, Real.mittagLefflerOne_def] at hBt
    have harg : -c * t ^ α j = -lam * t ^ α j / qMin T q j := by dsimp only [c]; ring
    linarith [harg ▸ hBt]

/-- **Sharp Mittag-Leffler lower bound for the multiterm initial-value problem**: for all
$t \in [0, T]$,
$w(t) \ge w_0 \max_{1 \le j \le \ell} E_{\alpha_j, 1}(-\lambda t^{\alpha_j} / \underline{q}_j)$. -/
theorem thm_wlowerbound {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_cont : ∀ i, ContinuousOn (q i) (Icc 0 T))
    (hq_nn : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t) {lam w₀ : ℝ} (hlam : 0 ≤ lam) (hw₀ : 0 ≤ w₀)
    {w v : ℝ → ℝ} (hw : TimeContLipOn T (α 0) w) (hw_init : w 0 = w₀)
    (hv_nn : ∀ t ∈ Ioc 0 T, 0 ≤ v t)
    (hivp : ∀ t ∈ Ioc 0 T, multitermCaputoDeriv α q w t + lam * w t = v t) :
    ∀ t ∈ Icc 0 T, w₀ * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n + 1) ↦
      if qMin T q j = 0 then 0
      else Real.mittagLeffler (α j) 1 (-lam * t ^ α j / qMin T q j)) ≤ w t := fun t ht ↦ by
  obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin (n + 1) ↦
    if qMin T q j = 0 then 0 else Real.mittagLeffler (α j) 1 (-lam * t ^ α j / qMin T q j))
  rw [hj₀]; exact thm_wlowerbound_term hT hα_anti hα_pos hα_le hq_cont hq_nn hq_sum hlam hw₀ hw
    hw_init hv_nn hivp j₀ ht

/-- **Sharpness of `thm_wlowerbound` for single-term constant-coefficient homogeneous IVPs**:
when $\ell = 1$, $q_1 > 0$ is constant, and $v = 0$, the Mittag-Leffler eigenfunction satisfies
all hypotheses of `thm_wlowerbound` and achieves equality identically on $[0, T]$. -/
theorem thm_wlowerbound_sharp_singleTerm {T α₀ q₀ lam w₀ : ℝ} (hT : 0 ≤ T)
    (hα0 : 0 < α₀) (hα1 : α₀ ≤ 1) (hq₀ : 0 < q₀) (hlam : 0 ≤ lam) :
    let α : Fin 1 → ℝ := fun _ ↦ α₀; let q : Fin 1 → ℝ → ℝ := fun _ _ ↦ q₀
    let w : ℝ → ℝ := fun s ↦ w₀ * Real.mittagLefflerOne α₀ (-lam * (max s 0) ^ α₀ / q₀)
    0 ≤ lam ∧ TimeContLipOn T (α 0) w ∧ w 0 = w₀ ∧
      (∀ t ∈ Ioc 0 T, multitermCaputoDeriv α q w t + lam * w t = 0) ∧
      ∀ t ∈ Icc 0 T, w t = w₀ * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 1 ↦
        if qMin T q j = 0 then 0
        else Real.mittagLeffler (α j) 1 (-lam * t ^ α j / qMin T q j)) := by
  intro α q w
  have hw_eq : w = fun s ↦ w₀ * Real.mittagLefflerOne α₀ (-(lam / q₀) * (max s 0) ^ α₀) := by
    ext s; dsimp only [w]; congr 2; ring
  have hqMin : qMin T q 0 = q₀ := le_antisymm
    (qMin_le hT (q := q) (j := 0) continuousOn_const (⟨le_rfl, hT⟩ : (0 : ℝ) ∈ Icc 0 T))
    (by
      obtain ⟨⟨_, _, heq⟩, _⟩ := isLeast_qMin hT (q := q) (j := 0) continuousOn_const
      exact heq.le)
  refine ⟨hlam, hw_eq ▸ barrier_timeContLipOn T α₀ hα0 w₀ (lam / q₀),
    by simp [w, Real.zero_rpow hα0.ne'], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [multitermCaputoDeriv_apply, Fin.sum_univ_one]; dsimp only [α, q, smul_eq_mul]
    by_cases h1 : α₀ = 1
    · subst h1; rw [timeFracDeriv_one]
      have hd : HasDerivAt w (w₀ * (-(lam / q₀) * t ^ ((1 : ℝ) - 1) *
          Real.mittagLeffler 1 1 (-(lam / q₀) * t ^ (1 : ℝ)))) t := by
        rw [hw_eq]; exact ((Real.hasDerivAt_mittagLefflerOne_mul_rpow one_pos (-(lam / q₀))
          ht.1).const_mul w₀).congr_of_eventuallyEq (eventuallyEq_of_mem (Ioi_mem_nhds ht.1)
          fun z hz ↦ by simp only [max_eq_left (mem_Ioi.mp hz).le])
      rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)]; dsimp only [w]
      rw [max_eq_left ht.1.le, sub_self, Real.rpow_zero, mul_one, Real.rpow_one,
        ← Real.mittagLefflerOne_def, show -lam * t / q₀ = -(lam / q₀) * t by ring]
      field_simp [hq₀.ne']; ring
    · have hlt : α₀ < 1 := lt_of_le_of_ne hα1 h1
      rw [hw_eq]; change q₀ * timeFracDeriv α₀
        (w₀ • fun s ↦ Real.mittagLefflerOne α₀ (-(lam / q₀) * (max s 0) ^ α₀)) t + _ = 0
      rw [timeFracDeriv_smul, timeFracDeriv_of_ne_one h1,
        marchaudCaputoZeroDeriv_mittagLefflerOne hα0 hlt ht.1]
      simp only [smul_eq_mul, max_eq_left ht.1.le]; field_simp [hq₀.ne']; ring
  · have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    simp only [huniv, Finset.sup'_singleton, hqMin, hq₀.ne', ite_false]
    dsimp only [w, α]; rw [max_eq_left ht.1, Real.mittagLefflerOne_def]

/-- Normalized fractional power test function $\phi(t) := (\max t\, 0)^{\alpha_0} /
\Gamma(1 + \alpha_0)$. -/
@[expose] noncomputable def rpowPhi (α₀ t : ℝ) : ℝ := (max t 0) ^ α₀ / Real.Gamma (1 + α₀)

/-- Definitional unfolding of `rpowPhi`. -/
lemma rpowPhi_def (α₀ : ℝ) : rpowPhi α₀ = fun t ↦ (max t 0) ^ α₀ / Real.Gamma (1 + α₀) := rfl

@[simp, grind =] theorem rpowPhi_apply (α₀ t : ℝ) :
    rpowPhi α₀ t = (max t 0) ^ α₀ / Real.Gamma (1 + α₀) := rfl

private lemma timeFracDeriv_max_rpow_self {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    timeFracDeriv α (fun s : ℝ ↦ (max s 0) ^ α) t = Real.Gamma (1 + α) := by
  by_cases h1 : α = 1
  · subst h1; rw [timeFracDeriv_one]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ (1 : ℝ)) (1 * t ^ ((1 : ℝ) - 1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_deriv (by ring)
    have heq : (fun s : ℝ ↦ (max s 0) ^ (1 : ℝ)) =ᶠ[𝓝 t] fun s ↦ s ^ (1 : ℝ) :=
      eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by rw [max_eq_left (mem_Ioi.mp hs).le]
    rw [((hd.congr_of_eventuallyEq heq).hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Iic t)]
    norm_num [Real.Gamma_two]
  · have hαlt : α < 1 := lt_of_le_of_ne hα1 h1
    rw [timeFracDeriv_of_ne_one h1]; let y : ℝ → ℝ := fun s ↦ (max s 0) ^ α
    have hy_eq : EqOn y (fun s ↦ s ^ α) (Icc 0 t) := fun s hs ↦ by simp only [y, max_eq_left hs.1]
    have hy_cont : ContinuousOn y (Icc 0 t) :=
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le).congr fun _ hs ↦ hy_eq hs
    have hpow_cd : ContDiffOn ℝ 1 (fun s : ℝ ↦ s ^ α) (Icc (t / 2) t) := fun s hs ↦
      (Real.contDiffAt_rpow_const_of_ne ((half_pos ht).trans_le hs.1).ne').contDiffWithinAt
    obtain ⟨C, hC⟩ := (hpow_cd.congr fun _ hs ↦
      hy_eq ⟨(half_pos ht).le.trans hs.1, hs.2⟩).exists_lipschitzOnWith
        one_ne_zero (convex_Icc (t / 2) t) isCompact_Icc
    have hpow_d : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s : ℝ ↦ s ^ α) (α * s ^ (α - 1)) s :=
      fun s hs ↦ (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).congr_deriv (by ring)
    have hy_deriv : EqOn (deriv y) (fun s ↦ α * s ^ (α - 1)) (Ioo 0 t) := fun s hs ↦
      ((hpow_d s hs).congr_of_eventuallyEq (eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2)
        fun z hz ↦ hy_eq (Ioo_subset_Icc_self hz))).deriv
    have hy_rl : RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) t := by
      rw [riemannLiouvilleIntegrable_iff]
      have h0 := (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
        (p := t) (q := 0) (by linarith : -1 < -α) (by linarith : -1 < α - 1)).symm
      refine IntegrableOn.congr_fun ((IntegrableOn.congr_fun
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp h0)
        (fun s hs ↦ by rw [sub_zero, abs_of_pos hs.1, abs_of_neg (sub_neg.mpr hs.2), neg_sub])
        measurableSet_Ioo).const_mul (α / Real.Gamma (1 - α))) (fun s hs ↦ ?_) measurableSet_Ioo
      rw [hy_deriv hs, smul_eq_mul, show (1 : ℝ) - α - 1 = -α by ring]; ring
    have hcap0 := caputoDeriv_sub_rpow hαlt hα0 ht
    simp only [sub_zero, sub_self, Real.rpow_zero, mul_one, add_sub_cancel_left, Real.Gamma_one,
      div_one] at hcap0
    rw [marchaudCaputoZeroDeriv_eq_caputoDeriv_of_holderOnWith hα0 hαlt (by simpa using hαlt) ht
      hy_cont hC.holderOnWith (fun s hs ↦ ((hpow_d s hs).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2)
          fun z hz ↦ hy_eq (Ioo_subset_Icc_self hz))).differentiableAt) hy_rl,
      caputoDeriv_def, riemannLiouvilleIntegral_congr (g := deriv (fun s : ℝ ↦ s ^ α)) fun s hs ↦
        (eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2)
          fun z hz ↦ hy_eq (Ioo_subset_Icc_self hz)).deriv_eq,
      ← caputoDeriv_def, hcap0, add_comm]

private lemma timeContLipOn_rpowPhi (T α₁ : ℝ) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    TimeContLipOn T α₁ (rpowPhi α₀) := by
  have hpow : ContDiffOn ℝ 1 (fun s : ℝ ↦ s ^ α₀) (Ioc 0 T) := fun s hs ↦
    (Real.contDiffAt_rpow_const_of_ne hs.1.ne').contDiffWithinAt
  exact timeContLipOn_of_continuousOn_of_contDiffOn
    (((continuous_id.max continuous_const).continuousOn.rpow_const
      fun _ _ ↦ Or.inr hα₀.le).div_const _)
    ((hpow.mul (contDiffOn_const (c := (Real.Gamma (1 + α₀))⁻¹))).congr fun s hs ↦ by
      simp only [rpowPhi_apply, max_eq_left hs.1.le, div_eq_mul_inv])

/-- Exact action of $D_t^{\bar\alpha} + \lambda$ on $\phi(t) = t^{\alpha_1} / \Gamma(1 + \alpha_1)$
for $t > 0$. -/
theorem multitermCaputoDeriv_rpowPhi {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    (q : Fin (n + 1) → ℝ → ℝ) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    multitermCaputoDeriv α q (rpowPhi (α 0)) t + lam * rpowPhi (α 0) t =
      q 0 t + (∑ i : Fin n,
        q i.succ t * t ^ (α 0 - α i.succ) / Real.Gamma (1 + α 0 - α i.succ)) +
        lam * t ^ α 0 / Real.Gamma (1 + α 0) := by
  have hG : Real.Gamma (1 + α 0) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hα_pos 0])).ne'
  have hphi_smul : rpowPhi (α 0) = (Real.Gamma (1 + α 0))⁻¹ • fun s : ℝ ↦ (max s 0) ^ α 0 := by
    ext s; simp [rpowPhi_apply, div_eq_inv_mul]
  rw [multitermCaputoDeriv_apply, Fin.sum_univ_succ]
  simp only [hphi_smul, timeFracDeriv_smul, smul_eq_mul, Pi.smul_apply, max_eq_left ht.le]
  rw [timeFracDeriv_max_rpow_self (hα_pos 0) hα_le ht, inv_mul_cancel₀ hG, mul_one,
    show lam * ((Real.Gamma (1 + α 0))⁻¹ * t ^ α 0) = lam * t ^ α 0 / Real.Gamma (1 + α 0) by ring]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt : α i.succ < α 0 := hα_anti (Fin.succ_pos i)
  rw [timeFracDeriv_max_rpow (hα_pos i.succ) (hlt.le.trans hα_le) hlt ht,
    show α 0 + 1 - α i.succ = 1 + α 0 - α i.succ by ring, show α 0 + 1 = 1 + α 0 by ring]
  field_simp [hG]

/-- As $t \to 0^+$, $(D_t^{\bar\alpha} + \lambda)\phi(t) \to q_1(0)$. -/
theorem tendsto_multitermCaputoDeriv_rpowPhi {n : ℕ} {T : ℝ} (hT : 0 < T)
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_cont : ∀ i, ContinuousOn (q i) (Icc 0 T)) (lam : ℝ) :
    Tendsto (fun t ↦ multitermCaputoDeriv α q (rpowPhi (α 0)) t + lam * rpowPhi (α 0) t)
      (𝓝[>] 0) (𝓝 (q 0 0)) := by
  have hq_lim : ∀ i, Tendsto (q i) (𝓝[>] 0) (𝓝 (q i 0)) := fun i ↦
    (hq_cont i 0 ⟨le_rfl, hT.le⟩).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self))
  have hpow0 : ∀ γ : ℝ, 0 < γ → Tendsto (fun t : ℝ ↦ t ^ γ) (𝓝[>] 0) (𝓝 0) := fun γ hγ ↦ by
    simpa [Real.zero_rpow hγ.ne'] using
      (Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto.mono_left nhdsWithin_le_nhds
  have hsum_lim : ∀ S : Finset (Fin n), Tendsto (fun t ↦ ∑ i ∈ S,
      q i.succ t * t ^ (α 0 - α i.succ) / Real.Gamma (1 + α 0 - α i.succ)) (𝓝[>] 0) (𝓝 0) := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_lim : Tendsto (fun t ↦ q a.succ t * t ^ (α 0 - α a.succ) /
          Real.Gamma (1 + α 0 - α a.succ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((hq_lim a.succ).mul (hpow0 _ (sub_pos.mpr
          (hα_anti (Fin.succ_pos a))))).div_const (Real.Gamma (1 + α 0 - α a.succ))
      simpa using ha_lim.add ih
  have hrhs := ((hq_lim 0).add (hsum_lim Finset.univ)).add
    (by simpa using ((hpow0 (α 0) (hα_pos 0)).const_mul lam).div_const (Real.Gamma (1 + α 0)))
  rw [add_zero, add_zero] at hrhs
  exact hrhs.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT hT) fun t ht ↦
    (multitermCaputoDeriv_rpowPhi hα_anti hα_pos hα_le q lam ht.1).symm)

/-- **Small-time comparison sandwich for $w(t) - w_0$**: when $q_1(0) = 1$, for every $\delta > 0$
there exists $\varepsilon \in (0, T]$ such that on $[0, \varepsilon]$,
$(v(0) - \lambda w_0 - \delta)\phi(t) \le w(t) - w_0 \le
(v(0) - \lambda w_0 + \delta)\phi(t)$. -/
theorem rem_w_deriv_sandwich {n : ℕ} {T : ℝ} (hT : 0 < T) {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_cont : ∀ i, ContinuousOn (q i) (Icc 0 T))
    (hq_nn : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ q i t) (hq0_one : q 0 0 = 1) {lam w₀ : ℝ} (hlam : 0 ≤ lam)
    {w v : ℝ → ℝ} (hw : TimeContLipOn T (α 0) w) (hw_init : w 0 = w₀)
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hivp : ∀ t ∈ Ioc 0 T, multitermCaputoDeriv α q w t + lam * w t = v t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε ∈ Ioc 0 T, ∀ t ∈ Icc 0 ε,
      (v 0 - lam * w₀ - δ) * rpowPhi (α 0) t ≤ w t - w₀ ∧
        w t - w₀ ≤ (v 0 - lam * w₀ + δ) * rpowPhi (α 0) t := by
  let A : ℝ → ℝ := fun t ↦ multitermCaputoDeriv α q (rpowPhi (α 0)) t + lam * rpowPhi (α 0) t
  have hA_lim : Tendsto A (𝓝[>] 0) (𝓝 1) :=
    hq0_one ▸ tendsto_multitermCaputoDeriv_rpowPhi hT hα_anti hα_pos hα_le hq_cont lam
  have hv_lim : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := (hv_cont 0 ⟨le_rfl, hT.le⟩).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self))
  have hq0_lim : Tendsto (q 0) (𝓝[>] 0) (𝓝 1) := hq0_one ▸ (hq_cont 0 0 ⟨le_rfl, hT.le⟩).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self))
  let cPlus : ℝ := v 0 - lam * w₀ + δ; let cMinus : ℝ := v 0 - lam * w₀ - δ
  have hlim_plus : Tendsto (fun t ↦ lam * w₀ + cPlus * A t - v t) (𝓝[>] 0) (𝓝 δ) := by
    convert ((tendsto_const_nhds (x := lam * w₀)).add (hA_lim.const_mul cPlus)).sub hv_lim using 2
    dsimp only [cPlus]; ring
  have hlim_minus : Tendsto (fun t ↦ v t - (lam * w₀ + cMinus * A t)) (𝓝[>] 0) (𝓝 δ) := by
    convert hv_lim.sub ((tendsto_const_nhds (x := lam * w₀)).add (hA_lim.const_mul cMinus)) using 2
    dsimp only [cMinus]; ring
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem (Ioc_mem_nhdsGT hT)
    (Filter.inter_mem (hq0_lim.eventually (Ioi_mem_nhds zero_lt_one))
      (Filter.inter_mem (hlim_plus.eventually (Ioi_mem_nhds hδ))
        (hlim_minus.eventually (Ioi_mem_nhds hδ)))))
  let ε : ℝ := min (r / 2) T
  have hε_pos : 0 < ε := lt_min (half_pos hr_pos) hT; have hε_T : ε ≤ T := min_le_right _ _
  have hε_prop : ∀ s ∈ Ioc 0 ε,
      0 < q 0 s ∧ 0 ≤ lam * w₀ + cPlus * A s - v s ∧ 0 ≤ v s - (lam * w₀ + cMinus * A s) :=
    fun s hs ↦ by
      have hm := hr_ball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
                             exact hs.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos)),
                          hs.1⟩
      exact ⟨hm.2.1, hm.2.2.1.le, hm.2.2.2.le⟩
  have hq_sum_ε : ∀ s ∈ Ioc 0 ε, 0 < ∑ i, q i s := fun s hs ↦ by
    rw [Fin.sum_univ_succ]; exact add_pos_of_pos_of_nonneg (hε_prop s hs).1
      (Finset.sum_nonneg fun i _ ↦ hq_nn i.succ s ⟨hs.1.le, hs.2.trans hε_T⟩)
  let wTilde (c : ℝ) : ℝ → ℝ := (fun _ ↦ w₀) + c • rpowPhi (α 0)
  have hwTilde_reg : ∀ c : ℝ, TimeContLipOn ε (α 0) (wTilde c) := fun c ↦
    (timeContLipOn_const ε (α 0) w₀).add ((timeContLipOn_rpowPhi ε (α 0) (hα_pos 0)).smul c)
  have hwTilde_op : ∀ (c : ℝ), ∀ s ∈ Ioc 0 ε,
      multitermCaputoDeriv α q (wTilde c) s + lam * wTilde c s =
        lam * w₀ + c * A s := fun c s hs ↦ by
    have h1 := ((timeContLipOn_const ε (α 0) w₀).toTimeBoundedLipOn
      hε_pos).multitermCaputoDeriv_add hα_anti hα_pos hα_le q
      (((timeContLipOn_rpowPhi ε (α 0) (hα_pos 0)).smul c).toTimeBoundedLipOn hε_pos) hs
    dsimp only [wTilde] at h1 ⊢
    rw [h1, multitermCaputoDeriv_const, multitermCaputoDeriv_smul]
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, A]; ring
  have hw_ε : TimeContLipOn ε (α 0) w := hw.mono hε_T
  have hup := lem_v0w0_le hα_anti hα_pos hα_le
    (fun i s hs ↦ hq_nn i s ⟨hs.1.le, hs.2.trans hε_T⟩) hq_sum_ε hlam ((hwTilde_reg cPlus).sub hw_ε)
    (by simp [wTilde, hw_init, rpowPhi_apply, Real.zero_rpow (hα_pos 0).ne']) fun s hs ↦ by
      rw [((hwTilde_reg cPlus).toTimeBoundedLipOn hε_pos).multitermCaputoDeriv_sub
        hα_anti hα_pos hα_le q (hw_ε.toTimeBoundedLipOn hε_pos) hs]; dsimp only [Pi.sub_apply]
      linarith [hwTilde_op cPlus s hs, hivp s ⟨hs.1, hs.2.trans hε_T⟩, (hε_prop s hs).2.1]
  have hlow := lem_v0w0_le hα_anti hα_pos hα_le
    (fun i s hs ↦ hq_nn i s ⟨hs.1.le, hs.2.trans hε_T⟩) hq_sum_ε hlam
    (hw_ε.sub (hwTilde_reg cMinus))
    (by simp [wTilde, hw_init, rpowPhi_apply, Real.zero_rpow (hα_pos 0).ne']) fun s hs ↦ by
      rw [(hw_ε.toTimeBoundedLipOn hε_pos).multitermCaputoDeriv_sub
        hα_anti hα_pos hα_le q ((hwTilde_reg cMinus).toTimeBoundedLipOn hε_pos) hs]
      dsimp only [Pi.sub_apply]
      linarith [hwTilde_op cMinus s hs, hivp s ⟨hs.1, hs.2.trans hε_T⟩, (hε_prop s hs).2.2]
  refine ⟨ε, ⟨hε_pos, hε_T⟩, fun t ht ↦ ?_⟩
  have h1 := hlow t ht; have h2 := hup t ht
  dsimp only [Pi.sub_apply, wTilde, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    cPlus, cMinus] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- **Exact right-hand fractional difference-quotient limit at $t = 0^+$**: when $q_1(0) > 0$,
$\lim_{t \to 0^+} \frac{w(t) - w(0)}{t^{\alpha_1}} =
\frac{v(0) - \lambda w(0)}{q_1(0)\,\Gamma(1 + \alpha_1)}$. -/
theorem rem_w_deriv_tendsto {n : ℕ} {T : ℝ} (hT : 0 < T) {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_cont : ∀ i, ContinuousOn (q i) (Icc 0 T))
    (hq_nn : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ q i t) (hq0_pos : 0 < q 0 0)
    {lam : ℝ} (hlam : 0 ≤ lam) {w v : ℝ → ℝ} (hw : TimeContLipOn T (α 0) w)
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hivp : ∀ t ∈ Ioc 0 T, multitermCaputoDeriv α q w t + lam * w t = v t) :
    Tendsto (fun t ↦ (w t - w 0) / t ^ α 0) (𝓝[>] 0)
      (𝓝 ((v 0 - lam * w 0) / (q 0 0 * Real.Gamma (1 + α 0)))) := by
  have hG : 0 < Real.Gamma (1 + α 0) := Real.Gamma_pos_of_pos (by linarith [hα_pos 0])
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨ε, hε, hsand⟩ := rem_w_deriv_sandwich hT hα_anti hα_pos hα_le
    (q := fun i t ↦ q i t / q 0 0) (v := fun t ↦ v t / q 0 0)
    (fun i ↦ (hq_cont i).div_const (q 0 0)) (fun i t ht ↦ div_nonneg (hq_nn i t ht) hq0_pos.le)
    (div_self hq0_pos.ne') (div_nonneg hlam hq0_pos.le) hw rfl (hv_cont.div_const (q 0 0))
    (fun t ht ↦ by simp only [multitermCaputoDeriv_apply, smul_eq_mul, div_mul_eq_mul_div,
      ← Finset.sum_div, ← add_div, ← hivp t ht])
    (by positivity : 0 < η * Real.Gamma (1 + α 0) / 2)
  filter_upwards [Ioo_mem_nhdsGT hε.1] with t ht
  obtain ⟨hL, hU⟩ := hsand t (Ioo_subset_Icc_self ht)
  rw [rpowPhi_apply, max_eq_left ht.1.le, ← mul_div_assoc, div_le_iff₀ hG] at hL
  rw [rpowPhi_apply, max_eq_left ht.1.le, ← mul_div_assoc, le_div_iff₀ hG] at hU
  have htp : 0 < t ^ α 0 := Real.rpow_pos_of_pos ht.1 _
  have hc : (v 0 / q 0 0 - lam / q 0 0 * w 0) / Real.Gamma (1 + α 0) =
      (v 0 - lam * w 0) / (q 0 0 * Real.Gamma (1 + α 0)) := by field_simp [hq0_pos.ne', hG.ne']
  rw [Real.dist_eq, ← hc, abs_lt]; refine ⟨?_, ?_⟩
  · have : (v 0 / q 0 0 - lam / q 0 0 * w 0 - η * Real.Gamma (1 + α 0) / 2) /
        Real.Gamma (1 + α 0) ≤ (w t - w 0) / t ^ α 0 := by rwa [div_le_div_iff₀ hG htp]
    have hsub : (v 0 / q 0 0 - lam / q 0 0 * w 0 - η * Real.Gamma (1 + α 0) / 2) /
        Real.Gamma (1 + α 0) = (v 0 / q 0 0 - lam / q 0 0 * w 0) / Real.Gamma (1 + α 0) - η / 2 :=
      by field_simp [hG.ne']
    linarith [half_lt_self hη]
  · have : (w t - w 0) / t ^ α 0 ≤
        (v 0 / q 0 0 - lam / q 0 0 * w 0 + η * Real.Gamma (1 + α 0) / 2) /
        Real.Gamma (1 + α 0) := by rwa [div_le_div_iff₀ htp hG]
    have hadd : (v 0 / q 0 0 - lam / q 0 0 * w 0 + η * Real.Gamma (1 + α 0) / 2) /
        Real.Gamma (1 + α 0) = (v 0 / q 0 0 - lam / q 0 0 * w 0) / Real.Gamma (1 + α 0) + η / 2 :=
      by field_simp [hG.ne']
    linarith [half_lt_self hη]

/-- **Small-time difference-quotient $O(t^{\alpha_1 - 1})$ bound**: when $q_1(0) > 0$, there exist
$\varepsilon \in (0, T]$ and $C > 0$ such that $|(w(t) - w(0)) / t| \le C t^{\alpha_1 - 1}$ for
all $t \in (0, \varepsilon]$. -/
theorem rem_w_deriv_slope_bigO {n : ℕ} {T : ℝ} (hT : 0 < T) {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_cont : ∀ i, ContinuousOn (q i) (Icc 0 T))
    (hq_nn : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ q i t) (hq0_pos : 0 < q 0 0)
    {lam : ℝ} (hlam : 0 ≤ lam) {w v : ℝ → ℝ} (hw : TimeContLipOn T (α 0) w)
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hivp : ∀ t ∈ Ioc 0 T, multitermCaputoDeriv α q w t + lam * w t = v t) :
    ∃ ε ∈ Ioc 0 T, ∃ C > 0, ∀ t ∈ Ioc 0 ε, |(w t - w 0) / t| ≤ C * t ^ (α 0 - 1) := by
  let L : ℝ := (v 0 - lam * w 0) / (q 0 0 * Real.Gamma (1 + α 0))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    (Filter.inter_mem (Metric.tendsto_nhds.mp (rem_w_deriv_tendsto hT hα_anti hα_pos hα_le hq_cont
      hq_nn hq0_pos hlam hw hv_cont hivp) 1 zero_lt_one) (Ioc_mem_nhdsGT hT))
  refine ⟨min (r / 2) T, ⟨lt_min (half_pos hr_pos) hT, min_le_right _ _⟩, |L| + 1, by positivity,
    fun t ht ↦ ?_⟩
  have hdist : |(w t - w 0) / t ^ α 0 - L| < 1 := by
    simpa [Real.dist_eq] using (hr_ball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos)), ht.1⟩).1
  have hpow : (w t - w 0) / t = ((w t - w 0) / t ^ α 0) * t ^ (α 0 - 1) := by
    rw [Real.rpow_sub ht.1, Real.rpow_one]
    field_simp [ht.1.ne', (Real.rpow_pos_of_pos ht.1 (α 0)).ne']
  rw [hpow, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
  exact mul_le_mul_of_nonneg_right
    (by linarith [abs_sub_abs_le_abs_sub ((w t - w 0) / t ^ α 0) L]) (Real.rpow_nonneg ht.1.le _)

end LowerBoundAndSlope

end Papers.arxiv_2202_13357
