module

/- Source paper attribution (adapted work):
   Adapted from: Mustafa Aydin and Nazim I. Mahmudov, "The $\mu$-neutral fractional multi-delayed
   differential equations", arXiv:2206.10002v1 (2022-06-20), https://arxiv.org/abs/2206.10002.
   Copyright (c) 2022 Mustafa Aydin and Nazim I. Mahmudov, licensed under Creative Commons
   Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.FractionalCalculus.PsiVolterra
public import Papers.arxiv_2206_10002.KernelMatrix

import Papers.arxiv_2206_10002.SystemDefs
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Repaired Analytic Solution Representations and Kernel Integral Bounds (Section 2.2–2.3)

Establishes the positive repaired forms of the Section 2.2–2.3 analytic representation results
from `main.tex` (`arXiv:2206.10002v1`, lines 258–504):

- `Papers.arxiv_2206_10002.IsAffineScale`: strictly increasing affine scales
  $\mu(t) = c t + d$ ($c > 0$), for which $\mathcal{X}_\mu^{\alpha,\beta}(t, s)$ is
  translation-invariant in $(t, s)$.
- `Papers.arxiv_2206_10002.lemmaEssentialLhs`, `Papers.arxiv_2206_10002.lemmaEssentialRhs`,
  `Papers.arxiv_2206_10002.lemmaEssential_volterra`,
  `Papers.arxiv_2206_10002.lemmaEssential_psiRiemannLiouvilleDeriv_of_not_mem_lattice`:
  Volterra-integral form of Theorem 4 (valid for all $t \in [0, T]$) and
  pointwise regularized $\psi$-Caputo derivative identity (valid for all $t \in (0, T)$ away from
  the delay lattice).
- `Papers.arxiv_2206_10002.norm_psiIntegral_delayedMittagLeffler_le_of_antitone`,
  `Papers.arxiv_2206_10002.norm_psiIntegral_delayedMittagLeffler_le`: repaired Lemma 11
  kernel integral bounds.

## Source correspondence

* `main.tex` (`arXiv:2206.10002v1`, Section 2.2–2.3):
  - Theorem 4 (lines 262–302): `lemmaEssentialLhs`, `lemmaEssentialRhs`,
    `lemmaEssential_volterra`, `lemmaEssential_psiRiemannLiouvilleDeriv_of_not_mem_lattice`.
  - Lemma 11 (lines 494–504):
    `norm_psiIntegral_delayedMittagLeffler_le_of_antitone`,
    `norm_psiIntegral_delayedMittagLeffler_le`.
-/

namespace Papers.arxiv_2206_10002

public section

open Filter FractionalCalculus MeasureTheory Set
open scoped Topology

/-! ### 1. Affine Scales and Kernel Shift Invariance -/

section AffineScale

/-- A strictly increasing affine scale function $\mu(t) = c t + d$ with $c > 0$. -/
@[expose] def IsAffineScale (μ : ℝ → ℝ) : Prop :=
  ∃ c d : ℝ, 0 < c ∧ ∀ t : ℝ, μ t = c * t + d

/-- Definitional unfolding of `Papers.arxiv_2206_10002.IsAffineScale`. -/
@[grind =]
theorem isAffineScale_iff {μ : ℝ → ℝ} :
    IsAffineScale μ ↔ ∃ c d : ℝ, 0 < c ∧ ∀ t : ℝ, μ t = c * t + d := Iff.rfl

/-- Every strictly increasing affine scale is an admissible fractional scale on every `[a, b]`. -/
theorem IsAffineScale.isFractionalScale {μ : ℝ → ℝ} (hμ : IsAffineScale μ) (a b : ℝ) :
    IsFractionalScale μ a b := by
  obtain ⟨c, d, hc, hformula⟩ := hμ
  have heq : μ = fun t ↦ c * t + d := funext hformula
  rw [heq]
  exact isFractionalScale_affine hc d a b

/-- Difference invariance $\mu(t) - \mu(s) = \mu(t - s) - \mu(0)$ for an affine scale $\mu$. -/
theorem IsAffineScale.sub_eq {μ : ℝ → ℝ} (hμ : IsAffineScale μ) (t s : ℝ) :
    μ t - μ s = μ (t - s) - μ 0 := by
  obtain ⟨c, d, _, hformula⟩ := hμ
  rw [hformula t, hformula s, hformula (t - s), hformula 0]
  ring

/-- Shift invariance $\mathcal{X}_\mu^{\alpha,\beta}(t, s) =
\mathcal{X}_\mu^{\alpha,\beta}(t - s, 0)$ for $0 \le s$ and affine $\mu$. -/
theorem IsAffineScale.delayedMittagLeffler_shift_zero {d : ℕ} {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] (A : Fin d → R) (B : R) (F : Fin d → R)
    (r : Fin d → ℝ) {μ : ℝ → ℝ} (hμ : IsAffineScale μ) (α β : ℝ) {t s : ℝ} (hs : 0 ≤ s) :
    delayedMittagLeffler A B F r μ α β t s = delayedMittagLeffler A B F r μ α β (t - s) 0 := by
  obtain ⟨c, c₀, _, hformula⟩ := hμ
  have heq : μ = fun x ↦ c * x + c₀ := funext hformula
  rw [heq]
  simpa using delayedMittagLeffler_affine_shift A B F r c c₀ α β le_rfl hs

/-- Shift invariance $\mathcal{X}_\mu^{\alpha,\beta}(t, s + h) =
\mathcal{X}_\mu^{\alpha,\beta}(t - h, s)$ for $s, h \ge 0$ and affine $\mu$. -/
theorem IsAffineScale.delayedMittagLeffler_shift {d : ℕ} {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] (A : Fin d → R) (B : R) (F : Fin d → R)
    (r : Fin d → ℝ) {μ : ℝ → ℝ} (hμ : IsAffineScale μ) (α β : ℝ) {t s h : ℝ}
    (hs : 0 ≤ s) (hh : 0 ≤ h) :
    delayedMittagLeffler A B F r μ α β t (s + h) =
      delayedMittagLeffler A B F r μ α β (t - h) s := by
  obtain ⟨c, c₀, _, hformula⟩ := hμ
  have heq : μ = fun x ↦ c * x + c₀ := funext hformula
  rw [heq]
  exact delayedMittagLeffler_affine_shift A B F r c c₀ α β hs hh

end AffineScale

/-! ### 2. Theorem 4 in Volterra Integral Form -/

section LemmaEssentialVolterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-hand neutral kernel combination
$\mathcal{X}_\mu^{\alpha,1}(t,0) - \sum_{m=1}^d A_m \mathcal{X}_\mu^{\alpha,1}(t, r_m)$
from Theorem 4. -/
@[expose] noncomputable def lemmaEssentialLhs {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α t : ℝ) : E →L[ℝ] E :=
  delayedMittagLeffler A B F r μ α 1 t 0 -
    ∑ m : Fin d, A m * delayedMittagLeffler A B F r μ α 1 t (r m)

lemma lemmaEssentialLhs_def {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α t : ℝ) :
    lemmaEssentialLhs A B F r μ α t =
      delayedMittagLeffler A B F r μ α 1 t 0 -
        ∑ m : Fin d, A m * delayedMittagLeffler A B F r μ α 1 t (r m) := rfl

/-- Right-hand linear kernel combination
$B \mathcal{X}_\mu^{\alpha,1}(t,0) + \sum_{m=1}^d F_m \mathcal{X}_\mu^{\alpha,1}(t, r_m)$
from Theorem 4. -/
@[expose] noncomputable def lemmaEssentialRhs {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α t : ℝ) : E →L[ℝ] E :=
  B * delayedMittagLeffler A B F r μ α 1 t 0 +
    ∑ m : Fin d, F m * delayedMittagLeffler A B F r μ α 1 t (r m)

lemma lemmaEssentialRhs_def {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α t : ℝ) :
    lemmaEssentialRhs A B F r μ α t =
      B * delayedMittagLeffler A B F r μ α 1 t 0 +
        ∑ m : Fin d, F m * delayedMittagLeffler A B F r μ α 1 t (r m) := rfl

private lemma sum_delayBox_shift {d : ℕ} {M : Type*} [AddCommMonoid M]
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) (b : ℝ) (m : Fin d) (G : (Fin d → ℕ) → M) :
    (∑ ι ∈ delayBox r (b + r m),
      if 0 < ι m then G (Function.update ι m (ι m - 1)) else 0) =
      ∑ ι ∈ delayBox r b, G ι := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun ι _ ↦ Function.update ι m (ι m - 1))
    (fun ι hι ↦ by
      obtain ⟨hmem, hm⟩ := Finset.mem_filter.mp hι
      refine (mem_delayBox_iff hr).mpr ?_
      have hle := (mem_delayBox_iff hr).mp hmem
      linarith [delaySum_update_sub_one r hm])
    (fun ι₁ hι₁ ι₂ hι₂ heq ↦ by
      have hm₁ := (Finset.mem_filter.mp hι₁).2
      have hm₂ := (Finset.mem_filter.mp hι₂).2
      ext j
      by_cases hj : j = m
      · subst hj
        have hval := congrFun heq j
        simp only [Function.update_self] at hval
        omega
      · have hval := congrFun heq j
        simpa [Function.update_of_ne hj] using hval)
    (fun ι' hι' ↦ by
      refine ⟨Function.update ι' m (ι' m + 1), Finset.mem_filter.mpr ⟨(mem_delayBox_iff hr).mpr (by
        rw [delaySum_update_add_one]
        exact add_le_add_left ((mem_delayBox_iff hr).mp hι') _), by simp⟩, ?_⟩
      ext j
      by_cases hj : j = m
      · subst hj
        simp only [Function.update_self]
        omega
      · simp [Function.update_of_ne hj])
    (fun _ _ ↦ rfl)

private noncomputable def truncScalePow (μ : ℝ → ℝ) (c : ℝ) (γ : ℝ) (s : ℝ) : ℝ :=
  if c ≤ s then (μ s - μ c) ^ γ / Real.Gamma (γ + 1) else 0

private lemma truncScalePow_nonneg {T : ℝ} {μ : ℝ → ℝ} (hμ : MonotoneOn μ (Icc 0 T))
    {c γ : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) (hγ : 0 ≤ γ) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) :
    0 ≤ truncScalePow μ c γ s := by
  dsimp only [truncScalePow]
  split_ifs with hcs
  · exact div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (hμ ⟨hc0, hcT⟩ ⟨hs0, hsT⟩ hcs)) _)
      (Real.Gamma_pos_of_pos (by linarith)).le
  · exact le_rfl

private lemma truncScalePow_le_of_le {T : ℝ} {μ : ℝ → ℝ} (hμ : MonotoneOn μ (Icc 0 T))
    {c γ : ℝ} (hc0 : 0 ≤ c) (hγ : 0 ≤ γ) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) :
    truncScalePow μ c γ s ≤ (μ T - μ 0) ^ γ / Real.Gamma (γ + 1) := by
  dsimp only [truncScalePow]
  split_ifs with hcs
  · have hnn : 0 ≤ μ s - μ c := sub_nonneg.mpr (hμ ⟨hc0, hcs.trans hsT⟩ ⟨hs0, hsT⟩ hcs)
    have hle : μ s - μ c ≤ μ T - μ 0 := sub_le_sub
      (hμ ⟨hs0, hsT⟩ (right_mem_Icc.mpr (hs0.trans hsT)) hsT)
      (hμ (left_mem_Icc.mpr (hs0.trans hsT)) ⟨hc0, hcs.trans hsT⟩ hc0)
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hnn hle hγ)
      (Real.Gamma_pos_of_pos (by linarith)).le
  · exact div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (hμ (left_mem_Icc.mpr (hs0.trans hsT))
      (right_mem_Icc.mpr (hs0.trans hsT)) (hs0.trans hsT))) _)
      (Real.Gamma_pos_of_pos (by linarith)).le

private lemma integrableOn_truncScalePow {T : ℝ} {μ : ℝ → ℝ} (hμ : IsFractionalScale μ 0 T)
    {c γ : ℝ} (hc0 : 0 ≤ c) (hγ : 0 ≤ γ) {t : ℝ} (htT : t ≤ T) :
    IntegrableOn (truncScalePow μ c γ) (Ioo 0 t) := by
  have hdom : IntegrableOn (fun _ : ℝ ↦ (μ T - μ 0) ^ γ / Real.Gamma (γ + 1)) (Ioo 0 t) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hmeas : AEStronglyMeasurable (truncScalePow μ c γ) (volume.restrict (Ioo 0 t)) := by
    have hcont_sub : ContinuousOn (fun s ↦ (μ s - μ c) ^ γ / Real.Gamma (γ + 1)) (Icc 0 T) :=
      ContinuousOn.div_const (ContinuousOn.rpow_const
        (hμ.continuousOn.sub continuousOn_const) fun _ _ ↦ Or.inr hγ) _
    have hmeas1 : AEStronglyMeasurable (fun s ↦ (μ s - μ c) ^ γ / Real.Gamma (γ + 1))
        (volume.restrict (Ioo 0 t)) :=
      (hcont_sub.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right htT))).aestronglyMeasurable
        measurableSet_Ioo
    have heq : truncScalePow μ c γ =
        (Ici c).indicator (fun s ↦ (μ s - μ c) ^ γ / Real.Gamma (γ + 1)) := by
      ext s; simp [truncScalePow, indicator, mem_Ici]
    rw [heq]
    exact hmeas1.indicator measurableSet_Ici
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs0 := hs.1.le
  have hsT := hs.2.le.trans htT
  by_cases hcs : c ≤ s
  · rw [Real.norm_eq_abs, abs_of_nonneg (truncScalePow_nonneg hμ.strictMonoOn.monotoneOn
      hc0 (hcs.trans hsT) hγ hs0 hsT)]
    exact truncScalePow_le_of_le hμ.strictMonoOn.monotoneOn hc0 hγ hs0 hsT
  · simp only [truncScalePow, ite_eq_right hcs, norm_zero]
    exact div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (hμ.strictMonoOn.monotoneOn
      (left_mem_Icc.mpr (hs0.trans hsT)) (right_mem_Icc.mpr (hs0.trans hsT))
      (hs0.trans hsT))) _) (Real.Gamma_pos_of_pos (by linarith)).le

private lemma psiRiemannLiouvilleIntegral_truncScalePow {α T : ℝ} {μ : ℝ → ℝ}
    (hα : 0 < α) (hμ : IsFractionalScale μ 0 T) {c γ : ℝ} (hc0 : 0 ≤ c) (hγ : 0 ≤ γ)
    {t : ℝ} (htT : t ≤ T) :
    psiRiemannLiouvilleIntegral α 0 μ (truncScalePow μ c γ) t =
      truncScalePow μ c (γ + α) t := by
  by_cases hct : c < t
  · have hμ_ct : IsFractionalScale μ c t := hμ.mono (Icc_subset_Icc hc0 htT)
    have hsplit : Ioo 0 t = Ioo 0 c ∪ (Ico c t ∩ Ioo 0 t) := by
      ext s; simp only [mem_Ioo, mem_union, mem_inter_iff, mem_Ico]; constructor
      · rintro ⟨h0, ht⟩; rcases lt_or_ge s c with hsc | hcs
        · exact Or.inl ⟨h0, hsc⟩
        · exact Or.inr ⟨⟨hcs, ht⟩, ⟨h0, ht⟩⟩
      · rintro (⟨h0, hsc⟩ | ⟨_, h0, ht⟩)
        · exact ⟨h0, hsc.trans hct⟩
        · exact ⟨h0, ht⟩
    have hae_part : (Ico c t ∩ Ioo 0 t : Set ℝ) =ᵐ[volume] Ioo c t := by
      rcases hc0.eq_or_lt with rfl | hc_pos
      · rw [show (Ico (0 : ℝ) t ∩ Ioo 0 t : Set ℝ) = Ioo 0 t by
          ext s; simp only [mem_inter_iff, mem_Ico, mem_Ioo]; constructor <;>
          intro h <;> [exact h.2; exact ⟨⟨h.1.le, h.2⟩, h⟩]]
      · rw [show (Ico c t ∩ Ioo 0 t : Set ℝ) = Ico c t by
          ext s; simp only [mem_inter_iff, mem_Ico, mem_Ioo]; constructor <;>
          intro h <;> [exact h.1; exact ⟨h, ⟨hc_pos.trans_le h.1, h.2⟩⟩]]
        exact Ioo_ae_eq_Ico.symm
    have hint_part : IntegrableOn (fun s ↦ (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) *
        truncScalePow μ c γ s) (Ico c t ∩ Ioo 0 t) := by
      rw [integrableOn_congr_set_ae hae_part]
      have hpow := psiRiemannLiouvilleIntegrable_of_continuousOn (E := ℝ) hα hμ_ct
        (ContinuousOn.rpow_const (hμ_ct.continuousOn.sub
          (continuousOn_const (c := μ c))) fun _ _ ↦ Or.inr hγ)
      rw [psiRiemannLiouvilleIntegrable_iff] at hpow
      refine IntegrableOn.congr_fun (hpow.div_const (Real.Gamma (γ + 1)))
        (fun s hs ↦ ?_) measurableSet_Ioo
      simp only [truncScalePow, ite_eq_left hs.1.le, smul_eq_mul, Pi.sub_apply]; ring
    have hint_left : IntegrableOn (fun s ↦ (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) *
        truncScalePow μ c γ s) (Ioo 0 c) := by
      refine (integrableOn_zero (μ := volume) (s := Ioo 0 c)).congr_fun (fun s hs ↦ ?_)
        measurableSet_Ioo
      simp [truncScalePow, not_le.mpr hs.2]
    rw [psiRiemannLiouvilleIntegral_def]
    simp_rw [smul_eq_mul]
    rw [hsplit, setIntegral_union
      (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 c) (h2 : _ ∈ Ico c t ∩ Ioo 0 t) ↦
        not_lt.mpr h2.1.1 h1.2)
      (measurableSet_Ico.inter measurableSet_Ioo) hint_left hint_part]
    have hzero_left : ∫ s in Ioo 0 c, (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) *
        truncScalePow μ c γ s = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [truncScalePow, not_le.mpr hs.2]
    rw [hzero_left, zero_add, setIntegral_congr_set hae_part]
    have hcongr : Set.EqOn
        (fun s ↦ (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) * truncScalePow μ c γ s)
        (fun s ↦ (Real.Gamma (γ + 1))⁻¹ *
          ((((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • (μ s - μ c) ^ γ))
        (Ioo c t) := fun s hs ↦ by
      simp only [truncScalePow, ite_eq_left hs.1.le, smul_eq_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      ← psiRiemannLiouvilleIntegral_def,
      psiRiemannLiouvilleIntegral_sub_rpow hα (by linarith : (-1 : ℝ) < γ) hct hμ_ct]
    have hG_ne : Real.Gamma (γ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    simp only [truncScalePow, ite_eq_left hct.le]
    rw [← mul_assoc, mul_div_assoc', inv_mul_cancel₀ hG_ne, one_div,
      show α + γ = γ + α by ring]
    ring
  · have htc : t ≤ c := not_lt.mp hct
    have hzero : psiRiemannLiouvilleIntegral α 0 μ (truncScalePow μ c γ) t = 0 :=
      (psiRiemannLiouvilleIntegral_congr (g := 0) fun s hs ↦ by
        simp [truncScalePow, not_le.mpr (hs.2.trans_le htc)]).trans
        (psiRiemannLiouvilleIntegral_zero α 0 μ t)
    rw [hzero]
    rcases lt_or_eq_of_le htc with hlt | rfl
    · simp [truncScalePow, not_le.mpr hlt]
    · simp only [truncScalePow, ite_eq_left le_rfl, sub_self,
        Real.zero_rpow (by linarith : γ + α ≠ 0), zero_div]

private lemma delayedMittagLeffler_term_eq_truncScalePow {d : ℕ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (r : Fin d → ℝ) (μ : ℝ → ℝ) (α s : ℝ) (k : ℕ) (ι : Fin d → ℕ) :
    delayedMittagLefflerTerm A B F r μ α 1 s 0 k ι =
      truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s • delayedMatrixCoeff A B F (k + 1) ι := by
  rw [delayedMittagLefflerTerm_def, truncScalePow, zero_add]
  split_ifs with hle
  · simp [show (k : ℝ) * α + 1 - 1 = (k : ℝ) * α by ring]
  · simp

private lemma delayedMittagLeffler_shifted_term_eq_truncScalePow {d : ℕ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (r : Fin d → ℝ) (μ : ℝ → ℝ) (α s : ℝ) (m : Fin d) (k : ℕ) (ι : Fin d → ℕ) :
    (if 0 < ι m then
        delayedMittagLefflerTerm A B F r μ α 1 s (r m) k (Function.update ι m (ι m - 1))
      else 0) =
      truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s •
        (if 0 < ι m then delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1))
          else 0) := by
  by_cases hm : 0 < ι m
  · rw [ite_eq_left hm, ite_eq_left hm, delayedMittagLefflerTerm_def, truncScalePow,
      delaySum_update_sub_one r hm, show r m + (delaySum r ι - r m) = delaySum r ι by ring]
    split_ifs
    · simp [show (k : ℝ) * α + 1 - 1 = (k : ℝ) * α by ring]
    · simp
  · simp [hm]

private lemma single_delay_le_delaySum {d : ℕ} {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m)
    {ι : Fin d → ℕ} {m : Fin d} (hm : 0 < ι m) :
    r m ≤ delaySum r ι := by
  rw [delaySum_def]
  have h1 : r m ≤ (ι m : ℝ) * r m := by
    have h1' : (1 : ℝ) ≤ (ι m : ℝ) := by exact_mod_cast hm
    nlinarith [hr m]
  exact h1.trans (Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr j).le)
    (Finset.mem_univ m))

private lemma hasSum_shifted_box_term [CompleteSpace E] {d : ℕ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) (μ : ℝ → ℝ) {α T s : ℝ}
    (hα : 0 < α) (hs0 : 0 ≤ s) (hsT : s ≤ T) (hμ : MonotoneOn μ (Icc 0 T))
    (C : Fin d → (E →L[ℝ] E)) (m : Fin d) :
    HasSum (fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
      truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s •
        (if 0 < ι m then
          C m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0))
      (C m * delayedMittagLeffler A B F r μ α 1 s (r m)) := by
  have hr_nn : 0 ≤ r m := (hr m).le
  by_cases hrm : r m ≤ s
  · rw [delayedMittagLeffler_eq_tsum_delayBox_of_le A B F hr μ α 1 hs0 hr_nn
      (by linarith [hsT, hr_nn] : s - r m ≤ T)]
    have hsum_m := summable_delayedMittagLeffler_sum A B F (fun j ↦ (hr j).le) hα hs0 hr_nn
      (hμ.mono (Icc_subset_Icc_right (max_le hsT (hrm.trans hsT)))) (β := 1)
    have hsum_mT : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
        delayedMittagLefflerTerm A B F r μ α 1 s (r m) k ι :=
      hsum_m.congr fun k ↦ Finset.sum_subset (delayBox_subset_of_le (fun j ↦ (hr j).le)
        (by linarith)) fun ι _ hnot ↦ delayedMittagLefflerTerm_eq_zero_of_lt A B F r μ α 1
        (by have h1 := (mem_delayBox_iff hr).not.mp hnot; linarith)
    have hcongr : ∀ k : ℕ, (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (C m))
        (∑ ι ∈ delayBox r T, delayedMittagLefflerTerm A B F r μ α 1 s (r m) k ι) =
        ∑ ι ∈ delayBox r T, truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s •
          (if 0 < ι m then
            C m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0) := by
      intro k
      rw [map_sum]; simp only [ContinuousLinearMap.mul_apply']
      have hshift := sum_delayBox_shift hr T m
        (fun ι ↦ C m * delayedMittagLefflerTerm A B F r μ α 1 s (r m) k ι)
      have htrunc : ∑ ι ∈ delayBox r (T + r m),
          (if 0 < ι m then C m * delayedMittagLefflerTerm A B F r μ α 1 s (r m) k
            (Function.update ι m (ι m - 1)) else 0) =
          ∑ ι ∈ delayBox r T,
            (if 0 < ι m then C m * delayedMittagLefflerTerm A B F r μ α 1 s (r m) k
              (Function.update ι m (ι m - 1)) else 0) := by
        symm
        refine Finset.sum_subset (delayBox_subset_of_le (fun j ↦ (hr j).le)
          (by linarith [hr_nn] : T ≤ T + r m)) fun ι _ hnot ↦ ?_
        split_ifs with hm
        · have hgt : T < delaySum r ι := not_le.mp ((mem_delayBox_iff hr).not.mp hnot)
          have hlt : s < r m + delaySum r (Function.update ι m (ι m - 1)) := by
            linarith [delaySum_update_sub_one r hm, hsT, hgt]
          rw [delayedMittagLefflerTerm_eq_zero_of_lt A B F r μ α 1 hlt, mul_zero]
        · rfl
      rw [← hshift, htrunc]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      rw [← mul_ite_zero, delayedMittagLeffler_shifted_term_eq_truncScalePow]
      by_cases hm : 0 < ι m
      · simp [hm, Algebra.mul_smul_comm]
      · simp [hm]
    have hS : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
        truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s •
          (if 0 < ι m then
            C m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0) :=
      ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (C m)).summable hsum_mT).congr hcongr
    have hE : C m * (∑' k : ℕ, ∑ ι ∈ delayBox r T,
        delayedMittagLefflerTerm A B F r μ α 1 s (r m) k ι) =
        ∑' k : ℕ, ∑ ι ∈ delayBox r T, truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s •
          (if 0 < ι m then
            C m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0) := by
      change (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (C m)) _ = _
      rw [(ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (C m)).map_tsum hsum_mT]
      exact tsum_congr hcongr
    rw [hE]; exact hS.hasSum
  · rw [delayedMittagLeffler_of_lt A B F r μ α 1 (not_le.mp hrm), mul_zero]
    refine hasSum_zero.congr_fun fun k ↦ Finset.sum_eq_zero fun ι _ ↦ ?_
    by_cases hm : 0 < ι m
    · have hle_sum : r m ≤ delaySum r ι := single_delay_le_delaySum hr hm
      simp [truncScalePow, show ¬ delaySum r ι ≤ s by linarith]
    · simp [hm]

private lemma shifted_box_sum_eq [CompleteSpace E] {d : ℕ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) (μ : ℝ → ℝ) {α T s : ℝ}
    (hα : 0 < α) (hs0 : 0 ≤ s) (hsT : s ≤ T) (hμ : MonotoneOn μ (Icc 0 T))
    (C : Fin d → (E →L[ℝ] E)) (m : Fin d) :
    C m * delayedMittagLeffler A B F r μ α 1 s (r m) =
      ∑' k : ℕ, ∑ ι ∈ delayBox r T,
        truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s •
          (if 0 < ι m then
            C m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0) :=
  (hasSum_shifted_box_term A B F hr μ hα hs0 hsT hμ C m).tsum_eq.symm

private lemma summable_shifted_box_term [CompleteSpace E] {d : ℕ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) (μ : ℝ → ℝ) {α T s : ℝ}
    (hα : 0 < α) (hs0 : 0 ≤ s) (hsT : s ≤ T) (hμ : MonotoneOn μ (Icc 0 T))
    (C : Fin d → (E →L[ℝ] E)) (m : Fin d) :
    Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
      truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s •
        (if 0 < ι m then
          C m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0) :=
  (hasSum_shifted_box_term A B F hr μ hα hs0 hsT hμ C m).summable

private lemma lemmaEssentialLhs_series [CompleteSpace E] {d : ℕ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) (μ : ℝ → ℝ)
    {α T s : ℝ} (hα : 0 < α) (hs0 : 0 ≤ s) (hsT : s ≤ T) (hμ : MonotoneOn μ (Icc 0 T)) :
    lemmaEssentialLhs A B F r μ α s =
      ∑' k : ℕ, ∑ ι ∈ delayBox r T,
        truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s •
          (delayedMatrixCoeff A B F (k + 1) ι -
            ∑ m : Fin d, if 0 < ι m then
              A m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0) := by
  have hsum0 := summable_delayedMittagLeffler_sum A B F (fun m ↦ (hr m).le) hα hs0 le_rfl
    (hμ.mono (Icc_subset_Icc_right (by simp [hs0.trans hsT, hsT]))) (β := 1)
  have hsum0T : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
      delayedMittagLefflerTerm A B F r μ α 1 s 0 k ι :=
    hsum0.congr fun k ↦ Finset.sum_subset (delayBox_subset_of_le (fun j ↦ (hr j).le)
      (by linarith)) fun ι _ hnot ↦ delayedMittagLefflerTerm_eq_zero_of_lt A B F r μ α 1
      (by have h1 := (mem_delayBox_iff hr).not.mp hnot; linarith)
  have hbox0 : delayedMittagLeffler A B F r μ α 1 s 0 =
      ∑' k : ℕ, ∑ ι ∈ delayBox r T,
        truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s • delayedMatrixCoeff A B F (k + 1) ι := by
    rw [delayedMittagLeffler_eq_tsum_delayBox_of_le A B F hr μ α 1 hs0 le_rfl (by linarith)]
    refine tsum_congr fun k ↦ Finset.sum_congr rfl fun ι _ ↦ ?_
    exact delayedMittagLeffler_term_eq_truncScalePow A B F r μ α s k ι
  rw [lemmaEssentialLhs, hbox0]
  simp_rw [shifted_box_sum_eq A B F hr μ hα hs0 hsT hμ A]
  rw [← Summable.tsum_finsetSum fun m _ ↦ summable_shifted_box_term A B F hr μ hα hs0 hsT hμ A m,
    ← Summable.tsum_sub (hsum0T.congr fun k ↦ Finset.sum_congr rfl fun ι _ ↦
      delayedMittagLeffler_term_eq_truncScalePow A B F r μ α s k ι)
      (summable_sum (s := Finset.univ) fun m _ ↦
        summable_shifted_box_term A B F hr μ hα hs0 hsT hμ A m)]
  refine tsum_congr fun k ↦ ?_
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  rw [← Finset.smul_sum, smul_sub]

private lemma lemmaEssentialRhs_series [CompleteSpace E] {d : ℕ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) (μ : ℝ → ℝ)
    {α T s : ℝ} (hα : 0 < α) (hs0 : 0 ≤ s) (hsT : s ≤ T) (hμ : MonotoneOn μ (Icc 0 T)) :
    lemmaEssentialRhs A B F r μ α s =
      ∑' k : ℕ, ∑ ι ∈ delayBox r T,
        truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s •
          (B * delayedMatrixCoeff A B F (k + 1) ι +
            ∑ m : Fin d, if 0 < ι m then
              F m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0) := by
  have hsum0 := summable_delayedMittagLeffler_sum A B F (fun m ↦ (hr m).le) hα hs0 le_rfl
    (hμ.mono (Icc_subset_Icc_right (by simp [hs0.trans hsT, hsT]))) (β := 1)
  have hsum0T : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
      delayedMittagLefflerTerm A B F r μ α 1 s 0 k ι :=
    hsum0.congr fun k ↦ Finset.sum_subset (delayBox_subset_of_le (fun j ↦ (hr j).le)
      (by linarith)) fun ι _ hnot ↦ delayedMittagLefflerTerm_eq_zero_of_lt A B F r μ α 1
      (by have h1 := (mem_delayBox_iff hr).not.mp hnot; linarith)
  have hboxB : B * delayedMittagLeffler A B F r μ α 1 s 0 =
      ∑' k : ℕ, ∑ ι ∈ delayBox r T,
        truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s •
          (B * delayedMatrixCoeff A B F (k + 1) ι) := by
    rw [delayedMittagLeffler_eq_tsum_delayBox_of_le A B F hr μ α 1 hs0 le_rfl (by linarith)]
    change (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) B)
      (∑' k : ℕ, ∑ ι ∈ delayBox r T, delayedMittagLefflerTerm A B F r μ α 1 s 0 k ι) = _
    rw [(ContinuousLinearMap.mul ℝ (E →L[ℝ] E) B).map_tsum hsum0T]
    refine tsum_congr fun k ↦ ?_
    rw [map_sum]; simp only [ContinuousLinearMap.mul_apply']
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    rw [delayedMittagLeffler_term_eq_truncScalePow, Algebra.mul_smul_comm]
  have hsumB_term : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
      truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s •
        (B * delayedMatrixCoeff A B F (k + 1) ι) := by
    refine ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E) B).summable hsum0T).congr fun k ↦ ?_
    rw [map_sum]; simp only [ContinuousLinearMap.mul_apply']
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    rw [delayedMittagLeffler_term_eq_truncScalePow, Algebra.mul_smul_comm]
  rw [lemmaEssentialRhs, hboxB]
  simp_rw [shifted_box_sum_eq A B F hr μ hα hs0 hsT hμ F]
  rw [← Summable.tsum_finsetSum fun m _ ↦ summable_shifted_box_term A B F hr μ hα hs0 hsT hμ F m,
    ← Summable.tsum_add hsumB_term
      (summable_sum (s := Finset.univ) fun m _ ↦
        summable_shifted_box_term A B F hr μ hα hs0 hsT hμ F m)]
  refine tsum_congr fun k ↦ ?_
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  rw [← Finset.smul_sum, ← smul_add]

/-- Initial value identity `lemmaEssentialLhs A B F r μ α 0 = 1` for $\alpha > 0$ and $r_m > 0$. -/
theorem lemmaEssentialLhs_zero {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) (μ : ℝ → ℝ)
    {α : ℝ} (hα : 0 < α) :
    lemmaEssentialLhs A B F r μ α 0 = 1 := by
  rw [lemmaEssentialLhs, delayedMittagLeffler_zero_zero A B F r μ hα]
  have hsum : ∑ m : Fin d, A m * delayedMittagLeffler A B F r μ α 1 0 (r m) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      rw [delayedMittagLeffler_zero_pos A B F r μ α (hr m), mul_zero]
  rw [hsum, sub_zero]

private lemma integrableOn_finset_sum {ι α F : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma setIntegral_finset_sum {ι α F : Type*} [MeasurableSpace α] {μ : Measure α}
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
      (integrableOn_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private noncomputable def lemmaEssentialRhsCoeff {d : ℕ} (A : Fin d → (E →L[ℝ] E))
    (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) (k : ℕ) (ι : Fin d → ℕ) : E →L[ℝ] E :=
  B * delayedMatrixCoeff A B F (k + 1) ι +
    ∑ m : Fin d, if 0 < ι m then
      F m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0

private lemma norm_lemmaEssentialRhsCoeff_le {d : ℕ} (A : Fin d → (E →L[ℝ] E))
    (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (T : ℝ) (k : ℕ)
    {ι : Fin d → ℕ} (hS : ∑ m : Fin d, ι m ≤ ∑ m : Fin d, Nat.floor (T / r m)) :
    ‖lemmaEssentialRhsCoeff A B F k ι‖ ≤
      (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) *
        (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ (k + 1) := by
  let M_k := (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) *
    (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ k
  have hM_nn : 0 ≤ M_k := by
    have := le_max_left 1 (∑ m : Fin d, ‖A m‖)
    have := norm_nonneg B
    have : 0 ≤ ∑ m : Fin d, ‖F m‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [M_k]; positivity
  have hq_le : ∀ ι' : Fin d → ℕ, (∑ m : Fin d, ι' m) ≤ ∑ m : Fin d, Nat.floor (T / r m) →
      ‖delayedMatrixCoeff A B F (k + 1) ι'‖ ≤ M_k := fun ι' hS' ↦ by
    have h1 := norm_delayedMatrixCoeff_le_two_pow A B F ContinuousLinearMap.norm_id_le k ι'
    have hpow_A : (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, ι' m) ≤
        (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) :=
      pow_le_pow_right₀ (by have := le_max_left 1 (∑ m : Fin d, ‖A m‖); linarith) hS'
    exact h1.trans (by dsimp only [M_k]; gcongr)
  refine (norm_add_le _ _).trans ?_
  have hB : ‖B * delayedMatrixCoeff A B F (k + 1) ι‖ ≤ ‖B‖ * M_k :=
    (ContinuousLinearMap.opNorm_comp_le B _).trans
      (mul_le_mul_of_nonneg_left (hq_le ι hS) (norm_nonneg B))
  have hF : ‖∑ m : Fin d, if 0 < ι m then
        F m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0‖ ≤
      (∑ m : Fin d, ‖F m‖) * M_k := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    split_ifs with hm
    · have hS_sub : (∑ j : Fin d, Function.update ι m (ι m - 1) j) ≤
          ∑ j : Fin d, Nat.floor (T / r j) :=
        (Finset.sum_le_sum fun j _ ↦ by by_cases hj : j = m <;> simp [hj]).trans hS
      exact (ContinuousLinearMap.opNorm_comp_le (F m) _).trans
        (mul_le_mul_of_nonneg_left (hq_le _ hS_sub) (norm_nonneg (F m)))
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg (F m)) hM_nn
  calc ‖B * delayedMatrixCoeff A B F (k + 1) ι‖ +
        ‖∑ m : Fin d, if 0 < ι m then
          F m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0‖
      ≤ ‖B‖ * M_k + (∑ m : Fin d, ‖F m‖) * M_k := add_le_add hB hF
    _ ≤ (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) * M_k := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by
          have := norm_nonneg B
          have : 0 ≤ ∑ m : Fin d, ‖F m‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          linarith) hM_nn
    _ = (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) *
        (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ (k + 1) := by
      dsimp only [M_k]; rw [pow_succ']; ring

private lemma norm_lemmaEssentialRhs_box_le {T γ : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    (hγ : 0 ≤ γ) (k : ℕ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖∑ ι ∈ delayBox r T,
        truncScalePow μ (delaySum r ι) γ s • lemmaEssentialRhsCoeff A B F k ι‖ ≤
      ((delayBox r T).card : ℝ) *
        ((2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) *
          (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ (k + 1)) *
        ((μ T - μ 0) ^ γ / Real.Gamma (γ + 1)) := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  have hΔ : 0 ≤ μ T - μ 0 :=
    sub_nonneg.mpr (hμ_mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)
  have hC_nn : 0 ≤ (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) *
      (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ (k + 1) := by
    have := le_max_left 1 (∑ m : Fin d, ‖A m‖); have := norm_nonneg B
    have : 0 ≤ ∑ m : Fin d, ‖F m‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _; positivity
  refine (norm_sum_le _ _).trans ?_
  have hbox_le : ∀ ι ∈ delayBox r T,
      ‖truncScalePow μ (delaySum r ι) γ s • lemmaEssentialRhsCoeff A B F k ι‖ ≤
        ((2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) *
          (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ (k + 1)) *
        ((μ T - μ 0) ^ γ / Real.Gamma (γ + 1)) := fun ι hι ↦ by
    have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hcs : delaySum r ι ≤ s
    · rw [abs_of_nonneg (truncScalePow_nonneg hμ_mono hc0 (hcs.trans hs.2) hγ hs.1 hs.2)]
      exact (mul_le_mul (truncScalePow_le_of_le hμ_mono hc0 hγ hs.1 hs.2)
        (norm_lemmaEssentialRhsCoeff_le A B F r T k (sum_le_of_mem_delayBox hι))
        (norm_nonneg _)
        (div_nonneg (Real.rpow_nonneg hΔ _) (Real.Gamma_pos_of_pos (by linarith)).le)).trans_eq
        (by ring)
    · simp only [truncScalePow, ite_eq_right hcs, abs_zero, zero_mul]
      exact mul_nonneg hC_nn (div_nonneg (Real.rpow_nonneg hΔ _)
        (Real.Gamma_pos_of_pos (by linarith)).le)
  exact (Finset.sum_le_sum hbox_le).trans <| by
    simp only [Finset.sum_const, nsmul_eq_mul]; ring_nf; exact le_rfl

private lemma lemmaEssentialRhs_summable_bound {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (hα : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (c : ℝ) (hc : 0 ≤ c) :
    Summable fun k : ℕ ↦ ((delayBox r T).card : ℝ) *
      ((2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) *
        (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ (k + 1)) *
      ((μ T - μ 0) ^ ((k : ℝ) * α + c) / Real.Gamma ((k : ℝ) * α + c + 1)) := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  have hΔ : 0 ≤ μ T - μ 0 :=
    sub_nonneg.mpr (hμ_mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)
  have hb0 : 0 ≤ ‖B‖ + ∑ m : Fin d, ‖F m‖ :=
    add_nonneg (norm_nonneg B) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let P0 := ((delayBox r T).card : ℝ) *
    ((2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m))) *
    (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) * (μ T - μ 0) ^ c
  have hbase := ((Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα)
    (1 + (c : ℂ)) (R := 2 * (‖B‖ + ∑ m : Fin d, ‖F m‖) * (μ T - μ 0) ^ α)
    (by positivity)).mul_left P0)
  refine hbase.congr fun k ↦ ?_
  have hgam : ‖Complex.Gamma ((α : ℂ) * (k : ℕ) + (1 + (c : ℂ)))‖ =
      Real.Gamma ((k : ℝ) * α + c + 1) := by
    have heq : (α : ℂ) * (k : ℕ) + (1 + (c : ℂ)) =
        (((k : ℝ) * α + c + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
  rw [hgam, mul_pow (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ((μ T - μ 0) ^ α) k,
    ← Real.rpow_natCast ((μ T - μ 0) ^ α) k, ← Real.rpow_mul hΔ, mul_comm α (k : ℝ)]
  have hpow : (μ T - μ 0) ^ ((k : ℝ) * α) * (μ T - μ 0) ^ c =
      (μ T - μ 0) ^ ((k : ℝ) * α + c) := by
    rcases eq_or_lt_of_le hΔ with h0 | hpos
    · rw [← h0]; rcases (by positivity : 0 ≤ (k : ℝ) * α).eq_or_lt with hk0 | hkpos
      · rw [← hk0, Real.rpow_zero, zero_add, one_mul]
      · have hkc : (k : ℝ) * α + c ≠ 0 := by linarith
        rw [Real.zero_rpow hkpos.ne', zero_mul, Real.zero_rpow hkc]
    · rw [← Real.rpow_add hpos]
  dsimp only [P0]; rw [pow_succ']
  have hring :
      ((delayBox r T).card : ℝ) *
          ((2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m))) *
          (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) * (μ T - μ 0) ^ c *
          ((2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ k * (μ T - μ 0) ^ ((k : ℝ) * α) /
            Real.Gamma ((k : ℝ) * α + c + 1)) =
        ((delayBox r T).card : ℝ) *
          ((2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) *
            (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖) * (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ k)) *
          ((μ T - μ 0) ^ ((k : ℝ) * α) * (μ T - μ 0) ^ c /
            Real.Gamma ((k : ℝ) * α + c + 1)) := by ring
  rw [hring, hpow]

private lemma lemmaEssentialLhs_sub_zero_eq_series [CompleteSpace E] {α T : ℝ} {μ : ℝ → ℝ}
    {d : ℕ} {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (hα : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    lemmaEssentialLhs A B F r μ α s - lemmaEssentialLhs A B F r μ α 0 =
      ∑' k : ℕ, ∑ ι ∈ delayBox r T,
        truncScalePow μ (delaySum r ι) ((k : ℝ) * α + α) s • lemmaEssentialRhsCoeff A B F k ι := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  rw [lemmaEssentialLhs_series A B F hr μ hα hs.1 hs.2 hμ_mono,
    lemmaEssentialLhs_zero A B F hr μ hα]
  have hsum_lhs := (summable_delayedMittagLeffler_sum A B F (fun m ↦ (hr m).le) hα hs.1 le_rfl
    (hμ_mono.mono (Icc_subset_Icc_right (by simp [hT, hs.2]))) (β := 1)).congr fun k ↦
      Finset.sum_subset (delayBox_subset_of_le (fun j ↦ (hr j).le) (by linarith [hs.2]))
        fun ι _ hnot ↦ delayedMittagLefflerTerm_eq_zero_of_lt A B F r μ α 1
          (by have h1 := (mem_delayBox_iff hr).not.mp hnot; linarith)
  have hsum_lhs_series : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
      truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s •
        (delayedMatrixCoeff A B F (k + 1) ι -
          ∑ m : Fin d, if 0 < ι m then
            A m * delayedMatrixCoeff A B F (k + 1) (Function.update ι m (ι m - 1)) else 0) := by
    refine (Summable.sub (hsum_lhs.congr fun k ↦ Finset.sum_congr rfl fun ι _ ↦
      delayedMittagLeffler_term_eq_truncScalePow A B F r μ α s k ι)
      (summable_sum (s := Finset.univ) fun m _ ↦
        summable_shifted_box_term A B F hr μ hα hs.1 hs.2 hμ_mono A m)).congr fun k ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ι _ ↦ ?_
    rw [← Finset.smul_sum, smul_sub]
  rw [hsum_lhs_series.tsum_eq_zero_add]
  have hk0 : (∑ ι ∈ delayBox r T,
      truncScalePow μ (delaySum r ι) (((0 : ℕ) : ℝ) * α) s •
        (delayedMatrixCoeff A B F (0 + 1) ι -
          ∑ m : Fin d, if 0 < ι m then
            A m * delayedMatrixCoeff A B F (0 + 1) (Function.update ι m (ι m - 1))
          else 0)) = 1 := by
    have h0_mem : (0 : Fin d → ℕ) ∈ delayBox r T := (mem_delayBox_iff hr).mpr (by simp [hT])
    refine (Finset.sum_eq_single 0 (fun ι _ hι0 ↦ ?_) (fun hnot ↦ absurd h0_mem hnot)).trans ?_
    · rw [zero_add, delayedMatrixCoeff_one_neutral_sub, ite_eq_right hι0, smul_zero]
    · rw [zero_add, delayedMatrixCoeff_one_neutral_sub, ite_eq_left rfl, delaySum_zero,
        truncScalePow, ite_eq_left hs.1, Nat.cast_zero, zero_mul, Real.rpow_zero, zero_add,
        Real.Gamma_one, div_one, one_smul]
  rw [hk0, add_sub_cancel_left]
  refine tsum_congr fun k ↦ Finset.sum_congr rfl fun ι _ ↦ ?_
  rw [delayedMatrixCoeff_neutral_sub A B F (Nat.succ_pos k) ι]
  congr 2; push_cast; ring

private lemma integrableOn_ker_truncScalePow {β T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (hβ : 0 < β) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    (γ : ℝ) (hγ : 0 ≤ γ) {u : ℝ} (hu : u ∈ Icc 0 T) (ι : Fin d → ℕ) :
    IntegrableOn (fun s ↦ (((μ u - μ s) ^ (β - 1) / Real.Gamma β) * deriv μ s) *
      truncScalePow μ (delaySum r ι) γ s) (Ioo 0 u) := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  have hΔ : 0 ≤ μ T - μ 0 :=
    sub_nonneg.mpr (hμ_mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)
  have hint_s := integrableOn_truncScalePow hμ (delaySum_nonneg (fun m ↦ (hr m).le) ι) hγ hu.2
  have hker_meas : AEStronglyMeasurable
      (fun s ↦ ((μ u - μ s) ^ (β - 1) / Real.Gamma β) * deriv μ s)
      (volume.restrict (Ioo 0 u)) := by
    have h1 := (psiRiemannLiouvilleIntegrable_of_continuousOn (E := ℝ) hβ
      (hμ.mono (Icc_subset_Icc_right hu.2))
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 u))).aestronglyMeasurable
    simpa [smul_eq_mul] using h1
  refine ((psiRiemannLiouvilleIntegrable_of_continuousOn (E := ℝ) hβ
    (hμ.mono (Icc_subset_Icc_right hu.2))
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦
      (μ T - μ 0) ^ γ / Real.Gamma (γ + 1)) (Icc 0 u))).mono'
    (hker_meas.mul hint_s.aestronglyMeasurable) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans hu.2⟩
  have hker_nn : 0 ≤ ((μ u - μ s) ^ (β - 1) / Real.Gamma β) * deriv μ s :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (hμ_mono hsT hu hs.2.le)) _)
      (Real.Gamma_pos_of_pos hβ).le) (hμ.deriv_pos s hsT).le
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hker_nn]
  by_cases hcs : delaySum r ι ≤ s
  · rw [abs_of_nonneg (truncScalePow_nonneg hμ_mono (delaySum_nonneg (fun m ↦ (hr m).le) ι)
      (hcs.trans hsT.2) hγ hsT.1 hsT.2)]
    exact mul_le_mul_of_nonneg_left (truncScalePow_le_of_le hμ_mono
      (delaySum_nonneg (fun m ↦ (hr m).le) ι) hγ hsT.1 hsT.2) hker_nn
  · simp only [truncScalePow, ite_eq_right hcs, abs_zero, mul_zero]
    exact mul_nonneg hker_nn (div_nonneg (Real.rpow_nonneg hΔ _)
      (Real.Gamma_pos_of_pos (by linarith)).le)

/-- Volterra-integral form of Theorem 4 (`main.tex` lines 262–302):
valid for **every** admissible fractional scale $\mu$ on $[0, T]$ and **every** $t \in [0, T]$,
including at delay lattice points where the $\psi$-Caputo derivative may fail to exist. -/
theorem lemmaEssential_volterra [CompleteSpace E] {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (hα : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    lemmaEssentialLhs A B F r μ α t - lemmaEssentialLhs A B F r μ α 0 =
      psiRiemannLiouvilleIntegral α 0 μ (lemmaEssentialRhs A B F r μ α) t := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  rw [lemmaEssentialLhs_sub_zero_eq_series A B F hα hT hμ hr ht]
  let C_k : ℕ → ℝ := fun k ↦
    (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) *
      (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ (k + 1)
  let termFn : ℕ → ℝ → (E →L[ℝ] E) := fun k s ↦
    ∑ ι ∈ delayBox r T,
      truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s • lemmaEssentialRhsCoeff A B F k ι
  have hterm_int : ∀ k : ℕ, IntegrableOn (fun s ↦
      (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • termFn k s) (Ioo 0 t) := fun k ↦ by
    dsimp only [termFn]; simp_rw [Finset.smul_sum]
    refine integrableOn_finset_sum (delayBox r T) fun ι _ ↦ ?_
    have h1 := (integrableOn_ker_truncScalePow hα hT hμ hr ((k : ℝ) * α)
      (by positivity) ht ι).smul_const (lemmaEssentialRhsCoeff A B F k ι)
    simpa only [IntegrableOn, smul_smul, smul_eq_mul] using h1
  let majorant : ℕ → ℝ → ℝ := fun k s ↦
    (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) *
      (((delayBox r T).card : ℝ) * C_k k *
        ((μ T - μ 0) ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)))
  have hint_maj : ∀ k : ℕ, IntegrableOn (majorant k) (Ioo 0 t) := fun k ↦ by
    have h1 := psiRiemannLiouvilleIntegrable_of_continuousOn (E := ℝ) hα
      (hμ.mono (Icc_subset_Icc_right ht.2))
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦
        (((delayBox r T).card : ℝ) * C_k k *
          ((μ T - μ 0) ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)))) (Icc 0 t))
    rw [psiRiemannLiouvilleIntegrable_iff] at h1
    simpa only [majorant, smul_eq_mul] using h1
  have hdom_norm : ∀ k : ℕ, ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      ‖(((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • termFn k s‖ ≤ majorant k s :=
    fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hker_nn : 0 ≤ ((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s :=
        mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (hμ_mono hsT ht hs.2.le)) _)
          (Real.Gamma_pos_of_pos hα).le) (hμ.deriv_pos s hsT).le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hker_nn]
      exact mul_le_mul_of_nonneg_left
        (norm_lemmaEssentialRhs_box_le A B F hT hμ hr (by positivity) k hsT) hker_nn
  have hbound : Summable fun k : ℕ ↦ ((delayBox r T).card : ℝ) * C_k k *
      ((μ T - μ 0) ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) := by
    simpa only [add_zero] using lemmaEssentialRhs_summable_bound A B F hα hT hμ 0 le_rfl
  have hsum_maj : Summable fun k : ℕ ↦ ∫ s in Ioo 0 t, majorant k s := by
    have h_eq : (fun k : ℕ ↦ ∫ s in Ioo 0 t, majorant k s) =
        fun k : ℕ ↦ (∫ s in Ioo 0 t, ((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) *
          (((delayBox r T).card : ℝ) * C_k k *
            ((μ T - μ 0) ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1))) := by
      ext k; dsimp only [majorant]; rw [integral_mul_const]
    rw [h_eq]; exact hbound.mul_left _
  have hae_rhs : (fun s ↦ (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) •
      lemmaEssentialRhs A B F r μ α s) =ᵐ[volume.restrict (Ioo 0 t)]
      fun s ↦ ∑' k : ℕ, (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) • termFn k s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    rw [lemmaEssentialRhs_series A B F hr μ hα hsT.1 hsT.2 hμ_mono]
    have hsum_s : Summable fun k : ℕ ↦ termFn k s :=
      Summable.of_norm_bounded hbound fun k ↦
        norm_lemmaEssentialRhs_box_le A B F hT hμ hr (by positivity) k hsT
    exact (hsum_s.hasSum.const_smul
      (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s)).tsum_eq.symm
  rw [psiRiemannLiouvilleIntegral_def, integral_congr_ae hae_rhs,
    ← integral_tsum_of_summable_integral_norm hterm_int (hsum_maj.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ integral_mono_ae (hterm_int k).norm (hint_maj k) (hdom_norm k)))]
  refine tsum_congr fun k ↦ ?_
  dsimp only [termFn]; simp_rw [Finset.smul_sum]
  rw [setIntegral_finset_sum (delayBox r T) fun ι _ ↦ by
    rw [IntegrableOn]; simpa only [smul_smul, smul_eq_mul] using
      (integrableOn_ker_truncScalePow hα hT hμ hr ((k : ℝ) * α) (by positivity) ht ι).smul_const _]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  have hpull : (∫ s in Ioo 0 t, (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) •
      (truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s • lemmaEssentialRhsCoeff A B F k ι)) =
      psiRiemannLiouvilleIntegral α 0 μ
        (truncScalePow μ (delaySum r ι) ((k : ℝ) * α)) t • lemmaEssentialRhsCoeff A B F k ι := by
    simpa only [smul_smul, smul_eq_mul, psiRiemannLiouvilleIntegral_def] using
      integral_smul_const (μ := volume.restrict (Ioo 0 t))
        (f := fun s ↦ (((μ t - μ s) ^ (α - 1) / Real.Gamma α) * deriv μ s) *
          truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s)
        (lemmaEssentialRhsCoeff A B F k ι)
  rw [hpull, psiRiemannLiouvilleIntegral_truncScalePow hα hμ
    (delaySum_nonneg (fun m ↦ (hr m).le) ι) (by positivity) ht.2]

private lemma psiRL_one_sub_lemmaEssentialLhs_eq [CompleteSpace E] {α T : ℝ} {μ : ℝ → ℝ}
    {d : ℕ} {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 < r m) {u : ℝ} (hu : u ∈ Icc 0 T) :
    psiRiemannLiouvilleIntegral (1 - α) 0 μ
      (fun s ↦ lemmaEssentialLhs A B F r μ α s - lemmaEssentialLhs A B F r μ α 0) u =
      ∫ s in Ioo 0 u, deriv μ s • lemmaEssentialRhs A B F r μ α s := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  let lhsTerm : ℕ → ℝ → (E →L[ℝ] E) := fun k s ↦
    ∑ ι ∈ delayBox r T,
      truncScalePow μ (delaySum r ι) ((k : ℝ) * α + α) s • lemmaEssentialRhsCoeff A B F k ι
  let rhsTerm : ℕ → ℝ → (E →L[ℝ] E) := fun k s ↦
    ∑ ι ∈ delayBox r T,
      truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s • lemmaEssentialRhsCoeff A B F k ι
  let C_k : ℕ → ℝ := fun k ↦
    (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) *
      (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ (k + 1)
  have hbound_0 : Summable fun k : ℕ ↦ ((delayBox r T).card : ℝ) * C_k k *
      ((μ T - μ 0) ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)) := by
    simpa only [add_zero] using lemmaEssentialRhs_summable_bound A B F hα0 hT hμ 0 le_rfl
  have hlhs_int : ∀ k : ℕ, IntegrableOn (fun s ↦
      (((μ u - μ s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * deriv μ s) • lhsTerm k s)
      (Ioo 0 u) := fun k ↦ by
    dsimp only [lhsTerm]; simp_rw [Finset.smul_sum]
    refine integrableOn_finset_sum (delayBox r T) fun ι _ ↦ ?_
    have h1 := (integrableOn_ker_truncScalePow h1α hT hμ hr ((k : ℝ) * α + α)
      (by positivity) hu ι).smul_const (lemmaEssentialRhsCoeff A B F k ι)
    simpa only [IntegrableOn, smul_smul, smul_eq_mul] using h1
  let majLhs : ℕ → ℝ → ℝ := fun k s ↦
    (((μ u - μ s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * deriv μ s) *
      (((delayBox r T).card : ℝ) * C_k k *
        ((μ T - μ 0) ^ ((k : ℝ) * α + α) / Real.Gamma ((k : ℝ) * α + α + 1)))
  have hint_majLhs : ∀ k : ℕ, IntegrableOn (majLhs k) (Ioo 0 u) := fun k ↦ by
    have h1 := psiRiemannLiouvilleIntegrable_of_continuousOn (E := ℝ) h1α
      (hμ.mono (Icc_subset_Icc_right hu.2))
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦
        (((delayBox r T).card : ℝ) * C_k k *
          ((μ T - μ 0) ^ ((k : ℝ) * α + α) / Real.Gamma ((k : ℝ) * α + α + 1)))) (Icc 0 u))
    rw [psiRiemannLiouvilleIntegrable_iff] at h1
    simpa only [majLhs, smul_eq_mul] using h1
  have hdom_lhs : ∀ k : ℕ, ∀ᵐ s ∂volume.restrict (Ioo 0 u),
      ‖(((μ u - μ s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * deriv μ s) • lhsTerm k s‖ ≤
        majLhs k s := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans hu.2⟩
    have hker_nn : 0 ≤ ((μ u - μ s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * deriv μ s :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (hμ_mono hsT hu hs.2.le)) _)
        (Real.Gamma_pos_of_pos h1α).le) (hμ.deriv_pos s hsT).le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hker_nn]
    exact mul_le_mul_of_nonneg_left
      (norm_lemmaEssentialRhs_box_le A B F hT hμ hr (by positivity) k hsT) hker_nn
  have hsum_majLhs : Summable fun k : ℕ ↦ ∫ s in Ioo 0 u, majLhs k s := by
    have h_eq : (fun k : ℕ ↦ ∫ s in Ioo 0 u, majLhs k s) = fun k : ℕ ↦
        (∫ s in Ioo 0 u, ((μ u - μ s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * deriv μ s) *
          (((delayBox r T).card : ℝ) * C_k k *
            ((μ T - μ 0) ^ ((k : ℝ) * α + α) / Real.Gamma ((k : ℝ) * α + α + 1))) := by
      ext k; dsimp only [majLhs]; rw [integral_mul_const]
    rw [h_eq]; exact (lemmaEssentialRhs_summable_bound A B F hα0 hT hμ α hα0.le).mul_left _
  have hae_lhs :
      (fun s ↦ (((μ u - μ s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * deriv μ s) •
        (lemmaEssentialLhs A B F r μ α s - lemmaEssentialLhs A B F r μ α 0))
        =ᵐ[volume.restrict (Ioo 0 u)] fun s ↦ ∑' k : ℕ,
          (((μ u - μ s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * deriv μ s) • lhsTerm k s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans hu.2⟩
    rw [lemmaEssentialLhs_sub_zero_eq_series A B F hα0 hT hμ hr hsT]
    have hsum_s : Summable fun k : ℕ ↦ lhsTerm k s :=
      Summable.of_norm_bounded (lemmaEssentialRhs_summable_bound A B F hα0 hT hμ α hα0.le)
        fun k ↦ norm_lemmaEssentialRhs_box_le A B F hT hμ hr (by positivity) k hsT
    exact (hsum_s.hasSum.const_smul
      (((μ u - μ s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * deriv μ s)).tsum_eq.symm
  have hrhs_int_fn : ∀ (k : ℕ) (ι : Fin d → ℕ),
      IntegrableOn (fun s ↦ deriv μ s * truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s)
        (Ioo 0 u) := fun k ι ↦ by
    simpa using integrableOn_ker_truncScalePow one_pos hT hμ hr ((k : ℝ) * α) (by positivity) hu ι
  have hrhs_int : ∀ k : ℕ, IntegrableOn (fun s ↦ deriv μ s • rhsTerm k s) (Ioo 0 u) := fun k ↦ by
    dsimp only [rhsTerm]; simp_rw [Finset.smul_sum]
    refine integrableOn_finset_sum (delayBox r T) fun ι _ ↦ ?_
    simpa only [IntegrableOn, smul_smul, smul_eq_mul] using
      (hrhs_int_fn k ι).smul_const (lemmaEssentialRhsCoeff A B F k ι)
  let majRhs : ℕ → ℝ → ℝ := fun k s ↦
    deriv μ s * (((delayBox r T).card : ℝ) * C_k k *
      ((μ T - μ 0) ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)))
  have hint_majRhs : ∀ k : ℕ, IntegrableOn (majRhs k) (Ioo 0 u) := fun k ↦
    ((hμ.continuousOn_deriv.mono (Icc_subset_Icc_right hu.2)).mul_const _).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hdom_rhs : ∀ k : ℕ, ∀ᵐ s ∂volume.restrict (Ioo 0 u),
      ‖deriv μ s • rhsTerm k s‖ ≤ majRhs k s := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans hu.2⟩
    have hd_nn : 0 ≤ deriv μ s := (hμ.deriv_pos s hsT).le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd_nn]
    exact mul_le_mul_of_nonneg_left
      (norm_lemmaEssentialRhs_box_le A B F hT hμ hr (by positivity) k hsT) hd_nn
  have hsum_majRhs : Summable fun k : ℕ ↦ ∫ s in Ioo 0 u, majRhs k s := by
    have h_eq : (fun k : ℕ ↦ ∫ s in Ioo 0 u, majRhs k s) = fun k : ℕ ↦
        (∫ s in Ioo 0 u, deriv μ s) * (((delayBox r T).card : ℝ) * C_k k *
          ((μ T - μ 0) ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1))) := by
      ext k; dsimp only [majRhs]; rw [integral_mul_const]
    rw [h_eq]; exact hbound_0.mul_left _
  have hae_rhs :
      (fun s ↦ deriv μ s • lemmaEssentialRhs A B F r μ α s) =ᵐ[volume.restrict (Ioo 0 u)]
        fun s ↦ ∑' k : ℕ, deriv μ s • rhsTerm k s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans hu.2⟩
    rw [lemmaEssentialRhs_series A B F hr μ hα0 hsT.1 hsT.2 hμ_mono]
    have hsum_s : Summable fun k : ℕ ↦ rhsTerm k s :=
      Summable.of_norm_bounded hbound_0 fun k ↦
        norm_lemmaEssentialRhs_box_le A B F hT hμ hr (by positivity) k hsT
    exact (hsum_s.hasSum.const_smul (deriv μ s)).tsum_eq.symm
  rw [psiRiemannLiouvilleIntegral_def, integral_congr_ae hae_lhs,
    ← integral_tsum_of_summable_integral_norm hlhs_int (hsum_majLhs.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ integral_mono_ae (hlhs_int k).norm (hint_majLhs k) (hdom_lhs k))),
    integral_congr_ae hae_rhs,
    ← integral_tsum_of_summable_integral_norm hrhs_int (hsum_majRhs.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ integral_mono_ae (hrhs_int k).norm (hint_majRhs k) (hdom_rhs k)))]
  refine tsum_congr fun k ↦ ?_
  dsimp only [lhsTerm, rhsTerm]; simp_rw [Finset.smul_sum]
  rw [setIntegral_finset_sum (delayBox r T) fun ι _ ↦ by
      rw [IntegrableOn]; simpa only [smul_smul, smul_eq_mul] using (integrableOn_ker_truncScalePow
        h1α hT hμ hr ((k : ℝ) * α + α) (by positivity) hu ι).smul_const _,
    setIntegral_finset_sum (delayBox r T) fun ι _ ↦ by
      rw [IntegrableOn]; simpa only [smul_smul, smul_eq_mul] using (hrhs_int_fn k ι).smul_const _]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  have hpull1 : (∫ s in Ioo 0 u, (((μ u - μ s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * deriv μ s) •
      (truncScalePow μ (delaySum r ι) ((k : ℝ) * α + α) s • lemmaEssentialRhsCoeff A B F k ι)) =
      psiRiemannLiouvilleIntegral (1 - α) 0 μ
        (truncScalePow μ (delaySum r ι) ((k : ℝ) * α + α)) u •
        lemmaEssentialRhsCoeff A B F k ι := by
    simpa only [smul_smul, smul_eq_mul, psiRiemannLiouvilleIntegral_def] using
      integral_smul_const (μ := volume.restrict (Ioo 0 u))
        (f := fun s ↦ (((μ u - μ s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * deriv μ s) *
          truncScalePow μ (delaySum r ι) ((k : ℝ) * α + α) s)
        (lemmaEssentialRhsCoeff A B F k ι)
  have hpull2 : (∫ s in Ioo 0 u, deriv μ s •
      (truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s • lemmaEssentialRhsCoeff A B F k ι)) =
      psiRiemannLiouvilleIntegral 1 0 μ
        (truncScalePow μ (delaySum r ι) ((k : ℝ) * α)) u • lemmaEssentialRhsCoeff A B F k ι := by
    rw [psiRiemannLiouvilleIntegral_one]
    simpa only [smul_smul, smul_eq_mul] using
      integral_smul_const (μ := volume.restrict (Ioo 0 u))
        (f := fun s ↦ deriv μ s * truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s)
        (lemmaEssentialRhsCoeff A B F k ι)
  rw [hpull1, hpull2,
    psiRiemannLiouvilleIntegral_truncScalePow h1α hμ (delaySum_nonneg (fun m ↦ (hr m).le) ι)
      (by positivity) hu.2,
    psiRiemannLiouvilleIntegral_truncScalePow one_pos hμ (delaySum_nonneg (fun m ↦ (hr m).le) ι)
      (by positivity) hu.2]
  congr 2; ring

/-- Pointwise regularized $\psi$-Caputo derivative form of Theorem 4
(`main.tex` lines 262–302): valid at every non-lattice point $t \in (0, T)$ (where
$\sum_{m=1}^d \iota_m r_m \neq t$ for all $\iota \in \mathrm{delayBox}(r, T)$). -/
theorem lemmaEssential_psiRiemannLiouvilleDeriv_of_not_mem_lattice [CompleteSpace E]
    {α T t : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 < r m) (ht : t ∈ Ioo 0 T)
    (hlatt : ∀ ι ∈ delayBox r T, delaySum r ι ≠ t) :
    DifferentiableAt ℝ
      (psiRiemannLiouvilleIntegral (1 - α) 0 μ
        (fun s ↦ lemmaEssentialLhs A B F r μ α s - lemmaEssentialLhs A B F r μ α 0)) t ∧
    psiRiemannLiouvilleDeriv α 0 μ
      (fun s ↦ lemmaEssentialLhs A B F r μ α s - lemmaEssentialLhs A B F r μ α 0) t =
      lemmaEssentialRhs A B F r μ α t := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  let S : Finset ℝ := (delayBox r T).image (delaySum r)
  have hS_not_mem : t ∉ (S : Set ℝ) := by
    simp only [S, Finset.coe_image, mem_image, Finset.mem_coe, not_exists, not_and]; exact hlatt
  obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_Ioo.inter S.finite_toSet.isClosed.isOpen_compl) t ⟨ht, hS_not_mem⟩
  let a' := t - δ / 2; let b' := t + δ / 2
  have ha'b' : a' < b' := by dsimp [a', b']; linarith
  have ht_ab : t ∈ Ioo a' b' := ⟨by dsimp [a']; linarith, by dsimp [b']; linarith⟩
  have hIcc_ball : Icc a' b' ⊆ Metric.ball t δ := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [a', b'] at hs; constructor <;> linarith [hs.1, hs.2]
  have hIcc_sub : Icc a' b' ⊆ Ioo 0 T := hIcc_ball.trans (hball.trans inter_subset_left)
  have ha'0 : 0 < a' := (hIcc_sub (left_mem_Icc.mpr ha'b'.le)).1
  have hb'T : b' < T := (hIcc_sub (right_mem_Icc.mpr ha'b'.le)).2
  have hIcc_avoid : ∀ ι ∈ delayBox r T, delaySum r ι ∉ Icc a' b' := fun ι hι hmem ↦
    (hIcc_ball.trans (hball.trans inter_subset_right)) hmem
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem (delaySum r) hι))
  let rhsTerm : ℕ → ℝ → (E →L[ℝ] E) := fun k s ↦
    ∑ ι ∈ delayBox r T,
      truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s • lemmaEssentialRhsCoeff A B F k ι
  let bound : ℕ → ℝ := fun k ↦ ((delayBox r T).card : ℝ) *
    ((2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) *
      (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ (k + 1)) *
    ((μ T - μ 0) ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1))
  have hbound_sum : Summable bound := by
    simpa only [add_zero] using lemmaEssentialRhs_summable_bound A B F hα0 hT hμ 0 le_rfl
  have hterm_cont : ∀ k : ℕ, ContinuousOn (rhsTerm k) (Icc a' b') := fun k ↦
    continuousOn_finsetSum _ fun ι hι ↦ by
      have hsc : ContinuousOn (fun s ↦ truncScalePow μ (delaySum r ι) ((k : ℝ) * α) s)
          (Icc a' b') := by
        have hnot := hIcc_avoid ι hι
        by_cases hca : delaySum r ι < a'
        · have hbase : ContinuousOn (fun s ↦
              (μ s - μ (delaySum r ι)) ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1))
              (Icc a' b') :=
            (((hμ.continuousOn.mono (Icc_subset_Icc ha'0.le hb'T.le)).sub
              continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by positivity)).div_const _
          exact hbase.congr fun s hs ↦ by simp [truncScalePow, hca.le.trans hs.1]
        · have hbc : b' < delaySum r ι := by
            rcases le_or_gt (delaySum r ι) b' with hle | hgt
            · exact absurd ⟨not_lt.mp hca, hle⟩ hnot
            · exact hgt
          exact (continuousOn_const (c := (0 : ℝ))).congr fun s hs ↦ by
            simp [truncScalePow, not_le.mpr (hs.2.trans_lt hbc)]
      exact hsc.smul continuousOn_const
  have hrhs_tsum_cont : ContinuousOn (fun s ↦ ∑' k : ℕ, rhsTerm k s) (Icc a' b') :=
    continuousOn_tsum hterm_cont hbound_sum fun k s hs ↦
      norm_lemmaEssentialRhs_box_le A B F hT hμ hr (by positivity) k
        (Ioo_subset_Icc_self (hIcc_sub hs))
  have hrhs_cont : ContinuousOn (lemmaEssentialRhs A B F r μ α) (Icc a' b') :=
    hrhs_tsum_cont.congr fun s hs ↦ lemmaEssentialRhs_series A B F hr μ hα0
      (hIcc_sub hs).1.le (hIcc_sub hs).2.le hμ_mono
  let g : ℝ → (E →L[ℝ] E) := fun s ↦ deriv μ s • lemmaEssentialRhs A B F r μ α s
  have hg_cont : ContinuousOn g (Icc a' b') :=
    (hμ.continuousOn_deriv.mono (Icc_subset_Icc ha'0.le hb'T.le)).smul hrhs_cont
  have hg_int_T : IntegrableOn g (Ioo 0 T) := by
    have hterm_int : ∀ k : ℕ, IntegrableOn (fun s ↦ deriv μ s • rhsTerm k s) (Ioo 0 T) := fun k ↦ by
      dsimp only [rhsTerm]; simp_rw [Finset.smul_sum]
      refine integrableOn_finset_sum (delayBox r T) fun ι _ ↦ ?_
      have h1 := integrableOn_ker_truncScalePow one_pos hT hμ hr ((k : ℝ) * α)
        (by positivity) (right_mem_Icc.mpr hT) ι
      simp only [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_mul] at h1
      simpa only [IntegrableOn, smul_smul, smul_eq_mul] using
        h1.smul_const (lemmaEssentialRhsCoeff A B F k ι)
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)) := by
      refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (fun N ↦
        Finset.aestronglyMeasurable_sum (Finset.range N) fun k _ ↦
          (hterm_int k).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsT : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
      have hsum_s : Summable fun k : ℕ ↦ rhsTerm k s :=
        Summable.of_norm_bounded hbound_sum fun k ↦
          norm_lemmaEssentialRhs_box_le A B F hT hμ hr (by positivity) k hsT
      have heq_g : g s = ∑' k : ℕ, deriv μ s • rhsTerm k s := by
        dsimp only [g]; rw [lemmaEssentialRhs_series A B F hr μ hα0 hsT.1 hsT.2 hμ_mono]
        exact (hsum_s.hasSum.const_smul (deriv μ s)).tsum_eq.symm
      rw [heq_g]
      simpa only [Finset.sum_apply] using (hsum_s.const_smul (deriv μ s)).hasSum.tendsto_sum_nat
    have hdom_int : IntegrableOn (fun s ↦ deriv μ s * ∑' k : ℕ, bound k) (Ioo 0 T) :=
      (hμ.continuousOn_deriv.mul_const _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine hdom_int.mono' hg_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsT : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    have hd_nn : 0 ≤ deriv μ s := (hμ.deriv_pos s hsT).le
    have hnorm_sum : Summable fun k : ℕ ↦ ‖rhsTerm k s‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ norm_lemmaEssentialRhs_box_le A B F hT hμ hr (by positivity) k hsT) hbound_sum
    dsimp only [g]; rw [lemmaEssentialRhs_series A B F hr μ hα0 hsT.1 hsT.2 hμ_mono,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hd_nn]
    exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hnorm_sum).trans
      (hnorm_sum.tsum_le_tsum (fun k ↦
        norm_lemmaEssentialRhs_box_le A B F hT hμ hr (by positivity) k hsT) hbound_sum)) hd_nn
  have hsplit_eq : ∀ u ∈ Icc a' b',
      (∫ s in Ioo 0 u, g s) = (∫ s in Ioo 0 a', g s) + ∫ s in a'..u, g s := fun u hu ↦ by
    have h1 : Ioo 0 u = Ioo 0 a' ∪ Ico a' u := by
      ext s; simp only [mem_Ioo, mem_union, mem_Ico]; constructor
      · rintro ⟨hs0, hsu⟩; rcases lt_or_ge s a' with hsa | has
        · exact Or.inl ⟨hs0, hsa⟩
        · exact Or.inr ⟨has, hsu⟩
      · rintro (⟨hs0, hsa⟩ | ⟨has, hsu⟩) <;> exact ⟨by linarith, by linarith [hu.1]⟩
    have hsplit : (Ioo 0 u : Set ℝ) =ᵐ[volume] Ioo 0 a' ∪ Ioo a' u := by
      rw [h1]
      exact ae_eq_set_union (by rfl) Ioo_ae_eq_Ico.symm
    rw [setIntegral_congr_set hsplit, setIntegral_union (disjoint_left.mpr fun s
        (h1 : s ∈ Ioo 0 a') (h2 : s ∈ Ioo a' u) ↦ not_lt.mpr h2.1.le h1.2) measurableSet_Ioo
        (hg_int_T.mono_set (Ioo_subset_Ioo_right (ha'b'.le.trans hb'T.le)))
        (hg_int_T.mono_set (Ioo_subset_Ioo ha'0.le (hIcc_sub hu).2.le)),
      intervalIntegral.integral_of_le hu.1, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hderiv_int : HasDerivAt (fun u ↦ (∫ s in Ioo 0 a', g s) + ∫ s in a'..u, g s) (g t) t := by
    have h_int_at : IntervalIntegrable g volume a' t :=
      (hg_cont.mono (Icc_subset_Icc_right ht_ab.2.le)).intervalIntegrable_of_Icc ht_ab.1.le
    exact (intervalIntegral.integral_hasDerivAt_right h_int_at
      ⟨Ioo a' b', Ioo_mem_nhds ht_ab.1 ht_ab.2,
        (hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      (hg_cont.continuousAt (Icc_mem_nhds ht_ab.1 ht_ab.2))).const_add _
  have hderiv_main : HasDerivAt
      (psiRiemannLiouvilleIntegral (1 - α) 0 μ
        (fun s ↦ lemmaEssentialLhs A B F r μ α s - lemmaEssentialLhs A B F r μ α 0))
      (g t) t := by
    refine hderiv_int.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht_ab.1 ht_ab.2] with u hu
    have hu0T : u ∈ Icc 0 T := Ioo_subset_Icc_self (hIcc_sub hu)
    rw [psiRL_one_sub_lemmaEssentialLhs_eq A B F hα0 hα1 hT hμ hr hu0T, hsplit_eq u hu]
  refine ⟨hderiv_main.differentiableAt, ?_⟩
  rw [psiRiemannLiouvilleDeriv_def, hderiv_main.deriv]
  dsimp only [g]
  rw [smul_smul, inv_mul_cancel₀ (hμ.deriv_pos t (Ioo_subset_Icc_self ht)).ne', one_smul]

end LemmaEssentialVolterra

/-! ### 3. Repaired Lemma 11 Kernel Integral Bounds (`main.tex` lines 494–504) -/

section LemmaEqlRepaired

variable {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Repaired Lemma 11 under the antitone-in-$s$ hypothesis on
$s \mapsto \|\mathcal{X}_\mu^{\alpha,\beta}(t, s)\|$ (which holds for $\beta \ge 1$ when the
coefficients are nonnegative matrices under the $L^\infty$ norm): for every admissible scale
$\mu$ on $[0, t]$, $\int_0^t \|\mathcal{X}_\mu^{\alpha,\beta}(t, s)\|\,\mu'(s)\,ds \le
(\mu(t) - \mu(0)) \|\mathcal{X}_\mu^{\alpha,\beta}(t, 0)\|$. -/
theorem norm_psiIntegral_delayedMittagLeffler_le_of_antitone (A : Fin d → R) (B : R) (F : Fin d → R)
    (r : Fin d → ℝ) {μ : ℝ → ℝ} (α β : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hμ : IsFractionalScale μ 0 t)
    (hint : IntegrableOn (fun s ↦ ‖delayedMittagLeffler A B F r μ α β t s‖ * deriv μ s) (Ioo 0 t))
    (hanti : ∀ s ∈ Ioo 0 t,
      ‖delayedMittagLeffler A B F r μ α β t s‖ ≤ ‖delayedMittagLeffler A B F r μ α β t 0‖) :
    (∫ s in Ioo 0 t, ‖delayedMittagLeffler A B F r μ α β t s‖ * deriv μ s) ≤
      (μ t - μ 0) * ‖delayedMittagLeffler A B F r μ α β t 0‖ := by
  have hdom : IntegrableOn (fun s ↦ deriv μ s * ‖delayedMittagLeffler A B F r μ α β t 0‖)
      (Ioo 0 t) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
      ((hμ.continuousOn_deriv.mono (by rw [uIcc_of_le ht])).intervalIntegrable)).mul_const
      ‖delayedMittagLeffler A B F r μ α β t 0‖
  have hle : (∫ s in Ioo 0 t, ‖delayedMittagLeffler A B F r μ α β t s‖ * deriv μ s) ≤
      ∫ s in Ioo 0 t, deriv μ s * ‖delayedMittagLeffler A B F r μ α β t 0‖ := by
    refine setIntegral_mono_on hint hdom measurableSet_Ioo fun s hs ↦ ?_
    have hder_nn : 0 ≤ deriv μ s := (hμ.deriv_pos s ⟨hs.1.le, hs.2.le⟩).le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hanti s hs) hder_nn
  refine hle.trans_eq ?_
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_deriv_eq_sub
      (fun s hs ↦ hμ.differentiableAt (by rwa [uIcc_of_le ht] at hs))
      ((hμ.continuousOn_deriv.mono (by rw [uIcc_of_le ht])).intervalIntegrable)]

/-- Unconditional singular Lemma 11 integral bound valid for **all** $\alpha, \beta > 0$
(including $\beta = \alpha \in (0, 1)$) and **all** admissible fractional scales $\mu$ on
$[0, T]$: there exists $C \ge 0$ such that for all $t \in [0, T]$,
$\int_0^t \|\mathcal{X}_\mu^{\alpha,\beta}(t, s)\|\,\mu'(s)\,ds \le C (\mu(t) - \mu(0))^\beta$. -/
theorem norm_psiIntegral_delayedMittagLeffler_le [CompleteSpace R]
    (A : Fin d → R) (B : R) (F : Fin d → R)
    {r : Fin d → ℝ} (hr : ∀ m : Fin d, 0 < r m) {μ : ℝ → ℝ} {α β T : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T,
      (∫ s in Ioo 0 t, ‖delayedMittagLeffler A B F r μ α β t s‖ * deriv μ s) ≤
        C * (μ t - μ 0) ^ β := by
  obtain ⟨C₀, hC₀, hbound⟩ := norm_delayedMittagLeffler_le A B F hr hα hβ hT
    hμ.strictMonoOn.monotoneOn
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hT) hμ.continuousOn_deriv
  obtain ⟨s_max, hs_max_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hT) hμ.continuousOn_deriv
  have hm_pos : 0 < deriv μ s_min := hμ.deriv_pos s_min hs_min_mem
  have hM_nn : 0 ≤ deriv μ s_max := (hμ.deriv_pos s_max hs_max_mem).le
  let ratio : ℝ := deriv μ s_max / deriv μ s_min
  have hratio_nn : 0 ≤ ratio := div_nonneg hM_nn hm_pos.le
  refine ⟨C₀ * ratio * ((delayBox r T).card : ℝ) / β,
    div_nonneg (mul_nonneg (mul_nonneg hC₀ hratio_nn) (Nat.cast_nonneg _)) hβ.le, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [Real.zero_rpow hβ.ne']
  · have hμ_mono := hμ.strictMonoOn.monotoneOn
    let g_ι : (Fin d → ℕ) → ℝ → ℝ := fun ι s ↦
      if s < t - delaySum r ι then
        C₀ * ratio * ((μ t - μ (s + delaySum r ι)) ^ (β - 1) * deriv μ (s + delaySum r ι))
      else 0
    have hint_g : ∀ ι ∈ delayBox r T, IntegrableOn (g_ι ι) (Ioo 0 t) := by
      intro ι hι
      have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
      by_cases hct : delaySum r ι < t
      · have hsplit : Ioo 0 t = Ioo 0 (t - delaySum r ι) ∪ Ico (t - delaySum r ι) t := by
          ext s; simp only [mem_Ioo, mem_union, mem_Ico]; constructor
          · rintro ⟨h0, hst⟩; rcases lt_or_ge s (t - delaySum r ι) with hlt | hge
            · exact Or.inl ⟨h0, hlt⟩
            · exact Or.inr ⟨hge, hst⟩
          · rintro (⟨h0, hlt⟩ | ⟨hge, hst⟩)
            · exact ⟨h0, by linarith⟩
            · exact ⟨by linarith, hst⟩
        have hψ_shift :
            IsFractionalScale (fun x ↦ μ (x + delaySum r ι)) 0 (t - delaySum r ι) := by
          refine ⟨fun x hx ↦
              (hμ.differentiableAt ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩).comp
              x (differentiableAt_id.add_const _), ?_, fun x hx ↦ ?_⟩
          · have hder : deriv (fun x ↦ μ (x + delaySum r ι)) =
                fun x ↦ deriv μ (x + delaySum r ι) :=
              funext fun x ↦ deriv_comp_add_const μ (delaySum r ι) x
            rw [hder]
            exact hμ.continuousOn_deriv.comp (continuous_id.add continuous_const).continuousOn
              fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩
          · rw [deriv_comp_add_const]
            exact hμ.deriv_pos _ ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩
        have hconst_int := psiRiemannLiouvilleIntegrable_of_continuousOn (E := ℝ) hβ hψ_shift
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 (t - delaySum r ι)))
        rw [psiRiemannLiouvilleIntegrable_iff] at hconst_int
        have hleft_int : IntegrableOn (g_ι ι) (Ioo 0 (t - delaySum r ι)) := by
          have hmul : IntegrableOn
              (fun x ↦ C₀ * ratio * ((((μ (t - delaySum r ι + delaySum r ι) -
                μ (x + delaySum r ι)) ^ (β - 1) / Real.Gamma β) *
                deriv (fun x ↦ μ (x + delaySum r ι)) x) • (1 : ℝ) * Real.Gamma β))
              (Ioo 0 (t - delaySum r ι)) :=
            (hconst_int.mul_const (Real.Gamma β)).const_mul (C₀ * ratio)
          refine hmul.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
          simp only [g_ι, ite_eq_left hs.2, smul_eq_mul, mul_one,
            deriv_comp_add_const, sub_add_cancel]
          have hG_ne : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
          field_simp [hG_ne]
        have h_union :
            IntegrableOn (g_ι ι) (Ioo 0 (t - delaySum r ι) ∪ Ico (t - delaySum r ι) t) := by
          refine IntegrableOn.union hleft_int ?_
          refine (integrableOn_zero (μ := volume) (s := Ico (t - delaySum r ι) t)).congr_fun
              (fun s hs ↦ ?_) measurableSet_Ico
          simp [g_ι, not_lt.mpr hs.1]
        rwa [← hsplit] at h_union
      · refine (integrableOn_zero (μ := volume) (s := Ioo 0 t)).congr_fun (fun s hs ↦ ?_)
          measurableSet_Ioo
        simp only [g_ι,
          ite_eq_right (show ¬ s < t - delaySum r ι by linarith [hs.1, not_lt.mp hct])]
    have hint_sum : IntegrableOn (fun s ↦ ∑ ι ∈ delayBox r T, g_ι ι s) (Ioo 0 t) :=
      integrableOn_finset_sum (delayBox r T) hint_g
    have hae_no_lattice : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) t),
        ∀ ι ∈ delayBox r T, s ≠ t - delaySum r ι := by
      simp_rw [← Finset.mem_coe]
      rw [ae_ball_iff (delayBox r T).countable_toSet]
      intro ι _
      exact ae_restrict_of_ae (ae_iff.mpr (by simp))
    have hdom_ae : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) t),
        ‖delayedMittagLeffler A B F r μ α β t s‖ * deriv μ s ≤ ∑ ι ∈ delayBox r T, g_ι ι s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_no_lattice] with s hs hno_lat
      have hder_nn : 0 ≤ deriv μ s := (hμ.deriv_pos s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le
      have h1 := mul_le_mul_of_nonneg_right (hbound s t hs.1.le hs.2.le ht.2) hder_nn
      refine h1.trans ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [mul_assoc]
      have hsub := delayBox_subset_of_le (fun m ↦ (hr m).le)
        (sub_le_self t hs.1.le |>.trans ht.2)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ι _ _ ↦ by
        have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
        dsimp only [g_ι]; split_ifs with hlt
        · exact mul_nonneg (mul_nonneg hC₀ hratio_nn) (mul_nonneg
            (Real.rpow_nonneg (sub_nonneg.mpr
              (hμ_mono ⟨by linarith [hs.1, hc0], by linarith [hlt, ht.2]⟩ ht (by linarith))) _)
            (hμ.deriv_pos _ ⟨by linarith [hs.1, hc0], by linarith [hlt, ht.2]⟩).le)
        · exact le_rfl)).trans' (Finset.sum_le_sum fun ι hι ↦ ?_)
      have hle_ts : s + delaySum r ι ≤ t := le_sub_iff_add_le'.mp ((mem_delayBox_iff hr).mp hι)
      have hne_ts : s ≠ t - delaySum r ι := hno_lat ι (hsub hι)
      have hlt_ts : s + delaySum r ι < t :=
        lt_of_le_of_ne hle_ts fun heq ↦ hne_ts (by linarith)
      dsimp only [g_ι]
      have hδ_pos : 0 < μ t - μ (s + delaySum r ι) := sub_pos.mpr
        (hμ.strictMonoOn ⟨add_nonneg hs.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι),
          hlt_ts.le.trans ht.2⟩ ht hlt_ts)
      rw [ite_eq_left hδ_pos, ite_eq_left (by linarith : s < t - delaySum r ι)]
      have hder_bound : deriv μ s ≤ ratio * deriv μ (s + delaySum r ι) := by
        have h1 : deriv μ s ≤ deriv μ s_max := hs_max ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have h2 : deriv μ s_min ≤ deriv μ (s + delaySum r ι) :=
          hs_min ⟨add_nonneg hs.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι),
            hlt_ts.le.trans ht.2⟩
        dsimp only [ratio]
        rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
        nlinarith
      calc C₀ * ((μ t - μ (s + delaySum r ι)) ^ (β - 1) * deriv μ s)
          ≤ C₀ * ((μ t - μ (s + delaySum r ι)) ^ (β - 1) *
              (ratio * deriv μ (s + delaySum r ι))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hder_bound (Real.rpow_nonneg hδ_pos.le _)) hC₀
        _ = C₀ * ratio * ((μ t - μ (s + delaySum r ι)) ^ (β - 1) *
              deriv μ (s + delaySum r ι)) := by ring
    have hint_lhs : IntegrableOn (fun s ↦ ‖delayedMittagLeffler A B F r μ α β t s‖ * deriv μ s)
        (Ioo 0 t) := by
      refine hint_sum.mono' ?_ ?_
      · have hmeas_ml : AEStronglyMeasurable (fun s ↦ delayedMittagLeffler A B F r μ α β t s)
            (volume.restrict (Ioo 0 t)) := by
          simp_rw [delayedMittagLeffler_def]
          let partialSum : ℕ → ℝ → R := fun N s ↦
            ∑ k ∈ Finset.range N, ∑ ι ∈ delayBox r T,
              delayedMittagLefflerTerm A B F r μ α β t s k ι
          have hmeas_part : ∀ N : ℕ, AEStronglyMeasurable (partialSum N)
              (volume.restrict (Ioo 0 t)) := by
            intro N
            refine Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
              Finset.aestronglyMeasurable_fun_sum (delayBox r T) fun ι _ ↦ ?_
            have hcont_term : ContinuousOn (fun s ↦
                ((μ t - μ (s + delaySum r ι)) ^ ((k : ℝ) * α + β - 1) /
                  Real.Gamma ((k : ℝ) * α + β)) • delayedMatrixCoeff A B F (k + 1) ι)
                (Ioo 0 (t - delaySum r ι)) := by
              refine ContinuousOn.smul (ContinuousOn.div_const ?_ _) continuousOn_const
              refine ContinuousOn.rpow_const (continuousOn_const.sub ?_) fun s hs ↦ Or.inl ?_
              · exact hμ.continuousOn.comp (continuous_id.add continuous_const).continuousOn
                  fun s hs ↦ ⟨add_nonneg hs.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι),
                    by linarith [hs.2, ht.2]⟩
              · exact sub_ne_zero.mpr (hμ.strictMonoOn
                  ⟨add_nonneg hs.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι),
                    by linarith [hs.2, ht.2]⟩ ht (by linarith [hs.2])).ne'
            have hmeas_ind : AEStronglyMeasurable
                ((Ioo 0 (t - delaySum r ι)).indicator fun s ↦
                  ((μ t - μ (s + delaySum r ι)) ^ ((k : ℝ) * α + β - 1) /
                    Real.Gamma ((k : ℝ) * α + β)) • delayedMatrixCoeff A B F (k + 1) ι)
                (volume.restrict (Ioo 0 t)) :=
              ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
                (hcont_term.aestronglyMeasurable measurableSet_Ioo) :
                AEStronglyMeasurable ((Ioo 0 (t - delaySum r ι)).indicator _) volume).restrict
            refine hmeas_ind.congr ?_
            have hne_pt : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) t), s ≠ t - delaySum r ι :=
              ae_restrict_of_ae (ae_iff.mpr (by simp))
            filter_upwards [ae_restrict_mem measurableSet_Ioo, hne_pt] with s hs hne
            rw [delayedMittagLefflerTerm_def]
            by_cases hlt : s < t - delaySum r ι
            · rw [indicator_of_mem (s := Ioo 0 (t - delaySum r ι)) ⟨hs.1, hlt⟩,
                ite_eq_left (by linarith)]
            · rw [indicator_of_notMem (s := Ioo 0 (t - delaySum r ι)) fun h ↦ hlt h.2,
                ite_eq_right (fun hle : s + delaySum r ι ≤ t ↦ hne (by linarith))]
          refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_part ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          simp only [ht.1, hs.1.le, and_self, ↓reduceIte]
          have hsum_k : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
              delayedMittagLefflerTerm A B F r μ α β t s k ι := by
            have h1 := summable_norm_delayedMittagLefflerTerm_coord A B F (fun m ↦ (hr m).le)
              hα ht.1 hs.1.le
              (hμ_mono.mono (Icc_subset_Icc_right (max_le ht.2 (hs.2.le.trans ht.2)))) (β := β)
            exact Summable.of_norm_bounded (summable_sum fun ι _ ↦ h1 ι) fun _ ↦ norm_sum_le _ _
          have heq_box : (∑' k : ℕ, ∑ ι ∈ delayBox r (t - s),
              delayedMittagLefflerTerm A B F r μ α β t s k ι) =
              ∑' k : ℕ, ∑ ι ∈ delayBox r T,
                delayedMittagLefflerTerm A B F r μ α β t s k ι := by
            congr 1; ext k
            exact Finset.sum_subset (delayBox_subset_of_le (fun m ↦ (hr m).le)
              (sub_le_self t hs.1.le |>.trans ht.2)) fun ι _ hnot ↦
              delayedMittagLefflerTerm_eq_zero_of_lt A B F r μ α β
                (by have h := (mem_delayBox_iff hr).not.mp hnot; linarith)
          rw [heq_box]
          exact hsum_k.hasSum.tendsto_sum_nat
        exact hmeas_ml.norm.mul ((hμ.continuousOn_deriv.mono (Ioo_subset_Icc_self.trans
          (Icc_subset_Icc_right ht.2))).aestronglyMeasurable (μ := volume) measurableSet_Ioo)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo, hdom_ae] with s hs hdom_s
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
          (hμ.deriv_pos s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le)]
        exact hdom_s
    have h_int_g_le : ∀ ι ∈ delayBox r T,
        (∫ s in Ioo 0 t, g_ι ι s) ≤ C₀ * ratio * ((μ t - μ 0) ^ β / β) := by
      intro ι hι
      have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
      by_cases hct : delaySum r ι < t
      · have hsplit : Ioo 0 t = Ioo 0 (t - delaySum r ι) ∪ Ico (t - delaySum r ι) t := by
          ext s; simp only [mem_Ioo, mem_union, mem_Ico]; constructor
          · rintro ⟨h0, hst⟩; rcases lt_or_ge s (t - delaySum r ι) with hlt | hge
            · exact Or.inl ⟨h0, hlt⟩
            · exact Or.inr ⟨hge, hst⟩
          · rintro (⟨h0, hlt⟩ | ⟨hge, hst⟩)
            · exact ⟨h0, by linarith⟩
            · exact ⟨by linarith, hst⟩
        have hψ_shift :
            IsFractionalScale (fun x ↦ μ (x + delaySum r ι)) 0 (t - delaySum r ι) := by
          refine ⟨fun x hx ↦
              (hμ.differentiableAt ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩).comp
              x (differentiableAt_id.add_const _), ?_, fun x hx ↦ ?_⟩
          · have hder : deriv (fun x ↦ μ (x + delaySum r ι)) =
                fun x ↦ deriv μ (x + delaySum r ι) :=
              funext fun x ↦ deriv_comp_add_const μ (delaySum r ι) x
            rw [hder]
            exact hμ.continuousOn_deriv.comp (continuous_id.add continuous_const).continuousOn
              fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩
          · rw [deriv_comp_add_const]
            exact hμ.deriv_pos _ ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩
        have hint_g' := hint_g ι hι
        rw [hsplit] at hint_g' ⊢
        rw [setIntegral_union
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 (t - delaySum r ι))
            (h2 : _ ∈ Ico (t - delaySum r ι) t) ↦ not_lt.mpr h2.1 h1.2)
          measurableSet_Ico (hint_g'.mono_set subset_union_left)
          (hint_g'.mono_set subset_union_right)]
        have hzero_right : ∫ s in Ico (t - delaySum r ι) t, g_ι ι s = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [g_ι, not_lt.mpr hs.1]
        rw [hzero_right, add_zero]
        have hcongr : Set.EqOn (g_ι ι)
            (fun s ↦ (C₀ * ratio * Real.Gamma β) *
              (((((fun x ↦ μ (x + delaySum r ι)) (t - delaySum r ι) -
                (fun x ↦ μ (x + delaySum r ι)) s) ^ (β - 1) / Real.Gamma β) *
                deriv (fun x ↦ μ (x + delaySum r ι)) s) • (1 : ℝ)))
            (Ioo 0 (t - delaySum r ι)) := fun s hs ↦ by
          dsimp only
          simp only [g_ι, ite_eq_left hs.2, sub_add_cancel, deriv_comp_add_const, smul_eq_mul,
            mul_one]
          have hG_ne : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
          field_simp [hG_ne]
        have hconst_rl :=
          psiRiemannLiouvilleIntegral_const hβ (sub_nonneg.mpr hct.le) hψ_shift (1 : ℝ)
        rw [psiRiemannLiouvilleIntegral_def] at hconst_rl
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, hconst_rl]
        simp only [sub_add_cancel, zero_add, smul_eq_mul, mul_one]
        have hG_rec : Real.Gamma (β + 1) = β * Real.Gamma β := Real.Gamma_add_one hβ.ne'
        have hG_ne : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
        have hβ_ne : β ≠ 0 := hβ.ne'
        have hval :
            C₀ * ratio * Real.Gamma β * ((μ t - μ (delaySum r ι)) ^ β / Real.Gamma (β + 1)) =
            C₀ * ratio * ((μ t - μ (delaySum r ι)) ^ β / β) := by
          rw [hG_rec]; field_simp [hG_ne, hβ_ne]
        rw [hval]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (sub_nonneg.mpr (hμ_mono ⟨hc0, hct.le.trans ht.2⟩ ht hct.le))
            (sub_le_sub_left (hμ_mono (left_mem_Icc.mpr hT) ⟨hc0, hct.le.trans ht.2⟩ hc0) _)
            hβ.le) hβ.le) (mul_nonneg hC₀ hratio_nn)
      · have hzero : ∫ s in Ioo 0 t, g_ι ι s = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
            simp only [g_ι, ite_eq_right
              (show ¬ s < t - delaySum r ι by linarith [hs.1, not_lt.mp hct])]
        rw [hzero]
        exact mul_nonneg (mul_nonneg hC₀ hratio_nn) (div_nonneg (Real.rpow_nonneg
          (sub_nonneg.mpr (hμ_mono (left_mem_Icc.mpr hT) ht ht.1)) _) hβ.le)
    refine (integral_mono_ae hint_lhs hint_sum hdom_ae).trans ?_
    rw [setIntegral_finset_sum (delayBox r T) hint_g]
    exact ((Finset.sum_le_sum h_int_g_le).trans <| by
      simp only [Finset.sum_const, nsmul_eq_mul]; exact le_rfl).trans_eq (by ring)

end LemmaEqlRepaired

end

end Papers.arxiv_2206_10002
