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

public import Papers.arxiv_2206_10002.LinearRepresentation

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Inhomogeneous $\mu$-Volterra Operator and Beta/Fubini Lemma

Formalization of the inhomogeneous $\mu$-Volterra solution operator and iterated Beta/Fubini
identity from Section 2.2 of Mustafa Aydin and Nazim I. Mahmudov,
*The $\mu$-neutral fractional multi-delayed differential equations*
(`arXiv:2206.10002v1`, `main.tex`, lines 325–351):

- `inhomNeutralSol`: defines the inhomogeneous zero-history $\mu$-Volterra solution operator
  $w(t) = \int_0^t \mathcal{X}_\mu^{\alpha,\alpha}(t, s)\,g(s)\,d\mu(s)$, extended by $0$ on
  $(-\infty, 0]$.
- `psiRiemannLiouvilleIntegral_inhomNeutralSol_series`: exchanges the outer Riemann–Liouville
  $\mu$-integral $I_{0+}^{\gamma_{\mathrm{out}};\mu} w(t)$ with the inner delayed Mittag-Leffler
  kernel expansion via Tonelli/Fubini and the Beta semigroup identity.
- **Lemma 6 (`\label{temelremark2}`, `main.tex:325-332`)**: `temelRemark2_fubini_beta` proves the
  iterated $\mu$-integral Beta/Fubini identity for $\mathcal{X}_\mu^{\alpha,\alpha}(s, x)$ on every
  $C^1$ fractional scale $\mu$.

See `Papers.arxiv_2206_10002.RepresentationTheorems` for **Theorem 7** and
`Papers.arxiv_2206_10002.HomogeneousRepresentations` for **Corollary 5**, **Theorem 8**, and
**Corollary 9**.
-/

namespace Papers.arxiv_2206_10002

public section

open Filter FractionalCalculus MeasureTheory Set
open scoped Topology

section TruncPowerBeta

private noncomputable def truncPow (μ : ℝ → ℝ) (c γ s : ℝ) : ℝ :=
  if c < s then (μ s - μ c) ^ γ / Real.Gamma (γ + 1) else 0
private lemma truncPow_nonneg {T : ℝ} {μ : ℝ → ℝ} (hμ : MonotoneOn μ (Icc 0 T))
    {c γ : ℝ} (hc0 : 0 ≤ c) (hγ : -1 < γ) {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) :
    0 ≤ truncPow μ c γ s := by
  dsimp only [truncPow]
  split_ifs with hcs
  · exact div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (hμ ⟨hc0, hcs.le.trans hsT⟩ ⟨hs0, hsT⟩
      hcs.le)) _) (Real.Gamma_pos_of_pos (by linarith)).le
  · exact le_rfl
private lemma psiRiemannLiouvilleIntegral_truncPow {β T : ℝ} {μ : ℝ → ℝ}
    (hβ : 0 < β) (hμ : IsFractionalScale μ 0 T) {c γ : ℝ} (hc0 : 0 ≤ c) (hγ : -1 < γ)
    {t : ℝ} (htT : t ≤ T) :
    psiRiemannLiouvilleIntegral β 0 μ (truncPow μ c γ) t = truncPow μ c (γ + β) t := by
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
    have hbeta : PsiRiemannLiouvilleIntegrable β c μ (fun s ↦ (μ s - μ c) ^ γ) t := by
      have hμ_lt : μ c < μ t := hμ_ct.strictMonoOn (left_mem_Icc.mpr hct.le)
        (right_mem_Icc.mpr hct.le) hct
      have hint_abs := (intervalIntegrable_iff_integrableOn_Ioo_of_le hμ_lt.le).mp
        (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := μ c) (q := μ t)
          hγ (by linarith : -1 < β - 1))
      rw [psiRiemannLiouvilleIntegrable_iff_riemannLiouvilleIntegrable hμ_ct
        (right_mem_Icc.mpr hct.le), riemannLiouvilleIntegrable_iff]
      refine IntegrableOn.congr_fun (hint_abs.div_const (Real.Gamma β))
        (fun u hu ↦ ?_) measurableSet_Ioo
      rw [comp_scaleInv hμ_ct hct.le (Ioo_subset_Icc_self hu),
        abs_of_pos (sub_pos.mpr hu.1), abs_of_neg (sub_neg.mpr hu.2), neg_sub, smul_eq_mul]; ring
    rw [psiRiemannLiouvilleIntegrable_iff] at hbeta
    have hint_part : IntegrableOn (fun s ↦ (((μ t - μ s) ^ (β - 1) / Real.Gamma β) * deriv μ s) *
        truncPow μ c γ s) (Ico c t ∩ Ioo 0 t) := by
      rw [integrableOn_congr_set_ae hae_part]
      refine IntegrableOn.congr_fun (hbeta.div_const (Real.Gamma (γ + 1)))
        (fun s hs ↦ ?_) measurableSet_Ioo
      simp only [truncPow, ite_eq_left hs.1, smul_eq_mul]; ring
    have hint_left : IntegrableOn (fun s ↦ (((μ t - μ s) ^ (β - 1) / Real.Gamma β) * deriv μ s) *
        truncPow μ c γ s) (Ioo 0 c) := by
      refine (integrableOn_zero (μ := volume) (s := Ioo 0 c)).congr_fun (fun s hs ↦ ?_)
        measurableSet_Ioo
      simp [truncPow, not_lt.mpr hs.2.le]
    rw [psiRiemannLiouvilleIntegral_def]
    simp_rw [smul_eq_mul]
    rw [hsplit, setIntegral_union
      (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 c) (h2 : _ ∈ Ico c t ∩ Ioo 0 t) ↦
        not_lt.mpr h2.1.1 h1.2)
      (measurableSet_Ico.inter measurableSet_Ioo) hint_left hint_part]
    have hzero_left : ∫ s in Ioo 0 c, (((μ t - μ s) ^ (β - 1) / Real.Gamma β) * deriv μ s) *
        truncPow μ c γ s = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [truncPow, not_lt.mpr hs.2.le]
    rw [hzero_left, zero_add, setIntegral_congr_set hae_part]
    have hcongr : Set.EqOn
        (fun s ↦ (((μ t - μ s) ^ (β - 1) / Real.Gamma β) * deriv μ s) * truncPow μ c γ s)
        (fun s ↦ (Real.Gamma (γ + 1))⁻¹ *
          ((((μ t - μ s) ^ (β - 1) / Real.Gamma β) * deriv μ s) • (μ s - μ c) ^ γ))
        (Ioo c t) := fun s hs ↦ by
      simp only [truncPow, ite_eq_left hs.1, smul_eq_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      ← psiRiemannLiouvilleIntegral_def, psiRiemannLiouvilleIntegral_sub_rpow hβ hγ hct hμ_ct]
    have hG_ne : Real.Gamma (γ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    simp only [truncPow, ite_eq_left hct]
    rw [← mul_assoc, mul_div_assoc', inv_mul_cancel₀ hG_ne, one_div, show β + γ = γ + β by ring]
    ring
  · have hzero : psiRiemannLiouvilleIntegral β 0 μ (truncPow μ c γ) t = 0 :=
      (psiRiemannLiouvilleIntegral_congr (g := 0) fun s hs ↦ by
        simp [truncPow, not_lt.mpr (hs.2.le.trans (not_lt.mp hct))]).trans
        (psiRiemannLiouvilleIntegral_zero β 0 μ t)
    rw [hzero]
    simp [truncPow, hct]
private lemma delayedMittagLefflerTerm_eq_truncPow {d : ℕ} {R : Type*} [Ring R] [Module ℝ R]
    (A : Fin d → R) (B : R) (F : Fin d → R) (r : Fin d → ℝ) (μ : ℝ → ℝ)
    {α t x : ℝ} (k : ℕ) (ι : Fin d → ℕ) (hne : x + delaySum r ι ≠ t) :
    delayedMittagLefflerTerm A B F r μ α α t x k ι =
      truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) t •
        delayedMatrixCoeff A B F (k + 1) ι := by
  rw [delayedMittagLefflerTerm_def, truncPow]
  by_cases hlt : x + delaySum r ι < t
  · rw [ite_eq_left hlt.le, ite_eq_left hlt,
      show (k : ℝ) * α + α - 1 + 1 = (k : ℝ) * α + α by ring]
  · rw [ite_eq_right hlt, ite_eq_right (fun hle ↦ hlt (lt_of_le_of_ne hle hne)), zero_smul]
end TruncPowerBeta

section Section22Representations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Inhomogeneous zero-history $\mu$-Volterra solution operator
$w(t) = \int_0^t \mathcal{X}_\mu^{\alpha,\alpha}(t, s)\,g(s)\,d\mu(s)$
from Theorem 7 (`\label{thmessential}`, `main.tex:345-351`), extended by $0$ on $(-\infty, 0]$. -/
@[expose] noncomputable def inhomNeutralSol {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (g : ℝ → E) (t : ℝ) : E :=
  if t ≤ 0 then 0
  else ∫ x in Ioo 0 t, deriv μ x • (delayedMittagLeffler A B F r μ α α t x (g x))

omit [CompleteSpace E] in
lemma inhomNeutralSol_def {d : ℕ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) (r : Fin d → ℝ) (μ : ℝ → ℝ) (α : ℝ) (g : ℝ → E) (t : ℝ) :
    inhomNeutralSol A B F r μ α g t =
      if t ≤ 0 then 0
      else ∫ x in Ioo 0 t, deriv μ x • (delayedMittagLeffler A B F r μ α α t x (g x)) := rfl

/-- Integrability and upper integral bound for `x ↦ truncPow μ (x + c) γ t * deriv μ x` on
`Ioo 0 t` for every exponent `γ > -1` and offset `c ≥ 0`. -/
private lemma integrableOn_truncPow_mul_deriv {γ T c : ℝ} {μ : ℝ → ℝ}
    (hγ : -1 < γ) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (hc0 : 0 ≤ c)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    IntegrableOn (fun x ↦ truncPow μ (x + c) γ t * deriv μ x) (Ioo 0 t) ∧
      (∫ x in Ioo 0 t, truncPow μ (x + c) γ t * deriv μ x) ≤
        (let s_max := Classical.choose ((isCompact_Icc (a := 0) (b := T)).exists_isMaxOn
          (nonempty_Icc.mpr hT) hμ.continuousOn_deriv)
         let s_min := Classical.choose ((isCompact_Icc (a := 0) (b := T)).exists_isMinOn
          (nonempty_Icc.mpr hT) hμ.continuousOn_deriv)
         (deriv μ s_max / deriv μ s_min) * ((μ t - μ 0) ^ (γ + 1) / Real.Gamma (γ + 2))) := by
  have hμ_mono := hμ.strictMonoOn.monotoneOn
  have hex_max := (isCompact_Icc (a := 0) (b := T)).exists_isMaxOn
    (nonempty_Icc.mpr hT) hμ.continuousOn_deriv
  have hex_min := (isCompact_Icc (a := 0) (b := T)).exists_isMinOn
    (nonempty_Icc.mpr hT) hμ.continuousOn_deriv
  set s_max := Classical.choose hex_max
  set s_min := Classical.choose hex_min
  have hs_max_mem : s_max ∈ Icc 0 T := (Classical.choose_spec hex_max).1
  have hs_max : IsMaxOn (deriv μ) (Icc 0 T) s_max := (Classical.choose_spec hex_max).2
  have hs_min_mem : s_min ∈ Icc 0 T := (Classical.choose_spec hex_min).1
  have hs_min : IsMinOn (deriv μ) (Icc 0 T) s_min := (Classical.choose_spec hex_min).2
  have hm_pos : 0 < deriv μ s_min := hμ.deriv_pos s_min hs_min_mem
  let ratio : ℝ := deriv μ s_max / deriv μ s_min
  have hratio_nn : 0 ≤ ratio := div_nonneg (hμ.deriv_pos s_max hs_max_mem).le hm_pos.le
  have hγ1 : 0 < γ + 1 := by linarith
  have hG1 : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos hγ1
  have hG2 : 0 < Real.Gamma (γ + 2) := Real.Gamma_pos_of_pos (by linarith)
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
    have hbeta := psiRiemannLiouvilleIntegrable_of_continuousOn (E := ℝ) hγ1 hψ_shift
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 (t - c)))
    rw [psiRiemannLiouvilleIntegrable_iff] at hbeta
    have hmajor_left : IntegrableOn (fun x ↦ ratio * (truncPow μ (x + c) γ t * deriv μ (x + c)))
        (Ioo 0 (t - c)) := by
      have hmul := (hbeta.mul_const (Real.Gamma (γ + 1) / Real.Gamma (γ + 1))).const_mul ratio
      refine IntegrableOn.congr_fun hmul (fun x hx ↦ ?_) measurableSet_Ioo
      simp only [truncPow, ite_eq_left (show x + c < t by linarith [hx.2]),
        deriv_comp_add_const, sub_add_cancel, add_sub_cancel_right, smul_eq_mul, mul_one]
      rw [div_self hG1.ne', mul_one]
    have hmeas_left : AEStronglyMeasurable (fun x ↦ truncPow μ (x + c) γ t * deriv μ x)
        (volume.restrict (Ioo 0 (t - c))) := by
      have hcont : ContinuousOn (fun x ↦ ((μ t - μ (x + c)) ^ γ / Real.Gamma (γ + 1)) * deriv μ x)
          (Ioo 0 (t - c)) := by
        refine (ContinuousOn.div_const (ContinuousOn.rpow_const
          (continuousOn_const.sub (hμ.continuousOn.comp
            (continuous_id.add continuous_const).continuousOn
            fun x hx ↦ by
              dsimp only [Pi.add_apply, id_eq]
              exact ⟨by linarith [hx.1], by linarith [hx.2, htT]⟩))
          fun x hx ↦ Or.inl (sub_ne_zero.mpr (hμ.strictMonoOn
            (by dsimp only [Pi.add_apply, id_eq]; exact ⟨by linarith [hx.1], by linarith [hx.2,
              htT]⟩)
            ⟨ht0.le, htT⟩ (by dsimp only [Pi.add_apply, id_eq]; linarith [hx.2])).ne'))
          _).mul (hμ.continuousOn_deriv.mono fun x hx ↦ ⟨hx.1.le, by linarith [hx.2, htT]⟩)
      refine (hcont.aestronglyMeasurable measurableSet_Ioo).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [truncPow, ite_eq_left (show x + c < t by linarith [hx.2])]
    have hder_le : ∀ x : ℝ, 0 ≤ x → x + c ≤ T → deriv μ x ≤ ratio * deriv μ (x + c) := by
      intro x hx0 hxcT
      have hx_nn : 0 ≤ deriv μ x := (hμ.deriv_pos x ⟨hx0, by linarith⟩).le
      have h1 : deriv μ x ≤ deriv μ s_max := hs_max ⟨hx0, by linarith⟩
      have h2 : deriv μ s_min ≤ deriv μ (x + c) := hs_min ⟨add_nonneg hx0 hc0, hxcT⟩
      dsimp only [ratio]; rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]; nlinarith
    have hint_left : IntegrableOn (fun x ↦ truncPow μ (x + c) γ t * deriv μ x) (Ioo 0 (t - c)) := by
      refine hmajor_left.mono' hmeas_left ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx0 : 0 ≤ x := hx.1.le
      have hxcT : x + c ≤ T := by linarith [hx.2, htT]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (truncPow_nonneg hμ_mono
        (add_nonneg hx0 hc0) hγ ht0.le htT) (hμ.deriv_pos x ⟨hx0, by linarith⟩).le)]
      exact (mul_le_mul_of_nonneg_left (hder_le x hx0 hxcT)
        (truncPow_nonneg hμ_mono (add_nonneg hx0 hc0) hγ ht0.le htT)).trans_eq (by ring)
    have hint_right : IntegrableOn (fun x ↦ truncPow μ (x + c) γ t * deriv μ x) (Ico (t - c) t)
      := by
      refine (integrableOn_zero (μ := volume) (s := Ico (t - c) t)).congr_fun (fun x hx ↦ ?_)
        measurableSet_Ico
      simp [truncPow, not_lt.mpr (show t ≤ x + c by linarith [hx.1])]
    have hint_all : IntegrableOn (fun x ↦ truncPow μ (x + c) γ t * deriv μ x) (Ioo 0 t) := by
      rw [hsplit]; exact hint_left.union hint_right
    refine ⟨hint_all, ?_⟩
    dsimp only
    rw [hsplit, setIntegral_union
      (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 (t - c)) (h2 : _ ∈ Ico (t - c) t) ↦
        not_lt.mpr h2.1 h1.2)
      measurableSet_Ico hint_left hint_right]
    have hzero_r : ∫ x in Ico (t - c) t, truncPow μ (x + c) γ t * deriv μ x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        simp [truncPow, not_lt.mpr (show t ≤ x + c by linarith [hx.1])]
    rw [hzero_r, add_zero]
    have hle_left : (∫ x in Ioo 0 (t - c), truncPow μ (x + c) γ t * deriv μ x) ≤
        ∫ x in Ioo 0 (t - c), ratio * (truncPow μ (x + c) γ t * deriv μ (x + c)) := by
      refine setIntegral_mono_on hint_left hmajor_left measurableSet_Ioo fun x hx ↦ ?_
      exact (mul_le_mul_of_nonneg_left (hder_le x hx.1.le (by linarith [hx.2, htT]))
        (truncPow_nonneg hμ_mono (add_nonneg hx.1.le hc0) hγ ht0.le htT)).trans_eq (by ring)
    have hconst_rl := psiRiemannLiouvilleIntegral_const hγ1 (sub_nonneg.mpr hct.le) hψ_shift (1 : ℝ)
    rw [psiRiemannLiouvilleIntegral_def] at hconst_rl
    have hcongr_rl : Set.EqOn
        (fun x ↦ ratio * (truncPow μ (x + c) γ t * deriv μ (x + c)))
        (fun x ↦ ratio *
          (((((fun y ↦ μ (y + c)) (t - c) - (fun y ↦ μ (y + c)) x) ^ ((γ + 1) - 1) /
            Real.Gamma (γ + 1)) * deriv (fun y ↦ μ (y + c)) x) • (1 : ℝ)))
        (Ioo 0 (t - c)) := fun x hx ↦ by
      simp only [truncPow, ite_eq_left (show x + c < t by linarith [hx.2]), sub_add_cancel,
        add_sub_cancel_right, deriv_comp_add_const, smul_eq_mul, mul_one]
    refine hle_left.trans ?_
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr_rl, integral_const_mul, hconst_rl]
    simp only [sub_add_cancel, zero_add, smul_eq_mul, mul_one]
    rw [show γ + 1 + 1 = γ + 2 by ring]
    have hμ_diff_le : μ t - μ c ≤ μ t - μ 0 :=
      sub_le_sub_left (hμ_mono (left_mem_Icc.mpr hT) ⟨hc0, hct.le.trans htT⟩ hc0) _
    have hμ_tc_nn : 0 ≤ μ t - μ c :=
      sub_nonneg.mpr (hμ_mono ⟨hc0, hct.le.trans htT⟩ ⟨ht0.le, htT⟩ hct.le)
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow hμ_tc_nn hμ_diff_le hγ1.le) hG2.le) hratio_nn
  · have hint0 : IntegrableOn (fun x ↦ truncPow μ (x + c) γ t * deriv μ x) (Ioo 0 t) := by
      refine (integrableOn_zero (μ := volume) (s := Ioo 0 t)).congr_fun (fun x hx ↦ ?_)
        measurableSet_Ioo
      simp [truncPow, not_lt.mpr (show t ≤ x + c by linarith [hx.1, not_lt.mp hct])]
    refine ⟨hint0, ?_⟩
    dsimp only
    rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      simp [truncPow, not_lt.mpr (show t ≤ x + c by linarith [hx.1, not_lt.mp hct])]]
    exact mul_nonneg hratio_nn (div_nonneg (Real.rpow_nonneg
      (sub_nonneg.mpr (hμ_mono (left_mem_Icc.mpr hT) ⟨ht0.le, htT⟩ ht0.le)) _) hG2.le)

/-- Unified iterated $\mu$-Riemann–Liouville / Fubini expansion of `inhomNeutralSol` for any
order $\gamma_{\mathrm{out}} > 0$ and any bounded `AEStronglyMeasurable` forcing $h$ on $(0, T)$. -/
theorem psiRiemannLiouvilleIntegral_inhomNeutralSol_series {α γ_out T Mh : ℝ}
    {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {h : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ_out : 0 < γ_out) (hT : 0 ≤ T)
    (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 T)))
    (hh_bound : ∀ x ∈ Ioo 0 T, ‖h x‖ ≤ Mh) {t : ℝ} (ht : t ∈ Icc 0 T) :
    psiRiemannLiouvilleIntegral γ_out 0 μ (inhomNeutralSol A B F r μ α h) t =
      ∑' k : ℕ, ∑ ι ∈ delayBox r T, delayedMatrixCoeff A B F (k + 1) ι
          (∫ x in Ioo 0 t, ((if x + delaySum r ι < t then
                (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α + γ_out - 1) /
                  Real.Gamma ((k : ℝ) * α + α + γ_out)
              else 0) * deriv μ x) • h x) := by
  have hμ_mono : MonotoneOn μ (Icc 0 T) := hμ.strictMonoOn.monotoneOn
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp only [psiRiemannLiouvilleIntegral_same, Ioo_self, Measure.restrict_empty,
      integral_zero_measure, map_zero, Finset.sum_const_zero]
    symm
    exact (tsum_congr fun _ ↦ rfl).trans tsum_zero
  · have hMh0 : 0 ≤ Mh :=
      (norm_nonneg (h (t / 2))).trans (hh_bound (t / 2) ⟨by linarith, by linarith [ht.2]⟩)
    obtain ⟨s_max, hs_max_mem, hs_max⟩ :=
      (isCompact_Icc (a := 0) (b := T)).exists_isMaxOn (nonempty_Icc.mpr hT) hμ.continuousOn_deriv
    obtain ⟨s_min, hs_min_mem, hs_min⟩ :=
      (isCompact_Icc (a := 0) (b := T)).exists_isMinOn (nonempty_Icc.mpr hT) hμ.continuousOn_deriv
    have hm_pos : 0 < deriv μ s_min := hμ.deriv_pos s_min hs_min_mem
    let Dmax := deriv μ s_max
    have hDmax_nn : 0 ≤ Dmax := (hμ.deriv_pos s_max hs_max_mem).le
    have hD_le : ∀ x ∈ Icc 0 T, deriv μ x ≤ Dmax := fun x hx ↦ hs_max hx
    let hex_max := (isCompact_Icc (a := 0) (b := T)).exists_isMaxOn
      (nonempty_Icc.mpr hT) hμ.continuousOn_deriv
    let hex_min := (isCompact_Icc (a := 0) (b := T)).exists_isMinOn
      (nonempty_Icc.mpr hT) hμ.continuousOn_deriv
    let ratio : ℝ := deriv μ (Classical.choose hex_max) / deriv μ (Classical.choose hex_min)
    have hratio_nn : 0 ≤ ratio := div_nonneg
      (hμ.deriv_pos _ (Classical.choose_spec hex_max).1).le
      (hμ.deriv_pos _ (Classical.choose_spec hex_min).1).le
    have hh_meas_t : AEStronglyMeasurable h (volume.restrict (Ioo 0 t)) :=
      hh_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
    -- Tonelli + Fubini for a single `(k, ι)` on `(s, x) ∈ Ioo 0 t ×ˢ Ioo 0 t`
    have hterm_fubini : ∀ (k : ℕ) (ι : Fin d → ℕ), (∫ s in Ioo 0 t,
          (((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ s) •
            ∫ x in Ioo 0 s, (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) •
                delayedMatrixCoeff A B F (k + 1) ι (h x)) =
          delayedMatrixCoeff A B F (k + 1) ι
            (∫ x in Ioo 0 t, (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α + γ_out - 1) t *
                deriv μ x) • h x) := by
      intro k ι
      let K_prod : ℝ × ℝ → ℝ := fun p ↦
        if p.2 < p.1 then
          (((μ t - μ p.1) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ p.1) *
            (truncPow μ (p.2 + delaySum r ι) ((k : ℝ) * α + α - 1) p.1 * deriv μ p.2)
        else 0
      have hK_nn_mem : ∀ p ∈ Ioo 0 t ×ˢ Ioo 0 t, 0 ≤ K_prod p := by
        rintro ⟨s, x⟩ ⟨hs, hx⟩
        dsimp only [K_prod]
        split_ifs with hxs
        · have hkα : (0 : ℝ) ≤ (k : ℝ) * α := by positivity
          exact mul_nonneg
            (mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
              (hμ_mono ⟨hs.1.le, hs.2.le.trans ht.2⟩ ht hs.2.le)) _)
              (Real.Gamma_pos_of_pos hγ_out).le)
              (hμ.deriv_pos s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le)
            (mul_nonneg (truncPow_nonneg hμ_mono
              (add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι))
              (by linarith) hs.1.le (hs.2.le.trans ht.2))
              (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans ht.2⟩).le)
        · exact le_rfl
      have hae_box : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))),
          p ∈ Ioo 0 t ×ˢ Ioo 0 t := by
        rw [ae_iff]
        have hcompl : {p : ℝ × ℝ | ¬ p ∈ Ioo 0 t ×ˢ Ioo 0 t} =
            (Ioo 0 t)ᶜ ×ˢ univ ∪ univ ×ˢ (Ioo 0 t)ᶜ := by
          ext ⟨s, x⟩; simp only [mem_compl_iff, mem_prod, mem_union]; tauto
        rw [hcompl]
        refine measure_union_null ?_ ?_
        · rw [Measure.prod_prod, Measure.restrict_apply_univ]; simp
        · rw [Measure.prod_prod, Measure.restrict_apply_univ]; simp
      -- Inner `s`-integral for fixed `x ∈ Ioo 0 t`
      have hinner_s : ∀ x ∈ Ioo 0 t, IntegrableOn (fun s ↦ K_prod (s, x)) (Ioo 0 t) ∧
          (∫ s in Ioo 0 t, K_prod (s, x)) =
            truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α + γ_out - 1) t * deriv μ x := by
        intro x hx
        have hsplit : Ioo 0 t = Ioo 0 x ∪ (Ico x t ∩ Ioo 0 t) := by
          ext s; simp only [mem_Ioo, mem_union, mem_inter_iff, mem_Ico]; constructor
          · rintro ⟨h0, hst⟩; rcases lt_or_ge s x with hsx | hxs
            · exact Or.inl ⟨h0, hsx⟩
            · exact Or.inr ⟨⟨hxs, hst⟩, ⟨h0, hst⟩⟩
          · rintro (⟨h0, hsx⟩ | ⟨_, h0, hst⟩)
            · exact ⟨h0, hsx.trans hx.2⟩
            · exact ⟨h0, hst⟩
        have hae_part : (Ico x t ∩ Ioo 0 t : Set ℝ) =ᵐ[volume] Ioo x t := by
          rw [show (Ico x t ∩ Ioo 0 t : Set ℝ) = Ico x t by
            ext s; simp only [mem_inter_iff, mem_Ico, mem_Ioo]; constructor <;>
            intro h <;> [exact h.1; exact ⟨h, ⟨hx.1.trans_le h.1, h.2⟩⟩]]
          exact Ioo_ae_eq_Ico.symm
        have hc0 : 0 ≤ x + delaySum r ι :=
          add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι)
        have hγ : -1 < (k : ℝ) * α + α - 1 := by
          have : (0 : ℝ) ≤ (k : ℝ) * α := by positivity
          linarith
        have hrl := psiRiemannLiouvilleIntegral_truncPow hγ_out hμ hc0 hγ ht.2
        rw [psiRiemannLiouvilleIntegral_def] at hrl
        simp_rw [smul_eq_mul] at hrl
        have hleft_int : IntegrableOn (fun s ↦ K_prod (s, x)) (Ioo 0 x) := by
          refine (integrableOn_zero (μ := volume) (s := Ioo 0 x)).congr_fun (fun s hs ↦ ?_)
            measurableSet_Ioo
          simp [K_prod, not_lt.mpr hs.2.le]
        have hright_int : IntegrableOn (fun s ↦ K_prod (s, x)) (Ico x t ∩ Ioo 0 t) := by
          rw [integrableOn_congr_set_ae hae_part]
          by_cases hct : x + delaySum r ι < t
          · have hμ_ct : IsFractionalScale μ (x + delaySum r ι) t :=
              hμ.mono (Icc_subset_Icc hc0 ht.2)
            have hbeta : PsiRiemannLiouvilleIntegrable γ_out (x + delaySum r ι) μ
                (fun s ↦ (μ s - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1)) t := by
              have hμ_lt : μ (x + delaySum r ι) < μ t := hμ_ct.strictMonoOn
                (left_mem_Icc.mpr hct.le) (right_mem_Icc.mpr hct.le) hct
              have hint_abs := (intervalIntegrable_iff_integrableOn_Ioo_of_le hμ_lt.le).mp
                (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
                  (p := μ (x + delaySum r ι)) (q := μ t) hγ (by linarith : -1 < γ_out - 1))
              rw [psiRiemannLiouvilleIntegrable_iff_riemannLiouvilleIntegrable hμ_ct
                (right_mem_Icc.mpr hct.le), riemannLiouvilleIntegrable_iff]
              refine IntegrableOn.congr_fun (hint_abs.div_const (Real.Gamma γ_out))
                (fun u hu ↦ ?_) measurableSet_Ioo
              rw [comp_scaleInv hμ_ct hct.le (Ioo_subset_Icc_self hu),
                abs_of_pos (sub_pos.mpr hu.1), abs_of_neg (sub_neg.mpr hu.2),
                neg_sub, smul_eq_mul]; ring
            rw [psiRiemannLiouvilleIntegrable_iff] at hbeta
            have hsub : IntegrableOn (fun s ↦ K_prod (s, x)) (Ioo (x + delaySum r ι) t) := by
              refine IntegrableOn.congr_fun
                ((hbeta.div_const (Real.Gamma ((k : ℝ) * α + α))).mul_const (deriv μ x))
                (fun s hs ↦ ?_) measurableSet_Ioo
              have hxs : x < s :=
                lt_of_le_of_lt (le_add_of_nonneg_right (delaySum_nonneg (fun m ↦ (hr m).le) ι)) hs.1
              simp only [K_prod, ite_eq_left hxs, truncPow, ite_eq_left hs.1, smul_eq_mul]; ring
            have hsplit2 : Ioo x t = Ioo x (x + delaySum r ι) ∪
                (Ico (x + delaySum r ι) t ∩ Ioo x t) := by
              ext s; simp only [mem_Ioo, mem_union, mem_inter_iff, mem_Ico]; constructor
              · rintro ⟨hx0, hst⟩; rcases lt_or_ge s (x + delaySum r ι) with hsc | hcs
                · exact Or.inl ⟨hx0, hsc⟩
                · exact Or.inr ⟨⟨hcs, hst⟩, ⟨hx0, hst⟩⟩
              · rintro (⟨hx0, hsc⟩ | ⟨_, hx0, hst⟩)
                · exact ⟨hx0, hsc.trans hct⟩
                · exact ⟨hx0, hst⟩
            have hae2 : (Ico (x + delaySum r ι) t ∩ Ioo x t : Set ℝ) =ᵐ[volume]
                Ioo (x + delaySum r ι) t := by
              rcases (delaySum_nonneg (fun m ↦ (hr m).le) ι).eq_or_lt with hd0 | hd_pos
              · rw [← hd0, add_zero, show (Ico x t ∩ Ioo x t : Set ℝ) = Ioo x t by
                  ext s; simp only [mem_inter_iff, mem_Ico, mem_Ioo]; constructor <;>
                  intro h <;> [exact h.2; exact ⟨⟨h.1.le, h.2⟩, h⟩]]
              · rw [show (Ico (x + delaySum r ι) t ∩ Ioo x t : Set ℝ) =
                    Ico (x + delaySum r ι) t by
                  ext s; simp only [mem_inter_iff, mem_Ico, mem_Ioo]; constructor <;>
                  intro h <;> [exact h.1; exact ⟨h, ⟨by linarith [h.1], h.2⟩⟩]]
                exact Ioo_ae_eq_Ico.symm
            rw [hsplit2]
            refine IntegrableOn.union ?_ ?_
            · refine (integrableOn_zero (μ := volume) (s := Ioo x (x + delaySum r ι))).congr_fun
                (fun s hs ↦ ?_) measurableSet_Ioo
              simp [K_prod, truncPow, not_lt.mpr hs.2.le]
            · rwa [integrableOn_congr_set_ae hae2]
          · refine (integrableOn_zero (μ := volume) (s := Ioo x t)).congr_fun (fun s hs ↦ ?_)
              measurableSet_Ioo
            simp [K_prod, truncPow, not_lt.mpr (hs.2.le.trans (not_lt.mp hct))]
        refine ⟨by rw [hsplit]; exact hleft_int.union hright_int, ?_⟩
        rw [hsplit, setIntegral_union
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 x) (h2 : _ ∈ Ico x t ∩ Ioo 0 t) ↦
            not_lt.mpr h2.1.1 h1.2)
          (measurableSet_Ico.inter measurableSet_Ioo) hleft_int hright_int]
        have hzero_left : ∫ s in Ioo 0 x, K_prod (s, x) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [K_prod, not_lt.mpr hs.2.le]
        rw [hzero_left, zero_add, setIntegral_congr_set hae_part]
        have hrl_split : (∫ s in Ioo 0 t, (((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) *
            deriv μ s) * truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s) =
            ∫ s in Ioo x t, (((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) *
              deriv μ s) * truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s := by
          have hint_rl : IntegrableOn (fun s ↦ (((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) *
              deriv μ s) * truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s) (Ioo 0 t) := by
            rw [hsplit]
            refine IntegrableOn.union ?_ ?_
            · refine (integrableOn_zero (μ := volume) (s := Ioo 0 x)).congr_fun (fun s hs ↦ ?_)
                measurableSet_Ioo
              simp [truncPow, not_lt.mpr (hs.2.le.trans (le_add_of_nonneg_right
                (delaySum_nonneg (fun m ↦ (hr m).le) ι)))]
            · rw [integrableOn_congr_set_ae hae_part]
              have hright' : IntegrableOn (fun s ↦ K_prod (s, x)) (Ioo x t) := by
                have hr0 := hright_int
                rwa [integrableOn_congr_set_ae hae_part] at hr0
              have hder_ne : deriv μ x ≠ 0 :=
                (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans ht.2⟩).ne'
              refine (hright'.div_const (deriv μ x)).congr
                (Filter.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioo) fun s hs ↦ ?_)
              simp only [K_prod, ite_eq_left hs.1]; field_simp [hder_ne]
          rw [hsplit] at hint_rl
          rw [hsplit, setIntegral_union
            (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 x) (h2 : _ ∈ Ico x t ∩ Ioo 0 t) ↦
              not_lt.mpr h2.1.1 h1.2)
            (measurableSet_Ico.inter measurableSet_Ioo)
            (hint_rl.mono_set subset_union_left) (hint_rl.mono_set subset_union_right)]
          have hz : ∫ s in Ioo 0 x, (((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) *
              deriv μ s) * truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
              simp [truncPow, not_lt.mpr (hs.2.le.trans (le_add_of_nonneg_right
                (delaySum_nonneg (fun m ↦ (hr m).le) ι)))]
          rw [hz, zero_add, setIntegral_congr_set hae_part]
        have hcongr_k : Set.EqOn (fun s ↦ K_prod (s, x))
            (fun s ↦ ((((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ s) *
              truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s) * deriv μ x) (Ioo x t) :=
          fun s hs ↦ by simp only [K_prod, ite_eq_left hs.1]; ring
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr_k, integral_mul_const, ← hrl_split, hrl,
          show (k : ℝ) * α + α - 1 + γ_out = (k : ℝ) * α + α + γ_out - 1 by ring]
      -- Apply `integral_integral_swap` on `Ioo 0 t ×ˢ Ioo 0 t` via Tonelli
      have hK_meas : AEStronglyMeasurable K_prod
          ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
        let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 + delaySum r ι < p.1}
        have hU_meas : MeasurableSet U :=
          measurableSet_lt (measurable_snd.add measurable_const) measurable_fst
        let U_full : Set (ℝ × ℝ) := (Ioo 0 t ×ˢ Ioo 0 t) ∩ U
        have hU_full_meas : MeasurableSet U_full :=
          (measurableSet_Ioo.prod measurableSet_Ioo).inter hU_meas
        have hcont_U : ContinuousOn (fun p : ℝ × ℝ ↦
            (((μ t - μ p.1) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ p.1) *
              (((μ p.1 - μ (p.2 + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                Real.Gamma ((k : ℝ) * α + α)) * deriv μ p.2))
            U_full := by
          rintro ⟨s, x⟩ ⟨⟨hs, hx⟩, hU⟩
          have hU' : x + delaySum r ι < s := hU
          have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
          have hfst_cont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ μ p.1) U_full (s, x) :=
            (hμ.continuousOn.continuousWithinAt ⟨hs.1.le, hs.2.le.trans ht.2⟩).comp
              continuous_fst.continuousWithinAt fun q hq ↦ ⟨hq.1.1.1.le, hq.1.1.2.le.trans ht.2⟩
          have hsnd_cont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ μ (p.2 + delaySum r ι))
              U_full (s, x) :=
            (hμ.continuousOn.continuousWithinAt ⟨add_nonneg hx.1.le hc0,
              by linarith [hU', hs.2, ht.2]⟩).comp
              (f := fun p : ℝ × ℝ ↦ p.2 + delaySum r ι)
              (continuous_snd.add continuous_const).continuousWithinAt
              fun q hq ↦ by
                have hq2 : q.2 + delaySum r ι < q.1 := hq.2
                exact ⟨add_nonneg hq.1.2.1.le hc0, by linarith [hq2, hq.1.1.2, ht.2]⟩
          refine ContinuousWithinAt.mul
            (ContinuousWithinAt.mul
              (ContinuousWithinAt.div_const (ContinuousWithinAt.rpow_const
                (continuousWithinAt_const.sub hfst_cont)
                (Or.inl (sub_ne_zero.mpr (hμ.strictMonoOn ⟨hs.1.le,
                  hs.2.le.trans ht.2⟩ ht hs.2).ne'))) _)
              ((hμ.continuousOn_deriv.continuousWithinAt ⟨hs.1.le, hs.2.le.trans ht.2⟩).comp
                continuous_fst.continuousWithinAt fun q hq ↦ ⟨hq.1.1.1.le, hq.1.1.2.le.trans ht.2⟩))
            (ContinuousWithinAt.mul
              (ContinuousWithinAt.div_const (ContinuousWithinAt.rpow_const (hfst_cont.sub hsnd_cont)
                (Or.inl (sub_ne_zero.mpr (hμ.strictMonoOn
                  ⟨add_nonneg hx.1.le hc0, by linarith [hU', hs.2, ht.2]⟩
                  ⟨hs.1.le, hs.2.le.trans ht.2⟩ hU').ne'))) _)
              ((hμ.continuousOn_deriv.continuousWithinAt ⟨hx.1.le, hx.2.le.trans ht.2⟩).comp
                continuous_snd.continuousWithinAt fun q hq ↦ ⟨hq.1.2.1.le, hq.1.2.2.le.trans ht.2⟩))
        have hmeas_ind : AEStronglyMeasurable (U_full.indicator fun p : ℝ × ℝ ↦
            (((μ t - μ p.1) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ p.1) *
              (((μ p.1 - μ (p.2 + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                Real.Gamma ((k : ℝ) * α + α)) * deriv μ p.2))
            ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) :=
          ((aestronglyMeasurable_indicator_iff hU_full_meas).mpr
            (hcont_U.aestronglyMeasurable hU_full_meas)).mono_measure
            (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
        refine hmeas_ind.congr ?_
        filter_upwards [hae_box] with ⟨s, x⟩ ⟨hs, hx⟩
        have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
        by_cases hU : x + delaySum r ι < s
        · have hxs : x < s := lt_of_le_of_lt (le_add_of_nonneg_right hc0) hU
          simp [K_prod, truncPow, indicator_of_mem (show (s, x) ∈ U_full from ⟨⟨hs, hx⟩, hU⟩),
            ite_eq_left hxs, ite_eq_left hU]
        · simp [K_prod, truncPow, indicator_of_notMem (show (s, x) ∉ U_full from fun h ↦ hU h.2),
            ite_eq_right hU]
      have hK_int : Integrable K_prod
          ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
        rw [integrable_prod_iff' hK_meas]
        refine ⟨?_, ?_⟩
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact (hinner_s x hx).1
        · have hkα : (0 : ℝ) ≤ (k : ℝ) * α := by positivity
          have hγ_sum : -1 < (k : ℝ) * α + α + γ_out - 1 := by linarith
          have hint_x := (integrableOn_truncPow_mul_deriv hγ_sum hT hμ
            (delaySum_nonneg (fun m ↦ (hr m).le) ι) ht0 ht.2).1
          refine hint_x.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          have hcongr_n : Set.EqOn (fun s ↦ ‖K_prod (s, x)‖) (fun s ↦ K_prod (s, x)) (Ioo 0 t) := by
            intro s hs; dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn_mem (s, x) ⟨hs, hx⟩)]
          rw [setIntegral_congr_fun measurableSet_Ioo hcongr_n, (hinner_s x hx).2]
      let F_prod : ℝ × ℝ → E := fun p ↦ K_prod p • delayedMatrixCoeff A B F (k + 1) ι (h p.2)
      have hF_meas : AEStronglyMeasurable F_prod
          ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) :=
        hK_meas.smul ((delayedMatrixCoeff A B F (k + 1) ι).continuous.comp_aestronglyMeasurable
          (hh_meas_t.comp_snd))
      have hF_int : Integrable F_prod
          ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
        refine (hK_int.mul_const (‖delayedMatrixCoeff A B F (k + 1) ι‖ * Mh)).mono' hF_meas ?_
        filter_upwards [hae_box] with ⟨s, x⟩ ⟨hs, hx⟩
        dsimp only [F_prod]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hK_nn_mem (s, x) ⟨hs, hx⟩)]
        exact mul_le_mul_of_nonneg_left
          (((delayedMatrixCoeff A B F (k + 1) ι).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hh_bound x ⟨hx.1, hx.2.trans_le ht.2⟩) (norm_nonneg _)))
          (hK_nn_mem (s, x) ⟨hs, hx⟩)
      have hswap := MeasureTheory.integral_integral_swap (f := fun s x ↦ F_prod (s, x)) hF_int
      -- Evaluate LHS of `hswap` (outer `s`, inner `x`)
      have hlhs_eq : (∫ s in Ioo 0 t, ∫ x in Ioo 0 t, F_prod (s, x)) =
          ∫ s in Ioo 0 t, (((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ s) •
            ∫ x in Ioo 0 s, (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) •
              delayedMatrixCoeff A B F (k + 1) ι (h x) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hsplit_x : Ioo 0 t = Ioo 0 s ∪ (Ico s t ∩ Ioo 0 t) := by
          ext x; simp only [mem_Ioo, mem_union, mem_inter_iff, mem_Ico]; constructor
          · rintro ⟨h0, hxt⟩; rcases lt_or_ge x s with hxs | hsx
            · exact Or.inl ⟨h0, hxs⟩
            · exact Or.inr ⟨⟨hsx, hxt⟩, ⟨h0, hxt⟩⟩
          · rintro (⟨h0, hxs⟩ | ⟨_, h0, hxt⟩)
            · exact ⟨h0, hxs.trans hs.2⟩
            · exact ⟨h0, hxt⟩
        have hint_x_s : IntegrableOn (fun x ↦ F_prod (s, x)) (Ioo 0 t) := by
          have hint_tp := (integrableOn_truncPow_mul_deriv (γ := (k : ℝ) * α + α - 1)
            (by have hk0 : (0 : ℝ) ≤ (k : ℝ) * α := by positivity
                linarith) hT hμ
            (delaySum_nonneg (fun m ↦ (hr m).le) ι) hs.1 (hs.2.le.trans ht.2)).1
          have hwt_nn : 0 ≤ ((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ s :=
            mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
              (hμ_mono ⟨hs.1.le, hs.2.le.trans ht.2⟩ ht hs.2.le)) _)
              (Real.Gamma_pos_of_pos hγ_out).le)
              (hμ.deriv_pos s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le
          have hdom_x : IntegrableOn (fun x ↦
              ((((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ s) *
                (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x)) *
              (‖delayedMatrixCoeff A B F (k + 1) ι‖ * Mh)) (Ioo 0 s) :=
            ((hint_tp.const_mul (((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ
              s)).mul_const
              (‖delayedMatrixCoeff A B F (k + 1) ι‖ * Mh)).congr
              (Filter.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioo) fun _ _ ↦ by ring)
          have hmeas_x : AEStronglyMeasurable (fun x ↦ F_prod (s,
            x)) (volume.restrict (Ioo 0 t)) := by
            let U_x : Set ℝ := Ioo 0 (s - delaySum r ι)
            have hcont_x : ContinuousOn (fun x ↦
                (((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ s) *
                  (((μ s - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                    Real.Gamma ((k : ℝ) * α + α)) * deriv μ x)) U_x := by
              have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
              refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul
                (ContinuousOn.div_const (ContinuousOn.rpow_const
                  (continuousOn_const.sub (hμ.continuousOn.comp
                    (continuous_id.add continuous_const).continuousOn
                    fun x hx ↦ by
                      simp only [U_x, mem_Ioo] at hx
                      dsimp only [Pi.add_apply, id_eq]
                      exact ⟨add_nonneg hx.1.le hc0, by linarith [hx.2, hs.2, ht.2]⟩))
                  fun x hx ↦ by
                    simp only [U_x, mem_Ioo] at hx
                    exact Or.inl (sub_ne_zero.mpr (hμ.strictMonoOn
                      ⟨add_nonneg hx.1.le hc0, by linarith [hx.2, hs.2, ht.2]⟩
                      ⟨hs.1.le, hs.2.le.trans ht.2⟩ (by linarith [hx.2])).ne')) _)
                (hμ.continuousOn_deriv.mono fun x hx ↦ by
                  simp only [U_x, mem_Ioo] at hx
                  exact ⟨hx.1.le, by linarith [hx.2, hs.2, ht.2]⟩))
            have hmeas_sc : AEStronglyMeasurable (fun x ↦ K_prod (s,
              x)) (volume.restrict (Ioo 0 t)) := by
              refine ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
                (hcont_x.aestronglyMeasurable measurableSet_Ioo) :
                AEStronglyMeasurable (U_x.indicator _) volume).restrict.congr ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
              have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
              by_cases hlt : x < s - delaySum r ι
              · have hxs : x < s := by linarith
                simp [K_prod, truncPow, U_x, indicator_of_mem (show x ∈ U_x from ⟨hx.1, hlt⟩),
                  ite_eq_left hxs, ite_eq_left (show x + delaySum r ι < s by linarith)]
              · simp [K_prod, truncPow, U_x,
                indicator_of_notMem (show x ∉ U_x from fun h ↦ hlt h.2),
                  ite_eq_right (show ¬ x + delaySum r ι < s by linarith)]
            exact hmeas_sc.smul
              ((delayedMatrixCoeff A B F (k + 1) ι).continuous.comp_aestronglyMeasurable hh_meas_t)
          rw [hsplit_x]
          refine IntegrableOn.union ?_ ?_
          · refine hdom_x.mono' (hmeas_x.mono_set (Ioo_subset_Ioo_right hs.2.le)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            have hkα : (0 : ℝ) ≤ (k : ℝ) * α := by positivity
            have hγ : -1 < (k : ℝ) * α + α - 1 := by linarith
            have htp_nn := mul_nonneg hwt_nn (mul_nonneg
              (truncPow_nonneg hμ_mono (add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι))
                hγ hs.1.le (hs.2.le.trans ht.2))
              (hμ.deriv_pos x ⟨hx.1.le, (hx.2.trans hs.2).le.trans ht.2⟩).le)
            dsimp only [F_prod, K_prod]
            rw [ite_eq_left hx.2, norm_smul, Real.norm_eq_abs, abs_of_nonneg htp_nn]
            exact mul_le_mul_of_nonneg_left
              (((delayedMatrixCoeff A B F (k + 1) ι).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left
                  (hh_bound x ⟨hx.1, (hx.2.trans hs.2).trans_le ht.2⟩) (norm_nonneg _)))
              htp_nn
          · refine (integrableOn_zero (μ := volume) (s := Ico s t ∩ Ioo 0 t)).congr_fun
              (fun x hx ↦ ?_) (measurableSet_Ico.inter measurableSet_Ioo)
            simp [F_prod, K_prod, not_lt.mpr hx.1.1]
        rw [hsplit_x] at hint_x_s
        rw [hsplit_x, setIntegral_union
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 s) (h2 : _ ∈ Ico s t ∩ Ioo 0 t) ↦
            not_lt.mpr h2.1.1 h1.2)
          (measurableSet_Ico.inter measurableSet_Ioo)
          (hint_x_s.mono_set subset_union_left) (hint_x_s.mono_set subset_union_right)]
        have hzero_x : ∫ x in Ico s t ∩ Ioo 0 t, F_prod (s, x) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
            simp [F_prod, K_prod, not_lt.mpr hx.1.1]
        rw [hzero_x, add_zero, ← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        simp only [F_prod, K_prod, ite_eq_left hx.2, smul_smul]
      -- Evaluate RHS of `hswap` (outer `x`, inner `s`)
      have hrhs_eq : (∫ x in Ioo 0 t, ∫ s in Ioo 0 t, F_prod (s, x)) =
          delayedMatrixCoeff A B F (k + 1) ι
            (∫ x in Ioo 0 t,
              (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α + γ_out - 1) t * deriv μ x) • h
                x) := by
        rw [← ContinuousLinearMap.integral_comp_comm _
          (by
            have hγ_sum : -1 < (k : ℝ) * α + α + γ_out - 1 := by
              have : (0 : ℝ) ≤ (k : ℝ) * α := by positivity
              linarith
            have hint_tp := (integrableOn_truncPow_mul_deriv hγ_sum hT hμ
              (delaySum_nonneg (fun m ↦ (hr m).le) ι) ht0 ht.2).1
            refine (hint_tp.mul_const Mh).mono'
              ((hint_tp.aestronglyMeasurable).smul hh_meas_t) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            have htp_nn := mul_nonneg
              (truncPow_nonneg hμ_mono (add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι))
                hγ_sum ht.1 ht.2) (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans ht.2⟩).le
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htp_nn]
            exact mul_le_mul_of_nonneg_left (hh_bound x ⟨hx.1, hx.2.trans_le ht.2⟩) htp_nn)]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        have hpull_s : (∫ s in Ioo 0 t, F_prod (s, x)) =
            (∫ s in Ioo 0 t, K_prod (s, x)) • delayedMatrixCoeff A B F (k + 1) ι (h x) :=
          integral_smul_const (f := fun s ↦ K_prod (s, x))
            (delayedMatrixCoeff A B F (k + 1) ι (h x))
        rw [hpull_s, (hinner_s x hx).2, map_smul]
      exact hlhs_eq.symm.trans (hswap.trans hrhs_eq)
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
    let termFn : ℕ → ℝ → E := fun k s ↦
      ∑ ι ∈ delayBox r T, ∫ x in Ioo 0 s,
          (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) •
            delayedMatrixCoeff A B F (k + 1) ι (h x)
    have hterm_s : ∀ s ∈ Ioo 0 t, inhomNeutralSol A B F r μ α h s = ∑' k : ℕ, termFn k s := by
      intro s hs
      rw [inhomNeutralSol, ite_eq_right (not_le.mpr hs.1)]
      have hsT : s ≤ T := hs.2.le.trans ht.2
      have hae_x : (fun x ↦ deriv μ x • delayedMittagLeffler A B F r μ α α s x (h x)) =ᵐ[
          volume.restrict (Ioo 0 s)]
          fun x ↦ ∑' k : ℕ, ∑ ι ∈ delayBox r T,
            (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) •
              delayedMatrixCoeff A B F (k + 1) ι (h x) := by
        have hae_no_lat : ∀ᵐ x ∂volume.restrict (Ioo 0 s),
            ∀ ι ∈ delayBox r T, x + delaySum r ι ≠ s := by
          simp_rw [← Finset.mem_coe]
          rw [ae_ball_iff (delayBox r T).countable_toSet]
          intro ι _
          refine ae_restrict_of_ae (ae_iff.mpr ?_)
          refine measure_mono_null (fun x (hx_not : ¬ x + delaySum r ι ≠ s) ↦ ?_)
            (measure_singleton (s - delaySum r ι))
          simp only [not_not, mem_singleton_iff] at hx_not ⊢
          linarith
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_no_lat] with x hx hno_lat
        rw [delayedMittagLeffler_def, ite_eq_left ⟨hs.1.le, hx.1.le⟩]
        have hbox_eq : (∑' k : ℕ, ∑ ι ∈ delayBox r (s - x),
            delayedMittagLefflerTerm A B F r μ α α s x k ι) =
            ∑' k : ℕ, ∑ ι ∈ delayBox r T, delayedMittagLefflerTerm A B F r μ α α s x k ι := by
          refine tsum_congr fun k ↦ Finset.sum_subset
            (delayBox_subset_of_le (fun m ↦ (hr m).le) (by linarith [hx.1, hsT]))
            fun ι _ hnot ↦ delayedMittagLefflerTerm_eq_zero_of_lt A B F r μ α α
              (by have h := (mem_delayBox_iff hr).not.mp hnot; linarith)
        rw [hbox_eq]
        have hsum_k : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T,
            delayedMittagLefflerTerm A B F r μ α α s x k ι := by
          have h1 := summable_norm_delayedMittagLefflerTerm_coord A B F (fun m ↦ (hr m).le)
            hα0 hs.1.le hx.1.le
            (hμ_mono.mono (Icc_subset_Icc_right (max_le hsT (hx.2.le.trans hsT)))) (β := α)
          exact Summable.of_norm_bounded (summable_sum fun ι _ ↦ h1 ι) fun _ ↦ norm_sum_le _ _
        have happ := ((hsum_k.hasSum.map (ContinuousLinearMap.apply ℝ E (h x))
          (ContinuousLinearMap.apply ℝ E (h x)).continuous).const_smul (deriv μ x)).tsum_eq.symm
        dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply] at happ
        rw [happ]
        refine tsum_congr fun k ↦ ?_
        rw [sum_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun ι hι ↦ ?_
        rw [delayedMittagLefflerTerm_eq_truncPow A B F r μ k ι (hno_lat ι hι),
          smul_apply, smul_smul, mul_comm]
      rw [integral_congr_ae hae_x]
      have hterm_single_int : ∀ (k : ℕ) (ι : Fin d → ℕ), IntegrableOn (fun x ↦
            (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) •
              delayedMatrixCoeff A B F (k + 1) ι (h x)) (Ioo 0 s) := by
        intro k ι
        have hkα : (0 : ℝ) ≤ (k : ℝ) * α := by positivity
        have hγ : -1 < (k : ℝ) * α + α - 1 := by linarith
        have hint_tp := (integrableOn_truncPow_mul_deriv hγ hT hμ
          (delaySum_nonneg (fun m ↦ (hr m).le) ι) hs.1 hsT).1
        refine ((hint_tp.mul_const (‖delayedMatrixCoeff A B F (k + 1) ι‖ * Mh))).mono'
          ((hint_tp.aestronglyMeasurable).smul
            ((delayedMatrixCoeff A B F (k + 1) ι).continuous.comp_aestronglyMeasurable
              (hh_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hsT) le_rfl)))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have htp_nn := mul_nonneg
          (truncPow_nonneg hμ_mono (add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι))
            hγ hs.1.le hsT) (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans hsT⟩).le
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htp_nn]
        exact mul_le_mul_of_nonneg_left
          (((delayedMatrixCoeff A B F (k + 1) ι).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hh_bound x ⟨hx.1, hx.2.trans_le hsT⟩) (norm_nonneg _)))
          htp_nn
      have hmaj_single_int : ∀ (k : ℕ) (ι : Fin d → ℕ), IntegrableOn (fun x ↦
            (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) *
              (C_coeff k * Mh)) (Ioo 0 s) := by
        intro k ι
        have hkα : (0 : ℝ) ≤ (k : ℝ) * α := by positivity
        have hγ : -1 < (k : ℝ) * α + α - 1 := by linarith
        exact (integrableOn_truncPow_mul_deriv hγ hT hμ
          (delaySum_nonneg (fun m ↦ (hr m).le) ι) hs.1 hsT).1.mul_const _
      let subTerm : ℕ → ℝ → E := fun k x ↦
        ∑ ι ∈ delayBox r T, (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) •
            delayedMatrixCoeff A B F (k + 1) ι (h x)
      let subMaj : ℕ → ℝ → ℝ := fun k x ↦
        ∑ ι ∈ delayBox r T, (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) *
            (C_coeff k * Mh)
      have hbox_ind : ∀ (k : ℕ) (s_box : Finset (Fin d → ℕ)), IntegrableOn (fun x ↦ ∑ ι ∈ s_box,
            (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) •
              delayedMatrixCoeff A B F (k + 1) ι (h x)) (Ioo 0 s) ∧
          IntegrableOn (fun x ↦ ∑ ι ∈ s_box,
            (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) *
              (C_coeff k * Mh)) (Ioo 0 s) ∧
          (∫ x in Ioo 0 s, ∑ ι ∈ s_box,
            (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) •
              delayedMatrixCoeff A B F (k + 1) ι (h x)) =
            ∑ ι ∈ s_box, ∫ x in Ioo 0 s,
              (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) •
                delayedMatrixCoeff A B F (k + 1) ι (h x) ∧
          (∫ x in Ioo 0 s, ∑ ι ∈ s_box,
            (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) *
              (C_coeff k * Mh)) =
            ∑ ι ∈ s_box, ∫ x in Ioo 0 s,
              (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) *
                (C_coeff k * Mh) := by
        intro k s_box
        induction s_box using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact ⟨integrableOn_zero, integrableOn_zero, integral_zero _ _, integral_zero _ _⟩
        | @insert a s' ha ih =>
          obtain ⟨h1, h2, h3, h4⟩ := ih
          simp only [Finset.sum_insert ha]
          exact ⟨(hterm_single_int k a).add h1, (hmaj_single_int k a).add h2,
            by rw [integral_add (hterm_single_int k a) h1, h3],
            by rw [integral_add (hmaj_single_int k a) h2, h4]⟩
      have hsub_dom : ∀ k : ℕ, ∀ᵐ x ∂volume.restrict (Ioo 0 s), ‖subTerm k x‖ ≤ subMaj k x := by
        intro k
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        dsimp only [subTerm, subMaj]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ι hι ↦ ?_)
        have hkα : (0 : ℝ) ≤ (k : ℝ) * α := by positivity
        have hγ : -1 < (k : ℝ) * α + α - 1 := by linarith
        have htp_nn := mul_nonneg (truncPow_nonneg hμ_mono
          (add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι)) hγ hs.1.le hsT)
          (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans hsT⟩).le
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htp_nn]
        exact mul_le_mul_of_nonneg_left
          (((delayedMatrixCoeff A B F (k + 1) ι).le_opNorm _).trans
            (mul_le_mul (hnorm_coeff k hι)
              (hh_bound x ⟨hx.1, hx.2.trans_le hsT⟩) (norm_nonneg _)
              (by dsimp only [C_coeff]; positivity)))
          htp_nn
      have hsub_sum : Summable fun k : ℕ ↦ ∫ x in Ioo 0 s, subMaj k x := by
        have hle_k : ∀ k : ℕ, (∫ x in Ioo 0 s, subMaj k x) ≤
            ((delayBox r T).card : ℝ) * ratio * (C_coeff k * Mh) *
              ((μ T - μ 0) ^ ((k : ℝ) * α + α) / Real.Gamma ((k : ℝ) * α + α + 1)) := by
          intro k
          have hkα : (0 : ℝ) ≤ (k : ℝ) * α := by positivity
          dsimp only [subMaj]
          rw [(hbox_ind k (delayBox r T)).2.2.2]
          refine ((Finset.sum_le_sum fun ι _ ↦ ?_).trans
            (Finset.sum_const (ratio * ((μ T - μ 0) ^ ((k : ℝ) * α + α) /
              Real.Gamma ((k : ℝ) * α + α + 1)) * (C_coeff k * Mh))).le).trans_eq
            (by simp only [nsmul_eq_mul]; ring)
          rw [integral_mul_const]
          have hγ : -1 < (k : ℝ) * α + α - 1 := by linarith
          have hb := (integrableOn_truncPow_mul_deriv hγ hT hμ
            (delaySum_nonneg (fun m ↦ (hr m).le) ι) hs.1 hsT).2
          have hpow_le : (μ s - μ 0) ^ ((k : ℝ) * α + α) / Real.Gamma ((k : ℝ) * α + α + 1) ≤
              (μ T - μ 0) ^ ((k : ℝ) * α + α) / Real.Gamma ((k : ℝ) * α + α + 1) :=
            div_le_div_of_nonneg_right (Real.rpow_le_rpow
              (sub_nonneg.mpr (hμ_mono (left_mem_Icc.mpr hT) ⟨hs.1.le, hsT⟩ hs.1.le))
              (sub_le_sub_right (hμ_mono ⟨hs.1.le, hsT⟩ (right_mem_Icc.mpr hT) hsT) _)
              (by positivity)) (Real.Gamma_pos_of_pos (by positivity)).le
          have hγ_simp : (k : ℝ) * α + α - 1 + 1 = (k : ℝ) * α + α := by ring
          have hγ_simp2 : (k : ℝ) * α + α - 1 + 2 = (k : ℝ) * α + α + 1 := by ring
          rw [hγ_simp, hγ_simp2] at hb
          exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left hpow_le hratio_nn))
            (by dsimp only [C_coeff]; positivity)
        have hΔ : 0 ≤ μ T - μ 0 :=
          sub_nonneg.mpr (hμ_mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)
        let P0 := ((delayBox r T).card : ℝ) * ratio * Mh *
          ((2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m))) *
          (μ T - μ 0) ^ α
        have hbase := ((Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα0)
          (α + 1 : ℂ) (R := 2 * (‖B‖ + ∑ m : Fin d,
            ‖F m‖) * (μ T - μ 0) ^ α) (by positivity)).mul_left P0)
        refine hbase.of_nonneg_of_le
          (fun k ↦ by
            have hkα : (0 : ℝ) ≤ (k : ℝ) * α := by positivity
            have hγ : -1 < (k : ℝ) * α + α - 1 := by linarith
            refine integral_nonneg_of_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            exact Finset.sum_nonneg fun ι _ ↦ mul_nonneg (mul_nonneg
              (truncPow_nonneg hμ_mono (add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι))
                hγ hs.1.le hsT)
              (hμ.deriv_pos x ⟨hx.1.le,
                hx.2.le.trans hsT⟩).le) (by dsimp only [C_coeff]; positivity))
          fun k ↦ (hle_k k).trans_eq ?_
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
      have hsub_int_eq : ∀ k : ℕ, IntegrableOn (subTerm k) (Ioo 0 s) :=
        fun k ↦ (hbox_ind k (delayBox r T)).1
      change (∫ x in Ioo 0 s, ∑' k : ℕ, subTerm k x) = _
      rw [← integral_tsum_of_summable_integral_norm hsub_int_eq
        (hsub_sum.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          fun k ↦ integral_mono_ae (hsub_int_eq k).norm
            (hbox_ind k (delayBox r T)).2.1 (hsub_dom k))]
      refine tsum_congr fun k ↦ ?_
      dsimp only [termFn, subTerm]
      exact (hbox_ind k (delayBox r T)).2.2.1
    let M_k : ℕ → ℝ := fun k ↦
      ((delayBox r T).card : ℝ) * ratio * (C_coeff k * Mh) *
        ((μ T - μ 0) ^ ((k : ℝ) * α + α) / Real.Gamma ((k : ℝ) * α + α + 1))
    have hM_k_nn : ∀ k : ℕ, 0 ≤ M_k k := fun k ↦ by
      dsimp only [M_k, C_coeff]
      have hΔ : 0 ≤ μ T - μ 0 :=
        sub_nonneg.mpr (hμ_mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)
      positivity
    have hterm_iota_bound : ∀ (k : ℕ) {ι : Fin d → ℕ} (hι : ι ∈ delayBox r T)
        {s : ℝ} (hs : s ∈ Ioo 0 t), ‖∫ x in Ioo 0 s,
          (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) •
            delayedMatrixCoeff A B F (k + 1) ι (h x)‖ ≤
          ratio * (C_coeff k * Mh) *
            ((μ T - μ 0) ^ ((k : ℝ) * α + α) / Real.Gamma ((k : ℝ) * α + α + 1)) := by
      intro k ι hι s hs
      have hsT : s ≤ T := hs.2.le.trans ht.2
      have hkα : (0 : ℝ) ≤ (k : ℝ) * α := by positivity
      have hγ : -1 < (k : ℝ) * α + α - 1 := by linarith
      have hint_tp := (integrableOn_truncPow_mul_deriv hγ hT hμ
        (delaySum_nonneg (fun m ↦ (hr m).le) ι) hs.1 hsT).1
      have hnorm_le : (‖∫ x in Ioo 0 s,
            (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) •
              delayedMatrixCoeff A B F (k + 1) ι (h x)‖) ≤
          ∫ x in Ioo 0 s, (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) *
              (C_coeff k * Mh) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine setIntegral_mono_on
          (by
            refine ((hint_tp.mul_const (‖delayedMatrixCoeff A B F (k + 1) ι‖ * Mh))).norm.mono'
              ((hint_tp.aestronglyMeasurable).smul
                ((delayedMatrixCoeff A B F (k + 1) ι).continuous.comp_aestronglyMeasurable
                  (hh_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hsT)
                    le_rfl)))).norm ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            have htp_nn := mul_nonneg
              (truncPow_nonneg hμ_mono (add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι))
                hγ hs.1.le hsT) (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans hsT⟩).le
            rw [Real.norm_eq_abs, abs_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg htp_nn,
              Real.norm_eq_abs, abs_of_nonneg (mul_nonneg htp_nn (mul_nonneg (norm_nonneg _) hMh0))]
            exact mul_le_mul_of_nonneg_left
              (((delayedMatrixCoeff A B F (k + 1) ι).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (hh_bound x ⟨hx.1, hx.2.trans_le hsT⟩) (norm_nonneg _)))
              htp_nn)
          (hint_tp.mul_const _) measurableSet_Ioo fun x hx ↦ ?_
        have htp_nn := mul_nonneg (truncPow_nonneg hμ_mono
          (add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι)) hγ hs.1.le hsT)
          (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans hsT⟩).le
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htp_nn]
        exact mul_le_mul_of_nonneg_left
          (((delayedMatrixCoeff A B F (k + 1) ι).le_opNorm _).trans
            (mul_le_mul (hnorm_coeff k hι)
              (hh_bound x ⟨hx.1, hx.2.trans_le hsT⟩) (norm_nonneg _)
              (by dsimp only [C_coeff]; positivity)))
          htp_nn
      rw [integral_mul_const] at hnorm_le
      have hb := (integrableOn_truncPow_mul_deriv hγ hT hμ
        (delaySum_nonneg (fun m ↦ (hr m).le) ι) hs.1 hsT).2
      dsimp only at hb
      have hγ_simp : (k : ℝ) * α + α - 1 + 1 = (k : ℝ) * α + α := by ring
      have hγ_simp2 : (k : ℝ) * α + α - 1 + 2 = (k : ℝ) * α + α + 1 := by ring
      rw [hγ_simp, hγ_simp2] at hb
      exact hnorm_le.trans ((mul_le_mul_of_nonneg_right
        (hb.trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.rpow_le_rpow
            (sub_nonneg.mpr (hμ_mono (left_mem_Icc.mpr hT) ⟨hs.1.le, hsT⟩ hs.1.le))
            (sub_le_sub_right (hμ_mono ⟨hs.1.le, hsT⟩ (right_mem_Icc.mpr hT) hsT) _)
            (by positivity)) (Real.Gamma_pos_of_pos (by positivity)).le) hratio_nn))
        (by dsimp only [C_coeff]; positivity)).trans_eq (by ring))
    have hterm_bound : ∀ (k : ℕ) {s : ℝ} (hs : s ∈ Ioo 0 t), ‖termFn k s‖ ≤ M_k k := by
      intro k s hs
      dsimp only [termFn]
      refine (norm_sum_le _ _).trans (((Finset.sum_le_sum fun ι hι ↦ hterm_iota_bound k hι
        hs).trans <| by
        simp only [Finset.sum_const, nsmul_eq_mul]; exact le_rfl).trans_eq (by ring))
    have hterm_meas_ι : ∀ (k : ℕ) (ι : Fin d → ℕ), AEStronglyMeasurable
        (fun s ↦ ∫ x in Ioo 0 s, (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s *
          deriv μ x) • delayedMatrixCoeff A B F (k + 1) ι (h x))
        (volume.restrict (Ioo 0 t)) := by
      intro k ι
      let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 + delaySum r ι < p.1}
      have hU_meas : MeasurableSet U :=
        measurableSet_lt (measurable_snd.add measurable_const) measurable_fst
      let U_full : Set (ℝ × ℝ) := (Ioo 0 t ×ˢ Ioo 0 t) ∩ U
      have hU_full_meas : MeasurableSet U_full :=
        (measurableSet_Ioo.prod measurableSet_Ioo).inter hU_meas
      let G_scal : ℝ × ℝ → ℝ := U_full.indicator fun p : ℝ × ℝ ↦
        ((μ p.1 - μ (p.2 + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
          Real.Gamma ((k : ℝ) * α + α)) * deriv μ p.2
      have hG_scal_meas : AEStronglyMeasurable G_scal
          ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
        have hcont_U : ContinuousOn (fun p : ℝ × ℝ ↦
            ((μ p.1 - μ (p.2 + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
              Real.Gamma ((k : ℝ) * α + α)) * deriv μ p.2)
            ((Ioo 0 t ×ˢ Ioo 0 t) ∩ U) := by
          rintro ⟨s, x⟩ ⟨⟨hs, hx⟩, hU⟩
          have hU' : x + delaySum r ι < s := hU
          have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
          have hfst_cont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ μ p.1)
              ((Ioo 0 t ×ˢ Ioo 0 t) ∩ U) (s, x) :=
            (hμ.continuousOn.continuousWithinAt ⟨hs.1.le, hs.2.le.trans ht.2⟩).comp
              continuous_fst.continuousWithinAt
              fun q hq ↦ ⟨hq.1.1.1.le, hq.1.1.2.le.trans ht.2⟩
          have hsnd_cont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ μ (p.2 + delaySum r ι))
              ((Ioo 0 t ×ˢ Ioo 0 t) ∩ U) (s, x) :=
            (hμ.continuousOn.continuousWithinAt ⟨add_nonneg hx.1.le hc0,
              by linarith [hU', hs.2, ht.2]⟩).comp
              (f := fun p : ℝ × ℝ ↦ p.2 + delaySum r ι)
              (continuous_snd.add continuous_const).continuousWithinAt
              fun q hq ↦ by
                have hq2 : q.2 + delaySum r ι < q.1 := hq.2
                exact ⟨add_nonneg hq.1.2.1.le hc0, by linarith [hq2, hq.1.1.2, ht.2]⟩
          refine ContinuousWithinAt.mul
            (ContinuousWithinAt.div_const
              (ContinuousWithinAt.rpow_const
                (hfst_cont.sub hsnd_cont)
                (Or.inl (sub_ne_zero.mpr (hμ.strictMonoOn
                  ⟨add_nonneg hx.1.le hc0, by linarith [hU, hs.2, ht.2]⟩
                  ⟨hs.1.le, hs.2.le.trans ht.2⟩ hU).ne'))) _)
            ((hμ.continuousOn_deriv.continuousWithinAt ⟨hx.1.le, hx.2.le.trans ht.2⟩).comp
              continuous_snd.continuousWithinAt
              fun q hq ↦ ⟨hq.1.2.1.le, hq.1.2.2.le.trans ht.2⟩)
        exact ((aestronglyMeasurable_indicator_iff hU_full_meas).mpr
          (hcont_U.aestronglyMeasurable hU_full_meas)).mono_measure
          (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
      let G_vec : ℝ × ℝ → E := fun p ↦ G_scal p • delayedMatrixCoeff A B F (k + 1) ι (h p.2)
      refine (hG_scal_meas.smul
        ((delayedMatrixCoeff A B F (k + 1) ι).continuous.comp_aestronglyMeasurable
          (hh_meas_t.comp_snd))).integral_prod_right'.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      change (∫ x in Ioo 0 t, G_vec (s, x)) = _
      have hsplit_x : Ioo 0 t = Ioo 0 s ∪ (Ico s t ∩ Ioo 0 t) := by
        ext x; simp only [mem_Ioo, mem_union, mem_inter_iff, mem_Ico]; constructor
        · rintro ⟨h0, hxt⟩; rcases lt_or_ge x s with hxs | hsx
          · exact Or.inl ⟨h0, hxs⟩
          · exact Or.inr ⟨⟨hsx, hxt⟩, ⟨h0, hxt⟩⟩
        · rintro (⟨h0, hxs⟩ | ⟨_, h0, hxt⟩)
          · exact ⟨h0, hxs.trans hs.2⟩
          · exact ⟨h0, hxt⟩
      have hkα : (0 : ℝ) ≤ (k : ℝ) * α := by positivity
      have hint_g : IntegrableOn (fun x ↦ G_vec (s, x)) (Ioo 0 t) := by
        have hγ : -1 < (k : ℝ) * α + α - 1 := by linarith
        have hint_tp := (integrableOn_truncPow_mul_deriv hγ hT hμ
          (delaySum_nonneg (fun m ↦ (hr m).le) ι) hs.1 (hs.2.le.trans ht.2)).1
        have hmeas_s : AEStronglyMeasurable (fun x ↦ G_vec (s, x)) (volume.restrict (Ioo 0 s)) := by
          let U_s : Set ℝ := Ioo 0 (s - delaySum r ι)
          have hcont_xs : ContinuousOn (fun x ↦
              ((μ s - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                Real.Gamma ((k : ℝ) * α + α)) * deriv μ x) U_s := by
            have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
            refine ContinuousOn.mul
              (ContinuousOn.div_const (ContinuousOn.rpow_const
                (continuousOn_const.sub (hμ.continuousOn.comp
                  (continuous_id.add continuous_const).continuousOn
                  fun x hx ↦ by
                    simp only [U_s, mem_Ioo] at hx
                    dsimp only [Pi.add_apply, id_eq]
                    exact ⟨add_nonneg hx.1.le hc0, by linarith [hx.2, hs.2, ht.2]⟩))
                fun x hx ↦ by
                  simp only [U_s, mem_Ioo] at hx
                  exact Or.inl (sub_ne_zero.mpr (hμ.strictMonoOn
                    ⟨add_nonneg hx.1.le hc0, by linarith [hx.2, hs.2, ht.2]⟩
                    ⟨hs.1.le, hs.2.le.trans ht.2⟩ (by linarith [hx.2])).ne')) _)
              (hμ.continuousOn_deriv.mono fun x hx ↦ by
                simp only [U_s, mem_Ioo] at hx
                exact ⟨hx.1.le, by linarith [hx.2, hs.2, ht.2]⟩)
          have hmeas_sc : AEStronglyMeasurable (fun x ↦ G_scal (s,
            x)) (volume.restrict (Ioo 0 s)) := by
            refine ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
              (hcont_xs.aestronglyMeasurable measurableSet_Ioo) :
              AEStronglyMeasurable (U_s.indicator _) volume).restrict.congr ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            by_cases hlt : x < s - delaySum r ι
            · have hmem_Us : x ∈ U_s := ⟨hx.1, hlt⟩
              have hmem_Uf : (s, x) ∈ U_full := ⟨⟨hs, ⟨hx.1, hx.2.trans hs.2⟩⟩,
                by simp only [U, mem_ofPred_eq]; linarith⟩
              dsimp only [G_scal]
              rw [indicator_of_mem hmem_Us, indicator_of_mem hmem_Uf]
            · have hnot_Us : x ∉ U_s := fun h ↦ hlt h.2
              have hnot_Uf : (s, x) ∉ U_full := fun h ↦ by
                have h2 := h.2; simp only [U, mem_ofPred_eq] at h2; exact hlt (by linarith)
              dsimp only [G_scal]
              rw [indicator_of_notMem hnot_Us, indicator_of_notMem hnot_Uf]
          exact hmeas_sc.smul ((delayedMatrixCoeff A B F (k + 1)
            ι).continuous.comp_aestronglyMeasurable
            (hh_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right (hs.2.le.trans
              ht.2)) le_rfl)))
        rw [hsplit_x]
        refine IntegrableOn.union ?_ ?_
        · refine ((hint_tp.mul_const (‖delayedMatrixCoeff A B F (k + 1) ι‖ * Mh))).mono' hmeas_s ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
          by_cases hU : x + delaySum r ι < s
          · have hmem_full : (s, x) ∈ U_full := ⟨⟨hs, ⟨hx.1, hx.2.trans hs.2⟩⟩, hU⟩
            simp only [G_vec, G_scal, indicator_of_mem hmem_full]
            have htp_nn := mul_nonneg (truncPow_nonneg hμ_mono (add_nonneg hx.1.le hc0)
              hγ hs.1.le (hs.2.le.trans ht.2))
              (hμ.deriv_pos x ⟨hx.1.le, (hx.2.trans hs.2).le.trans ht.2⟩).le
            have heq_tp : ((μ s - μ (x + delaySum r ι)) ^ ((k : ℝ) * α + α - 1) /
                Real.Gamma ((k : ℝ) * α + α)) * deriv μ x =
                truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x := by
              simp [truncPow, ite_eq_left hU]
            rw [heq_tp, norm_smul, Real.norm_eq_abs, abs_of_nonneg htp_nn]
            exact mul_le_mul_of_nonneg_left
              (((delayedMatrixCoeff A B F (k + 1) ι).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left
                  (hh_bound x ⟨hx.1, (hx.2.trans hs.2).trans_le ht.2⟩) (norm_nonneg _)))
              htp_nn
          · dsimp only [G_vec, G_scal]
            rw [indicator_of_notMem (show (s, x) ∉ U_full from fun h ↦ hU h.2), zero_smul,
              norm_zero]
            exact mul_nonneg (mul_nonneg (truncPow_nonneg hμ_mono (add_nonneg hx.1.le hc0)
              hγ hs.1.le (hs.2.le.trans ht.2))
              (hμ.deriv_pos x ⟨hx.1.le, (hx.2.trans hs.2).le.trans ht.2⟩).le)
              (mul_nonneg (norm_nonneg _) hMh0)
        · refine (integrableOn_zero (μ := volume) (s := Ico s t ∩ Ioo 0 t)).congr_fun
            (fun x hx ↦ ?_) (measurableSet_Ico.inter measurableSet_Ioo)
          have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
          dsimp only [G_vec, G_scal]
          rw [indicator_of_notMem (show (s, x) ∉ U_full from fun h ↦ by
            have := h.2; simp only [U, mem_ofPred_eq] at this; linarith [hx.1.1, hc0]), zero_smul]
      rw [hsplit_x] at hint_g
      conv_lhs => rw [hsplit_x]
      rw [setIntegral_union
        (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 s) (h2 : _ ∈ Ico s t ∩ Ioo 0 t) ↦
          not_lt.mpr h2.1.1 h1.2)
        (measurableSet_Ico.inter measurableSet_Ioo)
        (hint_g.mono_set subset_union_left)
        (hint_g.mono_set subset_union_right)]
      have hz : ∫ x in Ico s t ∩ Ioo 0 t, G_vec (s, x) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          have hc0 := delaySum_nonneg (fun m ↦ (hr m).le) ι
          dsimp only [G_vec, G_scal]
          rw [indicator_of_notMem (show (s, x) ∉ U_full from fun h ↦ by
            have := h.2; simp only [U, mem_ofPred_eq] at this; linarith [hx.1.1, hc0]), zero_smul]
      rw [hz, add_zero]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      by_cases hU : x + delaySum r ι < s
      · simp [G_vec, G_scal, indicator_of_mem (show (s, x) ∈ U_full from
          ⟨⟨hs, ⟨hx.1, hx.2.trans hs.2⟩⟩, hU⟩), truncPow, ite_eq_left hU]
      · simp [G_vec, G_scal, indicator_of_notMem (show (s, x) ∉ U_full from fun h ↦ hU h.2),
          truncPow, ite_eq_right hU]
    let outerTerm : ℕ → ℝ → E := fun k s ↦
      (((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ s) • termFn k s
    let outerMaj : ℕ → ℝ → ℝ := fun k s ↦
      (((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ s) * M_k k
    have houter_ker_int : IntegrableOn (fun s ↦ ((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) *
        deriv μ s) (Ioo 0 t) := by
      have hconst_int := psiRiemannLiouvilleIntegrable_of_continuousOn (E := ℝ) hγ_out
        (hμ.mono (Icc_subset_Icc_right ht.2))
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 t))
      rw [psiRiemannLiouvilleIntegrable_iff] at hconst_int
      simpa only [smul_eq_mul, mul_one] using hconst_int
    have houter_int : ∀ k : ℕ, IntegrableOn (outerTerm k) (Ioo 0 t) := by
      intro k
      have hterm_meas : AEStronglyMeasurable (termFn k) (volume.restrict (Ioo 0 t)) :=
        Finset.aestronglyMeasurable_fun_sum (delayBox r T) fun ι _ ↦ hterm_meas_ι k ι
      refine (houter_ker_int.mul_const (M_k k)).mono'
        (houter_ker_int.aestronglyMeasurable.smul hterm_meas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hker_nn : 0 ≤ ((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ s :=
        mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
          (hμ_mono ⟨hs.1.le, hs.2.le.trans ht.2⟩ ht hs.2.le)) _)
          (Real.Gamma_pos_of_pos hγ_out).le)
          (hμ.deriv_pos s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le
      dsimp only [outerTerm]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hker_nn]
      exact mul_le_mul_of_nonneg_left (hterm_bound k hs) hker_nn
    have hM_sum : Summable M_k := by
      have hΔ : 0 ≤ μ T - μ 0 :=
        sub_nonneg.mpr (hμ_mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)
      let P0 := ((delayBox r T).card : ℝ) * ratio * Mh *
        ((2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m))) *
        (μ T - μ 0) ^ α
      have hbase := ((Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα0)
        (α + 1 : ℂ) (R := 2 * (‖B‖ + ∑ m : Fin d,
          ‖F m‖) * (μ T - μ 0) ^ α) (by positivity)).mul_left P0)
      refine hbase.congr fun k ↦ ?_
      dsimp only [P0, M_k, C_coeff]
      have hgam : ‖Complex.Gamma ((α : ℂ) * (k : ℕ) + (α + 1 : ℂ))‖ =
          Real.Gamma ((k : ℝ) * α + α + 1) := by
        have heq2 : (α : ℂ) * (k : ℕ) + (α + 1 : ℂ) = (((k : ℝ) * α + α + 1 : ℝ) : ℂ) := by
          push_cast; ring
        rw [heq2, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
      rw [hgam, mul_pow (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ((μ T - μ 0) ^ α) k,
        ← Real.rpow_natCast ((μ T - μ 0) ^ α) k, ← Real.rpow_mul hΔ]
      calc P0 * ((2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ k * (μ T - μ 0) ^ (α * (k : ℝ)) /
            Real.Gamma ((k : ℝ) * α + α + 1))
          = ((delayBox r T).card : ℝ) * ratio *
              (((2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m))) *
                (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ k * Mh) *
              (((μ T - μ 0) ^ α * (μ T - μ 0) ^ (α * (k : ℝ))) /
                Real.Gamma ((k : ℝ) * α + α + 1)) := by dsimp only [P0]; ring
        _ = ((delayBox r T).card : ℝ) * ratio *
              (((2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m))) *
                (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ k * Mh) *
              ((μ T - μ 0) ^ ((k : ℝ) * α + α) / Real.Gamma ((k : ℝ) * α + α + 1)) := by
            rw [← Real.rpow_add' hΔ (by positivity),
              show α + α * (k : ℝ) = (k : ℝ) * α + α by ring]
    have houter_sum : Summable fun k : ℕ ↦ ∫ s in Ioo 0 t, outerMaj k s := by
      have heq : (fun k : ℕ ↦ ∫ s in Ioo 0 t, outerMaj k s) =
          fun k : ℕ ↦ (∫ s in Ioo 0 t, ((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) *
            deriv μ s) * M_k k := by
        ext k; dsimp only [outerMaj]; rw [integral_mul_const]
      rw [heq]
      exact hM_sum.mul_left _
    rw [psiRiemannLiouvilleIntegral_def]
    have hae_outer : (fun s ↦ (((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ s) •
        inhomNeutralSol A B F r μ α h s) =ᵐ[volume.restrict (Ioo 0 t)]
        fun s ↦ ∑' k : ℕ, outerTerm k s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsum_s : Summable fun k : ℕ ↦ termFn k s :=
        Summable.of_norm_bounded hM_sum fun k ↦ hterm_bound k hs
      rw [hterm_s s hs, (hsum_s.hasSum.const_smul _).tsum_eq.symm]
    rw [integral_congr_ae hae_outer, ← integral_tsum_of_summable_integral_norm houter_int
        (houter_sum.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          fun k ↦ integral_mono_ae (houter_int k).norm (houter_ker_int.mul_const (M_k k)) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hker_nn : 0 ≤ ((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ s :=
              mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
                (hμ_mono ⟨hs.1.le, hs.2.le.trans ht.2⟩ ht hs.2.le)) _)
                (Real.Gamma_pos_of_pos hγ_out).le)
                (hμ.deriv_pos s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le
            dsimp only [outerTerm, outerMaj]
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hker_nn]
            exact mul_le_mul_of_nonneg_left (hterm_bound k hs) hker_nn))]
    refine tsum_congr fun k ↦ ?_
    dsimp only [outerTerm, termFn]
    simp_rw [Finset.smul_sum]
    have hint_outer_ι : ∀ ι ∈ delayBox r T, IntegrableOn
        (fun s ↦ (((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ s) •
          ∫ x in Ioo 0 s, (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) •
              delayedMatrixCoeff A B F (k + 1) ι (h x)) (Ioo 0 t) := by
      intro ι hι
      let M_ι : ℝ := ratio * (C_coeff k * Mh) *
        ((μ T - μ 0) ^ ((k : ℝ) * α + α) / Real.Gamma ((k : ℝ) * α + α + 1))
      refine (houter_ker_int.mul_const M_ι).mono'
        (houter_ker_int.aestronglyMeasurable.smul (hterm_meas_ι k ι)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hker_nn : 0 ≤ ((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ s :=
        mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
          (hμ_mono ⟨hs.1.le, hs.2.le.trans ht.2⟩ ht hs.2.le)) _)
          (Real.Gamma_pos_of_pos hγ_out).le)
          (hμ.deriv_pos s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hker_nn]
      exact mul_le_mul_of_nonneg_left (hterm_iota_bound k hι hs) hker_nn
    have hsub_int_eq : ∀ s_box ⊆ delayBox r T, IntegrableOn (fun s ↦ ∑ ι ∈ s_box,
          (((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ s) •
            ∫ x in Ioo 0 s, (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) •
                delayedMatrixCoeff A B F (k + 1) ι (h x)) (Ioo 0 t) ∧
        (∫ s in Ioo 0 t, ∑ ι ∈ s_box,
          (((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ s) •
            ∫ x in Ioo 0 s, (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) •
                delayedMatrixCoeff A B F (k + 1) ι (h x)) =
        ∑ ι ∈ s_box, ∫ s in Ioo 0 t,
          (((μ t - μ s) ^ (γ_out - 1) / Real.Gamma γ_out) * deriv μ s) •
            ∫ x in Ioo 0 s, (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α - 1) s * deriv μ x) •
                delayedMatrixCoeff A B F (k + 1) ι (h x) := by
      intro s_box
      induction s_box using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.sum_empty]
        exact ⟨integrableOn_zero, integral_zero _ _⟩
      | @insert a s' ha ih =>
        intro hsub
        obtain ⟨hint_s', hsum_s'⟩ := ih fun ι hι ↦ hsub (Finset.mem_insert_of_mem hι)
        have hint_a := hint_outer_ι a (hsub (Finset.mem_insert_self a s'))
        simp only [Finset.sum_insert ha]
        exact ⟨hint_a.add hint_s', by rw [integral_add hint_a hint_s', hsum_s']⟩
    rw [(hsub_int_eq (delayBox r T) (Finset.Subset.refl _)).2]
    exact Finset.sum_congr rfl fun ι _ ↦ (hterm_fubini k ι).trans (by
      dsimp only [truncPow]
      rw [show (k : ℝ) * α + α + γ_out - 1 + 1 = (k : ℝ) * α + α + γ_out by ring])
/-- **Lemma 6 (`\label{temelremark2}`, `main.tex:325-332`)**: Iterated $\mu$-integral
Beta/Fubini identity for the $\mu$-neutral multi-delayed Mittag-Leffler kernel
$\mathcal{X}_\mu^{\alpha,\alpha}(s, x)$ on every $C^1$ fractional scale $\mu$:
$$\int_0^t (\mu(t) - \mu(s))^{-\alpha}
  \left(\int_0^s \mathcal{X}_\mu^{\alpha,\alpha}(s, x)\,h(x)\,\mu'(x)\,dx\right)\mu'(s)\,ds
  = \sum_{k=0}^\infty \sum_{\iota \in \mathrm{delayBox}(r, T)} Q_{k+1}(\iota)
    \int_0^t \frac{\Gamma(1-\alpha)\,[\mu(t)-\mu(x+\sum_m \iota_m r_m)]_+^{k\alpha}}
      {\Gamma(k\alpha+1)}\,h(x)\,\mu'(x)\,dx.$$ -/
theorem temelRemark2_fubini_beta {α T Mh : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {h : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 < r m) (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 T)))
    (hh_bound : ∀ x ∈ Ioo 0 T, ‖h x‖ ≤ Mh) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in Ioo 0 t, ((μ t - μ s) ^ (-α) * deriv μ s) • inhomNeutralSol A B F r μ α h s) =
      ∑' k : ℕ, ∑ ι ∈ delayBox r T, delayedMatrixCoeff A B F (k + 1) ι
          (∫ x in Ioo 0 t, (Real.Gamma (1 - α) *
              (if x + delaySum r ι < t then
                (μ t - μ (x + delaySum r ι)) ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1)
              else 0) *
              deriv μ x) • h x) := by
  have h1α : 0 < 1 - α := by linarith
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hser := psiRiemannLiouvilleIntegral_inhomNeutralSol_series A B F hα0 hα1 h1α hT hμ hr
    hh_meas hh_bound ht
  have hsum_rhs : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox r T, delayedMatrixCoeff A B F (k + 1) ι
        (∫ x in Ioo 0 t,
          (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α + (1 - α) - 1) t * deriv μ x) • h x) := by
    have hμ_mono : MonotoneOn μ (Icc 0 T) := hμ.strictMonoOn.monotoneOn
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp only [Ioo_self, Measure.restrict_empty, integral_zero_measure, map_zero,
        Finset.sum_const_zero]
      exact summable_zero
    · have hMh0 : 0 ≤ Mh :=
        (norm_nonneg (h (t / 2))).trans (hh_bound (t / 2) ⟨by linarith, by linarith [ht.2]⟩)
      let hex_max := (isCompact_Icc (a := 0) (b := T)).exists_isMaxOn
        (nonempty_Icc.mpr hT) hμ.continuousOn_deriv
      let hex_min := (isCompact_Icc (a := 0) (b := T)).exists_isMinOn
        (nonempty_Icc.mpr hT) hμ.continuousOn_deriv
      let ratio : ℝ := deriv μ (Classical.choose hex_max) / deriv μ (Classical.choose hex_min)
      have hratio_nn : 0 ≤ ratio := div_nonneg
        (hμ.deriv_pos _ (Classical.choose_spec hex_max).1).le
        (hμ.deriv_pos _ (Classical.choose_spec hex_min).1).le
      let C_coeff : ℕ → ℝ := fun k ↦
        (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) *
          (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ^ k
      have hΔ : 0 ≤ μ T - μ 0 :=
        sub_nonneg.mpr (hμ_mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT)
      let P0 := ((delayBox r T).card : ℝ) * ratio * Mh *
        ((2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m))) *
        (μ T - μ 0) ^ (1 : ℝ)
      have hbase := (Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα0)
        (2 : ℂ) (R := 2 * (‖B‖ + ∑ m : Fin d, ‖F m‖) * (μ T - μ 0) ^ α)
        (by positivity)).mul_left P0
      refine hbase.of_norm_bounded fun k ↦ ?_
      have hkα : (0 : ℝ) ≤ (k : ℝ) * α := by positivity
      have hγ : -1 < (k : ℝ) * α + α + (1 - α) - 1 := by linarith
      have hgam : ‖Complex.Gamma ((α : ℂ) * (k : ℕ) + (2 : ℂ))‖ =
          Real.Gamma ((k : ℝ) * α + 2) := by
        have heq2 : (α : ℂ) * (k : ℕ) + (2 : ℂ) = (((k : ℝ) * α + 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [heq2, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
      refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ ι ∈ delayBox r T, ‖delayedMatrixCoeff A B F (k + 1) ι (∫ x in Ioo 0 t,
            (truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α + (1 - α) - 1) t * deriv μ x) •
              h x)‖ ≤
          ratio * (C_coeff k * Mh) *
            ((μ T - μ 0) ^ ((k : ℝ) * α + 1) / Real.Gamma ((k : ℝ) * α + 2)) := by
        intro ι hι
        have hint_tp := (integrableOn_truncPow_mul_deriv hγ hT hμ
          (delaySum_nonneg (fun m ↦ (hr m).le) ι) ht0 ht.2).1
        have hq_le : ‖delayedMatrixCoeff A B F (k + 1) ι‖ ≤ C_coeff k := by
          have h1 := norm_delayedMatrixCoeff_le_two_pow A B F ContinuousLinearMap.norm_id_le k ι
          have hS : (∑ m : Fin d, ι m) ≤ ∑ m : Fin d, Nat.floor (T / r m) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            have hm_le := (Finset.single_le_sum
              (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr j).le) (Finset.mem_univ m)).trans
              ((mem_delayBox_iff hr).mp hι)
            exact Nat.le_floor ((le_div_iff₀ (hr m)).mpr hm_le)
          have hpow_A : (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, ι m) ≤
              (2 * max 1 (∑ m : Fin d, ‖A m‖)) ^ (∑ m : Fin d, Nat.floor (T / r m)) :=
            pow_le_pow_right₀ (by have := le_max_left 1 (∑ m : Fin d, ‖A m‖); linarith) hS
          exact h1.trans (by dsimp only [C_coeff]; gcongr)
        refine ((delayedMatrixCoeff A B F (k + 1) ι).le_opNorm _).trans ?_
        refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
          (norm_nonneg _)).trans ?_
        have hint_le : (∫ x in Ioo 0 t,
              ‖(truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α + (1 - α) - 1) t *
                deriv μ x) • h x‖) ≤
            (∫ x in Ioo 0 t, truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α + (1 - α) - 1) t *
                deriv μ x) * Mh := by
          rw [← integral_mul_const]
          refine setIntegral_mono_on
            (by
              refine (hint_tp.mul_const Mh).norm.mono' (hint_tp.aestronglyMeasurable.smul
                (hh_meas.mono_measure
                  (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))).norm ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
              have htp_nn := mul_nonneg (truncPow_nonneg hμ_mono
                (add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι)) hγ ht.1 ht.2)
                (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans ht.2⟩).le
              rw [Real.norm_eq_abs, abs_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg htp_nn,
                Real.norm_eq_abs, abs_of_nonneg (mul_nonneg htp_nn hMh0)]
              exact mul_le_mul_of_nonneg_left (hh_bound x ⟨hx.1, hx.2.trans_le ht.2⟩) htp_nn)
            (hint_tp.mul_const Mh) measurableSet_Ioo fun x hx ↦ ?_
          have htp_nn := mul_nonneg (truncPow_nonneg hμ_mono
            (add_nonneg hx.1.le (delaySum_nonneg (fun m ↦ (hr m).le) ι)) hγ ht.1 ht.2)
            (hμ.deriv_pos x ⟨hx.1.le, hx.2.le.trans ht.2⟩).le
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htp_nn]
          exact mul_le_mul_of_nonneg_left (hh_bound x ⟨hx.1, hx.2.trans_le ht.2⟩) htp_nn
        have hb := (integrableOn_truncPow_mul_deriv hγ hT hμ
          (delaySum_nonneg (fun m ↦ (hr m).le) ι) ht0 ht.2).2
        dsimp only at hb
        rw [show (k : ℝ) * α + α + (1 - α) - 1 + 1 = (k : ℝ) * α + 1 by ring,
          show (k : ℝ) * α + α + (1 - α) - 1 + 2 = (k : ℝ) * α + 2 by ring] at hb
        have hpow_le : (μ t - μ 0) ^ ((k : ℝ) * α + 1) / Real.Gamma ((k : ℝ) * α + 2) ≤
            (μ T - μ 0) ^ ((k : ℝ) * α + 1) / Real.Gamma ((k : ℝ) * α + 2) :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow
            (sub_nonneg.mpr (hμ_mono (left_mem_Icc.mpr hT) ht ht.1))
            (sub_le_sub_right (hμ_mono ht (right_mem_Icc.mpr hT) ht.2) _)
            (by positivity)) (Real.Gamma_pos_of_pos (by positivity)).le
        have hmul_b : (∫ x in Ioo 0 t,
            truncPow μ (x + delaySum r ι) ((k : ℝ) * α + α + (1 - α) - 1) t * deriv μ x) * Mh ≤
            ratio * ((μ T - μ 0) ^ ((k : ℝ) * α + 1) / Real.Gamma ((k : ℝ) * α + 2)) * Mh :=
          mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left hpow_le hratio_nn)) hMh0
        refine (mul_le_mul hq_le hint_le (integral_nonneg fun _ ↦ norm_nonneg _)
          (by dsimp only [C_coeff]; positivity)).trans ?_
        exact (mul_le_mul_of_nonneg_left hmul_b (by dsimp only [C_coeff]; positivity)).trans_eq
          (by ring)
      refine ((Finset.sum_le_sum hterm_le).trans <| by
        simp only [Finset.sum_const, nsmul_eq_mul]; exact le_rfl).trans_eq ?_
      dsimp only [P0, C_coeff]
      rw [hgam, mul_pow (2 * (‖B‖ + ∑ m : Fin d, ‖F m‖)) ((μ T - μ 0) ^ α) k,
        ← Real.rpow_natCast ((μ T - μ 0) ^ α) k, ← Real.rpow_mul hΔ,
        show (k : ℝ) * α + 1 = (1 : ℝ) + α * (k : ℝ) by ring, Real.rpow_add' hΔ (by positivity)]
      ring
  have hmul := congrArg (fun v : E ↦ Real.Gamma (1 - α) • v) hser
  dsimp only [truncPow] at hsum_rhs; simp only [sub_add_cancel] at hsum_rhs
  rw [(hsum_rhs.hasSum.const_smul (Real.Gamma (1 - α))).tsum_eq.symm,
    psiRiemannLiouvilleIntegral_def, ← integral_smul] at hmul
  have hlhs : (∫ s in Ioo 0 t, Real.Gamma (1 - α) •
      ((((μ t - μ s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * deriv μ s) •
        inhomNeutralSol A B F r μ α h s)) =
      ∫ s in Ioo 0 t, ((μ t - μ s) ^ (-α) * deriv μ s) • inhomNeutralSol A B F r μ α h s := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_smul, show (1 - α) - 1 = -α by ring]; congr 1; field_simp [hG.ne']
  rw [hlhs] at hmul; refine hmul.trans (tsum_congr fun k ↦ ?_)
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun ι _ ↦ ?_
  rw [← (delayedMatrixCoeff A B F (k + 1) ι).map_smul, ← integral_smul]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [smul_smul]; congr 1
  by_cases hlt : x + delaySum r ι < t
  · rw [ite_eq_left hlt, ite_eq_left hlt,
      show (k : ℝ) * α + α + (1 - α) - 1 = (k : ℝ) * α by ring,
      show (k : ℝ) * α + α + (1 - α) = (k : ℝ) * α + 1 by ring]
    ring
  · simp [hlt]
end Section22Representations
end
end Papers.arxiv_2206_10002
