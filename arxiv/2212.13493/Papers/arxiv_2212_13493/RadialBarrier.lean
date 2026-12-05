module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, "On blow-up conditions for
   solutions of differential inequalities with $\varphi$-Laplacian", arXiv:2212.13493v1,
   https://arxiv.org/abs/2212.13493v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13493.Comparison
public import Papers.arxiv_2212_13493.Kato
public import Papers.arxiv_2212_13493.RadialBarrierSol

import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Annular Oscillation and Quotient Bounds (Lemmas 3.3 and 3.4)

Formalization of Lemmas 3.3 and 3.4 from Section 3 of A. A. Kon'kov's *On Blow-up Conditions for
Solutions of Differential Inequalities with $\varphi$-Laplacian* (`arXiv:2212.13493`):

* `Papers.«arxiv-2212.13493».lemma_3_3`: oscillation lower bound $M(r_2) - M(r_1) \ge
  C (r_2 - r_1) \varphi^{-1}((r_2 - r_1) \mathcal{F})$ (`\label{l3.3}`, `(l3.3.1)`–`(l3.3.2)`).
* `Papers.«arxiv-2212.13493».lemma_3_4`: annular quotient bound
  $(M(r_2) - M(r_1)) / \varphi^{-1}(g(\tau)) \ge C \eta(r_2 - r_1) / \varphi^{-1}(1 / f(r))$
  (`\label{l3.4}`, `(l3.4.1)`).

## Source correspondence

Read against `main.tex` (`arXiv:2212.13493`):

* Lemma 3.3 (`\label{l3.3}`, eqs. `(l3.3.1)`–`(l3.3.2)`, lines 1328–1831): `lemma_3_3`.
* Lemma 3.4 (`\label{l3.4}`, eqs. `(l3.4.1)`, `(pl3.4.1)`–`(pl3.4.2)`, lines 1833–1996):
  `lemma_3_4`.

## Formalization notes

In Lemma 3.4 (`\label{l3.4}`, line 1854), the statement quantifies over all
$r \in [r_2 / \sigma, \sigma r_1]$ assuming only $r_* \le r_1 < r_2$ with $r_* > r_0$; however,
the proof (`\label{pl3.4.1}`, line 1859) invokes standing hypothesis (1.5), which only holds
for $r \ge r_0$. Restricting to $r \in [\max(r_0, r_2 / \sigma), \sigma r_1]$ restores validity
(`lemma_3_4`), whereas literal `[r_2 / \sigma, \sigma r_1]` fails (see
`Papers.«arxiv-2212.13493».not_lemma_3_4_without_r0_lower_bound` in `Section3Errata.lean`).
-/

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2212_13493

open TauCeti

public section

/-! ### 1. Annular oscillation lower bound (Lemma 3.3, `main.tex:1328-1831`) -/

section Lemma33
private lemma essSupBall_openBall_eq_of_katoExt {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u uExt : EuclideanSpace ℝ (Fin n) → ℝ}
    [∀ x, Decidable (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x)]
    (hu : MemLploc Ω (⊤ : ENNReal) u)
    (huExt_mem : MemLploc (⊤ : Opens (EuclideanSpace ℝ (Fin n))) (⊤ : ENNReal) uExt)
    (huExt_def : ∀ x, uExt x =
      if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x then u x else 0)
    {r : ℝ} (hr : 0 < r)
    (hne : (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    essSupBall (openBallOpens r) uExt r = essSupBall Ω u r := by
  have hωr_eq : (omegaBall (n := n) (openBallOpens r) r : Set (EuclideanSpace ℝ (Fin n))) =
      (openBallOpens (n := n) r : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x; simp [coe_omegaBall, coe_openBallOpens]
  have hvol_ball : volume
      (omegaBall (n := n) (openBallOpens r) r : Set (EuclideanSpace ℝ (Fin n))) ≠ 0 := by
    rw [hωr_eq]
    exact (openBallOpens r).isOpen.measure_ne_zero volume ⟨0, by simp [coe_openBallOpens, hr]⟩
  have hvol_ω : volume (omegaBall (n := n) Ω r : Set (EuclideanSpace ℝ (Fin n))) ≠ 0 :=
    (omegaBall Ω r).isOpen.measure_ne_zero volume hne
  apply le_antisymm
  · refine TauCeti.PDE.essSupOnReal_le_of_ae_le hvol_ball ?_
    have hae_ω : ∀ᵐ x ∂volume, x ∈ (omegaBall Ω r : Set (EuclideanSpace ℝ (Fin n))) →
        u x ≤ essSupBall Ω u r :=
      (ae_restrict_iff' (omegaBall (n := n) Ω r).isOpen.measurableSet).mp (ae_le_essSupBall hu hr)
    filter_upwards [ae_restrict_of_ae hae_ω,
      ae_restrict_mem (omegaBall (n := n) (openBallOpens r) r).isOpen.measurableSet] with x hxω hxB
    rw [huExt_def x]
    split_ifs with h
    · rw [max_eq_left h.2.le]; exact hxω ⟨h.1, hxB.2⟩
    · rw [max_self]; exact essSupBall_nonneg (Ω := Ω) (u := u) hne
  · refine TauCeti.PDE.essSupOnReal_le_of_ae_le hvol_ω ?_
    have hmem_B : MemLploc (openBallOpens (n := n) r) (⊤ : ENNReal) uExt :=
      huExt_mem.mono_set le_top
    have hae_B : ∀ᵐ x ∂volume,
        x ∈ (omegaBall (n := n) (openBallOpens r) r : Set (EuclideanSpace ℝ (Fin n))) →
          uExt x ≤ essSupBall (openBallOpens r) uExt r :=
      (ae_restrict_iff' (omegaBall (n := n) (openBallOpens r) r).isOpen.measurableSet).mp
        (ae_le_essSupBall (r := r) hmem_B hr)
    refine (ae_restrict_iff' (omegaBall (n := n) Ω r).isOpen.measurableSet).mpr ?_
    filter_upwards [hae_B] with x hxB hxωB
    have hx_in : x ∈ (omegaBall (n := n) (openBallOpens r) r : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [hωr_eq]; exact hxωB.2
    by_cases hu_pos : 0 < u x
    · rw [max_eq_left hu_pos.le]
      have heq : uExt x = u x := by
        rw [huExt_def x, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hxωB.1, hu_pos⟩ h]
      rw [← heq]; exact hxB hx_in
    · rw [max_eq_right (not_lt.mp hu_pos)]
      exact essSupBall_nonneg (Ω := openBallOpens r) (u := uExt)
        ⟨0, by rw [hωr_eq]; simp [coe_openBallOpens, hr]⟩

private lemma isWeakPhiSuperSol_openBall_of_katoExt {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hF_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, 0 ≤ t → 0 ≤ F x t)
    {u uExt : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradExt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    [∀ x, Decidable (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x)]
    (hu : MemLploc Ω (⊤ : ENNReal) u)
    (huExt_def : ∀ x, uExt x =
      if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x then u x else 0)
    (hkato : IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n))) φ
      (fun x _ ↦ if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x then F x (u x) else 0)
      uExt gradExt)
    {r₁ r₂ Fcal : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    [∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), Decidable
      (x ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ ∧ essSupBall Ω u r₁ / 2 ≤ t)]
    (hM₁_pos : 0 < essSupBall Ω u r₁) (hFcal_nn : 0 ≤ Fcal)
    (hFcal_le : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
      (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁),
      ∀ t ∈ Icc (essSupBall Ω u r₁ / 2) (essSupBall Ω u r₂), Fcal ≤ F x t) :
    IsWeakPhiSuperSol (openBallOpens r₂) φ
      (fun x t ↦ if x ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ ∧
        essSupBall Ω u r₁ / 2 ≤ t then Fcal else 0)
      uExt gradExt := by
  have hr₂_pos : 0 < r₂ := hr₁.trans hr₁₂
  set M₁ := essSupBall Ω u r₁
  set M₂ := essSupBall Ω u r₂
  refine ⟨?_, hkato.2.1.mono_set le_top, ?_, hkato.2.2.2.1.mono_set le_top, ?_⟩
  · intro r hr
    obtain ⟨w, hw_val, hw_grad⟩ := hkato.1 r hr
    have hsub : omegaBall (openBallOpens (n := n) r₂) r ≤ omegaBall ⊤ r :=
      fun _ hx ↦ ⟨Set.mem_univ _, hx.2⟩
    refine ⟨W1p.restrictL hsub w, ?_, ?_⟩
    · filter_upwards [W1p.value_restrictL_ae hsub w,
        ae_restrict_of_ae
          ((ae_restrict_iff' (omegaBall (n := n) ⊤ r).isOpen.measurableSet).mp hw_val),
        ae_restrict_mem (omegaBall (n := n) (openBallOpens r₂) r).isOpen.measurableSet]
        with x h1 h2 (hx : x ∈ (omegaBall (n := n) (openBallOpens r₂) r : Set _))
      rw [h1, h2 ⟨Set.mem_univ _, hx.2⟩]
    · filter_upwards [W1p.gradient_restrictL_ae hsub w,
        ae_restrict_of_ae
          ((ae_restrict_iff' (omegaBall (n := n) ⊤ r).isOpen.measurableSet).mp hw_grad),
        ae_restrict_mem (omegaBall (n := n) (openBallOpens r₂) r).isOpen.measurableSet]
        with x h1 h2 (hx : x ∈ (omegaBall (n := n) (openBallOpens r₂) r : Set _))
      rw [h1, h2 ⟨Set.mem_univ _, hx.2⟩]
  · intro r hr
    rw [memLp_one_iff_integrable]
    have hsub_ball : ((openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))) ∩
        Metric.ball 0 r) ⊆ ((omegaBall (n := n) ⊤ r : Opens _) : Set _) :=
      fun _ hx ↦ ⟨Set.mem_univ _, hx.2⟩
    have huExt_m : AEStronglyMeasurable uExt
        (volume.restrict ((openBallOpens (n := n) r₂ : Set _) ∩ Metric.ball 0 r)) :=
      (hkato.2.1 r hr).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hsub_ball le_rfl)
    let S' : Set (EuclideanSpace ℝ (Fin n)) :=
      (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁) ∩ {x | M₁ / 2 ≤ huExt_m.mk uExt x}
    have hS'_meas : MeasurableSet S' :=
      (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measurableSet.inter
        (huExt_m.measurable_mk measurableSet_Ici)
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        if x ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ ∧ M₁ / 2 ≤ uExt x then Fcal else 0)
        (volume.restrict ((openBallOpens (n := n) r₂ : Set _) ∩ Metric.ball 0 r)) := by
      refine (aestronglyMeasurable_const (b := Fcal).indicator hS'_meas).congr ?_
      filter_upwards [huExt_m.ae_eq_mk] with x hx
      by_cases hxS : x ∈ S'
      · have hcond : x ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ ∧ M₁ / 2 ≤ uExt x :=
          ⟨hxS.1, hx ▸ hxS.2⟩
        rw [Set.indicator_of_mem hxS, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      · have hcond : ¬(x ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ ∧ M₁ / 2 ≤ uExt x) :=
          fun h ↦ hxS ⟨h.1, show M₁ / 2 ≤ huExt_m.mk uExt x by rw [← hx]; exact h.2⟩
        rw [Set.indicator_of_notMem hxS, ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    dsimp only
    convert (integrableOn_const (C := Fcal) (hs := ((measure_mono inter_subset_right).trans_lt
      measure_ball_lt_top).ne)).mono' hmeas ?_
    filter_upwards with x
    split_ifs <;> simp [Real.norm_of_nonneg hFcal_nn, hFcal_nn]
  · intro ψ hψ_nn hint_grad
    have hle_top : openBallOpens (n := n) r₂ ≤ ⊤ := le_top
    have hvol_top :
        volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) =
          volume := Measure.restrict_univ
    let ψTop : W1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 1 :=
      W1p0.extendByZeroL hle_top ψ
    let ψVal : EuclideanSpace ℝ (Fin n) → ℝ :=
      W1p.value (ψ : W1p volume (openBallOpens (n := n) r₂) 1)
    let ψGrad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      W1p.gradient (ψ : W1p volume (openBallOpens (n := n) r₂) 1)
    have hcoe_val : W1p.value (ψTop : W1p volume ⊤ 1) =ᵐ[volume]
        (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))).indicator ψVal := by
      rw [W1p0.value_extendByZeroL (Omega := openBallOpens (n := n) r₂)
        (Omega' := (⊤ : Opens _)) hle_top ψ]
      have h := coeFn_extendByZeroLpₗᵢ ℝ
        (openBallOpens (n := n) r₂).isOpen.measurableSet.nullMeasurableSet
        (Set.subset_univ _) (W1p.value (ψ : W1p volume (openBallOpens (n := n) r₂) 1))
      exact ((ae_restrict_iff' MeasurableSet.univ).mp h).mono fun x hx ↦ hx (Set.mem_univ x)
    have hcoe_grad : W1p.gradient (ψTop : W1p volume ⊤ 1) =ᵐ[volume]
        (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))).indicator ψGrad := by
      rw [W1p0.gradient_extendByZeroL (Omega := openBallOpens (n := n) r₂)
        (Omega' := (⊤ : Opens _)) hle_top ψ]
      have h := coeFn_extendByZeroLpₗᵢ ℝ
        (openBallOpens (n := n) r₂).isOpen.measurableSet.nullMeasurableSet
        (Set.subset_univ _) (W1p.gradient (ψ : W1p volume (openBallOpens (n := n) r₂) 1))
      exact ((ae_restrict_iff' MeasurableSet.univ).mp h).mono fun x hx ↦ hx (Set.mem_univ x)
    have hψTop_cpt : IsCompactSupportTestFun (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ψTop :=
      extendByZeroL_isCompactSupportTestFun_of_isBounded hle_top Metric.isBounded_ball hψ_nn.1.1
    have hψTop_nn : 0 ≤ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))]
        W1p.value (ψTop : W1p volume ⊤ 1) := by
      refine ae_restrict_of_ae ?_
      have hψ_nonneg : ∀ᵐ x ∂volume,
          x ∈ (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))) → 0 ≤ ψVal x :=
        (ae_restrict_iff' (openBallOpens (n := n) r₂).isOpen.measurableSet).mp hψ_nn.2
      filter_upwards [hcoe_val, hψ_nonneg] with x hx hnonneg
      rw [hx]
      by_cases hxB : x ∈ (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n)))
      · rw [Set.indicator_of_mem hxB]; exact hnonneg hxB
      · rw [Set.indicator_of_notMem hxB]; exact le_rfl
    have hint_grad_top : IntegrableOn
        (fun x ↦ φ ‖gradExt x‖ * ‖W1p.gradient (ψTop : W1p volume ⊤ 1) x‖)
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) volume := by
      rw [IntegrableOn]
      refine ((hint_grad.integrable_indicator
        (openBallOpens (n := n) r₂).isOpen.measurableSet).congr ?_).mono_measure
        Measure.restrict_le_self
      filter_upwards [hcoe_grad] with x hx
      rw [hx]
      by_cases hxB : x ∈ (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n)))
      · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB]
      · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB, norm_zero, mul_zero]
    have hkato_ineq := hkato.2.2.2.2 ψTop ⟨hψTop_cpt, hψTop_nn⟩ hint_grad_top
    have hlhs_top : ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _),
        (if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x then F x (u x) else 0) *
          W1p.value (ψTop : W1p volume ⊤ 1) x =
        ∫ x in (openBallOpens (n := n) r₂ : Set _),
          (if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x then F x (u x) else 0) *
            ψVal x := by
      change ∫ x in Set.univ,
        (if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x then F x (u x) else 0) *
          W1p.value (ψTop : W1p volume ⊤ 1) x = _
      rw [setIntegral_univ, ← integral_indicator (openBallOpens (n := n) r₂).isOpen.measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [hcoe_val] with x hx
      rw [hx]
      by_cases hxB : x ∈ (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n)))
      · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB]
      · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB, mul_zero]
    have hrhs_top : ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _),
        inner ℝ (phiLaplaceVec φ (gradExt x)) (W1p.gradient (ψTop : W1p volume ⊤ 1) x) =
        ∫ x in (openBallOpens (n := n) r₂ : Set _),
          inner ℝ (phiLaplaceVec φ (gradExt x)) (ψGrad x) := by
      change ∫ x in Set.univ,
        inner ℝ (phiLaplaceVec φ (gradExt x)) (W1p.gradient (ψTop : W1p volume ⊤ 1) x) = _
      rw [setIntegral_univ, ← integral_indicator (openBallOpens (n := n) r₂).isOpen.measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [hcoe_grad] with x hx
      rw [hx]
      by_cases hxB : x ∈ (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n)))
      · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB]
      · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB, inner_zero_right]
    dsimp only at hkato_ineq
    rw [hlhs_top, hrhs_top] at hkato_ineq
    have hae_u_le : ∀ᵐ x ∂volume, x ∈ (omegaBall Ω r₂ : Set (EuclideanSpace ℝ (Fin n))) →
        u x ≤ M₂ :=
      (ae_restrict_iff' (omegaBall (n := n) Ω r₂).isOpen.measurableSet).mp
        (ae_le_essSupBall hu hr₂_pos)
    have h_src_top : IntegrableOn
        (fun x ↦ if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x then F x (u x) else 0)
        (openBallOpens (n := n) r₂ : Set _) volume := by
      have h0 : IntegrableOn
          (fun x ↦ if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x then F x (u x) else 0)
          (omegaBall (n := n) ⊤ r₂ : Set _) volume :=
        memLp_one_iff_integrable.mp (hkato.2.2.1 r₂ hr₂_pos)
      exact h0.mono_set fun _ hx ↦ ⟨Set.mem_univ _, hx⟩
    have hint_cmp : ∫ x in (openBallOpens (n := n) r₂ : Set _),
        (if x ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ ∧ M₁ / 2 ≤ uExt x then Fcal else 0) *
          ψVal x ≤
        ∫ x in (openBallOpens (n := n) r₂ : Set _),
          (if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x then F x (u x) else 0) *
            ψVal x := by
      refine integral_mono_ae ?_ ?_ ?_
      · have huExt_B : AEStronglyMeasurable uExt
            (volume.restrict (openBallOpens (n := n) r₂ : Set _)) := by
          have hsub' : (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))) ⊆
              (omegaBall (n := n) ⊤ r₂ : Set (EuclideanSpace ℝ (Fin n))) :=
            fun _ hx ↦ ⟨Set.mem_univ _, hx⟩
          exact (hkato.2.1 r₂ hr₂_pos).aestronglyMeasurable.mono_measure
            (Measure.restrict_mono hsub' le_rfl)
        let S₀ : Set (EuclideanSpace ℝ (Fin n)) :=
          (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁) ∩ {x | M₁ / 2 ≤ huExt_B.mk uExt x}
        have hS₀_meas : MeasurableSet S₀ :=
          (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measurableSet.inter
            (huExt_B.measurable_mk measurableSet_Ici)
        have hm1 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
            if x ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ ∧ M₁ / 2 ≤ uExt x then Fcal else 0)
            (volume.restrict (openBallOpens (n := n) r₂ : Set _)) := by
          refine (aestronglyMeasurable_const (b := Fcal).indicator hS₀_meas).congr ?_
          filter_upwards [huExt_B.ae_eq_mk] with x hx
          by_cases hxS : x ∈ S₀
          · rw [Set.indicator_of_mem hxS,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨hxS.1, hx ▸ hxS.2⟩ h]
          · rw [Set.indicator_of_notMem hxS, ite_eq_right_iff.mpr]
            intro (hc : x ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ ∧ M₁ / 2 ≤ uExt x)
            exact absurd ⟨hc.1, show M₁ / 2 ≤ huExt_B.mk uExt x by rw [← hx]; exact hc.2⟩ hxS
        have hψ_int1 : IntegrableOn ψVal (openBallOpens (n := n) r₂ : Set _) volume :=
          memLp_one_iff_integrable.mp (Lp.memLp _)
        exact (hψ_int1.norm.const_mul Fcal).mono' (hm1.mul hψ_int1.aestronglyMeasurable)
          (.of_forall fun x ↦ by
            rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            split_ifs <;> simp [Real.norm_of_nonneg hFcal_nn, hFcal_nn])
      · have htop_ne : eLpNormEssSup ψVal
            (volume.restrict (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n)))) ≠ ⊤ := by
          rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
          exact hψ_nn.1.1.eLpNorm_lt_top.ne
        set M_ψ := (eLpNormEssSup ψVal
          (volume.restrict (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))))).toReal
        refine (h_src_top.norm.mul_const M_ψ).mono'
          (h_src_top.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
        filter_upwards [ae_le_eLpNormEssSup (f := ψVal)
          (μ := volume.restrict (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))))]
          with x hx
        rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
        exact ENNReal.toReal_mono htop_ne hx
      · filter_upwards [hψ_nn.2, ae_restrict_of_ae hae_u_le,
          ae_restrict_mem (openBallOpens (n := n) r₂).isOpen.measurableSet] with x hxψ hxu hxB
        refine mul_le_mul_of_nonneg_right ?_ hxψ
        by_cases h1 : x ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ ∧ M₁ / 2 ≤ uExt x
        · have hx_pos_u : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x := by
            by_contra hnot
            have hu0 : uExt x = 0 := by
              rw [huExt_def x, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
            rw [hu0] at h1; linarith [h1.2, hM₁_pos]
          have heq_u : uExt x = u x := by
            rw [huExt_def x, ite_eq_left_iff.mpr fun h ↦ absurd hx_pos_u h]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd hx_pos_u h]
          exact hFcal_le x ⟨hx_pos_u.1, h1.1⟩ (u x) ⟨heq_u ▸ h1.2, hxu ⟨hx_pos_u.1, hxB⟩⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
          by_cases h2 : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
            exact hF_nn x h2.1 (u x) h2.2.le
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
    dsimp only
    convert hint_cmp.trans hkato_ineq

private lemma leOnBoundary_openBall_of_eventually_le {n : ℕ}
    {r_in r₂ : ℝ} (hr_in₂ : r_in < r₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (w₁ w₂ : W1p volume (openBallOpens r₂) 1)
    (hw₁ : W1p.value w₁ =ᵐ[volume.restrict (openBallOpens (n := n) r₂ : Set _)] u₁)
    (hw₂ : W1p.value w₂ =ᵐ[volume.restrict (openBallOpens (n := n) r₂ : Set _)] u₂)
    (h_ann : ∀ᵐ x ∂volume.restrict (openBallOpens (n := n) r₂ : Set _), r_in < ‖x‖ → u₁ x ≤ u₂ x) :
    LeOnBoundary (openBallOpens r₂) u₁ u₂ := by
  have hmem : W1p.posPart (by norm_num) (w₁ - w₂) ∈ w1p0Submodule volume (openBallOpens r₂) 1 := by
    refine W1p.mem_w1p0Submodule_of_isCompact (by norm_num) (isCompact_closedBall 0 r_in)
      (Metric.closedBall_subset_ball hr_in₂) ?_
    rw [W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value (w₁ - w₂)), W1p.value_sub_ae w₁ w₂,
      hw₁, hw₂, h_ann] with x hx1 hx2 h1 h2 hann hxK
    rw [hx1, hx2, Pi.sub_apply, h1, h2]
    have hgt : r_in < ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxK; exact hxK
    exact max_eq_right (sub_nonpos.mpr (hann hgt))
  have hbdry_w := (leOnBoundary_iff_posPart_mem_of_isBounded Metric.isBounded_ball w₁ w₂).mpr hmem
  intro γ hγ hcpt
  obtain ⟨v, hv⟩ := hbdry_w γ hγ hcpt
  refine ⟨v, ?_⟩
  filter_upwards [hv, hw₁, hw₂] with x hxv h1 h2
  rw [hxv, h1, h2]

private lemma lemma_3_3_open_annulus_of_katoExt {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ} (hφ : IsPhiProfile n φ)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hF_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ, 0 ≤ t → 0 ≤ F x t)
    {u uExt : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradExt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    [∀ x, Decidable (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x)]
    (hu : MemLploc Ω (⊤ : ENNReal) u)
    (huExt_def : ∀ x, uExt x =
      if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x then u x else 0)
    (hkato : IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n))) φ
      (fun x _ ↦ if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x then F x (u x) else 0)
      uExt gradExt)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hne₁ : (omegaBall Ω r₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hM₁_pos : 0 < essSupBall Ω u r₁) :
    radialBarrierProfile n φ r₁
      (sInf {y | ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
        (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁),
        ∃ t ∈ Icc (essSupBall Ω u r₁ / 2) (essSupBall Ω u r₂), F x t = y}) r₂ ≤
      essSupBall Ω u r₂ - essSupBall Ω u r₁ := by
  classical
  have hr₂_pos : 0 < r₂ := hr₁.trans hr₁₂
  set M₁ := essSupBall Ω u r₁
  set M₂ := essSupBall Ω u r₂
  have hne₂ : (omegaBall Ω r₂ : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    let ⟨x, hx⟩ := hne₁; ⟨x, hx.1, Metric.ball_subset_ball hr₁₂.le hx.2⟩
  have hM₁₂ : M₁ ≤ M₂ := essSupBall_mono hu hr₂_pos hr₁₂.le hne₁
  set S_F := {y | ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
    (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁),
    ∃ t ∈ Icc (M₁ / 2) M₂, F x t = y}
  set Fcal := sInf S_F
  have hFcal_nn : 0 ≤ Fcal := Real.sInf_nonneg fun y ⟨x, hx, t, ht, hy⟩ ↦
    hy ▸ hF_nn x hx.1 t ((half_pos hM₁_pos).le.trans ht.1)
  have hFcal_le : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
      (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁),
      ∀ t ∈ Icc (M₁ / 2) M₂, Fcal ≤ F x t := fun x hx t ht ↦
    csInf_le ⟨0, fun y ⟨x', hx', t', ht', hy⟩ ↦
      hy ▸ hF_nn x' hx'.1 t' ((half_pos hM₁_pos).le.trans ht'.1)⟩ ⟨x, hx, t, ht, rfl⟩
  let diff : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ uExt x - radialBarrierExt n φ r₁ Fcal x
  set K := essSupBall (openBallOpens r₂) diff r₂
  have hdiff_mem : MemLploc (openBallOpens r₂) (⊤ : ENNReal) diff := by
    intro r _
    have hcont := continuous_radialBarrierExt hφ hr₁ Fcal
    obtain ⟨M_w, hM_w⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).exists_bound_of_continuousOn
        hcont.continuousOn
    refine (hkato.2.1.mono_set le_top r (by positivity)).sub
      (memLp_top_of_bound hcont.aestronglyMeasurable M_w ?_)
    filter_upwards [ae_restrict_mem
      ((omegaBall (n := n) (openBallOpens r₂) r).isOpen.measurableSet)] with x hx
    exact hM_w x (Metric.ball_subset_closedBall hx.2)
  have hM₁_le_K : M₁ ≤ K := by
    dsimp [M₁]
    rw [← essSupBall_openBall_eq_of_katoExt hu hkato.2.1 huExt_def hr₁ hne₁]
    have hω₁_eq : (omegaBall (n := n) (openBallOpens r₁) r₁ : Set (EuclideanSpace ℝ (Fin n))) =
        (openBallOpens (n := n) r₁ : Set (EuclideanSpace ℝ (Fin n))) := by
      ext x; simp [coe_omegaBall, coe_openBallOpens]
    have hω₂_eq : (omegaBall (n := n) (openBallOpens r₂) r₂ : Set (EuclideanSpace ℝ (Fin n))) =
        (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))) := by
      ext x; simp [coe_omegaBall, coe_openBallOpens]
    have hsub₁₂ : (omegaBall (n := n) (openBallOpens r₁) r₁ : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (omegaBall (n := n) (openBallOpens r₂) r₂ : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [hω₁_eq, hω₂_eq]; exact Metric.ball_subset_ball hr₁₂.le
    have hpos₁ : 0 < volume
        (omegaBall (n := n) (openBallOpens r₁) r₁ : Set (EuclideanSpace ℝ (Fin n))) :=
      (omegaBall (openBallOpens r₁) r₁).isOpen.measure_pos volume
        ⟨0, by rw [hω₁_eq]; simp [coe_openBallOpens, hr₁]⟩
    have hup : ∃ M' : ℝ,
        ∀ᵐ x ∂volume.restrict (omegaBall (n := n) (openBallOpens r₂) r₂ : Set _),
          max (diff x) 0 ≤ M' := by
      refine ⟨K, ?_⟩
      filter_upwards [ae_le_essSupBall hdiff_mem hr₂_pos] with x hx
      exact max_le hx (essSupBall_nonneg (Ω := openBallOpens r₂) (u := diff)
        ⟨0, by rw [hω₂_eq]; simp [coe_openBallOpens, hr₂_pos]⟩)
    have hle := TauCeti.PDE.essSupOnReal_mono_subset hsub₁₂ hpos₁ hup
    have hcongr : TauCeti.PDE.essSupOnReal
        (omegaBall (n := n) (openBallOpens r₁) r₁ : Set (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ max (uExt x) 0) =
        TauCeti.PDE.essSupOnReal
          (omegaBall (n := n) (openBallOpens r₁) r₁ : Set (EuclideanSpace ℝ (Fin n)))
          (fun x ↦ max (diff x) 0) := by
      refine TauCeti.PDE.essSupOnReal_congr_ae ?_
      filter_upwards [ae_restrict_mem
        (omegaBall (n := n) (openBallOpens r₁) r₁).isOpen.measurableSet] with x hx
      rw [hω₁_eq, coe_openBallOpens, Metric.mem_ball, dist_zero_right] at hx
      dsimp [diff]; rw [radialBarrierExt_of_norm_le hx.le, sub_zero]
    rw [essSupBall_def, hcongr]; exact hle
  set c_top := radialBarrierProfile n φ r₁ Fcal r₂ + K
  have hM₂_eq_B : M₂ = essSupBall (openBallOpens r₂) uExt r₂ :=
    (essSupBall_openBall_eq_of_katoExt hu hkato.2.1 huExt_def hr₂_pos hne₂).symm
  have hω₂_eq : (omegaBall (n := n) (openBallOpens r₂) r₂ : Set (EuclideanSpace ℝ (Fin n))) =
      (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x; simp [coe_omegaBall, coe_openBallOpens]
  have hvol₂ : volume
      (omegaBall (n := n) (openBallOpens r₂) r₂ : Set (EuclideanSpace ℝ (Fin n))) ≠ 0 := by
    rw [hω₂_eq]
    exact (openBallOpens r₂).isOpen.measure_ne_zero volume ⟨0, by simp [coe_openBallOpens, hr₂_pos]⟩
  have hM₂_le_ctop : M₂ ≤ c_top := by
    rw [hM₂_eq_B]
    refine TauCeti.PDE.essSupOnReal_le_of_ae_le hvol₂ ?_
    filter_upwards [ae_le_essSupBall hdiff_mem hr₂_pos,
      ae_restrict_mem (omegaBall (n := n) (openBallOpens r₂) r₂).isOpen.measurableSet] with x hdx hx
    rw [hω₂_eq, coe_openBallOpens, Metric.mem_ball, dist_zero_right] at hx
    have hw_le := radialBarrierExt_le_of_norm_le hφ hr₁ hr₁₂.le hx.le (Fcal := Fcal)
    dsimp [diff] at hdx
    have hctop_nn : 0 ≤ c_top :=
      add_nonneg (radialBarrierProfile_nonneg hφ hr₁₂.le) (hM₁_pos.le.trans hM₁_le_K)
    exact max_le (by linarith) hctop_nn
  suffices hctop_le : c_top ≤ M₂ by
    dsimp [c_top] at hctop_le; linarith
  by_contra hlt_not
  have hlt : M₂ < c_top := not_le.mp hlt_not
  set ε := min ((c_top - M₂) / 2) (M₁ / 4)
  have hε_pos : 0 < ε := lt_min (half_pos (sub_pos.mpr hlt)) (by positivity)
  have hε_M₁ : ε < M₁ / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hε_ctop : M₂ + ε < c_top := by linarith [min_le_left ((c_top - M₂) / 2) (M₁ / 4)]
  obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.mp
    ((hasDerivAt_radialBarrierProfile hφ hr₁ hr₂_pos (Fcal := Fcal)).continuousAt)
    (c_top - (M₂ + ε)) (sub_pos.mpr hε_ctop)
  set r_in := max r₁ (r₂ - δ / 2)
  have hr_in₂ : r_in < r₂ := max_lt hr₁₂ (by linarith)
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ if x ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ ∧ M₁ / 2 ≤ t then Fcal else 0
  have hρ_mono : ∀ x ∈ (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))),
      Monotone (ρ x) := fun x _ t₁ t₂ ht₁₂ ↦ by
    dsimp [ρ]; split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 ⟨h1.1, h1.2.trans ht₁₂⟩
    · exact hFcal_nn
    · exact le_rfl
  let vTilde : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ radialBarrierExt n φ r₁ Fcal x + (K - ε)
  have hsuper : IsWeakPhiSuperSol (openBallOpens r₂) φ ρ uExt gradExt :=
    isWeakPhiSuperSol_openBall_of_katoExt hF_nn hu huExt_def hkato hr₁ hr₁₂ hM₁_pos
      hFcal_nn hFcal_le
  have hvTilde_sol :=
    isWeakPhiSol_radialBarrierExt_add_const hφ (r₂ := r₂) hr₁ hFcal_nn (K - ε)
  have hsub : IsWeakPhiSubSol (openBallOpens r₂) φ ρ vTilde (radialBarrierGrad n φ r₁ Fcal) := by
    refine ⟨hvTilde_sol.1, hvTilde_sol.2.1, ?_, hvTilde_sol.2.2.2.1, ?_⟩
    · intro r hr
      rw [memLp_one_iff_integrable]
      refine (memLp_one_iff_integrable.mp (hvTilde_sol.2.2.1 r hr)).congr ?_
      filter_upwards [ae_restrict_mem
        ((omegaBall (n := n) (openBallOpens r₂) r).isOpen.measurableSet)] with x hx
      rw [coe_openBallOpens, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right] at hx
      have hvTilde_gt : M₁ / 2 ≤ vTilde x := by
        dsimp [vTilde]; linarith [radialBarrierExt_nonneg hφ r₁ Fcal x]
      dsimp [ρ]
      by_cases h1 : r₁ < ‖x‖
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd
            ⟨⟨Metric.mem_ball.mpr (by simpa [dist_zero_right] using hx.1),
              by simpa [Metric.mem_closedBall, dist_zero_right] using h1⟩, hvTilde_gt⟩ h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun hc ↦
            absurd (by simpa [Metric.mem_closedBall, dist_zero_right] using hc.1.2) h1]
    · intro ψ hψ_nn hint_g
      have heq := hvTilde_sol.2.2.2.2 ψ hψ_nn.1 hint_g
      have hrhs_eq : ∫ x in (openBallOpens (n := n) r₂ : Set _),
          (if r₁ < ‖x‖ then Fcal else 0) *
            W1p.value (ψ : W1p volume (openBallOpens (n := n) r₂) 1) x =
          ∫ x in (openBallOpens (n := n) r₂ : Set _),
            ρ x (vTilde x) *
              W1p.value (ψ : W1p volume (openBallOpens (n := n) r₂) 1) x := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem (openBallOpens (n := n) r₂).isOpen.measurableSet] with x hx
        rw [coe_openBallOpens, Metric.mem_ball, dist_zero_right] at hx
        have hvTilde_gt : M₁ / 2 ≤ vTilde x := by
          dsimp [vTilde]; linarith [radialBarrierExt_nonneg hφ r₁ Fcal x]
        dsimp [ρ]
        by_cases h1 : r₁ < ‖x‖
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd
              ⟨⟨Metric.mem_ball.mpr (by simpa [dist_zero_right] using hx),
                by simpa [Metric.mem_closedBall, dist_zero_right] using h1⟩, hvTilde_gt⟩ h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun hc ↦
              absurd (by simpa [Metric.mem_closedBall, dist_zero_right] using hc.1.2) h1]
      linarith
  have hsub₂ : openBallOpens (n := n) r₂ ≤ omegaBall (openBallOpens (n := n) r₂) r₂ :=
    fun _ hx ↦ ⟨hx, hx⟩
  obtain ⟨w₁', hw₁', hg₁'⟩ := hsuper.1 r₂ hr₂_pos
  obtain ⟨w₂', hw₂', hg₂'⟩ := hsub.1 r₂ hr₂_pos
  let w₁ : W1p volume (openBallOpens (n := n) r₂) 1 := W1p.restrictL hsub₂ w₁'
  let w₂ : W1p volume (openBallOpens (n := n) r₂) 1 := W1p.restrictL hsub₂ w₂'
  have hw₁ : W1p.value w₁ =ᵐ[volume.restrict (openBallOpens (n := n) r₂ : Set _)] uExt := by
    filter_upwards [W1p.value_restrictL_ae hsub₂ w₁',
      ae_restrict_of_ae
        ((ae_restrict_iff'
          (omegaBall (n := n) (openBallOpens (n := n) r₂) r₂).isOpen.measurableSet).mp hw₁'),
      ae_restrict_mem (openBallOpens (n := n) r₂).isOpen.measurableSet] with x h1 h2 hx
    rw [h1, h2 ⟨hx, hx⟩]
  have hg₁ : W1p.gradient w₁ =ᵐ[volume.restrict (openBallOpens (n := n) r₂ : Set _)] gradExt := by
    filter_upwards [W1p.gradient_restrictL_ae hsub₂ w₁',
      ae_restrict_of_ae
        ((ae_restrict_iff'
          (omegaBall (n := n) (openBallOpens (n := n) r₂) r₂).isOpen.measurableSet).mp hg₁'),
      ae_restrict_mem (openBallOpens (n := n) r₂).isOpen.measurableSet] with x h1 h2 hx
    rw [h1, h2 ⟨hx, hx⟩]
  have hw₂ : W1p.value w₂ =ᵐ[volume.restrict (openBallOpens (n := n) r₂ : Set _)] vTilde := by
    filter_upwards [W1p.value_restrictL_ae hsub₂ w₂',
      ae_restrict_of_ae
        ((ae_restrict_iff'
          (omegaBall (n := n) (openBallOpens (n := n) r₂) r₂).isOpen.measurableSet).mp hw₂'),
      ae_restrict_mem (openBallOpens (n := n) r₂).isOpen.measurableSet] with x h1 h2 hx
    rw [h1, h2 ⟨hx, hx⟩]
  have hg₂ : W1p.gradient w₂ =ᵐ[volume.restrict (openBallOpens (n := n) r₂ : Set _)]
      radialBarrierGrad n φ r₁ Fcal := by
    filter_upwards [W1p.gradient_restrictL_ae hsub₂ w₂',
      ae_restrict_of_ae
        ((ae_restrict_iff'
          (omegaBall (n := n) (openBallOpens (n := n) r₂) r₂).isOpen.measurableSet).mp hg₂'),
      ae_restrict_mem (openBallOpens (n := n) r₂).isOpen.measurableSet] with x h1 h2 hx
    rw [h1, h2 ⟨hx, hx⟩]
  have hbdry : LeOnBoundary (openBallOpens r₂) uExt vTilde := by
    refine leOnBoundary_openBall_of_eventually_le hr_in₂ w₁ w₂ hw₁ hw₂ ?_
    have hae_uExt : ∀ᵐ x ∂volume.restrict (openBallOpens (n := n) r₂ : Set _), uExt x ≤ M₂ := by
      have h1 := ae_le_essSupBall (hkato.2.1.mono_set (le_top : openBallOpens r₂ ≤ ⊤)) hr₂_pos
      rw [hω₂_eq, ← hM₂_eq_B] at h1; exact h1
    filter_upwards [hae_uExt,
      ae_restrict_mem (openBallOpens (n := n) r₂).isOpen.measurableSet] with x hxu hxB hrin
    rw [coe_openBallOpens, Metric.mem_ball, dist_zero_right] at hxB
    have hr₁_lt_x : r₁ < ‖x‖ := (le_max_left _ _).trans_lt hrin
    have hdist : dist ‖x‖ r₂ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxB)]
      linarith [le_max_right r₁ (r₂ - δ / 2)]
    have hprof_close := hδ_cont hdist
    rw [Real.dist_eq] at hprof_close
    have hvTilde_ge : M₂ ≤ vTilde x := by
      dsimp [vTilde, c_top] at hprof_close ⊢
      rw [radialBarrierExt_of_lt_norm hr₁_lt_x]
      linarith [(abs_lt.mp hprof_close).1]
    exact hxu.trans hvTilde_ge
  have hφ_ext_cont : Continuous (fun t : ℝ ↦ φ (max t 0)) :=
    hφ.continuousOn_Ici.comp_continuous (continuous_id.max continuous_const)
      fun t ↦ mem_Ici.mpr (le_max_right t 0)
  have hφ_int : ∀ i j : Fin 2,
      IntegrableOn (fun x ↦ φ ‖(if i = 0 then gradExt else radialBarrierGrad n φ r₁ Fcal) x‖ *
        ‖(if j = 0 then gradExt else radialBarrierGrad n φ r₁ Fcal) x‖)
        (openBallOpens (n := n) r₂ : Set _) volume := by
    have h_young : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → φ a * b ≤ φ a * a + φ b * b := fun a b ha hb ↦ by
      rcases le_or_gt b a with hba | hab
      · linarith [mul_le_mul_of_nonneg_left hba (hφ.map_nonneg ha),
          mul_nonneg (hφ.map_nonneg hb) hb]
      · have hφab : φ a ≤ φ b :=
          hφ.strictMonoOn_Ici.monotoneOn (mem_Ici.mpr ha) (mem_Ici.mpr hb) hab.le
        linarith [mul_le_mul_of_nonneg_right hφab hb, mul_nonneg (hφ.map_nonneg ha) ha]
    have hint_g1 : IntegrableOn (fun x ↦ φ ‖gradExt x‖ * ‖gradExt x‖)
        (openBallOpens (n := n) r₂ : Set _) volume := by
      have h0 : IntegrableOn (fun x ↦ φ ‖gradExt x‖ * ‖gradExt x‖)
          (omegaBall (n := n) ⊤ r₂ : Set _) volume :=
        memLp_one_iff_integrable.mp (hkato.2.2.2.1 r₂ hr₂_pos)
      exact h0.mono_set fun _ hx ↦ ⟨Set.mem_univ _, hx⟩
    have hint_g2 : IntegrableOn
        (fun x ↦ φ ‖radialBarrierGrad n φ r₁ Fcal x‖ * ‖radialBarrierGrad n φ r₁ Fcal x‖)
        (openBallOpens (n := n) r₂ : Set _) volume := by
      have h0 : MemLp (fun x ↦ φ ‖radialBarrierGrad n φ r₁ Fcal x‖ *
          ‖radialBarrierGrad n φ r₁ Fcal x‖) 1
          (volume.restrict (omegaBall (n := n) (openBallOpens r₂) r₂ : Set _)) :=
        hvTilde_sol.2.2.2.1 r₂ hr₂_pos
      rw [hω₂_eq] at h0
      exact memLp_one_iff_integrable.mp h0
    have hmeas_g : ∀ k : Fin 2, AEStronglyMeasurable
        (if k = 0 then gradExt else radialBarrierGrad n φ r₁ Fcal)
        (volume.restrict (openBallOpens (n := n) r₂ : Set _)) := fun k ↦ by
      fin_cases k
      · obtain ⟨w, _, hg⟩ := hkato.1 r₂ hr₂_pos
        have hsub' : (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))) ⊆
            (omegaBall (n := n) ⊤ r₂ : Set (EuclideanSpace ℝ (Fin n))) :=
          fun _ hx ↦ ⟨Set.mem_univ _, hx⟩
        exact ((Lp.aestronglyMeasurable (W1p.gradient w)).congr hg).mono_measure
          (Measure.restrict_mono hsub' le_rfl)
      · exact (continuous_radialBarrierGrad hφ hr₁ Fcal).aestronglyMeasurable
    intro i j
    refine ((hint_g1.add hint_g2).add (hint_g1.add hint_g2)).mono' ?_ ?_
    · have hm_i : AEStronglyMeasurable
          (fun x ↦ φ ‖(if i = 0 then gradExt else radialBarrierGrad n φ r₁ Fcal) x‖)
          (volume.restrict (openBallOpens (n := n) r₂ : Set _)) := by
        have heq : (fun x ↦ φ ‖(if i = 0 then gradExt else radialBarrierGrad n φ r₁ Fcal) x‖) =
            fun x ↦ φ (max ‖(if i = 0 then gradExt else radialBarrierGrad n φ r₁ Fcal) x‖ 0) := by
          ext x; rw [max_eq_left (norm_nonneg _)]
        rw [heq]; exact hφ_ext_cont.comp_aestronglyMeasurable (hmeas_g i).norm
      exact hm_i.mul (hmeas_g j).norm
    · filter_upwards with x
      have ha : 0 ≤ ‖(if i = 0 then gradExt else radialBarrierGrad n φ r₁ Fcal) x‖ := norm_nonneg _
      have hb : 0 ≤ ‖(if j = 0 then gradExt else radialBarrierGrad n φ r₁ Fcal) x‖ := norm_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg (hφ.map_nonneg ha) hb)]
      have hterm : ∀ k : Fin 2,
          φ ‖(if k = 0 then gradExt else radialBarrierGrad n φ r₁ Fcal) x‖ *
            ‖(if k = 0 then gradExt else radialBarrierGrad n φ r₁ Fcal) x‖ ≤
          φ ‖gradExt x‖ * ‖gradExt x‖ +
            φ ‖radialBarrierGrad n φ r₁ Fcal x‖ * ‖radialBarrierGrad n φ r₁ Fcal x‖ := fun k ↦ by
        fin_cases k
        · exact le_add_of_nonneg_right (mul_nonneg (hφ.map_nonneg (norm_nonneg _)) (norm_nonneg _))
        · have hne : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by decide
          simp only [hne, ↓reduceIte]
          exact le_add_of_nonneg_left (mul_nonneg (hφ.map_nonneg (norm_nonneg _)) (norm_nonneg _))
      exact (h_young _ _ ha hb).trans (add_le_add (hterm i) (hterm j))
  have hρ_int : ∀ i j : Fin 2,
      IntegrableOn (fun x ↦ ρ x ((if i = 0 then uExt else vTilde) x) *
        (if j = 0 then uExt else vTilde) x) (openBallOpens (n := n) r₂ : Set _) volume := by
    have hint_u1 : IntegrableOn uExt (openBallOpens (n := n) r₂ : Set _) volume := by
      have : IsFiniteMeasure
          (volume.restrict (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n)))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
      have hsub' : (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n))) ⊆
          (omegaBall (n := n) ⊤ r₂ : Set (EuclideanSpace ℝ (Fin n))) :=
        fun _ hx ↦ ⟨Set.mem_univ _, hx⟩
      have hmem_B : MemLp uExt ⊤
          (volume.restrict (openBallOpens (n := n) r₂ : Set (EuclideanSpace ℝ (Fin n)))) :=
        (hkato.2.1 r₂ hr₂_pos).mono_measure (Measure.restrict_mono hsub' le_rfl)
      exact memLp_one_iff_integrable.mp (hmem_B.mono_exponent le_top)
    have hint_u2 : IntegrableOn vTilde (openBallOpens (n := n) r₂ : Set _) volume := by
      have hvTilde_cont : Continuous vTilde :=
        (continuous_radialBarrierExt hφ hr₁ Fcal).add continuous_const
      exact (hvTilde_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r₂)).mono_set
        Metric.ball_subset_closedBall
    have hm_u : ∀ k : Fin 2, AEStronglyMeasurable (if k = 0 then uExt else vTilde)
        (volume.restrict (openBallOpens (n := n) r₂ : Set _)) := fun k ↦ by
      fin_cases k
      · exact hint_u1.aestronglyMeasurable
      · exact hint_u2.aestronglyMeasurable
    intro i j
    refine ((hint_u1.norm.add hint_u2.norm).const_mul Fcal).mono' ?_ ?_
    · let S_i : Set (EuclideanSpace ℝ (Fin n)) :=
        (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁) ∩
          {x | M₁ / 2 ≤ (hm_u i).mk (if i = 0 then uExt else vTilde) x}
      have hS_i : MeasurableSet S_i :=
        (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measurableSet.inter
          ((hm_u i).measurable_mk measurableSet_Ici)
      have hm_ρ : AEStronglyMeasurable (fun x ↦ ρ x ((if i = 0 then uExt else vTilde) x))
          (volume.restrict (openBallOpens (n := n) r₂ : Set _)) := by
        refine (aestronglyMeasurable_const (b := Fcal).indicator hS_i).congr ?_
        filter_upwards [(hm_u i).ae_eq_mk] with x hx
        dsimp [ρ]; by_cases hxS : x ∈ S_i
        · rw [Set.indicator_of_mem hxS, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hxS.1, hx ▸ hxS.2⟩ h]
        · rw [Set.indicator_of_notMem hxS, ite_eq_right_iff.mpr]
          intro (hc : x ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ ∧
            M₁ / 2 ≤ (if i = 0 then uExt else vTilde) x)
          exact absurd ⟨hc.1, show M₁ / 2 ≤ (hm_u i).mk (if i = 0 then uExt else vTilde) x by
            rw [← hx]; exact hc.2⟩ hxS
      exact hm_ρ.mul (hm_u j)
    · filter_upwards with x
      rw [norm_mul]
      have hρ_le : ‖ρ x ((if i = 0 then uExt else vTilde) x)‖ ≤ Fcal := by
        dsimp [ρ]
        by_cases hρc : x ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ ∧
            M₁ / 2 ≤ (if i = 0 then uExt else vTilde) x
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hρc h, abs_of_nonneg hFcal_nn]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hρc, abs_zero]; exact hFcal_nn
      refine mul_le_mul hρ_le ?_ (norm_nonneg _) hFcal_nn
      fin_cases j
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · have hne : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by decide
        simp only [hne, ↓reduceIte]; exact le_add_of_nonneg_left (norm_nonneg _)
  have hcomp := lemma_3_1 Metric.isBounded_ball hφ hρ_mono w₁ w₂ hw₁ hw₂ hg₁ hg₂
    hsuper hsub hbdry hφ_int hρ_int
  have hK_le : K ≤ K - ε := by
    change essSupBall (openBallOpens r₂) diff r₂ ≤ K - ε
    rw [essSupBall_def, hω₂_eq]
    refine TauCeti.PDE.essSupOnReal_le_of_ae_le (by rwa [← hω₂_eq]) ?_
    filter_upwards [hcomp] with x hx
    dsimp [vTilde] at hx
    have hdiff_le : diff x ≤ K - ε := by dsimp [diff]; linarith
    exact max_le hdiff_le (by linarith [hM₁_le_K, hε_M₁])
  linarith


private theorem lemma_3_3_open_annulus {n : ℕ} [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {φ : ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {r₀ σ : ℝ} {f g : ℝ → ℝ}
    (hsys : IsKonkovSystem n Ω φ F r₀ σ f g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsWeakPhiSuperSol Ω φ F u gradU)
    (hbdry : LeOnBoundary Ω u 0)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hne₁ : (omegaBall Ω r₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hM₁_pos : 0 < essSupBall Ω u r₁) :
    radialBarrierProfile n φ r₁
      (sInf {y | ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
        (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁),
        ∃ t ∈ Icc (essSupBall Ω u r₁ / 2) (essSupBall Ω u r₂), F x t = y}) r₂ ≤
      essSupBall Ω u r₂ - essSupBall Ω u r₁ := by
  classical
  have hφ : IsPhiProfile n φ := hsys.2.1
  have hF_nn := hsys.2.2.2.1
  have hsuper_a : IsWeakPhiSuperSol Ω φ (fun x _ ↦ F x (u x)) u gradU :=
    ⟨hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1, hsol.2.2.2.2⟩
  have hkato_raw := lemma_3_2 hφ hsuper_a hbdry
  have huExt_def : ∀ x, katoExtVal Ω u x =
      if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x then u x else 0 := by
    intro x; split_ifs with h
    · exact katoExtVal_of_mem (mem_posSupport_iff.mpr h)
    · exact katoExtVal_of_notMem (fun hm ↦ h (mem_posSupport_iff.mp hm))
  have hkato : IsWeakPhiSuperSol (⊤ : Opens (EuclideanSpace ℝ (Fin n))) φ
      (fun x _ ↦ if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x then F x (u x) else 0)
      (katoExtVal Ω u) (katoExtGrad Ω u gradU) := by
    have hsrc_eq : (fun x (_ : ℝ) ↦ katoExtSource Ω u (fun y ↦ F y (u y)) x) =
        fun x _ ↦ if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧ 0 < u x then F x (u x) else 0 := by
      ext x _; split_ifs with h
      · exact katoExtSource_of_mem (mem_posSupport_iff.mpr h)
      · exact katoExtSource_of_notMem (fun hm ↦ h (mem_posSupport_iff.mp hm))
    rwa [hsrc_eq] at hkato_raw
  exact lemma_3_3_open_annulus_of_katoExt hφ hF_nn hsol.2.1 huExt_def hkato
    hr₁ hr₁₂ hne₁ hM₁_pos

/-- **Lemma 3.3** (`\label{l3.3}`, eqs. `(l3.3.1)`–`(l3.3.2)`, `main.tex:1328-1831`):
if $u$ is a weak solution of $\mathcal{L}_\varphi u \ge F(x, u)$ in $\Omega$ with
$u \le 0$ on $\partial\Omega$ and $M(r_*) > 0$, then there exists $C > 0$ depending only
on $n$, $\varphi$, and $\sigma$ such that for all $r_* \le r_1 < r_2 \le \sigma r_1$,
$M(r_2) - M(r_1) \ge C (r_2 - r_1) \varphi^{-1}((r_2 - r_1) \mathcal{F})$. -/
theorem lemma_3_3 {n : ℕ} [NeZero n] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {φ : ℝ → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {r₀ σ : ℝ} {f g : ℝ → ℝ}
    (hsys : IsKonkovSystem n Ω φ F r₀ σ f g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsWeakPhiSuperSol Ω φ F u gradU)
    (hbdry : LeOnBoundary Ω u 0)
    {rstar : ℝ} (hrstar : r₀ < rstar)
    (hM_pos : 0 < essSupBall Ω u rstar) :
    ∃ C > 0, ∀ {r₁ r₂ : ℝ}, rstar ≤ r₁ → r₁ < r₂ → r₂ ≤ σ * r₁ →
      essSupBall Ω u r₂ ≤ 2 * essSupBall Ω u r₁ →
      C * (r₂ - r₁) * phiInv φ ((r₂ - r₁) *
        sInf {y | ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
          (Metric.ball 0 r₂ \ Metric.ball 0 r₁),
          ∃ t ∈ Icc (essSupBall Ω u r₁ / 2) (essSupBall Ω u r₂), F x t = y}) ≤
        essSupBall Ω u r₂ - essSupBall Ω u r₁ := by
  have hsys' := hsys
  obtain ⟨_, hφ, hφInv, hF_nn, hr₀, hsphere, hσ, _, _, _, _, _, _, _⟩ := hsys
  obtain ⟨C, hC_pos, hprof_lb⟩ := exists_const_mul_le_radialBarrierProfile hφ hφInv hσ
  refine ⟨C, hC_pos, fun {r₁ r₂} hr₁ hr₁₂ hr₂σ _ ↦ ?_⟩
  have hr₁_pos : 0 < r₁ := (hr₀.trans hrstar).trans_le hr₁
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁₂
  have hne_star : (omegaBall Ω rstar : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
    obtain ⟨x, hxΩ, hxs⟩ := hsphere r₀ le_rfl
    rw [Metric.mem_sphere, dist_zero_right] at hxs
    exact ⟨x, hxΩ, by rw [coe_openBallOpens, Metric.mem_ball, dist_zero_right]; linarith⟩
  have hne₁ : (omegaBall Ω r₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    let ⟨x, hx⟩ := hne_star; ⟨x, hx.1, Metric.ball_subset_ball hr₁ hx.2⟩
  have hM₁_pos : 0 < essSupBall Ω u r₁ :=
    hM_pos.trans_le (essSupBall_mono hsol.2.1 hr₁_pos hr₁ hne_star)
  have hM₁₂ : essSupBall Ω u r₁ ≤ essSupBall Ω u r₂ :=
    essSupBall_mono hsol.2.1 hr₂_pos hr₁₂.le hne₁
  set S_half := {y | ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
    (Metric.ball 0 r₂ \ Metric.ball 0 r₁),
    ∃ t ∈ Icc (essSupBall Ω u r₁ / 2) (essSupBall Ω u r₂), F x t = y}
  set S_open := {y | ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
    (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁),
    ∃ t ∈ Icc (essSupBall Ω u r₁ / 2) (essSupBall Ω u r₂), F x t = y}
  have hFcal_half_nn : 0 ≤ sInf S_half := Real.sInf_nonneg fun y ⟨x, hx, t, ht, hy⟩ ↦
    hy ▸ hF_nn x hx.1 t ((half_pos hM₁_pos).le.trans ht.1)
  have hS_open_ne : S_open.Nonempty := by
    obtain ⟨x, hxΩ, hxs⟩ := hsphere ((r₁ + r₂) / 2) (by linarith [hr₀.trans hrstar])
    rw [Metric.mem_sphere, dist_zero_right] at hxs
    refine ⟨F x (essSupBall Ω u r₁), x, ⟨hxΩ, ?_, ?_⟩, essSupBall Ω u r₁,
      ⟨by linarith, hM₁₂⟩, rfl⟩
    · rw [Metric.mem_ball, dist_zero_right]; linarith
    · rw [Metric.mem_closedBall, dist_zero_right, not_le]; linarith
  have hS_sub : S_open ⊆ S_half := fun y ⟨x, hx, t, ht, hy⟩ ↦
    ⟨x, ⟨hx.1, hx.2.1, fun hb ↦ hx.2.2 (Metric.ball_subset_closedBall hb)⟩, t, ht, hy⟩
  have hFcal_le : sInf S_half ≤ sInf S_open :=
    csInf_le_csInf ⟨0, fun y ⟨x, hx, t, ht, hy⟩ ↦
      hy ▸ hF_nn x hx.1 t ((half_pos hM₁_pos).le.trans ht.1)⟩ hS_open_ne hS_sub
  have harg_le : (r₂ - r₁) * sInf S_half ≤ (r₂ - r₁) * sInf S_open :=
    mul_le_mul_of_nonneg_left hFcal_le (sub_nonneg.mpr hr₁₂.le)
  have hφ_le : phiInv φ ((r₂ - r₁) * sInf S_half) ≤ phiInv φ ((r₂ - r₁) * sInf S_open) :=
    (monotoneOn_phiInv hφ)
      (mem_Ici.mpr (mul_nonneg (sub_nonneg.mpr hr₁₂.le) hFcal_half_nn))
      (mem_Ici.mpr ((mul_nonneg (sub_nonneg.mpr hr₁₂.le) hFcal_half_nn).trans harg_le))
      harg_le
  calc C * (r₂ - r₁) * phiInv φ ((r₂ - r₁) * sInf S_half)
      ≤ C * (r₂ - r₁) * phiInv φ ((r₂ - r₁) * sInf S_open) :=
        mul_le_mul_of_nonneg_left hφ_le (mul_nonneg hC_pos.le (sub_nonneg.mpr hr₁₂.le))
    _ ≤ radialBarrierProfile n φ r₁ (sInf S_open) r₂ :=
        hprof_lb hr₁_pos hr₁₂ hr₂σ (hFcal_half_nn.trans hFcal_le)
    _ ≤ essSupBall Ω u r₂ - essSupBall Ω u r₁ :=
        lemma_3_3_open_annulus hsys' hsol hbdry hr₁_pos hr₁₂ hne₁ hM₁_pos

end Lemma33

/-! ### 2. Annular quotient bound (Lemma 3.4, `main.tex:1833-1996`) -/

section Lemma34

/-- **Lemma 3.4** (`\label{l3.4}`, eq. `(l3.4.1)`, `main.tex:1833-1996`):
under the hypotheses of Lemma 3.3, there exists $C > 0$ (independent of $r_1, r_2, r, \tau$)
such that for all $r_* \le r_1 < r_2 \le \sigma r_1$ with $M(r_2) \le 2 M(r_1)$,
all $r \in [\max(r_0, r_2 / \sigma), \sigma r_1]$, and all $\tau \in [M(r_1)/2, 2 M(r_2)]$,
$$\frac{M(r_2) - M(r_1)}{\varphi^{-1}(g(\tau))} \ge
  \frac{C \eta(r_2 - r_1)}{\varphi^{-1}(1 / f(r))}.$$ -/
theorem lemma_3_4 {n : ℕ} [NeZero n] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {φ : ℝ → ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {r₀ σ : ℝ} {f g : ℝ → ℝ}
    (hsys : IsKonkovSystem n Ω φ F r₀ σ f g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsWeakPhiSuperSol Ω φ F u gradU)
    (hbdry : LeOnBoundary Ω u 0)
    {rstar : ℝ} (hrstar : r₀ < rstar)
    (hM_pos : 0 < essSupBall Ω u rstar) :
    ∃ C₀ > 0, ∀ r₁ r₂ : ℝ, rstar ≤ r₁ → r₁ < r₂ → r₂ ≤ σ * r₁ →
      essSupBall Ω u r₂ ≤ 2 * essSupBall Ω u r₁ →
      ∀ r ∈ Icc (max r₀ (r₂ / σ)) (σ * r₁),
      ∀ τ ∈ Icc (essSupBall Ω u r₁ / 2) (2 * essSupBall Ω u r₂),
        C₀ * etaTransform φ (r₂ - r₁) / phiInv φ (1 / f r) ≤
          (essSupBall Ω u r₂ - essSupBall Ω u r₁) / phiInv φ (g τ) := by
  have hsys' := hsys
  obtain ⟨_, hφ, hφInv, hF_nn, hr₀, hsphere, hσ, hf_bound, hf_nn, _, _,
    hg_asm, _, hg_compact⟩ := hsys
  obtain ⟨C₃, hC₃, hprof_lb⟩ := exists_const_mul_le_radialBarrierProfile hφ hφInv hσ
  obtain ⟨_, M_g, _, hMg_le⟩ := hg_compact (1 / 4) 8 (by norm_num) (by norm_num)
  obtain ⟨c_g, hc_g_pos, hg_div⟩ :=
    hg_asm.exists_le_of_div_mem_Icc (a := 1 / 4) (b := 8) (by norm_num) (by norm_num)
      fun t ht ↦ (hMg_le t ht).2
  obtain ⟨c_d, hc_d_pos, _, _, hc_d_bound⟩ :=
    hφInv.exists_dilation_bounds hc_g_pos
  obtain ⟨c_φ, hc_φ⟩ := hφInv
  have hc_φ_pos : 0 < c_φ := hc_φ.const_pos
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  refine ⟨C₃ * c_d * c_φ ^ 2, by positivity,
    fun r₁ r₂ hr₁ hr₁₂ hr₂σ hM_double r hr τ hτ ↦ ?_⟩
  have hr₁_pos : 0 < r₁ := (hr₀.trans hrstar).trans_le hr₁
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁₂
  have hdiff_pos : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  have hne_star : (omegaBall Ω rstar : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
    obtain ⟨x, hxΩ, hxs⟩ := hsphere r₀ le_rfl
    rw [Metric.mem_sphere, dist_zero_right] at hxs
    exact ⟨x, hxΩ, by rw [coe_openBallOpens, Metric.mem_ball, dist_zero_right]; linarith⟩
  have hne₁ : (omegaBall Ω r₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    let ⟨x, hx⟩ := hne_star; ⟨x, hx.1, Metric.ball_subset_ball hr₁ hx.2⟩
  have hM₁_pos : 0 < essSupBall Ω u r₁ :=
    hM_pos.trans_le (essSupBall_mono hsol.2.1 hr₁_pos hr₁ hne_star)
  have hM₁₂ : essSupBall Ω u r₁ ≤ essSupBall Ω u r₂ :=
    essSupBall_mono hsol.2.1 hr₂_pos hr₁₂.le hne₁
  have hr_ge_r₀ : r₀ ≤ r := (max_le_iff.mp hr.1).1
  have hr_pos : 0 < r := hr₀.trans_le hr_ge_r₀
  have hτ_pos : 0 < τ := (half_pos hM₁_pos).trans_le hτ.1
  have hφgτ_pos : 0 < phiInv φ (g τ) := phiInv_pos hφ (hg_asm.pos hτ_pos)
  by_cases hfr0 : f r = 0
  · rw [hfr0, div_zero, phiInv_zero, div_zero]
    exact div_nonneg (sub_nonneg.mpr hM₁₂) hφgτ_pos.le
  have hfr_pos : 0 < f r := lt_of_le_of_ne (hf_nn r hr_ge_r₀) (Ne.symm hfr0)
  set S_open := {y | ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
    (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁),
    ∃ t ∈ Icc (essSupBall Ω u r₁ / 2) (essSupBall Ω u r₂), F x t = y}
  have hS_ne : S_open.Nonempty := by
    obtain ⟨x, hxΩ, hxs⟩ := hsphere ((r₁ + r₂) / 2) (by linarith [hr₀.trans hrstar])
    rw [Metric.mem_sphere, dist_zero_right] at hxs
    refine ⟨F x (essSupBall Ω u r₁), x, ⟨hxΩ, ?_, ?_⟩, essSupBall Ω u r₁,
      ⟨by linarith, hM₁₂⟩, rfl⟩
    · rw [Metric.mem_ball, dist_zero_right]; linarith
    · rw [Metric.mem_closedBall, dist_zero_right, not_le]; linarith
  have hFcal_lb : c_g * f r * g τ ≤ sInf S_open := by
    refine le_csInf hS_ne fun y ⟨x, hx, t, ht, hy⟩ ↦ ?_
    subst hy
    have ht_pos : 0 < t := (half_pos hM₁_pos).trans_le ht.1
    have hx_ann : x ∈ omegaAnnulus Ω r σ := by
      rw [mem_omegaAnnulus_iff]
      refine ⟨hx.1, ?_, ?_⟩
      · have hx2 : ‖x‖ < r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hx.2.1
        have hr2_le : r₂ ≤ σ * r := (div_le_iff₀ hσ_pos).mp (max_le_iff.mp hr.1).2 |>.trans_eq
          (mul_comm r σ)
        exact hx2.trans_le hr2_le
      · have hx1 : r₁ < ‖x‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx.2.2
        have hr_div : r / σ ≤ r₁ := (div_le_iff₀ hσ_pos).mpr (by linarith [hr.2])
        exact hr_div.trans_lt hx1
    have hdiv_mem : τ / t ∈ Icc (1 / 4 : ℝ) 8 := by
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ ht_pos]
        linarith [ht.2, hτ.1]
      · rw [div_le_iff₀ ht_pos]
        linarith [ht.1, hτ.2]
    have hg_step : c_g * g τ ≤ g t := hg_div τ hτ_pos t ht_pos hdiv_mem
    calc c_g * f r * g τ = f r * (c_g * g τ) := by ring
      _ ≤ f r * g t := mul_le_mul_of_nonneg_left hg_step hfr_pos.le
      _ ≤ F x t := hf_bound r hr_ge_r₀ t ht_pos x hx_ann
  have hFcal_nn : 0 ≤ sInf S_open :=
    (mul_nonneg (mul_nonneg hc_g_pos.le hfr_pos.le) (hg_asm.pos hτ_pos).le).trans hFcal_lb
  have h33_open := lemma_3_3_open_annulus hsys' hsol hbdry hr₁_pos hr₁₂ hne₁ hM₁_pos
  have hprof_step := hprof_lb hr₁_pos hr₁₂ hr₂σ hFcal_nn
  set A := (r₂ - r₁) * f r * g τ
  have hA_pos : 0 < A := mul_pos (mul_pos hdiff_pos hfr_pos) (hg_asm.pos hτ_pos)
  have harg_le : c_g * A ≤ (r₂ - r₁) * sInf S_open := by
    have h1 : c_g * A = (r₂ - r₁) * (c_g * f r * g τ) := by dsimp [A]; ring
    rw [h1]; exact mul_le_mul_of_nonneg_left hFcal_lb hdiff_pos.le
  have hφ_mono : phiInv φ (c_g * A) ≤ phiInv φ ((r₂ - r₁) * sInf S_open) :=
    (monotoneOn_phiInv hφ)
      (mem_Ici.mpr (mul_nonneg hc_g_pos.le hA_pos.le))
      (mem_Ici.mpr ((mul_nonneg hc_g_pos.le hA_pos.le).trans harg_le))
      harg_le
  have hdil : c_d * phiInv φ A ≤ phiInv φ (c_g * A) := (hc_d_bound A hA_pos).1
  have h1_inv_pos : 0 < 1 / (r₂ - r₁) := one_div_pos.mpr hdiff_pos
  have h1_fr_pos : 0 < 1 / f r := one_div_pos.mpr hfr_pos
  have hφ_1 : c_φ * phiInv φ (f r * g τ) / phiInv φ (1 / (r₂ - r₁)) ≤ phiInv φ A := by
    have h := hc_φ.div_le_map_mul (mul_pos hfr_pos (hg_asm.pos hτ_pos)) hdiff_pos
    have heq : (f r * g τ) * (r₂ - r₁) = A := by dsimp [A]; ring
    rwa [heq] at h
  have hφ_2 : c_φ * phiInv φ (g τ) / phiInv φ (1 / f r) ≤ phiInv φ (f r * g τ) := by
    have h := hc_φ.div_le_map_mul (hg_asm.pos hτ_pos) hfr_pos
    rwa [mul_comm (g τ) (f r)] at h
  have hφ_eta_pos : 0 < phiInv φ (1 / (r₂ - r₁)) := phiInv_pos hφ h1_inv_pos
  have hφ_fr_pos : 0 < phiInv φ (1 / f r) := phiInv_pos hφ h1_fr_pos
  have hchain :
      (C₃ * c_d * c_φ ^ 2) * etaTransform φ (r₂ - r₁) / phiInv φ (1 / f r) * phiInv φ (g τ) ≤
        essSupBall Ω u r₂ - essSupBall Ω u r₁ := by
    have heta_eq : etaTransform φ (r₂ - r₁) = (r₂ - r₁) / phiInv φ (1 / (r₂ - r₁)) := rfl
    rw [heta_eq]
    have hcomb :
        (C₃ * c_d * c_φ ^ 2) * ((r₂ - r₁) / phiInv φ (1 / (r₂ - r₁))) /
          phiInv φ (1 / f r) * phiInv φ (g τ) =
        C₃ * (r₂ - r₁) * (c_d * (c_φ * (c_φ * phiInv φ (g τ) / phiInv φ (1 / f r)) /
          phiInv φ (1 / (r₂ - r₁)))) := by
      field_simp [hφ_eta_pos.ne', hφ_fr_pos.ne']
    rw [hcomb]
    have hstep1 : c_φ * (c_φ * phiInv φ (g τ) / phiInv φ (1 / f r)) /
        phiInv φ (1 / (r₂ - r₁)) ≤ phiInv φ A :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hφ_2 hc_φ_pos.le)
        hφ_eta_pos.le).trans hφ_1
    have hstep2 : c_d * (c_φ * (c_φ * phiInv φ (g τ) / phiInv φ (1 / f r)) /
        phiInv φ (1 / (r₂ - r₁))) ≤ phiInv φ ((r₂ - r₁) * sInf S_open) :=
      (mul_le_mul_of_nonneg_left hstep1 hc_d_pos.le).trans (hdil.trans hφ_mono)
    exact ((mul_le_mul_of_nonneg_left hstep2 (mul_nonneg hC₃.le hdiff_pos.le)).trans
      hprof_step).trans h33_open
  exact (le_div_iff₀ hφgτ_pos).mpr hchain

end Lemma34

end

end Papers.arxiv_2212_13493
