module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragičević, "Multiscale
   linearization of nonautonomous systems", arXiv:2203.03694, https://arxiv.org/abs/2203.03694,
   DOI: https://doi.org/10.1017/prm.2022.63. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03694.ContinuousEvol

import Papers.arxiv_2203_03694.NonlinearPropagator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Continuous-Time Multiscale Nonautonomous Linearization

Formalization of the continuous-time multiscale linearization theory (Section 3, `\label{THM2}`)
of Lucas Backes and Davor Dragičević, *Multiscale linearization of nonautonomous systems*
(`arXiv:2203.03694`).

Given a continuous linear generator family $A : [0, \infty) \to \mathcal{B}(X)$ and a jointly
continuous nonlinearity $f : [0, \infty) \times X \to X$ on a real Banach space $X$, together
with a finite disjoint measurable multiscale splitting $K = K^s \sqcup K^u \sqcup K^c$,
standing Green-integral assumptions `\eqref{c1}`–`\eqref{c4}`, projected supremum and Lipschitz
bounds `\eqref{c1c}`–`\eqref{c2c}` along $K^s \cup K^u$, and contraction bound
$\sum_{k \in K^s \cup K^u} \lambda_k < 1$:

- `Papers.«arxiv-2203.03694».continuous_multiscale_forward_quasi_conjugacy`: constructs the
  jointly continuous boundedly-deviating forward quasi-conjugacy $H : [0, \infty) \times X \to X$
  sending classical solutions of `\eqref{lde}` to Carathéodory / integral, a.e.-differentiable,
  and mild variation-of-constants solutions of `\eqref{sde1}` (upgrading automatically to
  classical solutions when each $P^k$ for $k \in K^s \cup K^u$ is continuous on $[0, \infty)$).
- `Papers.«arxiv-2203.03694».continuous_multiscale_quasi_conjugacy`: given in addition a global
  nonlinear evolution family $U$ satisfying `IsHalfLineNonlinearEvol A f U`, constructs both $H$
  and a jointly continuous boundedly-deviating backward quasi-conjugacy
  $\bar H : [0, \infty) \times X \to X$ sending classical solutions of `\eqref{sde}` to
  integral, a.e.-differentiable, and (when $P^k$ is continuous for $k \in K^c$) classical
  solutions of `\eqref{sde2}`.
- `Papers.«arxiv-2203.03694».continuous_multiscale_linearization`: when the center component
  vanishes ($K^c = \emptyset$ or $P^k(t) f(t, \cdot) \equiv 0$ on $K^c$), constructs the
  nonlinear evolution family $U$ unconditionally and proves that $H(t, \cdot)$ and
  $\bar H(t, \cdot)$ are mutually inverse homeomorphisms satisfying `\eqref{HH}` and
  `\eqref{213}` and intertwining classical solutions of `\eqref{lde}` and `\eqref{sde}`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

Corresponds to `main.tex`, Section 3, Theorem 2 (`\label{THM2}`,
lines 609–864, including `\eqref{sde1}`, `\eqref{sde2}`, `\eqref{Bound}`, `\eqref{HH}`,
`\eqref{213}`).
-/

public section

namespace Papers.arxiv_2203_03694

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

/-! ### Continuous Green-integral operators -/

section GreenOps

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def contGreenStable {ι : Type*} (A : ℝ → X →L[ℝ] X)
    (P : ι → ℝ → X →L[ℝ] X) (f : ℝ → X → X) (φ : ℝ → ℝ → X → X)
    (k : ι) (t : ℝ) (x : X) : X :=
  ∫ s in (0 : ℝ)..t, halfLineLinearEvol A t s (P k s (f s (φ s t x)))

private noncomputable def contGreenUnstable {ι : Type*} (A : ℝ → X →L[ℝ] X)
    (P : ι → ℝ → X →L[ℝ] X) (f : ℝ → X → X) (φ : ℝ → ℝ → X → X)
    (k : ι) (t : ℝ) (x : X) : X :=
  -∫ s in Ioi t, halfLineLinearEvol A t s (P k s (f s (φ s t x)))

private noncomputable def contGreenTotal {ι : Type*} (A : ℝ → X →L[ℝ] X) (Ks Ku : Finset ι)
    (P : ι → ℝ → X →L[ℝ] X) (f : ℝ → X → X) (φ : ℝ → ℝ → X → X)
    (t : ℝ) (x : X) : X :=
  (∑ k ∈ Ks, contGreenStable A P f φ k t x) + (∑ k ∈ Ku, contGreenUnstable A P f φ k t x)

private lemma contGreenTotal_congr {ι : Type*} (A : ℝ → X →L[ℝ] X) (Ks Ku : Finset ι)
    (P : ι → ℝ → X →L[ℝ] X) (f : ℝ → X → X) {φ₁ φ₂ : ℝ → ℝ → X → X}
    {t : ℝ} (ht : 0 ≤ t) (x : X)
    (hφ : ∀ s : ℝ, 0 ≤ s → φ₁ s t x = φ₂ s t x) :
    contGreenTotal A Ks Ku P f φ₁ t x = contGreenTotal A Ks Ku P f φ₂ t x := by
  have hs : ∀ k ∈ Ks,
      contGreenStable A P f φ₁ k t x = contGreenStable A P f φ₂ k t x := by
    intro k _
    refine intervalIntegral.integral_congr fun s hs_mem ↦ ?_
    rw [uIcc_of_le ht] at hs_mem
    rw [hφ s hs_mem.1]
  have hu : ∀ k ∈ Ku,
      contGreenUnstable A P f φ₁ k t x = contGreenUnstable A P f φ₂ k t x := by
    intro k _
    refine congrArg Neg.neg (setIntegral_congr_fun measurableSet_Ioi fun s hs_mem ↦ ?_)
    rw [hφ s (ht.trans hs_mem.le)]
  simp only [contGreenTotal, Finset.sum_congr rfl hs, Finset.sum_congr rfl hu]

variable [CompleteSpace X]

private lemma norm_evol_proj_apply_le {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {k : ι} (hk : k ∈ Ks ∨ k ∈ Ku) {s : ℝ} (hs : 0 ≤ s) (τ σ : ℝ) (z : X) :
    ‖halfLineLinearEvol A τ s (P k s z)‖ ≤
      ‖halfLineLinearEvol A τ σ‖ * ‖(halfLineLinearEvol A σ s).comp (P k s)‖ * ‖P k s z‖ := by
  have hk' : k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc := hk.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
  have hidem : P k s (P k s z) = P k s z := hmulti.proj_idem_apply hk' hs z
  have hcomp : halfLineLinearEvol A τ s (P k s z) =
      halfLineLinearEvol A τ σ (((halfLineLinearEvol A σ s).comp (P k s)) (P k s z)) := by
    rw [ContinuousLinearMap.comp_apply, hidem, halfLineLinearEvol_comp_apply hA]
  rw [hcomp]
  calc
    ‖halfLineLinearEvol A τ σ (((halfLineLinearEvol A σ s).comp (P k s)) (P k s z))‖
        ≤ ‖halfLineLinearEvol A τ σ‖ *
            ‖((halfLineLinearEvol A σ s).comp (P k s)) (P k s z)‖ :=
          (halfLineLinearEvol A τ σ).le_opNorm _
    _ ≤ ‖halfLineLinearEvol A τ σ‖ *
          (‖(halfLineLinearEvol A σ s).comp (P k s)‖ * ‖P k s z‖) := by
        gcongr; exact ((halfLineLinearEvol A σ s).comp (P k s)).le_opNorm _
    _ = ‖halfLineLinearEvol A τ σ‖ * ‖(halfLineLinearEvol A σ s).comp (P k s)‖ * ‖P k s z‖ := by
        ring

omit [CompleteSpace X] in
private lemma norm_evol_proj_sub_le {ι : Type*} (A : ℝ → X →L[ℝ] X)
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {k : ι} (hk : k ∈ Ks ∨ k ∈ Ku) {s : ℝ} (hs : 0 ≤ s) (τ : ℝ) (z₁ z₂ : X) :
    ‖halfLineLinearEvol A τ s (P k s z₁) - halfLineLinearEvol A τ s (P k s z₂)‖ ≤
      ‖(halfLineLinearEvol A τ s).comp (P k s)‖ * ‖P k s z₁ - P k s z₂‖ := by
  have heq : halfLineLinearEvol A τ s (P k s z₁) - halfLineLinearEvol A τ s (P k s z₂) =
      halfLineLinearEvol A τ s (P k s (P k s z₁ - P k s z₂)) := by
    have hk' : k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc := hk.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
    have hidem := hmulti.proj_idem_apply hk' hs (z₁ - z₂)
    rw [← (halfLineLinearEvol A τ s).map_sub, ← (P k s).map_sub z₁ z₂, hidem]
  rw [heq]
  exact ((halfLineLinearEvol A τ s).comp (P k s)).le_opNorm _

private lemma aestronglyMeasurable_evol_proj_f {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {k : ι} (hk : k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc)
    {u : ℝ → X} (hu : ContinuousOn u (Ici 0)) (τ : ℝ) :
    AEStronglyMeasurable (fun s ↦ halfLineLinearEvol A τ s (P k s (f s (u s))))
      (volume.restrict (Ici 0)) := by
  have hfu : ContinuousOn (fun s ↦ f s (u s)) (Ici 0) :=
    hf_cont.comp (continuousOn_id.prodMk hu) fun _ hs ↦ ⟨hs, mem_univ _⟩
  have hfu_meas : AEStronglyMeasurable (fun s ↦ f s (u s)) (volume.restrict (Ici 0)) :=
    hfu.aestronglyMeasurable measurableSet_Ici
  have hP_meas : AEStronglyMeasurable (P k) (volume.restrict (Ici 0)) :=
    (isContinuousMultiscale_iff.mp hmulti).2.2.2.2.2 k hk
  have hPf_meas :
      AEStronglyMeasurable (fun s ↦ P k s (f s (u s))) (volume.restrict (Ici 0)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := X)).continuous.comp_aestronglyMeasurable
      (hP_meas.prodMk hfu_meas)
  have hT_cont : Continuous (fun s : ℝ ↦ halfLineLinearEvol A τ s) :=
    (continuous_halfLineLinearEvol hA).comp (continuous_const.prodMk continuous_id)
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := X)).continuous.comp_aestronglyMeasurable
    (hT_cont.aestronglyMeasurable.prodMk hPf_meas)

private lemma intervalIntegrable_evol_proj_Ks {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ}
    (hstand : HasContinuousStandingAssumptions A Ks Ku P lam μ ν)
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖P k t (f t x)‖ ≤ ν k t)
    {k : ι} (hk : k ∈ Ks) {u : ℝ → X} (hu : ContinuousOn u (Ici 0))
    (τ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s ↦ halfLineLinearEvol A τ s (P k s (f s (u s)))) volume a b := by
  let T : ℝ := max a b
  have hT : 0 ≤ T := ha.trans (le_max_left a b)
  have hmeas_Ioc : AEStronglyMeasurable
      (fun s ↦ halfLineLinearEvol A τ s (P k s (f s (u s)))) (volume.restrict (Ioc 0 T)) :=
    (aestronglyMeasurable_evol_proj_f hA hf_cont hmulti (Or.inl hk) hu τ).mono_measure
      (Measure.restrict_mono (fun _ hs ↦ (mem_Ioc.mp hs).1.le) le_rfl)
  have hint_nu :
      IntegrableOn (fun s ↦ ‖(halfLineLinearEvol A T s).comp (P k s)‖ * ν k s)
        (Ioc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (((hasContinuousStandingAssumptions_iff.mp hstand).2.1 k hk).1 T hT)
  have hint_T : IntegrableOn
      (fun s ↦ halfLineLinearEvol A τ s (P k s (f s (u s)))) (Ioc 0 T) volume := by
    refine (hint_nu.const_mul ‖halfLineLinearEvol A τ T‖).mono' hmeas_Ioc ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 ≤ s := hs.1.le
    calc
      ‖halfLineLinearEvol A τ s (P k s (f s (u s)))‖
          ≤ ‖halfLineLinearEvol A τ T‖ * ‖(halfLineLinearEvol A T s).comp (P k s)‖ *
              ‖P k s (f s (u s))‖ :=
            norm_evol_proj_apply_le hA hmulti (Or.inl hk) hs0 τ T (f s (u s))
      _ ≤ ‖halfLineLinearEvol A τ T‖ * (‖(halfLineLinearEvol A T s).comp (P k s)‖ * ν k s) := by
          rw [mul_assoc]
          gcongr
          exact hf_bound k (Or.inl hk) s hs0 (u s)
  have h0T : IntervalIntegrable
      (fun s ↦ halfLineLinearEvol A τ s (P k s (f s (u s)))) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hint_T
  refine h0T.mono_set' ?_
  rw [uIoc_of_le hT]
  exact fun s hs ↦ ⟨(le_min ha hb).trans_lt hs.1, hs.2⟩

private lemma integrableOn_Ioi_evol_proj_Ku {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ}
    (hstand : HasContinuousStandingAssumptions A Ks Ku P lam μ ν)
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖P k t (f t x)‖ ≤ ν k t)
    {k : ι} (hk : k ∈ Ku) {u : ℝ → X} (hu : ContinuousOn u (Ici 0))
    (τ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun s ↦ halfLineLinearEvol A τ s (P k s (f s (u s)))) (Ioi a) volume := by
  have hmeas_Ioi0 : AEStronglyMeasurable
      (fun s ↦ halfLineLinearEvol A τ s (P k s (f s (u s)))) (volume.restrict (Ioi 0)) :=
    (aestronglyMeasurable_evol_proj_f hA hf_cont hmulti (Or.inr (Or.inl hk)) hu τ).mono_measure
      (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  have hint_nu :
      IntegrableOn (fun s ↦ ‖(halfLineLinearEvol A 0 s).comp (P k s)‖ * ν k s) (Ioi 0) volume :=
    ((hasContinuousStandingAssumptions_iff.mp hstand).2.2 k hk).1 0 le_rfl
  have hint_Ioi0 : IntegrableOn
      (fun s ↦ halfLineLinearEvol A τ s (P k s (f s (u s)))) (Ioi 0) volume := by
    refine (hint_nu.const_mul ‖halfLineLinearEvol A τ 0‖).mono' hmeas_Ioi0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := hs.le
    calc
      ‖halfLineLinearEvol A τ s (P k s (f s (u s)))‖
          ≤ ‖halfLineLinearEvol A τ 0‖ * ‖(halfLineLinearEvol A 0 s).comp (P k s)‖ *
              ‖P k s (f s (u s))‖ :=
            norm_evol_proj_apply_le hA hmulti (Or.inr hk) hs0 τ 0 (f s (u s))
      _ ≤ ‖halfLineLinearEvol A τ 0‖ * (‖(halfLineLinearEvol A 0 s).comp (P k s)‖ * ν k s) := by
          rw [mul_assoc]
          gcongr
          exact hf_bound k (Or.inr hk) s hs0 (u s)
  exact hint_Ioi0.mono_set fun _ hs ↦ ha.trans_lt hs

private lemma intervalIntegrable_evol_proj_Ku {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ}
    (hstand : HasContinuousStandingAssumptions A Ks Ku P lam μ ν)
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖P k t (f t x)‖ ≤ ν k t)
    {k : ι} (hk : k ∈ Ku) {u : ℝ → X} (hu : ContinuousOn u (Ici 0))
    (τ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s ↦ halfLineLinearEvol A τ s (P k s (f s (u s)))) volume a b := by
  have hint0 := integrableOn_Ioi_evol_proj_Ku hA hf_cont hmulti hstand hf_bound hk hu τ le_rfl
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hint0.mono_set fun _ hs ↦ ha.trans_lt hs.1)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hba).mpr
      (hint0.mono_set fun _ hs ↦ hb.trans_lt hs.1)).symm

private lemma intervalIntegrable_evol_forced_KsKu {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ}
    (hstand : HasContinuousStandingAssumptions A Ks Ku P lam μ ν)
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖P k t (f t x)‖ ≤ ν k t)
    {u : ℝ → X} (hu : ContinuousOn u (Ici 0))
    (τ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s ↦ halfLineLinearEvol A τ s
      ((∑ k ∈ Ks, P k s (f s (u s))) + (∑ k ∈ Ku, P k s (f s (u s))))) volume a b := by
  have hKs : IntervalIntegrable
      (fun s ↦ ∑ k ∈ Ks, halfLineLinearEvol A τ s (P k s (f s (u s)))) volume a b :=
    (IntervalIntegrable.sum Ks fun k hk ↦
      intervalIntegrable_evol_proj_Ks hA hf_cont hmulti hstand hf_bound hk hu τ ha hb).congr
      fun s _ ↦ Finset.sum_apply s Ks _
  have hKu : IntervalIntegrable
      (fun s ↦ ∑ k ∈ Ku, halfLineLinearEvol A τ s (P k s (f s (u s)))) volume a b :=
    (IntervalIntegrable.sum Ku fun k hk ↦
      intervalIntegrable_evol_proj_Ku hA hf_cont hmulti hstand hf_bound hk hu τ ha hb).congr
      fun s _ ↦ Finset.sum_apply s Ku _
  exact (hKs.add hKu).congr fun s _ ↦ by simp only [map_add, map_sum]

private lemma exists_contGreenTotal_bound {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ}
    (hstand : HasContinuousStandingAssumptions A Ks Ku P lam μ ν)
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖P k t (f t x)‖ ≤ ν k t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : ℝ → ℝ → X → X),
      (∀ t : ℝ, 0 ≤ t → ∀ x : X, ContinuousOn (fun s ↦ φ s t x) (Ici 0)) →
      ∀ {t : ℝ}, 0 ≤ t → ∀ x : X, ‖contGreenTotal A Ks Ku P f φ t x‖ ≤ C := by
  classical
  rcases hasContinuousStandingAssumptions_iff.mp hstand with ⟨_, hstandKs, hstandKu⟩
  let Cs : ι → ℝ := fun k ↦
    if hk : k ∈ Ks then max 0 (Classical.choose (hstandKs k hk).2.1) else 0
  let Cu : ι → ℝ := fun k ↦
    if hk : k ∈ Ku then max 0 (Classical.choose (hstandKu k hk).2.1) else 0
  refine ⟨(∑ k ∈ Ks, Cs k) + (∑ k ∈ Ku, Cu k),
    add_nonneg (Finset.sum_nonneg fun k hk ↦ by simp [Cs, hk])
      (Finset.sum_nonneg fun k hk ↦ by simp [Cu, hk]),
    fun φ hφ_cont t ht x ↦ ?_⟩
  have hstab : ∀ k ∈ Ks, ‖contGreenStable A P f φ k t x‖ ≤ Cs k := by
    intro k hk
    have h_int := intervalIntegrable_evol_proj_Ks hA hf_cont hmulti hstand hf_bound hk
      (hφ_cont t ht x) t le_rfl ht
    calc
      ‖contGreenStable A P f φ k t x‖
          ≤ ∫ s in (0 : ℝ)..t, ‖halfLineLinearEvol A t s (P k s (f s (φ s t x)))‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..t, ‖(halfLineLinearEvol A t s).comp (P k s)‖ * ν k s := by
          refine intervalIntegral.integral_mono_on ht h_int.norm ((hstandKs k hk).1 t ht)
            fun s hs ↦ ?_
          have hidem : P k s (P k s (f s (φ s t x))) = P k s (f s (φ s t x)) :=
            hmulti.proj_idem_apply (Or.inl hk) hs.1 _
          have hle : ‖halfLineLinearEvol A t s (P k s (f s (φ s t x)))‖ ≤
              ‖(halfLineLinearEvol A t s).comp (P k s)‖ * ‖P k s (f s (φ s t x))‖ := by
            conv_lhs => rw [← hidem]
            exact ((halfLineLinearEvol A t s).comp (P k s)).le_opNorm _
          exact hle.trans (mul_le_mul_of_nonneg_left (hf_bound k (Or.inl hk) s hs.1 _)
            (norm_nonneg _))
      _ ≤ Classical.choose (hstandKs k hk).2.1 := Classical.choose_spec (hstandKs k hk).2.1 t ht
      _ ≤ Cs k := by simp [Cs, hk]
  have hunstab : ∀ k ∈ Ku, ‖contGreenUnstable A P f φ k t x‖ ≤ Cu k := by
    intro k hk
    have h_int := integrableOn_Ioi_evol_proj_Ku hA hf_cont hmulti hstand hf_bound hk
      (hφ_cont t ht x) t ht
    rw [contGreenUnstable, norm_neg]
    calc
      ‖∫ s in Ioi t, halfLineLinearEvol A t s (P k s (f s (φ s t x)))‖
          ≤ ∫ s in Ioi t, ‖halfLineLinearEvol A t s (P k s (f s (φ s t x)))‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi t, ‖(halfLineLinearEvol A t s).comp (P k s)‖ * ν k s := by
          refine setIntegral_mono_on h_int.norm ((hstandKu k hk).1 t ht) measurableSet_Ioi
            fun s hs ↦ ?_
          have hs0 : 0 ≤ s := ht.trans hs.le
          have hidem : P k s (P k s (f s (φ s t x))) = P k s (f s (φ s t x)) :=
            hmulti.proj_idem_apply (Or.inr (Or.inl hk)) hs0 _
          have hle : ‖halfLineLinearEvol A t s (P k s (f s (φ s t x)))‖ ≤
              ‖(halfLineLinearEvol A t s).comp (P k s)‖ * ‖P k s (f s (φ s t x))‖ := by
            conv_lhs => rw [← hidem]
            exact ((halfLineLinearEvol A t s).comp (P k s)).le_opNorm _
          exact hle.trans (mul_le_mul_of_nonneg_left (hf_bound k (Or.inr hk) s hs0 _)
            (norm_nonneg _))
      _ ≤ Classical.choose (hstandKu k hk).2.1 := Classical.choose_spec (hstandKu k hk).2.1 t ht
      _ ≤ Cu k := by simp [Cu, hk]
  calc
    ‖contGreenTotal A Ks Ku P f φ t x‖
        ≤ ‖∑ k ∈ Ks, contGreenStable A P f φ k t x‖ +
            ‖∑ k ∈ Ku, contGreenUnstable A P f φ k t x‖ := norm_add_le _ _
    _ ≤ (∑ k ∈ Ks, ‖contGreenStable A P f φ k t x‖) +
          (∑ k ∈ Ku, ‖contGreenUnstable A P f φ k t x‖) :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (∑ k ∈ Ks, Cs k) + (∑ k ∈ Ku, Cu k) :=
        add_le_add (Finset.sum_le_sum hstab) (Finset.sum_le_sum hunstab)

private lemma contGreenTotal_sub_norm_le {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ}
    (hstand : HasContinuousStandingAssumptions A Ks Ku P lam μ ν)
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖P k t (f t x)‖ ≤ ν k t)
    (hf_lip : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x y : X, ‖P k t (f t x) - P k t (f t y)‖ ≤ μ k t * ‖x - y‖)
    {φ₁ φ₂ : ℝ → ℝ → X → X}
    (hφ₁_cont : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ContinuousOn (fun s ↦ φ₁ s t x) (Ici 0))
    (hφ₂_cont : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ContinuousOn (fun s ↦ φ₂ s t x) (Ici 0))
    {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : X)
    (hφ : ∀ s : ℝ, 0 ≤ s → ‖φ₁ s t x - φ₂ s t x‖ ≤ M) :
    ‖contGreenTotal A Ks Ku P f φ₁ t x - contGreenTotal A Ks Ku P f φ₂ t x‖ ≤
      ((∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k)) * M := by
  rcases hasContinuousStandingAssumptions_iff.mp hstand with ⟨hstand₁, hstandKs, hstandKu⟩
  have hstab : ∀ k ∈ Ks,
      ‖contGreenStable A P f φ₁ k t x - contGreenStable A P f φ₂ k t x‖ ≤ lam k * M := by
    intro k hk
    have h₁ := intervalIntegrable_evol_proj_Ks hA hf_cont hmulti hstand hf_bound hk
      (hφ₁_cont t ht x) t le_rfl ht
    have h₂ := intervalIntegrable_evol_proj_Ks hA hf_cont hmulti hstand hf_bound hk
      (hφ₂_cont t ht x) t le_rfl ht
    rw [contGreenStable, contGreenStable, ← intervalIntegral.integral_sub h₁ h₂]
    calc
      ‖∫ s in (0 : ℝ)..t, (halfLineLinearEvol A t s (P k s (f s (φ₁ s t x))) -
          halfLineLinearEvol A t s (P k s (f s (φ₂ s t x))))‖
          ≤ ∫ s in (0 : ℝ)..t, ‖halfLineLinearEvol A t s (P k s (f s (φ₁ s t x))) -
              halfLineLinearEvol A t s (P k s (f s (φ₂ s t x)))‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..t, (‖(halfLineLinearEvol A t s).comp (P k s)‖ * μ k s) * M := by
          refine intervalIntegral.integral_mono_on ht (h₁.sub h₂).norm
            (((hstandKs k hk).2.2.1 t ht).mul_const M) fun s hs ↦ ?_
          have hμ_nn : 0 ≤ μ k s := (hstand₁ k (Or.inl hk)).2.2.2.1 s hs.1
          have h1 := norm_evol_proj_sub_le A hmulti (Or.inl hk) hs.1 t
            (f s (φ₁ s t x)) (f s (φ₂ s t x))
          have h2 := (hf_lip k (Or.inl hk) s hs.1 (φ₁ s t x) (φ₂ s t x)).trans
            (mul_le_mul_of_nonneg_left (hφ s hs.1) hμ_nn)
          exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq (by ring))
      _ = (∫ s in (0 : ℝ)..t, ‖(halfLineLinearEvol A t s).comp (P k s)‖ * μ k s) * M :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ lam k * M := mul_le_mul_of_nonneg_right ((hstandKs k hk).2.2.2 t ht) hM
  have hunstab : ∀ k ∈ Ku,
      ‖contGreenUnstable A P f φ₁ k t x - contGreenUnstable A P f φ₂ k t x‖ ≤ lam k * M := by
    intro k hk
    have h₁ := integrableOn_Ioi_evol_proj_Ku hA hf_cont hmulti hstand hf_bound hk
      (hφ₁_cont t ht x) t ht
    have h₂ := integrableOn_Ioi_evol_proj_Ku hA hf_cont hmulti hstand hf_bound hk
      (hφ₂_cont t ht x) t ht
    rw [contGreenUnstable, contGreenUnstable, neg_sub_neg, ← integral_sub h₂ h₁]
    calc
      ‖∫ s in Ioi t, (halfLineLinearEvol A t s (P k s (f s (φ₂ s t x))) -
          halfLineLinearEvol A t s (P k s (f s (φ₁ s t x))))‖
          ≤ ∫ s in Ioi t, ‖halfLineLinearEvol A t s (P k s (f s (φ₂ s t x))) -
              halfLineLinearEvol A t s (P k s (f s (φ₁ s t x)))‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi t, (‖(halfLineLinearEvol A t s).comp (P k s)‖ * μ k s) * M := by
          refine setIntegral_mono_on (h₂.sub h₁).norm
            (((hstandKu k hk).2.2.1 t ht).mul_const M) measurableSet_Ioi fun s hs ↦ ?_
          have hs0 : 0 ≤ s := ht.trans hs.le
          have hμ_nn : 0 ≤ μ k s := (hstand₁ k (Or.inr hk)).2.2.2.1 s hs0
          have h1 := norm_evol_proj_sub_le A hmulti (Or.inr hk) hs0 t
            (f s (φ₂ s t x)) (f s (φ₁ s t x))
          have h2 : ‖P k s (f s (φ₂ s t x)) - P k s (f s (φ₁ s t x))‖ ≤ μ k s * M := by
            have hraw := hf_lip k (Or.inr hk) s hs0 (φ₂ s t x) (φ₁ s t x)
            rw [norm_sub_rev (φ₂ s t x) (φ₁ s t x)] at hraw
            exact hraw.trans (mul_le_mul_of_nonneg_left (hφ s hs0) hμ_nn)
          exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq (by ring))
      _ = (∫ s in Ioi t, ‖(halfLineLinearEvol A t s).comp (P k s)‖ * μ k s) * M :=
          integral_mul_const _ _
      _ ≤ lam k * M := mul_le_mul_of_nonneg_right ((hstandKu k hk).2.2.2 t ht) hM
  have hsplit : contGreenTotal A Ks Ku P f φ₁ t x - contGreenTotal A Ks Ku P f φ₂ t x =
      (∑ k ∈ Ks, (contGreenStable A P f φ₁ k t x - contGreenStable A P f φ₂ k t x)) +
      (∑ k ∈ Ku, (contGreenUnstable A P f φ₁ k t x - contGreenUnstable A P f φ₂ k t x)) := by
    simp only [contGreenTotal, Finset.sum_sub_distrib]
    abel
  rw [hsplit]
  calc
    ‖(∑ k ∈ Ks, (contGreenStable A P f φ₁ k t x - contGreenStable A P f φ₂ k t x)) +
        (∑ k ∈ Ku, (contGreenUnstable A P f φ₁ k t x - contGreenUnstable A P f φ₂ k t x))‖
        ≤ (∑ k ∈ Ks, ‖contGreenStable A P f φ₁ k t x - contGreenStable A P f φ₂ k t x‖) +
            (∑ k ∈ Ku, ‖contGreenUnstable A P f φ₁ k t x - contGreenUnstable A P f φ₂ k t x‖) :=
          (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
    _ ≤ (∑ k ∈ Ks, lam k * M) + (∑ k ∈ Ku, lam k * M) :=
          add_le_add (Finset.sum_le_sum hstab) (Finset.sum_le_sum hunstab)
    _ = ((∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k)) * M := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]

private lemma continuous_contGreenTotal {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ}
    (hstand : HasContinuousStandingAssumptions A Ks Ku P lam μ ν)
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖P k t (f t x)‖ ≤ ν k t)
    {φ : ℝ → ℝ → X → X}
    (hφ_s : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ContinuousOn (fun s ↦ φ s t x) (Ici 0))
    (hφ_joint : ∀ s : ℝ, 0 ≤ s → ContinuousOn (fun p : ℝ × X ↦ φ s p.1 p.2) (Ici 0 ×ˢ univ)) :
    Continuous (fun p : ↥(Ici (0 : ℝ)) × X ↦ contGreenTotal A Ks Ku P f φ p.1.1 p.2) := by
  rcases hasContinuousStandingAssumptions_iff.mp hstand with ⟨hstand₁, hstandKs, hstandKu⟩
  refine continuous_iff_seqContinuous.mpr fun p p₀ hp ↦ ?_
  let t₀ : ℝ := p₀.1.1
  have ht₀ : 0 ≤ t₀ := p₀.1.2
  let x₀ : X := p₀.2
  let t : ℕ → ℝ := fun n ↦ (p n).1.1
  have ht : ∀ n : ℕ, 0 ≤ t n := fun n ↦ (p n).1.2
  let x : ℕ → X := fun n ↦ (p n).2
  have ht_tend : Tendsto t atTop (nhds t₀) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hp
  have hx_tend : Tendsto x atTop (nhds x₀) :=
    continuous_snd.continuousAt.tendsto.comp hp
  let T₀ : ℝ := t₀ + 1
  have hT₀ : 0 ≤ T₀ := by linarith
  have ht₀_lt : t₀ < T₀ := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_tend.eventually (Iio_mem_nhds ht₀_lt))
  rw [← tendsto_add_atTop_iff_nat N]
  let ts : ℕ → ℝ := fun n ↦ t (n + N)
  let xs : ℕ → X := fun n ↦ x (n + N)
  have hts_nn : ∀ n : ℕ, 0 ≤ ts n := fun n ↦ ht (n + N)
  have hts_le : ∀ n : ℕ, ts n ≤ T₀ := fun n ↦ (hN (n + N) (Nat.le_add_left N n)).le
  have hts_tend : Tendsto ts atTop (nhds t₀) := (tendsto_add_atTop_iff_nat N).mpr ht_tend
  have hxs_tend : Tendsto xs atTop (nhds x₀) := (tendsto_add_atTop_iff_nat N).mpr hx_tend
  have hpt_tend : ∀ {k : ι} {s : ℝ}, 0 ≤ s →
      Tendsto (fun n ↦ halfLineLinearEvol A (ts n) s (P k s (f s (φ s (ts n) (xs n)))))
        atTop (nhds (halfLineLinearEvol A t₀ s (P k s (f s (φ s t₀ x₀))))) := by
    intro k s hs
    have hpair_tend : Tendsto (fun n ↦ (ts n, xs n)) atTop (𝓝[Ici 0 ×ˢ univ] (t₀, x₀)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hts_tend.prodMk_nhds hxs_tend, Eventually.of_forall fun n ↦ ⟨hts_nn n, mem_univ _⟩⟩
    have hφ_tend : Tendsto (fun n ↦ φ s (ts n) (xs n)) atTop (nhds (φ s t₀ x₀)) :=
      ((hφ_joint s hs (t₀, x₀) ⟨ht₀, mem_univ _⟩).tendsto).comp hpair_tend
    have hf_pair_tend :
        Tendsto (fun n ↦ (s, φ s (ts n) (xs n))) atTop (𝓝[Ici 0 ×ˢ univ] (s, φ s t₀ x₀)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(tendsto_const_nhds (x := s)).prodMk_nhds hφ_tend,
          Eventually.of_forall fun _ ↦ ⟨hs, mem_univ _⟩⟩
    have hf_tend : Tendsto (fun n ↦ f s (φ s (ts n) (xs n))) atTop (nhds (f s (φ s t₀ x₀))) :=
      ((hf_cont (s, φ s t₀ x₀) ⟨hs, mem_univ _⟩).tendsto).comp hf_pair_tend
    have hPf_tend : Tendsto (fun n ↦ P k s (f s (φ s (ts n) (xs n)))) atTop
        (nhds (P k s (f s (φ s t₀ x₀)))) :=
      (P k s).continuous.continuousAt.tendsto.comp hf_tend
    have hT_tend : Tendsto (fun n ↦ halfLineLinearEvol A (ts n) s) atTop
        (nhds (halfLineLinearEvol A t₀ s)) :=
      ((continuous_halfLineLinearEvol hA).comp
        (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hts_tend
    exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := X)).continuous.continuousAt.tendsto
      ).comp (hT_tend.prodMk_nhds hPf_tend)
  have hKs_tend : ∀ k ∈ Ks,
      Tendsto (fun n ↦ contGreenStable A P f φ k (ts n) (xs n)) atTop
        (nhds (contGreenStable A P f φ k t₀ x₀)) := by
    intro k hk
    let μs : Measure ℝ := volume.restrict (Ioc 0 T₀)
    let Fn : ℕ → ℝ → X := fun n ↦
      (Iic (ts n)).indicator
        (fun r ↦ halfLineLinearEvol A (ts n) r (P k r (f r (φ r (ts n) (xs n)))))
    let F₀ : ℝ → X :=
      (Iic t₀).indicator (fun r ↦ halfLineLinearEvol A t₀ r (P k r (f r (φ r t₀ x₀))))
    have hIoc_eq : ∀ {τ : ℝ}, τ ≤ T₀ → Ioc (0 : ℝ) T₀ ∩ Iic τ = Ioc 0 τ := fun {τ} hτ ↦ by
      ext r; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hτ⟩, h2⟩⟩
    have hEq_n : ∀ n : ℕ, contGreenStable A P f φ k (ts n) (xs n) = ∫ s, Fn n s ∂μs := fun n ↦ by
      rw [contGreenStable, intervalIntegral.integral_of_le (hts_nn n),
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      simp only [Fn, indicator_indicator, hIoc_eq (hts_le n)]
    have hEq_0 : contGreenStable A P f φ k t₀ x₀ = ∫ s, F₀ s ∂μs := by
      rw [contGreenStable, intervalIntegral.integral_of_le ht₀,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      simp only [F₀, indicator_indicator, hIoc_eq ht₀_lt.le]
    have hFn_meas : ∀ n : ℕ, AEStronglyMeasurable (Fn n) μs := fun n ↦
      ((aestronglyMeasurable_evol_proj_f hA hf_cont hmulti (Or.inl hk)
        (hφ_s (ts n) (hts_nn n) (xs n)) (ts n)).mono_measure
        (Measure.restrict_mono (fun _ hs ↦ (mem_Ioc.mp hs).1.le) le_rfl)).indicator
        measurableSet_Iic
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((continuous_halfLineLinearEvol hA).comp
        (continuous_id.prodMk continuous_const)).continuousOn (s := Icc 0 T₀))
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM T₀ ⟨hT₀, le_rfl⟩)
    let bound : ℝ → ℝ := fun s ↦ M * (‖(halfLineLinearEvol A T₀ s).comp (P k s)‖ * ν k s)
    have hbound_int : Integrable bound μs :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀).mp
        ((hstandKs k hk).1 T₀ hT₀)).const_mul M
    have hbound_le : ∀ n : ℕ, ∀ᵐ s ∂μs, ‖Fn n s‖ ≤ bound s := fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 ≤ s := hs.1.le
      have hbd0 : 0 ≤ bound s :=
        mul_nonneg hM_nn (mul_nonneg (norm_nonneg _) ((hstand₁ k (Or.inl hk)).2.2.2.2 s hs0))
      dsimp only [Fn]
      by_cases hst : s ≤ ts n
      · rw [indicator_of_mem (mem_Iic.mpr hst)]
        calc
          ‖halfLineLinearEvol A (ts n) s (P k s (f s (φ s (ts n) (xs n))))‖
              ≤ ‖halfLineLinearEvol A (ts n) T₀‖ * ‖(halfLineLinearEvol A T₀ s).comp (P k s)‖ *
                  ‖P k s (f s (φ s (ts n) (xs n)))‖ :=
                norm_evol_proj_apply_le hA hmulti (Or.inl hk) hs0 (ts n) T₀ _
          _ ≤ M * (‖(halfLineLinearEvol A T₀ s).comp (P k s)‖ * ν k s) := by
              rw [mul_assoc]
              gcongr
              · exact hM (ts n) ⟨hts_nn n, hts_le n⟩
              · exact hf_bound k (Or.inl hk) s hs0 _
      · rw [indicator_of_notMem (mt mem_Iic.mp hst), norm_zero]; exact hbd0
    have hFn_lim : ∀ᵐ s ∂μs, Tendsto (fun n ↦ Fn n s) atTop (nhds (F₀ s)) := by
      have hae_ne : ∀ᵐ s ∂μs, s ≠ t₀ :=
        ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton t₀))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with s hs hs_ne
      rcases lt_or_gt_of_ne hs_ne with hlt | hgt
      · have hev : ∀ᶠ n in atTop, Fn n s =
            halfLineLinearEvol A (ts n) s (P k s (f s (φ s (ts n) (xs n)))) :=
          (hts_tend.eventually (Ioi_mem_nhds hlt)).mono fun n hn ↦ by
            dsimp only [Fn]; exact indicator_of_mem (mem_Iic.mpr hn.le) _
        have hF₀ : F₀ s = halfLineLinearEvol A t₀ s (P k s (f s (φ s t₀ x₀))) := by
          dsimp only [F₀]; exact indicator_of_mem (mem_Iic.mpr hlt.le) _
        rw [hF₀]
        exact (hpt_tend hs.1.le).congr' (hev.mono fun _ h ↦ h.symm)
      · have hev : ∀ᶠ n in atTop, Fn n s = 0 :=
          (hts_tend.eventually (Iio_mem_nhds hgt)).mono fun n hn ↦ by
            dsimp only [Fn]; exact indicator_of_notMem (mt mem_Iic.mp (not_le.mpr hn)) _
        have hF₀ : F₀ s = 0 := by
          dsimp only [F₀]; exact indicator_of_notMem (mt mem_Iic.mp (not_le.mpr hgt)) _
        rw [hF₀]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    simp_rw [hEq_n]; rw [hEq_0]
    exact tendsto_integral_of_dominated_convergence bound hFn_meas hbound_int hbound_le hFn_lim
  have hKu_tend : ∀ k ∈ Ku,
      Tendsto (fun n ↦ contGreenUnstable A P f φ k (ts n) (xs n)) atTop
        (nhds (contGreenUnstable A P f φ k t₀ x₀)) := by
    intro k hk
    let μu : Measure ℝ := volume.restrict (Ioi 0)
    let Gn : ℕ → ℝ → X := fun n ↦
      (Ioi (ts n)).indicator
        (fun r ↦ halfLineLinearEvol A (ts n) r (P k r (f r (φ r (ts n) (xs n)))))
    let G₀ : ℝ → X :=
      (Ioi t₀).indicator (fun r ↦ halfLineLinearEvol A t₀ r (P k r (f r (φ r t₀ x₀))))
    have hEq_n : ∀ n : ℕ, contGreenUnstable A P f φ k (ts n) (xs n) = -∫ s, Gn n s ∂μu := fun n ↦ by
      rw [contGreenUnstable]; congr 1
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      simp only [Gn, indicator_indicator, inter_eq_right.mpr (Ioi_subset_Ioi (hts_nn n))]
    have hEq_0 : contGreenUnstable A P f φ k t₀ x₀ = -∫ s, G₀ s ∂μu := by
      rw [contGreenUnstable]; congr 1
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      simp only [G₀, indicator_indicator, inter_eq_right.mpr (Ioi_subset_Ioi ht₀)]
    have hGn_meas : ∀ n : ℕ, AEStronglyMeasurable (Gn n) μu := fun n ↦
      ((aestronglyMeasurable_evol_proj_f hA hf_cont hmulti (Or.inr (Or.inl hk))
        (hφ_s (ts n) (hts_nn n) (xs n)) (ts n)).mono_measure
        (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)).indicator measurableSet_Ioi
    obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((continuous_halfLineLinearEvol hA).comp
        (continuous_id.prodMk continuous_const)).continuousOn (s := Icc 0 T₀))
    have hM'_nn : 0 ≤ M' := (norm_nonneg _).trans (hM' 0 ⟨le_rfl, hT₀⟩)
    let bound : ℝ → ℝ := fun s ↦ M' * (‖(halfLineLinearEvol A 0 s).comp (P k s)‖ * ν k s)
    have hbound_int : Integrable bound μu := ((hstandKu k hk).1 0 le_rfl).const_mul M'
    have hbound_le : ∀ n : ℕ, ∀ᵐ s ∂μu, ‖Gn n s‖ ≤ bound s := fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 ≤ s := hs.le
      have hbd0 : 0 ≤ bound s :=
        mul_nonneg hM'_nn (mul_nonneg (norm_nonneg _) ((hstand₁ k (Or.inr hk)).2.2.2.2 s hs0))
      dsimp only [Gn]
      by_cases hts : ts n < s
      · rw [indicator_of_mem (mem_Ioi.mpr hts)]
        calc
          ‖halfLineLinearEvol A (ts n) s (P k s (f s (φ s (ts n) (xs n))))‖
              ≤ ‖halfLineLinearEvol A (ts n) 0‖ * ‖(halfLineLinearEvol A 0 s).comp (P k s)‖ *
                  ‖P k s (f s (φ s (ts n) (xs n)))‖ :=
                norm_evol_proj_apply_le hA hmulti (Or.inr hk) hs0 (ts n) 0 _
          _ ≤ M' * (‖(halfLineLinearEvol A 0 s).comp (P k s)‖ * ν k s) := by
              rw [mul_assoc]
              gcongr
              · exact hM' (ts n) ⟨hts_nn n, hts_le n⟩
              · exact hf_bound k (Or.inr hk) s hs0 _
      · rw [indicator_of_notMem (mt mem_Ioi.mp hts), norm_zero]; exact hbd0
    have hGn_lim : ∀ᵐ s ∂μu, Tendsto (fun n ↦ Gn n s) atTop (nhds (G₀ s)) := by
      have hae_ne : ∀ᵐ s ∂μu, s ≠ t₀ :=
        ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton t₀))
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_ne] with s hs hs_ne
      rcases lt_or_gt_of_ne hs_ne with hlt | hgt
      · have hev : ∀ᶠ n in atTop, Gn n s = 0 :=
          (hts_tend.eventually (Ioi_mem_nhds hlt)).mono fun n hn ↦ by
            dsimp only [Gn]; exact indicator_of_notMem (mt mem_Ioi.mp (not_lt.mpr hn.le)) _
        have hG₀ : G₀ s = 0 := by
          dsimp only [G₀]; exact indicator_of_notMem (mt mem_Ioi.mp (not_lt.mpr hlt.le)) _
        rw [hG₀]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      · have hev : ∀ᶠ n in atTop, Gn n s =
            halfLineLinearEvol A (ts n) s (P k s (f s (φ s (ts n) (xs n)))) :=
          (hts_tend.eventually (Iio_mem_nhds hgt)).mono fun n hn ↦ by
            dsimp only [Gn]; exact indicator_of_mem (mem_Ioi.mpr hn) _
        have hG₀ : G₀ s = halfLineLinearEvol A t₀ s (P k s (f s (φ s t₀ x₀))) := by
          dsimp only [G₀]; exact indicator_of_mem (mem_Ioi.mpr hgt) _
        rw [hG₀]
        exact (hpt_tend hs.le).congr' (hev.mono fun _ h ↦ h.symm)
    simp_rw [hEq_n]; rw [hEq_0]
    exact (tendsto_integral_of_dominated_convergence bound hGn_meas hbound_int hbound_le
      hGn_lim).neg
  change Tendsto (fun n ↦ contGreenTotal A Ks Ku P f φ (ts n) (xs n)) atTop
    (nhds (contGreenTotal A Ks Ku P f φ t₀ x₀))
  simp only [contGreenTotal]
  exact (tendsto_finsetSum Ks hKs_tend).add (tendsto_finsetSum Ku hKu_tend)

private lemma contGreenTotal_cocycle {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ}
    (hstand : HasContinuousStandingAssumptions A Ks Ku P lam μ ν)
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖P k t (f t x)‖ ≤ ν k t)
    {E φ : ℝ → ℝ → X → X}
    (hφ_s : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ContinuousOn (fun s ↦ φ s t x) (Ici 0))
    (hφ_cocycle : ∀ r t s : ℝ, 0 ≤ r → 0 ≤ t → 0 ≤ s → ∀ x : X,
      φ r t (E t s x) = φ r s x)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : X) :
    contGreenTotal A Ks Ku P f φ t (E t s x) =
      halfLineLinearEvol A t s (contGreenTotal A Ks Ku P f φ s x) +
        ∫ r in s..t, halfLineLinearEvol A t r
          ((∑ k ∈ Ks, P k r (f r (φ r s x))) + (∑ k ∈ Ku, P k r (f r (φ r s x)))) := by
  have hu_cont : ContinuousOn (fun r ↦ φ r s x) (Ici 0) := hφ_s s hs x
  have hstab : ∀ k ∈ Ks,
      contGreenStable A P f φ k t (E t s x) =
        halfLineLinearEvol A t s (contGreenStable A P f φ k s x) +
          ∫ r in s..t, halfLineLinearEvol A t r (P k r (f r (φ r s x))) := by
    intro k hk
    have h0s :=
      intervalIntegrable_evol_proj_Ks hA hf_cont hmulti hstand hf_bound hk hu_cont t le_rfl hs
    have hst := intervalIntegrable_evol_proj_Ks hA hf_cont hmulti hstand hf_bound hk hu_cont t hs ht
    have h0s' :=
      intervalIntegrable_evol_proj_Ks hA hf_cont hmulti hstand hf_bound hk hu_cont s le_rfl hs
    have hcongr1 : contGreenStable A P f φ k t (E t s x) =
        ∫ r in (0 : ℝ)..t, halfLineLinearEvol A t r (P k r (f r (φ r s x))) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le ht] at hr
      rw [hφ_cocycle r t s hr.1 ht hs x]
    have hcongr2 : ∫ r in (0 : ℝ)..s, halfLineLinearEvol A t r (P k r (f r (φ r s x))) =
        halfLineLinearEvol A t s (contGreenStable A P f φ k s x) := by
      rw [contGreenStable, ← (halfLineLinearEvol A t s).intervalIntegral_comp_comm h0s']
      exact intervalIntegral.integral_congr fun r _ ↦ by rw [halfLineLinearEvol_comp_apply hA]
    rw [hcongr1, ← intervalIntegral.integral_add_adjacent_intervals h0s hst, hcongr2]
  have hunstab : ∀ k ∈ Ku,
      contGreenUnstable A P f φ k t (E t s x) =
        halfLineLinearEvol A t s (contGreenUnstable A P f φ k s x) +
          ∫ r in s..t, halfLineLinearEvol A t r (P k r (f r (φ r s x))) := by
    intro k hk
    have hIs := integrableOn_Ioi_evol_proj_Ku hA hf_cont hmulti hstand hf_bound hk hu_cont t hs
    have hIt := integrableOn_Ioi_evol_proj_Ku hA hf_cont hmulti hstand hf_bound hk hu_cont t ht
    have hIs' := integrableOn_Ioi_evol_proj_Ku hA hf_cont hmulti hstand hf_bound hk hu_cont s hs
    have hcongr1 : contGreenUnstable A P f φ k t (E t s x) =
        -∫ r in Ioi t, halfLineLinearEvol A t r (P k r (f r (φ r s x))) := by
      refine congrArg Neg.neg (setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_)
      rw [hφ_cocycle r t s (ht.trans hr.le) ht hs x]
    have hadd := intervalIntegral.integral_interval_add_Ioi hIs hIt
    have hcongr2 : ∫ r in Ioi s, halfLineLinearEvol A t r (P k r (f r (φ r s x))) =
        halfLineLinearEvol A t s
          (∫ r in Ioi s, halfLineLinearEvol A s r (P k r (f r (φ r s x)))) := by
      rw [← (halfLineLinearEvol A t s).integral_comp_comm hIs']
      exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
        rw [halfLineLinearEvol_comp_apply hA]
    rw [hcongr1, show -∫ r in Ioi t, halfLineLinearEvol A t r (P k r (f r (φ r s x))) =
        -(∫ r in Ioi s, halfLineLinearEvol A t r (P k r (f r (φ r s x)))) +
          ∫ r in s..t, halfLineLinearEvol A t r (P k r (f r (φ r s x))) from
        by rw [← hadd]; abel, hcongr2, ← map_neg, contGreenUnstable]
  have hKs_int : ∀ k ∈ Ks,
      IntervalIntegrable (fun r ↦ halfLineLinearEvol A t r (P k r (f r (φ r s x)))) volume s t :=
    fun k hk ↦ intervalIntegrable_evol_proj_Ks hA hf_cont hmulti hstand hf_bound hk hu_cont t hs ht
  have hKu_int : ∀ k ∈ Ku,
      IntervalIntegrable (fun r ↦ halfLineLinearEvol A t r (P k r (f r (φ r s x)))) volume s t :=
    fun k hk ↦ intervalIntegrable_evol_proj_Ku hA hf_cont hmulti hstand hf_bound hk hu_cont t hs ht
  have htot_eq :
      (∑ k ∈ Ks, ∫ r in s..t, halfLineLinearEvol A t r (P k r (f r (φ r s x)))) +
        (∑ k ∈ Ku, ∫ r in s..t, halfLineLinearEvol A t r (P k r (f r (φ r s x)))) =
        ∫ r in s..t, halfLineLinearEvol A t r
          ((∑ k ∈ Ks, P k r (f r (φ r s x))) + (∑ k ∈ Ku, P k r (f r (φ r s x)))) := by
    rw [← intervalIntegral.integral_finsetSum hKs_int,
      ← intervalIntegral.integral_finsetSum hKu_int,
      ← intervalIntegral.integral_add
        ((IntervalIntegrable.sum Ks hKs_int).congr fun r _ ↦ Finset.sum_apply r Ks _)
        ((IntervalIntegrable.sum Ku hKu_int).congr fun r _ ↦ Finset.sum_apply r Ku _)]
    exact intervalIntegral.integral_congr fun r _ ↦ by simp only [map_add, map_sum]
  rw [contGreenTotal, Finset.sum_congr rfl hstab, Finset.sum_congr rfl hunstab,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← map_sum (halfLineLinearEvol A t s),
    ← map_sum (halfLineLinearEvol A t s), add_add_add_comm, ← map_add (halfLineLinearEvol A t s),
    htot_eq]
  rfl

end GreenOps

/-! ### Fixed-point construction for the forward quasi-conjugacy -/

section FixedPoint

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma exists_fixed_contGreenTotal {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ}
    (hstand : HasContinuousStandingAssumptions A Ks Ku P lam μ ν)
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖P k t (f t x)‖ ≤ ν k t)
    (hf_lip : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x y : X, ‖P k t (f t x) - P k t (f t y)‖ ≤ μ k t * ‖x - y‖)
    (hcontr : (∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k) < 1) :
    ∃ (h_fp : ℝ → X → X) (C₀ : ℝ),
      0 ≤ C₀ ∧
      Continuous (fun p : ℝ × X ↦ h_fp p.1 p.2) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖h_fp t x‖ ≤ C₀) ∧
      (∀ (φ : ℝ → ℝ → X → X),
        (∀ t : ℝ, 0 ≤ t → ∀ x : X, ContinuousOn (fun s ↦ φ s t x) (Ici 0)) →
        ∀ {t : ℝ}, 0 ≤ t → ∀ x : X, ‖contGreenTotal A Ks Ku P f φ t x‖ ≤ C₀) ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ x : X,
        h_fp t x = contGreenTotal A Ks Ku P f
          (fun s r y ↦ halfLineLinearEvol A s r y + h_fp s (halfLineLinearEvol A s r y)) t x) := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_contGreenTotal_bound hA hf_cont hmulti hstand hf_bound
  let Y := ↥(Ici (0 : ℝ)) × X →ᵇ X
  let φ_of : Y → ℝ → ℝ → X → X := fun h s t x ↦
    halfLineLinearEvol A s t x + h (⟨max 0 s, le_max_left 0 s⟩, halfLineLinearEvol A s t x)
  have hφ_of_s : ∀ (h : Y) (t : ℝ), 0 ≤ t → ∀ x : X,
      ContinuousOn (fun s ↦ φ_of h s t x) (Ici 0) := by
    intro h t _ x
    have hT : Continuous (fun s : ℝ ↦ halfLineLinearEvol A s t x) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := X)).continuous.comp
        (((continuous_halfLineLinearEvol hA).comp
          (continuous_id.prodMk continuous_const)).prodMk continuous_const)
    have hclamp : Continuous (fun s : ℝ ↦ (⟨max 0 s, le_max_left 0 s⟩ : ↥(Ici (0 : ℝ)))) :=
      Continuous.subtype_mk (continuous_const.max continuous_id) _
    exact (hT.add (h.continuous.comp (hclamp.prodMk hT))).continuousOn
  have hφ_of_joint : ∀ (h : Y) (s : ℝ), 0 ≤ s →
      ContinuousOn (fun p : ℝ × X ↦ φ_of h s p.1 p.2) (Ici 0 ×ˢ univ) := by
    intro h s _
    have hT : Continuous (fun p : ℝ × X ↦ halfLineLinearEvol A s p.1 p.2) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := X)).continuous.comp
        (((continuous_halfLineLinearEvol hA).comp
          (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
    exact (hT.add (h.continuous.comp (continuous_const.prodMk hT))).continuousOn
  let T : Y → Y := fun h ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : ↥(Ici (0 : ℝ)) × X ↦ contGreenTotal A Ks Ku P f (φ_of h) p.1.1 p.2)
      (continuous_contGreenTotal hA hf_cont hmulti hstand hf_bound
        (hφ_of_s h) (hφ_of_joint h))
      C₀ (fun p ↦ hC₀ (φ_of h) (hφ_of_s h) p.1.2 p.2)
  have hT_apply : ∀ (h : Y) (t : ℝ) (ht : 0 ≤ t) (x : X),
      T h (⟨t, ht⟩, x) = contGreenTotal A Ks Ku P f (φ_of h) t x :=
    fun _ _ _ _ ↦ rfl
  let Ksum : ℝ := (∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k)
  have hKsum_nn : 0 ≤ Ksum := by
    rcases hasContinuousStandingAssumptions_iff.mp hstand with ⟨hstand₁, -, -⟩
    exact add_nonneg
      (Finset.sum_nonneg fun k hk ↦ (hstand₁ k (Or.inl hk)).1.le)
      (Finset.sum_nonneg fun k hk ↦ (hstand₁ k (Or.inr hk)).1.le)
  let Knn : NNReal := ⟨Ksum, hKsum_nn⟩
  have : Nonempty (↥(Ici (0 : ℝ)) × X) := ⟨(⟨0, le_rfl⟩, 0)⟩
  have hT_lip : LipschitzWith Knn T := by
    refine LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_
    have hbound : 0 ≤ (Knn : ℝ) * dist h₁ h₂ := mul_nonneg hKsum_nn dist_nonneg
    rw [BoundedContinuousFunction.dist_le hbound]
    rintro ⟨⟨t, ht⟩, x⟩
    rw [dist_eq_norm, hT_apply h₁ t ht x, hT_apply h₂ t ht x]
    refine contGreenTotal_sub_norm_le hA hf_cont hmulti hstand hf_bound hf_lip
      (hφ_of_s h₁) (hφ_of_s h₂) dist_nonneg ht x fun s _ ↦ ?_
    dsimp only [φ_of]
    rw [add_sub_add_left_eq_sub, ← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  have hT_contr : ContractingWith Knn T := ⟨by exact_mod_cast hcontr, hT_lip⟩
  let h_fp : Y := hT_contr.fixedPoint T
  have hh_fixed : T h_fp = h_fp := hT_contr.fixedPoint_isFixedPt
  let h_ext : ℝ → X → X := fun t x ↦ h_fp (⟨max 0 t, le_max_left 0 t⟩, x)
  have hh_ext_cont : Continuous (fun p : ℝ × X ↦ h_ext p.1 p.2) :=
    h_fp.continuous.comp
      ((Continuous.subtype_mk (continuous_const.max continuous_fst) _).prodMk continuous_snd)
  have hh_ext_eq_sub : ∀ {t : ℝ} (ht : 0 ≤ t) (x : X), h_ext t x = h_fp (⟨t, ht⟩, x) := by
    intro t ht x
    dsimp only [h_ext]
    congr 2
    exact Subtype.ext (max_eq_right ht)
  refine ⟨h_ext, C₀, hC₀_nn, hh_ext_cont, ?_, hC₀, ?_⟩
  · intro t ht x
    rw [hh_ext_eq_sub ht x, ← hh_fixed, hT_apply h_fp t ht x]
    exact hC₀ (φ_of h_fp) (hφ_of_s h_fp) ht x
  · intro t ht x
    rw [hh_ext_eq_sub ht x, ← hh_fixed, hT_apply h_fp t ht x]

end FixedPoint

/-! ### Multiscale quasi-conjugacy and center-zero linearization theorems -/

section MainTheorems

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma forward_quasi_conjugacy_of_fixed {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ}
    (hstand : HasContinuousStandingAssumptions A Ks Ku P lam μ ν)
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖P k t (f t x)‖ ≤ ν k t)
    {h_fp : ℝ → X → X} {C₀ : ℝ}
    (hh_cont : Continuous (fun p : ℝ × X ↦ h_fp p.1 p.2))
    (hh_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖h_fp t x‖ ≤ C₀)
    (hh_eq : ∀ {t : ℝ}, 0 ≤ t → ∀ x : X,
      h_fp t x = contGreenTotal A Ks Ku P f
        (fun s r y ↦ halfLineLinearEvol A s r y + h_fp s (halfLineLinearEvol A s r y)) t x) :
    let H : ℝ → X → X := fun t x ↦ x + h_fp t x
    ContinuousOn (fun p : ℝ × X ↦ H p.1 p.2) (Ici 0 ×ˢ univ) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖H t x - x‖ ≤ C) ∧
      (∀ x : ℝ → X, IsHalfLineLinearSol A x →
        IsHalfLineForcedIntegralSol A
          (fun t ↦ (∑ k ∈ Ks, P k t (f t (H t (x t)))) + (∑ k ∈ Ku, P k t (f t (H t (x t)))))
          (fun t ↦ H t (x t))) ∧
      (∀ x : ℝ → X, IsHalfLineLinearSol A x →
        ∀ᵐ t ∂(volume.restrict (Ici 0)),
          HasDerivAt (fun τ ↦ H τ (x τ))
            (A t (H t (x t)) +
              ((∑ k ∈ Ks, P k t (f t (H t (x t)))) + (∑ k ∈ Ku, P k t (f t (H t (x t))))))
            t) ∧
      ((∀ k, k ∈ Ks ∨ k ∈ Ku → ContinuousOn (P k) (Ici 0)) →
        ∀ x : ℝ → X, IsHalfLineLinearSol A x →
          IsHalfLineForcedSol A
            (fun t ↦ (∑ k ∈ Ks, P k t (f t (H t (x t)))) + (∑ k ∈ Ku, P k t (f t (H t (x t)))))
            (fun t ↦ H t (x t))) ∧
      (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x : X,
        H t (halfLineLinearEvol A t s x) = halfLineLinearEvol A t s (H s x) +
          ∫ r in s..t, halfLineLinearEvol A t r
            ((∑ k ∈ Ks, P k r (f r (H r (halfLineLinearEvol A r s x)))) +
              (∑ k ∈ Ku, P k r (f r (H r (halfLineLinearEvol A r s x)))))) := by
  intro H
  have hH_cont : Continuous (fun p : ℝ × X ↦ H p.1 p.2) := continuous_snd.add hh_cont
  have hH_contOn : ContinuousOn (fun p : ℝ × X ↦ H p.1 p.2) (Ici 0 ×ˢ univ) := hH_cont.continuousOn
  have hH_bd : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖H t x - x‖ ≤ C := by
    refine ⟨C₀, fun t ht x ↦ ?_⟩
    simpa [H] using hh_bd t ht x
  let φ : ℝ → ℝ → X → X := fun r s x ↦ H r (halfLineLinearEvol A r s x)
  have hφ_s : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ContinuousOn (fun s ↦ φ s t x) (Ici 0) := by
    intro t _ x
    have hT : Continuous (fun s : ℝ ↦ halfLineLinearEvol A s t x) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := X)).continuous.comp
        (((continuous_halfLineLinearEvol hA).comp
          (continuous_id.prodMk continuous_const)).prodMk continuous_const)
    exact (hH_cont.comp (continuous_id.prodMk hT)).continuousOn
  have hφ_cocycle : ∀ r t s : ℝ, 0 ≤ r → 0 ≤ t → 0 ≤ s → ∀ x : X,
      φ r t (halfLineLinearEvol A t s x) = φ r s x := fun r t s _ _ _ x ↦ by
    simp only [φ, halfLineLinearEvol_comp_apply hA]
  have hH_cocycle : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x : X,
      H t (halfLineLinearEvol A t s x) = halfLineLinearEvol A t s (H s x) +
        ∫ r in s..t, halfLineLinearEvol A t r
          ((∑ k ∈ Ks, P k r (f r (H r (halfLineLinearEvol A r s x)))) +
            (∑ k ∈ Ku, P k r (f r (H r (halfLineLinearEvol A r s x))))) := by
    intro t s ht hs x
    have hgreen := contGreenTotal_cocycle hA hf_cont hmulti hstand hf_bound
      (E := fun t s x ↦ halfLineLinearEvol A t s x) hφ_s hφ_cocycle ht hs x
    rw [← hh_eq ht (halfLineLinearEvol A t s x), ← hh_eq hs x] at hgreen
    dsimp only [H]
    rw [hgreen, map_add]
    abel
  have hmild : ∀ x : ℝ → X, IsHalfLineLinearSol A x →
      IsHalfLineForcedMildSol A
        (fun t ↦ (∑ k ∈ Ks, P k t (f t (H t (x t)))) + (∑ k ∈ Ku, P k t (f t (H t (x t)))))
        (fun t ↦ H t (x t)) := by
    intro x hx
    have hx_cont : ContinuousOn x (Ici 0) :=
      fun t ht ↦ (isHalfLineLinearSol_iff.mp hx t ht).continuousWithinAt
    have hy_cont : ContinuousOn (fun t ↦ H t (x t)) (Ici 0) :=
      hH_contOn.comp (continuousOn_id.prodMk hx_cont) fun _ ht ↦ ⟨ht, mem_univ _⟩
    rw [isHalfLineForcedMildSol_iff]
    refine ⟨hy_cont, fun t s ht hs ↦ ⟨?_, ?_⟩⟩
    · exact intervalIntegrable_evol_forced_KsKu hA hf_cont hmulti hstand hf_bound hy_cont t hs ht
    · have hxs : ∀ r : ℝ, 0 ≤ r → x r = halfLineLinearEvol A r s (x s) :=
        fun r hr ↦ hx.eq_evol hA hr hs
      have hcongr :
          ∫ r in s..t, halfLineLinearEvol A t r
            ((∑ k ∈ Ks, P k r (f r (H r (halfLineLinearEvol A r s (x s))))) +
              (∑ k ∈ Ku, P k r (f r (H r (halfLineLinearEvol A r s (x s)))))) =
          ∫ r in s..t, halfLineLinearEvol A t r
            ((∑ k ∈ Ks, P k r (f r (H r (x r)))) +
              (∑ k ∈ Ku, P k r (f r (H r (x r))))) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        have hr0 : 0 ≤ r := (le_min hs ht).trans hr.1
        rw [← hxs r hr0]
      have hcoc := hH_cocycle t s ht hs (x s)
      rw [← hxs t ht, hcongr] at hcoc
      exact hcoc
  refine ⟨hH_contOn, hH_bd,
    fun x hx ↦ (hmild x hx).isHalfLineForcedIntegralSol hA,
    fun x hx ↦ (hmild x hx).ae_hasDerivAt hA, ?_, hH_cocycle⟩
  intro hP_cont x hx
  have hx_cont : ContinuousOn x (Ici 0) :=
    fun t ht ↦ (isHalfLineLinearSol_iff.mp hx t ht).continuousWithinAt
  have hy_cont : ContinuousOn (fun t ↦ H t (x t)) (Ici 0) :=
    hH_contOn.comp (continuousOn_id.prodMk hx_cont) fun _ ht ↦ ⟨ht, mem_univ _⟩
  have hf_y_cont : ContinuousOn (fun t ↦ f t (H t (x t))) (Ici 0) :=
    hf_cont.comp (continuousOn_id.prodMk hy_cont) fun _ ht ↦ ⟨ht, mem_univ _⟩
  have hg_cont : ContinuousOn
      (fun t ↦ (∑ k ∈ Ks, P k t (f t (H t (x t)))) + (∑ k ∈ Ku, P k t (f t (H t (x t)))))
      (Ici 0) :=
    (continuousOn_finsetSum Ks fun k hk ↦ (hP_cont k (Or.inl hk)).clm_apply hf_y_cont).add
      (continuousOn_finsetSum Ku fun k hk ↦ (hP_cont k (Or.inr hk)).clm_apply hf_y_cont)
  exact (hmild x hx).isHalfLineForcedSol_of_continuousOn hA hg_cont

private lemma barH_cocycle_and_quasi_conjugacy {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ}
    (hstand : HasContinuousStandingAssumptions A Ks Ku P lam μ ν)
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖P k t (f t x)‖ ≤ ν k t)
    {U : ℝ → ℝ → X → X} (hU : IsHalfLineNonlinearEvol A f U) :
    let barH : ℝ → X → X := fun t x ↦ x - contGreenTotal A Ks Ku P f U t x
    ContinuousOn (fun p : ℝ × X ↦ barH p.1 p.2) (Ici 0 ×ˢ univ) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖barH t x - x‖ ≤ C) ∧
      (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x : X,
        barH t (U t s x) = halfLineLinearEvol A t s (barH s x) +
          ∫ r in s..t, halfLineLinearEvol A t r (∑ k ∈ Kc, P k r (f r (U r s x)))) ∧
      (∀ y : ℝ → X, IsHalfLineNonlinearSol A f y →
        IsHalfLineForcedIntegralSol A (fun t ↦ ∑ k ∈ Kc, P k t (f t (y t)))
          (fun t ↦ barH t (y t))) ∧
      (∀ y : ℝ → X, IsHalfLineNonlinearSol A f y →
        ∀ᵐ t ∂(volume.restrict (Ici 0)),
          HasDerivAt (fun τ ↦ barH τ (y τ))
            (A t (barH t (y t)) + ∑ k ∈ Kc, P k t (f t (y t))) t) ∧
      ((∀ k ∈ Kc, ContinuousOn (P k) (Ici 0)) →
        ∀ y : ℝ → X, IsHalfLineNonlinearSol A f y →
          IsHalfLineForcedSol A (fun t ↦ ∑ k ∈ Kc, P k t (f t (y t)))
            (fun t ↦ barH t (y t))) := by
  intro barH
  rcases isHalfLineNonlinearEvol_iff.mp hU with ⟨hU_diag, hU_coc, hU_joint, hU_sol, hU_uniq⟩
  obtain ⟨C₀, _, hC₀⟩ := exists_contGreenTotal_bound hA hf_cont hmulti hstand hf_bound
  have hU_s : ∀ t : ℝ, 0 ≤ t → ∀ x : X, ContinuousOn (fun s ↦ U s t x) (Ici 0) :=
    fun t ht x s hs ↦ ((isHalfLineNonlinearSol_iff.mp (hU_sol t ht x)) s hs).continuousWithinAt
  have hG_cont : ContinuousOn (fun p : ℝ × X ↦ contGreenTotal A Ks Ku P f U p.1 p.2)
      (Ici 0 ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_contGreenTotal hA hf_cont hmulti hstand hf_bound hU_s hU_joint).comp
      ((Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) (fun x ↦ x.2.1)).prodMk
        (continuous_snd.comp continuous_subtype_val))
  have hbarH_contOn : ContinuousOn (fun p : ℝ × X ↦ barH p.1 p.2) (Ici 0 ×ˢ univ) :=
    continuousOn_snd.sub hG_cont
  have hbarH_bd : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖barH t x - x‖ ≤ C := by
    refine ⟨C₀, fun t ht x ↦ ?_⟩
    change ‖x - contGreenTotal A Ks Ku P f U t x - x‖ ≤ C₀
    rw [sub_sub_cancel_left, norm_neg]
    exact hC₀ U hU_s ht x
  have hbarH_cocycle : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x : X,
      barH t (U t s x) = halfLineLinearEvol A t s (barH s x) +
        ∫ r in s..t, halfLineLinearEvol A t r (∑ k ∈ Kc, P k r (f r (U r s x))) := by
    intro t s ht hs x
    have hgreen := contGreenTotal_cocycle hA hf_cont hmulti hstand hf_bound
      (E := U) hU_s hU_coc ht hs x
    have hU_forced : IsHalfLineForcedSol A (fun r ↦ f r (U r s x)) (fun r ↦ U r s x) :=
      isHalfLineForcedSol_iff.mpr (isHalfLineNonlinearSol_iff.mp (hU_sol s hs x))
    have hU_cont : ContinuousOn (fun r ↦ U r s x) (Ici 0) := hU_s s hs x
    have hfU_cont : ContinuousOn (fun r ↦ f r (U r s x)) (Ici 0) :=
      hf_cont.comp (continuousOn_id.prodMk hU_cont) fun _ hr ↦ ⟨hr, mem_univ _⟩
    have hfU_int : ∀ τ : ℝ, 0 ≤ τ →
        IntervalIntegrable (fun r ↦ f r (U r s x)) volume 0 τ :=
      fun τ hτ ↦ (hfU_cont.mono (fun _ hr ↦ (uIcc_of_le hτ ▸ hr).1)).intervalIntegrable
    have hU_mild := (isHalfLineForcedMildSol_iff.mp
      (hU_forced.isHalfLineForcedMildSol hA hfU_int)).2 t s ht hs
    have hU_eq : U t s x = halfLineLinearEvol A t s x +
        ∫ r in s..t, halfLineLinearEvol A t r (f r (U r s x)) := by
      simpa only [hU_diag s hs x] using hU_mild.2
    have hKsKu_int := intervalIntegrable_evol_forced_KsKu hA hf_cont hmulti hstand hf_bound
      hU_cont t hs ht
    have hsub_int :
        (∫ r in s..t, halfLineLinearEvol A t r (f r (U r s x))) -
          (∫ r in s..t, halfLineLinearEvol A t r
            ((∑ k ∈ Ks, P k r (f r (U r s x))) + (∑ k ∈ Ku, P k r (f r (U r s x))))) =
        ∫ r in s..t, halfLineLinearEvol A t r (∑ k ∈ Kc, P k r (f r (U r s x))) := by
      rw [← intervalIntegral.integral_sub hU_mild.1 hKsKu_int]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hr0 : 0 ≤ r := (le_min hs ht).trans hr.1
      have hid := DFunLike.congr_fun
        ((isContinuousMultiscale_iff.mp hmulti).2.2.2.1 r hr0) (f r (U r s x))
      simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.id_apply] at hid
      rw [← map_sub, eq_sub_of_add_eq' hid]
    dsimp only [barH]
    rw [hgreen, hU_eq, map_sub]
    calc
      halfLineLinearEvol A t s x + (∫ r in s..t, halfLineLinearEvol A t r (f r (U r s x))) -
          (halfLineLinearEvol A t s (contGreenTotal A Ks Ku P f U s x) +
            ∫ r in s..t, halfLineLinearEvol A t r
              ((∑ k ∈ Ks, P k r (f r (U r s x))) + (∑ k ∈ Ku, P k r (f r (U r s x)))))
          = (halfLineLinearEvol A t s x -
              halfLineLinearEvol A t s (contGreenTotal A Ks Ku P f U s x)) +
            ((∫ r in s..t, halfLineLinearEvol A t r (f r (U r s x))) -
              ∫ r in s..t, halfLineLinearEvol A t r
                ((∑ k ∈ Ks, P k r (f r (U r s x))) + (∑ k ∈ Ku, P k r (f r (U r s x))))) := by
          abel
      _ = halfLineLinearEvol A t s x -
            halfLineLinearEvol A t s (contGreenTotal A Ks Ku P f U s x) +
            ∫ r in s..t, halfLineLinearEvol A t r (∑ k ∈ Kc, P k r (f r (U r s x))) := by
          rw [hsub_int]
  have hmild : ∀ y : ℝ → X, IsHalfLineNonlinearSol A f y →
      IsHalfLineForcedMildSol A (fun t ↦ ∑ k ∈ Kc, P k t (f t (y t)))
        (fun t ↦ barH t (y t)) := by
    intro y hy
    have hy_cont : ContinuousOn y (Ici 0) :=
      fun t ht ↦ (isHalfLineNonlinearSol_iff.mp hy t ht).continuousWithinAt
    have hz_cont : ContinuousOn (fun t ↦ barH t (y t)) (Ici 0) :=
      hbarH_contOn.comp (continuousOn_id.prodMk hy_cont) fun _ ht ↦ ⟨ht, mem_univ _⟩
    rw [isHalfLineForcedMildSol_iff]
    refine ⟨hz_cont, fun t s ht hs ↦ ?_⟩
    have hy_evol : ∀ r : ℝ, 0 ≤ r → y r = U r s (y s) := fun r hr ↦ hU_uniq y hy r s hr hs
    have hf_y_cont : ContinuousOn (fun r ↦ f r (y r)) (Ici 0) :=
      hf_cont.comp (continuousOn_id.prodMk hy_cont) fun _ hr ↦ ⟨hr, mem_univ _⟩
    have hf_y_int : ∀ τ : ℝ, 0 ≤ τ → IntervalIntegrable (fun r ↦ f r (y r)) volume 0 τ :=
      fun τ hτ ↦ (hf_y_cont.mono (fun _ hr ↦ (uIcc_of_le hτ ▸ hr).1)).intervalIntegrable
    have hy_forced : IsHalfLineForcedSol A (fun r ↦ f r (y r)) y :=
      isHalfLineForcedSol_iff.mpr (isHalfLineNonlinearSol_iff.mp hy)
    have hT_fy_int : IntervalIntegrable (fun r ↦ halfLineLinearEvol A t r (f r (y r))) volume s t :=
      ((isHalfLineForcedMildSol_iff.mp
        (hy_forced.isHalfLineForcedMildSol hA hf_y_int)).2 t s ht hs).1
    have hKsKu_int := intervalIntegrable_evol_forced_KsKu hA hf_cont hmulti hstand hf_bound
      hy_cont t hs ht
    have hKc_int : IntervalIntegrable
        (fun r ↦ halfLineLinearEvol A t r (∑ k ∈ Kc, P k r (f r (y r)))) volume s t := by
      refine (hT_fy_int.sub hKsKu_int).congr fun r hr ↦ ?_
      have hr0 : 0 ≤ r := (le_min hs ht).trans (uIoc_subset_uIcc hr).1
      have hid := DFunLike.congr_fun
        ((isContinuousMultiscale_iff.mp hmulti).2.2.2.1 r hr0) (f r (y r))
      simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.id_apply] at hid
      rw [← map_sub, eq_sub_of_add_eq' hid]
    have hcongr :
        ∫ r in s..t, halfLineLinearEvol A t r (∑ k ∈ Kc, P k r (f r (U r s (y s)))) =
        ∫ r in s..t, halfLineLinearEvol A t r (∑ k ∈ Kc, P k r (f r (y r))) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hr0 : 0 ≤ r := (le_min hs ht).trans hr.1
      rw [← hy_evol r hr0]
    have hcoc := hbarH_cocycle t s ht hs (y s)
    rw [← hy_evol t ht, hcongr] at hcoc
    exact ⟨hKc_int, hcoc⟩
  refine ⟨hbarH_contOn, hbarH_bd, hbarH_cocycle,
    fun y hy ↦ (hmild y hy).isHalfLineForcedIntegralSol hA,
    fun y hy ↦ (hmild y hy).ae_hasDerivAt hA, ?_⟩
  intro hP_cont y hy
  have hy_cont : ContinuousOn y (Ici 0) :=
    fun t ht ↦ (isHalfLineNonlinearSol_iff.mp hy t ht).continuousWithinAt
  have hf_y_cont : ContinuousOn (fun t ↦ f t (y t)) (Ici 0) :=
    hf_cont.comp (continuousOn_id.prodMk hy_cont) fun _ ht ↦ ⟨ht, mem_univ _⟩
  have hg_cont : ContinuousOn (fun t ↦ ∑ k ∈ Kc, P k t (f t (y t))) (Ici 0) :=
    continuousOn_finsetSum Kc fun k hk ↦ (hP_cont k hk).clm_apply hf_y_cont
  exact (hmild y hy).isHalfLineForcedSol_of_continuousOn hA hg_cont

/-- Continuous-time multiscale forward quasi-conjugacy (`\label{THM2}`, bullet 1 and `\eqref{Bound}`
for `H`): on an arbitrary real Banach space `X`, under continuous `A` and `f`, measurable
multiscale splitting `IsContinuousMultiscale`, standing Green-integral bounds
`\eqref{c1}`–`\eqref{c4}`, projected bounds `\eqref{c1c}`–`\eqref{c2c}` along `Ks ∪ Ku`, and
contraction condition `(∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k) < 1`, there exists a jointly
continuous map `H : ℝ → X → X` uniformly close to the identity on `[0, ∞)` sending every classical
solution of `\eqref{lde}` to an integral, a.e.-differentiable, and mild variation-of-constants
solution of `\eqref{sde1}` (upgrading to a classical solution when `P k` is continuous on `[0, ∞)`
for `k ∈ Ks ∪ Ku`). -/
theorem continuous_multiscale_forward_quasi_conjugacy {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    (hstand : HasContinuousStandingAssumptions A Ks Ku P lam μ ν)
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖P k t (f t x)‖ ≤ ν k t)
    (hf_lip : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x y : X, ‖P k t (f t x) - P k t (f t y)‖ ≤ μ k t * ‖x - y‖)
    (hcontr : (∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k) < 1) :
    ∃ H : ℝ → X → X,
      ContinuousOn (fun p : ℝ × X ↦ H p.1 p.2) (Ici 0 ×ˢ univ) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖H t x - x‖ ≤ C) ∧
      (∀ x : ℝ → X, IsHalfLineLinearSol A x →
        IsHalfLineForcedIntegralSol A
          (fun t ↦ (∑ k ∈ Ks, P k t (f t (H t (x t)))) + (∑ k ∈ Ku, P k t (f t (H t (x t)))))
          (fun t ↦ H t (x t))) ∧
      (∀ x : ℝ → X, IsHalfLineLinearSol A x →
        ∀ᵐ t ∂(volume.restrict (Ici 0)),
          HasDerivAt (fun τ ↦ H τ (x τ))
            (A t (H t (x t)) +
              ((∑ k ∈ Ks, P k t (f t (H t (x t)))) + (∑ k ∈ Ku, P k t (f t (H t (x t))))))
            t) ∧
      ((∀ k, k ∈ Ks ∨ k ∈ Ku → ContinuousOn (P k) (Ici 0)) →
        ∀ x : ℝ → X, IsHalfLineLinearSol A x →
          IsHalfLineForcedSol A
            (fun t ↦ (∑ k ∈ Ks, P k t (f t (H t (x t)))) + (∑ k ∈ Ku, P k t (f t (H t (x t)))))
            (fun t ↦ H t (x t))) ∧
      (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x : X,
        H t (halfLineLinearEvol A t s x) = halfLineLinearEvol A t s (H s x) +
          ∫ r in s..t, halfLineLinearEvol A t r
            ((∑ k ∈ Ks, P k r (f r (H r (halfLineLinearEvol A r s x)))) +
              (∑ k ∈ Ku, P k r (f r (H r (halfLineLinearEvol A r s x)))))) := by
  obtain ⟨h_fp, C₀, _, hh_cont, hh_bd, _, hh_eq⟩ :=
    exists_fixed_contGreenTotal hA hf_cont hmulti hstand hf_bound hf_lip hcontr
  exact ⟨fun t x ↦ x + h_fp t x,
    forward_quasi_conjugacy_of_fixed hA hf_cont hmulti hstand hf_bound hh_cont hh_bd hh_eq⟩

/-- Full continuous-time multiscale quasi-conjugacy (`\label{THM2}`, bullets 1–3) given a global
nonlinear evolution family `U` satisfying `IsHalfLineNonlinearEvol A f U`: constructs both the
forward map `H` (as in `continuous_multiscale_forward_quasi_conjugacy`) and a jointly continuous
backward map `barH` uniformly close to the identity on `[0, ∞)` sending every classical solution
`y` of `\eqref{sde}` to an integral and a.e.-differentiable solution of `\eqref{sde2}` (upgrading
to a classical solution when `P k` is continuous on `[0, ∞)` for `k ∈ Kc`). -/
theorem continuous_multiscale_quasi_conjugacy {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    (hstand : HasContinuousStandingAssumptions A Ks Ku P lam μ ν)
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖P k t (f t x)‖ ≤ ν k t)
    (hf_lip : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x y : X, ‖P k t (f t x) - P k t (f t y)‖ ≤ μ k t * ‖x - y‖)
    (hcontr : (∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k) < 1)
    {U : ℝ → ℝ → X → X} (hU : IsHalfLineNonlinearEvol A f U) :
    ∃ H barH : ℝ → X → X,
      ContinuousOn (fun p : ℝ × X ↦ H p.1 p.2) (Ici 0 ×ˢ univ) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖H t x - x‖ ≤ C) ∧
      (∀ x : ℝ → X, IsHalfLineLinearSol A x →
        IsHalfLineForcedIntegralSol A
          (fun t ↦ (∑ k ∈ Ks, P k t (f t (H t (x t)))) + (∑ k ∈ Ku, P k t (f t (H t (x t)))))
          (fun t ↦ H t (x t))) ∧
      (∀ x : ℝ → X, IsHalfLineLinearSol A x →
        ∀ᵐ t ∂(volume.restrict (Ici 0)),
          HasDerivAt (fun τ ↦ H τ (x τ))
            (A t (H t (x t)) +
              ((∑ k ∈ Ks, P k t (f t (H t (x t)))) + (∑ k ∈ Ku, P k t (f t (H t (x t))))))
            t) ∧
      ((∀ k, k ∈ Ks ∨ k ∈ Ku → ContinuousOn (P k) (Ici 0)) →
        ∀ x : ℝ → X, IsHalfLineLinearSol A x →
          IsHalfLineForcedSol A
            (fun t ↦ (∑ k ∈ Ks, P k t (f t (H t (x t)))) + (∑ k ∈ Ku, P k t (f t (H t (x t)))))
            (fun t ↦ H t (x t))) ∧
      (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x : X,
        H t (halfLineLinearEvol A t s x) = halfLineLinearEvol A t s (H s x) +
          ∫ r in s..t, halfLineLinearEvol A t r
            ((∑ k ∈ Ks, P k r (f r (H r (halfLineLinearEvol A r s x)))) +
              (∑ k ∈ Ku, P k r (f r (H r (halfLineLinearEvol A r s x)))))) ∧
      ContinuousOn (fun p : ℝ × X ↦ barH p.1 p.2) (Ici 0 ×ˢ univ) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖barH t x - x‖ ≤ C) ∧
      (∀ y : ℝ → X, IsHalfLineNonlinearSol A f y →
        IsHalfLineForcedIntegralSol A (fun t ↦ ∑ k ∈ Kc, P k t (f t (y t)))
          (fun t ↦ barH t (y t))) ∧
      (∀ y : ℝ → X, IsHalfLineNonlinearSol A f y →
        ∀ᵐ t ∂(volume.restrict (Ici 0)),
          HasDerivAt (fun τ ↦ barH τ (y τ))
            (A t (barH t (y t)) + ∑ k ∈ Kc, P k t (f t (y t))) t) ∧
      ((∀ k ∈ Kc, ContinuousOn (P k) (Ici 0)) →
        ∀ y : ℝ → X, IsHalfLineNonlinearSol A f y →
          IsHalfLineForcedSol A (fun t ↦ ∑ k ∈ Kc, P k t (f t (y t)))
            (fun t ↦ barH t (y t))) := by
  obtain ⟨h_fp, C₀, _, hh_cont, hh_bd, _, hh_eq⟩ :=
    exists_fixed_contGreenTotal hA hf_cont hmulti hstand hf_bound hf_lip hcontr
  have hH := forward_quasi_conjugacy_of_fixed hA hf_cont hmulti hstand hf_bound
    hh_cont hh_bd hh_eq
  have hbarH := barH_cocycle_and_quasi_conjugacy hA hf_cont hmulti hstand hf_bound hU
  exact ⟨fun t x ↦ x + h_fp t x, fun t x ↦ x - contGreenTotal A Ks Ku P f U t x,
    hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hH.2.2.2.2.1, hH.2.2.2.2.2,
    hbarH.1, hbarH.2.1, hbarH.2.2.2.1, hbarH.2.2.2.2.1, hbarH.2.2.2.2.2⟩

/-- Continuous-time multiscale linearization (`\label{THM2}` in the center-zero case): when
`Kc = ∅` or `P k t (f t x) = 0` for all `k ∈ Kc`, `t ≥ 0`, `x : X`, there exist a global
nonlinear evolution family `U` satisfying `IsHalfLineNonlinearEvol A f U` and jointly continuous
maps `H, barH : ℝ → X → X` uniformly close to the identity on `[0, ∞)` such that for every
`t ≥ 0`, `H t` and `barH t` are mutually inverse homeomorphisms satisfying `\eqref{HH}`,
intertwining the linear and nonlinear evolution families `\eqref{213}`, and conjugating
classical solutions of `\eqref{lde}` and `\eqref{sde}`. -/
theorem continuous_multiscale_linearization {ι : Type*}
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {f : ℝ → X → X} (hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    {Ks Ku Kc : Finset ι} {P : ι → ℝ → X →L[ℝ] X}
    {lam : ι → ℝ} {μ ν : ι → ℝ → ℝ}
    (hmulti : IsContinuousMultiscale Ks Ku Kc P)
    (hstand : HasContinuousStandingAssumptions A Ks Ku P lam μ ν)
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖P k t (f t x)‖ ≤ ν k t)
    (hf_lip : ∀ k, k ∈ Ks ∨ k ∈ Ku →
      ∀ t : ℝ, 0 ≤ t → ∀ x y : X, ‖P k t (f t x) - P k t (f t y)‖ ≤ μ k t * ‖x - y‖)
    (hcontr : (∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k) < 1)
    (hKc : Kc = ∅ ∨ ∀ k ∈ Kc, ∀ t : ℝ, 0 ≤ t → ∀ x : X, P k t (f t x) = 0) :
    ∃ (U : ℝ → ℝ → X → X) (H barH : ℝ → X → X),
      IsHalfLineNonlinearEvol A f U ∧
      ContinuousOn (fun p : ℝ × X ↦ H p.1 p.2) (Ici 0 ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × X ↦ barH p.1 p.2) (Ici 0 ×ˢ univ) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖H t x - x‖ ≤ C) ∧
      (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : X, ‖barH t x - x‖ ≤ C) ∧
      (∀ t : ℝ, 0 ≤ t → IsHomeomorph (H t)) ∧
      (∀ t : ℝ, 0 ≤ t → IsHomeomorph (barH t)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : X, H t (barH t x) = x) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : X, barH t (H t x) = x) ∧
      (∀ x : ℝ → X, IsHalfLineLinearSol A x → IsHalfLineNonlinearSol A f (fun t ↦ H t (x t))) ∧
      (∀ y : ℝ → X, IsHalfLineNonlinearSol A f y → IsHalfLineLinearSol A (fun t ↦ barH t (y t))) ∧
      (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x : X,
        H t (halfLineLinearEvol A t s x) = U t s (H s x)) ∧
      (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x : X,
        barH t (U t s x) = halfLineLinearEvol A t s (barH s x)) := by
  obtain ⟨U, hU, _⟩ :=
    exists_isHalfLineNonlinearEvol_of_center_zero hA hf_cont hmulti hstand hf_lip hKc
  obtain ⟨h_fp, C₀, _, hh_cont, hh_bd, hC₀_all, hh_eq⟩ :=
    exists_fixed_contGreenTotal hA hf_cont hmulti hstand hf_bound hf_lip hcontr
  let H : ℝ → X → X := fun t x ↦ x + h_fp t x
  let barH : ℝ → X → X := fun t x ↦ x - contGreenTotal A Ks Ku P f U t x
  have hH := forward_quasi_conjugacy_of_fixed hA hf_cont hmulti hstand hf_bound
    hh_cont hh_bd hh_eq
  have hbarH := barH_cocycle_and_quasi_conjugacy hA hf_cont hmulti hstand hf_bound hU
  rcases isHalfLineNonlinearEvol_iff.mp hU with ⟨-, -, -, hU_sol, hU_uniq⟩
  have hKc_sum_zero : ∀ r : ℝ, 0 ≤ r → ∀ z : X, ∑ k ∈ Kc, P k r (f r z) = 0 := by
    intro r hr z
    rcases hKc with rfl | hzero
    · simp
    · exact Finset.sum_eq_zero fun k hk ↦ hzero k hk r hr z
  have hH_conj_evol : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x : X,
      H t (halfLineLinearEvol A t s x) = U t s (H s x) := by
    intro t s ht hs x
    let y : ℝ → X := fun r ↦ H r (halfLineLinearEvol A r s x)
    have hlin : IsHalfLineLinearSol A (fun r ↦ halfLineLinearEvol A r s x) :=
      isHalfLineLinearSol_evol hA s x
    have hy_forced := isHalfLineForcedIntegralSol_iff.mp
      (hH.2.2.1 (fun r ↦ halfLineLinearEvol A r s x) hlin)
    have hy_nonlin_int : IsHalfLineNonlinearIntegralSol A f y := by
      rw [isHalfLineNonlinearIntegralSol_iff, isHalfLineForcedIntegralSol_iff]
      refine ⟨hy_forced.1, fun t₁ t₂ ht₁ ht₂ ↦ ?_⟩
      have hf_y_cont : ContinuousOn (fun r ↦ f r (y r)) (Ici 0) :=
        hf_cont.comp (continuousOn_id.prodMk hy_forced.1) fun _ hr ↦ ⟨hr, mem_univ _⟩
      have hf_y_int : IntervalIntegrable (fun r ↦ f r (y r)) volume t₂ t₁ :=
        (hf_y_cont.mono fun r (hr : r ∈ uIcc t₂ t₁) ↦
          (le_min ht₂ ht₁).trans hr.1).intervalIntegrable
      refine ⟨hf_y_int, ?_⟩
      have hcongr :
          ∫ r in t₂..t₁, (A r (y r) +
            ((∑ k ∈ Ks, P k r (f r (y r))) + (∑ k ∈ Ku, P k r (f r (y r))))) =
          ∫ r in t₂..t₁, (A r (y r) + f r (y r)) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        have hr0 : 0 ≤ r := (le_min ht₂ ht₁).trans hr.1
        have hid := DFunLike.congr_fun
          ((isContinuousMultiscale_iff.mp hmulti).2.2.2.1 r hr0) (f r (y r))
        simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.id_apply] at hid
        rw [hKc_sum_zero r hr0 (y r), add_zero] at hid
        rw [hid]
      simpa only [← hcongr] using (hy_forced.2 t₁ t₂ ht₁ ht₂).2
    have hy_sol : IsHalfLineNonlinearSol A f y :=
      hy_nonlin_int.isHalfLineNonlinearSol hA hf_cont
    have hy_eq := hU_uniq y hy_sol t s ht hs
    simpa only [y, halfLineLinearEvol_self hA, ContinuousLinearMap.id_apply] using hy_eq
  have hbarH_conj_evol : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ x : X,
      barH t (U t s x) = halfLineLinearEvol A t s (barH s x) := by
    intro t s ht hs x
    have hcoc := hbarH.2.2.1 t s ht hs x
    have hint_zero :
        ∫ r in s..t, halfLineLinearEvol A t r (∑ k ∈ Kc, P k r (f r (U r s x))) = 0 := by
      calc
        ∫ r in s..t, halfLineLinearEvol A t r (∑ k ∈ Kc, P k r (f r (U r s x)))
            = ∫ _ in s..t, (0 : X) := by
              refine intervalIntegral.integral_congr fun r hr ↦ ?_
              have hr0 : 0 ≤ r := (le_min hs ht).trans hr.1
              rw [hKc_sum_zero r hr0 (U r s x), map_zero]
        _ = 0 := intervalIntegral.integral_zero
    rw [hint_zero, add_zero] at hcoc
    exact hcoc
  have hbarH_H : ∀ t : ℝ, 0 ≤ t → ∀ x : X, barH t (H t x) = x := by
    intro t ht x
    have hU_eq : ∀ s : ℝ, 0 ≤ s → U s t (H t x) =
        halfLineLinearEvol A s t x + h_fp s (halfLineLinearEvol A s t x) :=
      fun s hs ↦ (hH_conj_evol s t hs ht x).symm
    have hstab_eq : ∀ k ∈ Ks,
        contGreenStable A P f U k t (H t x) =
          contGreenStable A P f
            (fun s r y ↦ halfLineLinearEvol A s r y +
              h_fp s (halfLineLinearEvol A s r y)) k t x := by
      intro k _
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      rw [hU_eq s hs.1]
    have hunstab_eq : ∀ k ∈ Ku,
        contGreenUnstable A P f U k t (H t x) =
          contGreenUnstable A P f
            (fun s r y ↦ halfLineLinearEvol A s r y +
              h_fp s (halfLineLinearEvol A s r y)) k t x := by
      intro k _
      refine congrArg Neg.neg (setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_)
      rw [hU_eq s (ht.trans hs.le)]
    have hgreen_eq : contGreenTotal A Ks Ku P f U t (H t x) = h_fp t x := by
      rw [hh_eq ht x, contGreenTotal, contGreenTotal,
        Finset.sum_congr rfl hstab_eq, Finset.sum_congr rfl hunstab_eq]
    dsimp only [barH, H]
    rw [hgreen_eq]
    abel
  have hU_s : ∀ r : ℝ, 0 ≤ r → ∀ z : X, ContinuousOn (fun s ↦ U s r z) (Ici 0) :=
    fun r hr z s hs ↦ ((isHalfLineNonlinearSol_iff.mp (hU_sol r hr z)) s hs).continuousWithinAt
  have hH_barH : ∀ t : ℝ, 0 ≤ t → ∀ x : X, H t (barH t x) = x := by
    let S : Set ℝ := Set.range (fun p : ↥(Ici (0 : ℝ)) × X ↦ ‖H p.1.1 (barH p.1.1 p.2) - p.2‖)
    have hSne : S.Nonempty := ⟨‖H 0 (barH 0 0) - 0‖, ⟨(⟨0, le_rfl⟩, 0), rfl⟩⟩
    have hSbdd : BddAbove S := by
      refine ⟨C₀ + C₀, ?_⟩
      rintro _ ⟨⟨⟨m, hm⟩, y⟩, rfl⟩
      have h1 : ‖H m (barH m y) - barH m y‖ ≤ C₀ := by
        simpa [H] using hh_bd m hm (barH m y)
      have h2 : ‖barH m y - y‖ ≤ C₀ := by
        change ‖y - contGreenTotal A Ks Ku P f U m y - y‖ ≤ C₀
        rw [sub_sub_cancel_left, norm_neg]
        exact hC₀_all U hU_s hm y
      calc
        ‖H m (barH m y) - y‖ = ‖(H m (barH m y) - barH m y) + (barH m y - y)‖ := by
          rw [sub_add_sub_cancel]
        _ ≤ ‖H m (barH m y) - barH m y‖ + ‖barH m y - y‖ := norm_add_le _ _
        _ ≤ C₀ + C₀ := add_le_add h1 h2
    let M : ℝ := sSup S
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (le_csSup hSbdd ⟨(⟨0, le_rfl⟩, 0), rfl⟩)
    have hle_M : ∀ {m : ℝ}, 0 ≤ m → ∀ y : X, ‖H m (barH m y) - y‖ ≤ M :=
      fun {m} hm y ↦ le_csSup hSbdd ⟨(⟨m, hm⟩, y), rfl⟩
    let Ksum : ℝ := (∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k)
    have hpoint : ∀ {m : ℝ}, 0 ≤ m → ∀ y : X, ‖H m (barH m y) - y‖ ≤ Ksum * M := by
      intro m hm y
      let ψ₁ : ℝ → ℝ → X → X := fun s r z ↦
        halfLineLinearEvol A s r (barH r z) + h_fp s (halfLineLinearEvol A s r (barH r z))
      have hψ₁_eq : ∀ {s r : ℝ}, 0 ≤ s → 0 ≤ r → ∀ z : X,
          ψ₁ s r z = H s (barH s (U s r z)) := fun {s r} hs hr z ↦ by
        dsimp only [ψ₁, H]
        rw [← hbarH_conj_evol s r hs hr z]
      have hψ₁_s : ∀ r : ℝ, 0 ≤ r → ∀ z : X, ContinuousOn (fun s ↦ ψ₁ s r z) (Ici 0) := by
        intro r _ z
        have hT : Continuous (fun s : ℝ ↦ halfLineLinearEvol A s r (barH r z)) :=
          (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := X)).continuous.comp
            (((continuous_halfLineLinearEvol hA).comp
              (continuous_id.prodMk continuous_const)).prodMk continuous_const)
        exact (hT.add (hh_cont.comp (continuous_id.prodMk hT))).continuousOn
      have hdiff : H m (barH m y) - y =
          contGreenTotal A Ks Ku P f ψ₁ m y - contGreenTotal A Ks Ku P f U m y := by
        have hfp_eq : h_fp m (barH m y) = contGreenTotal A Ks Ku P f ψ₁ m y :=
          hh_eq hm (barH m y)
        dsimp only [H, barH]
        rw [hfp_eq]
        abel
      rw [hdiff]
      refine contGreenTotal_sub_norm_le hA hf_cont hmulti hstand hf_bound hf_lip
        hψ₁_s hU_s hM_nn hm y fun s hs ↦ ?_
      rw [hψ₁_eq hs hm y]
      exact hle_M hs (U s m y)
    have hM_le : M ≤ Ksum * M := by
      refine csSup_le hSne ?_
      rintro _ ⟨⟨⟨m, hm⟩, y⟩, rfl⟩
      exact hpoint hm y
    have hM_zero : M ≤ 0 := by nlinarith
    intro t ht x
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hle_M ht x).trans hM_zero))
  let hequiv : ∀ t : ℝ, 0 ≤ t → X ≃ₜ X := fun t ht ↦
    { toFun := H t
      invFun := barH t
      left_inv := hbarH_H t ht
      right_inv := hH_barH t ht
      continuous_toFun := hH.1.comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨ht, mem_univ x⟩
      continuous_invFun := hbarH.1.comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨ht, mem_univ x⟩ }
  have hH_sol : ∀ x : ℝ → X, IsHalfLineLinearSol A x →
      IsHalfLineNonlinearSol A f (fun t ↦ H t (x t)) := by
    intro x hx
    rw [isHalfLineNonlinearSol_iff]
    intro t ht
    have hderiv := (isHalfLineNonlinearSol_iff.mp (hU_sol 0 le_rfl (H 0 (x 0)))) t ht
    have heq_on : EqOn (fun r ↦ U r 0 (H 0 (x 0))) (fun r ↦ H r (x r)) (Ici 0) := by
      intro r hr
      dsimp only
      rw [hx.eq_evol hA hr le_rfl, hH_conj_evol r 0 hr le_rfl (x 0)]
    have heq_t : U t 0 (H 0 (x 0)) = H t (x t) := heq_on ht
    rw [← heq_t]
    exact hderiv.congr (fun r hr ↦ (heq_on hr).symm) heq_t.symm
  have hbarH_sol : ∀ y : ℝ → X, IsHalfLineNonlinearSol A f y →
      IsHalfLineLinearSol A (fun t ↦ barH t (y t)) := by
    intro y hy
    rw [isHalfLineLinearSol_iff]
    intro t ht
    have hderiv := (isHalfLineLinearSol_iff.mp (isHalfLineLinearSol_evol hA 0 (barH 0 (y 0)))) t ht
    have heq_on : EqOn (fun r ↦ halfLineLinearEvol A r 0 (barH 0 (y 0)))
        (fun r ↦ barH r (y r)) (Ici 0) := by
      intro r hr
      dsimp only
      rw [hU_uniq y hy r 0 hr le_rfl, hbarH_conj_evol r 0 hr le_rfl (y 0)]
    have heq_t : halfLineLinearEvol A t 0 (barH 0 (y 0)) = barH t (y t) := heq_on ht
    rw [← heq_t]
    exact hderiv.congr (fun r hr ↦ (heq_on hr).symm) heq_t.symm
  exact ⟨U, H, barH, hU, hH.1, hbarH.1, hH.2.1, hbarH.2.1,
    fun t ht ↦ (hequiv t ht).isHomeomorph, fun t ht ↦ (hequiv t ht).symm.isHomeomorph,
    hH_barH, hbarH_H, hH_sol, hbarH_sol, hH_conj_evol, hbarH_conj_evol⟩

end MainTheorems

end Papers.arxiv_2203_03694
