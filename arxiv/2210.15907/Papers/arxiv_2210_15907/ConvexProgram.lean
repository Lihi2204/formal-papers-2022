module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Jessica Lazarus, Alexandre
   Bayen, Marco Pavone, "Credit-Based Congestion Pricing: Equilibrium Properties and Optimal
   Scheme Design", arXiv:2210.15907 (v1), https://arxiv.org/abs/2210.15907v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15907.EdgeUniqueness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid

/-!
# Convex Program for CBCP Equilibria under Time-Invariant Eligible Values of Time

This module formalizes Section 4.2 and Appendix C.4 of Jalota, Lazarus, Bayen, and Pavone
(`arXiv:2210.15907v1`):

- The Beckmann-style convex program objective `(4a)` (`convexProgramObj`) over `feasibleFlows`.
- Boundary-safe potential lifting (`lPos`, `beckmannObj`, `beckmannGrad`) extending
  latency integrals cleanly across `0`, establishing global differentiability (`HasGradientAt`),
  convexity (`convexOn_convexProgramObj`), joint continuity in `(τ, y)` and `(CBCPParams, y)`
  (`continuousOn_convexProgramObj`, `continuousOn_convexProgramObj_prod`,
  `continuousOn_convexProgramObj_params`), and minimizer existence
  (`exists_isMinOn_convexProgramObj`).
- Theorem 2 and its converse
  (`isMinOn_convexProgramObj_iff_isCBCPEquilibrium`,
  `isCBCPEquilibrium_of_isMinOn_convexProgramObj`): when eligible values of time are positive and
  time-invariant and ineligible values of time are positive, optimal solutions of `(4a)-(4d)`
  coincide with CBCP `(τ, B)`-equilibria.
- The line-474 edge-flow uniqueness remark (`strictConvexOn_intervalIntegral_of_strictMonoOn`,
  `eq_edgeFlow_of_isMinOn_convexProgramObj`,
  `eq_edgeFlow_of_isMinOn_convexProgramObj_of_strictConvexOn`,
  `eq_edgeFlow_of_isCBCPEquilibrium_of_timeInvariant`), proved directly from strict convexity of
  the potential integrals without invoking Lemma 4 (`eq_edgeFlow_of_isCBCPEquilibrium`).

## Main declarations

- `Papers.arxiv_2210_15907.convexProgramObj`, `Papers.arxiv_2210_15907.convexProgramObj_def`.
- `Papers.arxiv_2210_15907.convexOn_convexProgramObj`,
  `Papers.arxiv_2210_15907.continuousOn_convexProgramObj`,
  `Papers.arxiv_2210_15907.continuousOn_convexProgramObj_prod`,
  `Papers.arxiv_2210_15907.continuousOn_convexProgramObj_params`,
  `Papers.arxiv_2210_15907.exists_isMinOn_convexProgramObj`.
- `Papers.arxiv_2210_15907.isMinOn_convexProgramObj_iff_isCBCPEquilibrium`,
  `Papers.arxiv_2210_15907.isCBCPEquilibrium_of_isMinOn_convexProgramObj`.
- `Papers.arxiv_2210_15907.strictConvexOn_intervalIntegral_of_strictMonoOn`,
  `Papers.arxiv_2210_15907.eq_edgeFlow_of_isMinOn_convexProgramObj`,
  `Papers.arxiv_2210_15907.eq_edgeFlow_of_isMinOn_convexProgramObj_of_strictConvexOn`,
  `Papers.arxiv_2210_15907.eq_edgeFlow_of_isCBCPEquilibrium_of_timeInvariant`.

## Source correspondence

Corresponds to `Jalota.ea.Arxiv_Oct27_2022.tex` (`\arxivtrue`):

- Program `(4a)-(4d)` (Section 4.2): `convexProgramObj`,
  `feasibleFlows`.
- Theorem 2 (Section 4.2, Appendix C.4): `isMinOn_convexProgramObj_iff_isCBCPEquilibrium`,
  `isCBCPEquilibrium_of_isMinOn_convexProgramObj`.
- Line-474 uniqueness remark: `strictConvexOn_intervalIntegral_of_strictMonoOn`,
  `eq_edgeFlow_of_isMinOn_convexProgramObj`,
  `eq_edgeFlow_of_isMinOn_convexProgramObj_of_strictConvexOn`,
  `eq_edgeFlow_of_isCBCPEquilibrium_of_timeInvariant`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_15907

open Filter Set MeasureTheory

/-! ### Convex Program Objective and Boundary-Safe Potential Lifting -/

section ObjectiveAndRegularity

/-- Objective function of the Beckmann-style convex program for computing CBCP `(τ, B)`-equilibria
under time-invariant eligible values of time. -/
noncomputable def convexProgramObj {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ) (y : Flow GE GI T) : ℝ :=
  ∑ t : Fin T,
    ((∑ e : Fin 2, ∫ ω in (0 : ℝ)..edgeFlow y (e, t), l e ω) +
      ∑ g : GI, y (.inr g, t, 0) * τ t / v t (.inr g))

/-- Definitional equality for `convexProgramObj`. -/
theorem convexProgramObj_def {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ) (y : Flow GE GI T) :
    convexProgramObj v l τ y =
      ∑ t : Fin T,
        ((∑ e : Fin 2, ∫ ω in (0 : ℝ)..edgeFlow y (e, t), l e ω) +
          ∑ g : GI, y (.inr g, t, 0) * τ t / v t (.inr g)) := by rfl

private def lPos (l : Fin 2 → ℝ → ℝ) (e : Fin 2) (ω : ℝ) : ℝ := l e (max 0 ω)

private lemma lPos_eq_of_nonneg {l : Fin 2 → ℝ → ℝ} (e : Fin 2) {ω : ℝ} (hω : 0 ≤ ω) :
    lPos l e ω = l e ω := by
  simp [lPos, hω]

private lemma continuous_lPos {l : Fin 2 → ℝ → ℝ} (hl : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (e : Fin 2) : Continuous (lPos l e) :=
  (hl e).comp_continuous (continuous_const.max continuous_id) fun ω ↦ le_max_left 0 ω

private lemma intervalIntegrable_lPos {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, ContinuousOn (l e) (Set.Ici 0)) (e : Fin 2) (a b : ℝ) :
    IntervalIntegrable (lPos l e) volume a b :=
  (continuous_lPos hl e).intervalIntegrable a b

private lemma intervalIntegral_lPos_eq {l : Fin 2 → ℝ → ℝ} (e : Fin 2) {x : ℝ} (hx : 0 ≤ x) :
    ∫ ω in (0 : ℝ)..x, lPos l e ω = ∫ ω in (0 : ℝ)..x, l e ω := by
  refine intervalIntegral.integral_congr fun ω hω ↦ lPos_eq_of_nonneg e ?_
  rw [Set.uIcc_of_le hx] at hω
  exact hω.1

private lemma hasDerivAt_integral_lPos {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, ContinuousOn (l e) (Set.Ici 0)) (e : Fin 2) (x : ℝ) :
    HasDerivAt (fun u ↦ ∫ ω in (0 : ℝ)..u, lPos l e ω) (lPos l e x) x := by
  have hc := continuous_lPos hl e
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_lPos hl e 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma continuous_integral_lPos {l : Fin 2 → ℝ → ℝ}
    (hl : ∀ e, ContinuousOn (l e) (Set.Ici 0)) (e : Fin 2) :
    Continuous (fun x ↦ ∫ ω in (0 : ℝ)..x, lPos l e ω) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_integral_lPos hl e x).continuousAt

private lemma monotone_lPos {l : Fin 2 → ℝ → ℝ} (hl : ∀ e, MonotoneOn (l e) (Set.Ici 0))
    (e : Fin 2) : Monotone (lPos l e) := fun x y hxy ↦
  hl e (le_max_left 0 x) (le_max_left 0 y) (max_le_max le_rfl hxy)

private lemma convexOn_integral_lPos {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (hl_mono : ∀ e, MonotoneOn (l e) (Set.Ici 0)) (e : Fin 2) :
    ConvexOn ℝ Set.univ (fun x ↦ ∫ ω in (0 : ℝ)..x, lPos l e ω) := by
  refine Monotone.convexOn_univ_of_deriv
    (fun x ↦ (hasDerivAt_integral_lPos hl_cont e x).differentiableAt) ?_
  have hderiv : deriv (fun x ↦ ∫ ω in (0 : ℝ)..x, lPos l e ω) = lPos l e :=
    funext fun x ↦ (hasDerivAt_integral_lPos hl_cont e x).deriv
  rw [hderiv]
  exact monotone_lPos hl_mono e

private noncomputable def beckmannObj {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ) (y : Flow GE GI T) : ℝ :=
  ∑ t : Fin T,
    ((∑ e : Fin 2, ∫ ω in (0 : ℝ)..edgeFlow y (e, t), lPos l e ω) +
      ∑ g : GI, y (.inr g, t, 0) * τ t / v t (.inr g))

private lemma beckmannObj_eq_of_edgeFlow_nonneg {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} {l : Fin 2 → ℝ → ℝ} {τ : Fin T → ℝ} {y : Flow GE GI T}
    (hy : ∀ e t, 0 ≤ edgeFlow y (e, t)) :
    beckmannObj v l τ y = convexProgramObj v l τ y := by
  rw [beckmannObj, convexProgramObj_def]
  exact Finset.sum_congr rfl fun t _ ↦ congrArg (· + _)
    (Finset.sum_congr rfl fun e _ ↦ intervalIntegral_lPos_eq e (hy e t))

private lemma beckmannObj_eq_of_mem {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} {l : Fin 2 → ℝ → ℝ} {τ : Fin T → ℝ} {B : ℝ}
    {y : Flow GE GI T} (hy : y ∈ feasibleFlows GE GI τ B) :
    beckmannObj v l τ y = convexProgramObj v l τ y :=
  beckmannObj_eq_of_edgeFlow_nonneg fun e t ↦ edgeFlow_nonneg hy e t

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (t : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) : ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def edgeFlowCoordLinear {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (e : Fin 2) (t : Fin T) : Flow GE GI T →ₗ[ℝ] ℝ where
  toFun y := edgeFlow y (e, t)
  map_add' y₁ y₂ := by simp [edgeFlow_apply, Finset.sum_add_distrib]
  map_smul' c y := by simp [edgeFlow_apply, ← Finset.mul_sum]

private noncomputable def tollLinear {GE GI : Type*} [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (τ : Fin T → ℝ) : Flow GE GI T →ₗ[ℝ] ℝ where
  toFun y := ∑ t : Fin T, ∑ g : GI, y (.inr g, t, 0) * τ t / v t (.inr g)
  map_add' y₁ y₂ := by simp only [PiLp.add_apply, add_mul, add_div, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun g _ ↦ by ring

private lemma convexOn_beckmannObj {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (hl_mono : ∀ e, MonotoneOn (l e) (Set.Ici 0)) (τ : Fin T → ℝ) :
    ConvexOn ℝ Set.univ (beckmannObj v l τ) := by
  have hpot : ConvexOn ℝ Set.univ (fun y : Flow GE GI T ↦
      ∑ t : Fin T, ∑ e : Fin 2, ∫ ω in (0 : ℝ)..edgeFlow y (e, t), lPos l e ω) :=
    convexOn_finset_sum convex_univ Finset.univ fun t _ ↦
      convexOn_finset_sum convex_univ Finset.univ fun e _ ↦
        (convexOn_integral_lPos hl_cont hl_mono e).comp_linearMap (edgeFlowCoordLinear e t)
  refine (hpot.add ((tollLinear v τ).convexOn convex_univ)).congr fun y _ ↦ ?_
  simp [beckmannObj, tollLinear, Finset.sum_add_distrib]

/-- Convexity of the Beckmann-style objective `convexProgramObj` on `feasibleFlows GE GI τ B`
whenever the latency functions `l e` are continuous and monotone on `Set.Ici 0`. -/
theorem convexOn_convexProgramObj {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (hl_mono : ∀ e, MonotoneOn (l e) (Set.Ici 0)) (τ : Fin T → ℝ) (B : ℝ) :
    ConvexOn ℝ (feasibleFlows GE GI τ B) (convexProgramObj v l τ) :=
  ((convexOn_beckmannObj v hl_cont hl_mono τ).subset (Set.subset_univ _)
    (convex_feasibleFlows GE GI τ B)).congr fun _ hy ↦ beckmannObj_eq_of_mem hy

private lemma continuous_beckmannObj_prod {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0)) :
    Continuous (fun p : (Fin T → ℝ) × Flow GE GI T ↦ beckmannObj v l p.1 p.2) := by
  refine continuous_finsetSum Finset.univ fun t _ ↦ Continuous.add ?_ ?_
  · refine continuous_finsetSum Finset.univ fun e _ ↦ (continuous_integral_lPos hl_cont e).comp ?_
    exact ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (e, t)).comp
      continuous_edgeFlow).comp continuous_snd
  · refine continuous_finsetSum Finset.univ fun g _ ↦ Continuous.div_const ?_ _
    exact (((PiLp.continuous_apply 2 (fun _ ↦ ℝ)
      ((Sum.inr g, (t, 0)) : (GE ⊕ GI) × (Fin T × Fin 2))).comp continuous_snd).mul
      ((continuous_apply t).comp continuous_fst))

/-- Joint continuity of `convexProgramObj` in `(τ, y)` on `Set.univ ×ˢ {y | ∀ e t, 0 ≤ edgeFlow y
(e, t)}` whenever latency functions are continuous on `Set.Ici 0`. -/
theorem continuousOn_convexProgramObj_prod {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0)) :
    ContinuousOn (fun p : (Fin T → ℝ) × Flow GE GI T ↦ convexProgramObj v l p.1 p.2)
      (Set.univ ×ˢ {y : Flow GE GI T | ∀ e t, 0 ≤ edgeFlow y (e, t)}) :=
  (continuous_beckmannObj_prod v hl_cont).continuousOn.congr fun _ hp ↦
    (beckmannObj_eq_of_edgeFlow_nonneg hp.2).symm

/-- Joint continuity of `convexProgramObj` in `((τ, B), y) : CBCPParams T × Flow GE GI T` on
`Set.univ ×ˢ {y | ∀ e t, 0 ≤ edgeFlow y (e, t)}`. -/
theorem continuousOn_convexProgramObj_params {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0)) :
    ContinuousOn (fun p : CBCPParams T × Flow GE GI T ↦ convexProgramObj v l p.1.1 p.2)
      (Set.univ ×ˢ {y : Flow GE GI T | ∀ e t, 0 ≤ edgeFlow y (e, t)}) :=
  ((continuous_beckmannObj_prod v hl_cont).comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).continuousOn.congr
      fun _ hp ↦ (beckmannObj_eq_of_edgeFlow_nonneg hp.2).symm

/-- Continuity of `convexProgramObj v l τ` on `feasibleFlows GE GI τ B` when latency functions are
continuous on `Set.Ici 0`. -/
theorem continuousOn_convexProgramObj {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0)) (τ : Fin T → ℝ) (B : ℝ) :
    ContinuousOn (convexProgramObj v l τ) (feasibleFlows GE GI τ B) :=
  ((continuous_beckmannObj_prod v hl_cont).comp
    (continuous_const.prodMk continuous_id)).continuousOn.congr
      fun _ hy ↦ (beckmannObj_eq_of_mem hy).symm

/-- Existence of a minimizer of `convexProgramObj v l τ` on `feasibleFlows GE GI τ B` whenever
latency functions are continuous on `Set.Ici 0` and `0 ≤ B`. -/
theorem exists_isMinOn_convexProgramObj (GE GI : Type*) [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0)) (τ : Fin T → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ yStar ∈ feasibleFlows GE GI τ B,
      IsMinOn (convexProgramObj v l τ) (feasibleFlows GE GI τ B) yStar :=
  (isCompact_feasibleFlows GE GI τ B).exists_isMinOn (nonempty_feasibleFlows GE GI τ hB)
    (continuousOn_convexProgramObj v hl_cont τ B)

end ObjectiveAndRegularity

/-! ### Gradient of `beckmannObj` and Theorem 2 -/

section GradientAndTheorem2

private noncomputable def beckmannGrad {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ) (y : Flow GE GI T) :
    Flow GE GI T :=
  WithLp.toLp 2 (fun p : (GE ⊕ GI) × (Fin T × Fin 2) ↦
    match p.1 with
    | .inl _ => lPos l p.2.2 (edgeFlow y (p.2.2, p.2.1))
    | .inr g =>
        lPos l p.2.2 (edgeFlow y (p.2.2, p.2.1)) +
          (if p.2.2 = 0 then τ p.2.1 / v p.2.1 (.inr g) else 0))

private noncomputable def edgeFlowCLM {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (e : Fin 2) (t : Fin T) : Flow GE GI T →L[ℝ] ℝ :=
  ∑ g : GE ⊕ GI, PiLp.proj 2 (fun _ ↦ ℝ) (g, t, e)

private lemma edgeFlowCLM_apply {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (e : Fin 2) (t : Fin T) (y : Flow GE GI T) :
    edgeFlowCLM (GE := GE) (GI := GI) e t y = edgeFlow y (e, t) := by
  simp [edgeFlowCLM, edgeFlow_apply]

private noncomputable def tollCLM {GE GI : Type*} [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (τ : Fin T → ℝ) : Flow GE GI T →L[ℝ] ℝ :=
  ∑ t : Fin T, ∑ g : GI, (τ t / v t (.inr g)) • PiLp.proj 2 (fun _ ↦ ℝ) (.inr g, t, 0)

private lemma tollCLM_apply {GE GI : Type*} [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (τ : Fin T → ℝ) (y : Flow GE GI T) :
    tollCLM (GE := GE) v τ y = ∑ t : Fin T, ∑ g : GI, y (.inr g, t, 0) * τ t / v t (.inr g) := by
  simp only [tollCLM, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    PiLp.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun g _ ↦ by ring

private lemma toDual_beckmannGrad_eq {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (τ : Fin T → ℝ) (y : Flow GE GI T) :
    InnerProductSpace.toDual ℝ (Flow GE GI T) (beckmannGrad v l τ y) =
      (∑ t : Fin T, ∑ e : Fin 2,
        lPos l e (edgeFlow y (e, t)) • edgeFlowCLM (GE := GE) (GI := GI) e t) +
        tollCLM v τ := by
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, edgeFlowCLM_apply, tollCLM_apply]
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, RCLike.inner_apply, conj_trivial, beckmannGrad]
  have h1 : ∀ t : Fin T, (∑ e : Fin 2, lPos l e (edgeFlow y (e, t)) * edgeFlow h (e, t)) =
      (∑ e : Fin 2, ∑ g : GE, h (.inl g, t, e) * lPos l e (edgeFlow y (e, t))) +
        ∑ e : Fin 2, ∑ g : GI, h (.inr g, t, e) * lPos l e (edgeFlow y (e, t)) := by
    intro t
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [edgeFlow_apply h, Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_comm]
  simp_rw [h1, Finset.sum_add_distrib]
  have hL : (∑ g : GE, ∑ t : Fin T, ∑ e : Fin 2,
      h (.inl g, t, e) * lPos l e (edgeFlow y (e, t))) =
      ∑ t : Fin T, ∑ e : Fin 2, ∑ g : GE, h (.inl g, t, e) * lPos l e (edgeFlow y (e, t)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm
  have hR : (∑ g : GI, ∑ t : Fin T, ∑ e : Fin 2,
      h (.inr g, t, e) * (lPos l e (edgeFlow y (e, t)) +
        if e = 0 then τ t / v t (.inr g) else 0)) =
      (∑ t : Fin T, ∑ e : Fin 2, ∑ g : GI, h (.inr g, t, e) * lPos l e (edgeFlow y (e, t))) +
        ∑ t : Fin T, ∑ g : GI, h (.inr g, t, 0) * τ t / v t (.inr g) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
      simp [mul_div_assoc]
  rw [hL, hR]
  ring

private lemma hasGradientAt_beckmannObj {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0)) (τ : Fin T → ℝ) (y : Flow GE GI T) :
    HasGradientAt (beckmannObj v l τ) (beckmannGrad v l τ y) y := by
  have hpot_term : ∀ (t : Fin T) (e : Fin 2), HasFDerivAt
      (fun z : Flow GE GI T ↦ ∫ ω in (0 : ℝ)..edgeFlow z (e, t), lPos l e ω)
      (lPos l e (edgeFlow y (e, t)) • edgeFlowCLM (GE := GE) (GI := GI) e t) y := fun t e ↦ by
    have hderiv : HasDerivAt (fun u ↦ ∫ ω in (0 : ℝ)..u, lPos l e ω)
        (lPos l e (edgeFlow y (e, t))) (edgeFlowCLM (GE := GE) (GI := GI) e t y) := by
      rw [edgeFlowCLM_apply]
      exact hasDerivAt_integral_lPos hl_cont e (edgeFlow y (e, t))
    have hcomp := hderiv.comp_hasFDerivAt y (edgeFlowCLM (GE := GE) (GI := GI) e t).hasFDerivAt
    exact hcomp.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [edgeFlowCLM_apply])
  have hpot : HasFDerivAt (fun z : Flow GE GI T ↦
      ∑ t : Fin T, ∑ e : Fin 2, ∫ ω in (0 : ℝ)..edgeFlow z (e, t), lPos l e ω)
      (∑ t : Fin T, ∑ e : Fin 2,
        lPos l e (edgeFlow y (e, t)) • edgeFlowCLM (GE := GE) (GI := GI) e t) y :=
    HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin T))) fun t _ ↦
      HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun e _ ↦ hpot_term t e
  have htoll : HasFDerivAt
      (fun z : Flow GE GI T ↦ ∑ t : Fin T, ∑ g : GI, z (.inr g, t, 0) * τ t / v t (.inr g))
      (tollCLM (GE := GE) v τ) y :=
    (tollCLM (GE := GE) (GI := GI) v τ).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (tollCLM_apply v τ z).symm)
  have htot : HasFDerivAt (beckmannObj v l τ)
      ((∑ t : Fin T, ∑ e : Fin 2,
        lPos l e (edgeFlow y (e, t)) • edgeFlowCLM (GE := GE) (GI := GI) e t) +
        tollCLM v τ) y :=
    (hpot.add htoll).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [beckmannObj, Finset.sum_add_distrib])
  rw [← toDual_beckmannGrad_eq v l τ y] at htot
  exact hasGradientAt_iff_hasFDerivAt.mpr htot

/-- Equivalence between convex-program optimality and CBCP equilibria: when all values of time are
positive, eligible values of time are time-invariant, and latency functions are continuous and
monotone on `Set.Ici 0`, a flow `yStar` minimizes `convexProgramObj v l τ` on
`feasibleFlows GE GI τ B` if and only if `yStar` is a CBCP `(τ, B)`-equilibrium. -/
theorem isMinOn_convexProgramObj_iff_isCBCPEquilibrium {GE GI : Type*} [Fintype GE] [Fintype GI]
    {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g)
    (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g))
    {l : Fin 2 → ℝ → ℝ} (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (hl_mono : ∀ e, MonotoneOn (l e) (Set.Ici 0)) {τ : Fin T → ℝ} {B : ℝ}
    {yStar : Flow GE GI T} :
    (yStar ∈ feasibleFlows GE GI τ B ∧
      IsMinOn (convexProgramObj v l τ) (feasibleFlows GE GI τ B) yStar) ↔
      IsCBCPEquilibrium v l τ B yStar := by
  by_cases hyStar : yStar ∈ feasibleFlows GE GI τ B
  · have hmin_eq : IsMinOn (convexProgramObj v l τ) (feasibleFlows GE GI τ B) yStar ↔
        IsMinOn (beckmannObj v l τ) (feasibleFlows GE GI τ B) yStar := by
      simp only [isMinOn_iff]
      refine forall₂_congr fun z hz ↦ ?_
      rw [beckmannObj_eq_of_mem hyStar, beckmannObj_eq_of_mem hz]
    have hvi_iff :
        (yStar ∈ feasibleFlows GE GI τ B ∧
          IsMinOn (beckmannObj v l τ) (feasibleFlows GE GI τ B) yStar) ↔
          GameTheory.IsVariationalInequalitySol (feasibleFlows GE GI τ B)
            (beckmannGrad v l τ) yStar :=
      GameTheory.mem_and_isMinOn_iff_isVariationalInequalitySol_of_convexOn
        ((convexOn_beckmannObj v hl_cont hl_mono τ).subset (Set.subset_univ _)
          (convex_feasibleFlows GE GI τ B))
        fun z _ ↦ hasGradientAt_beckmannObj v hl_cont τ z
    rw [and_congr_right (fun _ ↦ hmin_eq), hvi_iff, feasibleFlows_def,
      GameTheory.isVariationalInequalitySol_blockProductSet_iff, isCBCPEquilibrium_iff_optimal]
    have hblock : ∀ i, GameTheory.blockSlice yStar i ∈ groupFeasibleSet GE GI τ B i := by
      have hy := hyStar
      rwa [feasibleFlows_def, GameTheory.mem_blockProductSet_iff] at hy
    have hIN_inner : ∀ (g : GI) (w : UserFlow T),
        inner ℝ (GameTheory.blockSlice (beckmannGrad v l τ yStar) (.inr g))
          (w - GameTheory.blockSlice yStar (.inr g)) =
        ineligibleCost (GE := GE) (fun _ _ ↦ 1) l (fun t ↦ τ t / v t (.inr g))
            (edgeFlow yStar) g w -
          ineligibleCost (GE := GE) (fun _ _ ↦ 1) l (fun t ↦ τ t / v t (.inr g))
            (edgeFlow yStar) g (GameTheory.blockSlice yStar (.inr g)) := by
      intro g w
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      simp only [PiLp.sub_apply, GameTheory.blockSlice_apply, RCLike.inner_apply, conj_trivial,
        beckmannGrad, ineligibleCost_def, ineligibleEdgeCost_def, one_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      rw [lPos_eq_of_nonneg e (edgeFlow_nonneg hyStar e t)]
      ring
    have hIN_opt : ∀ g : GI,
        (∀ w ∈ ineligibleGroupSet T,
          0 ≤ inner ℝ (GameTheory.blockSlice (beckmannGrad v l τ yStar) (.inr g))
            (w - GameTheory.blockSlice yStar (.inr g))) ↔
          IsOptimalIneligible v l τ (edgeFlow yStar) g (GameTheory.blockSlice yStar (.inr g)) := by
      intro g
      have hunit : (∀ w ∈ ineligibleGroupSet T,
          0 ≤ inner ℝ (GameTheory.blockSlice (beckmannGrad v l τ yStar) (.inr g))
            (w - GameTheory.blockSlice yStar (.inr g))) ↔
          IsOptimalIneligible (GE := GE) (fun _ _ ↦ 1) l (fun t ↦ τ t / v t (.inr g))
            (edgeFlow yStar) g (GameTheory.blockSlice yStar (.inr g)) := by
        simp only [hIN_inner g, sub_nonneg, isOptimalIneligible_iff, isMinOn_iff]
        exact ⟨fun h ↦ ⟨(groupFeasibleSet_inr GE GI τ B g) ▸ hblock (.inr g), h⟩, fun h ↦ h.2⟩
      rw [hunit, isOptimalIneligible_iff_edge_min, isOptimalIneligible_iff_edge_min]
      refine and_congr_right fun _ ↦ forall₃_congr fun t e _ ↦ forall_congr' fun e' ↦ ?_
      have hvgt := hv_pos t (.inr g)
      rw [← mul_le_mul_iff_right₀ hvgt]
      simp only [ineligibleEdgeCost_def, one_mul, mul_add]
      have hite : ∀ f : Fin 2, v t (.inr g) * (if f = 0 then τ t / v t (.inr g) else 0) =
          if f = 0 then τ t else 0 := fun f ↦ by
        split_ifs
        · exact mul_div_cancel₀ (τ t) hvgt.ne'
        · exact mul_zero _
      rw [hite e, hite e']
    have hEL_inner : ∀ (g : GE) (w : UserFlow T),
        inner ℝ (GameTheory.blockSlice (beckmannGrad v l τ yStar) (.inl g))
          (w - GameTheory.blockSlice yStar (.inl g)) =
        ∑ t : Fin T, ∑ e : Fin 2,
          l e (edgeFlow yStar (e, t)) * (w (t, e) - yStar (.inl g, t, e)) := by
      intro g w
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      simp only [PiLp.sub_apply, GameTheory.blockSlice_apply, RCLike.inner_apply, conj_trivial,
        beckmannGrad]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      rw [lPos_eq_of_nonneg e (edgeFlow_nonneg hyStar e t)]
      ring
    have hEL_diff : ∀ (hT : T ≠ 0) (g : GE) (w : UserFlow T),
        let t₀ : Fin T := ⟨0, Nat.pos_of_ne_zero hT⟩
        eligibleCost v l (edgeFlow yStar) g w -
            eligibleCost v l (edgeFlow yStar) g (GameTheory.blockSlice yStar (.inl g)) =
          v t₀ (.inl g) * inner ℝ (GameTheory.blockSlice (beckmannGrad v l τ yStar) (.inl g))
            (w - GameTheory.blockSlice yStar (.inl g)) := by
      intro hT g w t₀
      rw [hEL_inner g w, eligibleCost_def, eligibleCost_def, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [GameTheory.blockSlice_apply]
      rw [hv_time g t t₀]
      ring
    have hEL_opt : ∀ g : GE,
        (∀ w ∈ eligibleGroupSet τ B,
          0 ≤ inner ℝ (GameTheory.blockSlice (beckmannGrad v l τ yStar) (.inl g))
            (w - GameTheory.blockSlice yStar (.inl g))) ↔
          IsOptimalEligible v l τ B (edgeFlow yStar) g (GameTheory.blockSlice yStar (.inl g)) := by
      intro g
      have hg : GameTheory.blockSlice yStar (.inl g) ∈ eligibleGroupSet τ B :=
        (groupFeasibleSet_inl GE GI τ B g) ▸ hblock (.inl g)
      rw [isOptimalEligible_iff, isMinOn_iff, iff_true_intro hg, true_and]
      refine forall₂_congr fun w _ ↦ ?_
      rcases eq_or_ne T 0 with rfl | hT
      · simp [hEL_inner g w, eligibleCost_def]
      · rw [← sub_nonneg (a := eligibleCost v l (edgeFlow yStar) g _), hEL_diff hT g w,
          mul_nonneg_iff_of_pos_left (hv_pos ⟨0, Nat.pos_of_ne_zero hT⟩ (.inl g))]
    constructor
    · intro h
      refine ⟨hyStar,
        fun g ↦ (hIN_opt g).mp (fun w hw ↦ (h (.inr g)).2 w (by rwa [groupFeasibleSet_inr])),
        fun g ↦ (hEL_opt g).mp (fun w hw ↦ (h (.inl g)).2 w (by rwa [groupFeasibleSet_inl]))⟩
    · rintro ⟨_, hI, hE⟩ i
      cases i with
      | inl g =>
        refine ⟨hblock (.inl g), fun w hw ↦ (hEL_opt g).mpr (hE g) w ?_⟩
        rwa [← groupFeasibleSet_inl GE GI τ B g]
      | inr g =>
        refine ⟨hblock (.inr g), fun w hw ↦ (hIN_opt g).mpr (hI g) w ?_⟩
        rwa [← groupFeasibleSet_inr GE GI τ B g]
  · constructor
    · rintro ⟨hy, _⟩; exact absurd hy hyStar
    · intro h; rw [isCBCPEquilibrium_def] at h; exact absurd h.1 hyStar

/-- Sufficiency direction of convex-program equilibrium computation: when all values of time are
positive, eligible values of time are time-invariant, and latency functions are continuous and
monotone on `Set.Ici 0`, every minimizer `yStar` of `convexProgramObj v l τ` on
`feasibleFlows GE GI τ B` is a CBCP `(τ, B)`-equilibrium. -/
theorem isCBCPEquilibrium_of_isMinOn_convexProgramObj {GE GI : Type*} [Fintype GE] [Fintype GI]
    {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g)
    (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g))
    {l : Fin 2 → ℝ → ℝ} (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (hl_mono : ∀ e, MonotoneOn (l e) (Set.Ici 0)) {τ : Fin T → ℝ} {B : ℝ}
    {yStar : Flow GE GI T} (hyStar : yStar ∈ feasibleFlows GE GI τ B)
    (hmin : IsMinOn (convexProgramObj v l τ) (feasibleFlows GE GI τ B) yStar) :
    IsCBCPEquilibrium v l τ B yStar :=
  (isMinOn_convexProgramObj_iff_isCBCPEquilibrium hv_pos hv_time hl_cont hl_mono).mp ⟨hyStar, hmin⟩

end GradientAndTheorem2

/-! ### Edge-Flow Uniqueness via Strict Convexity of the Convex Program -/

section EdgeUniquenessFromConvexProgram

/-- For any function `f` that is continuous and strictly monotone on `Set.Ici 0`, its antiderivative
`x ↦ ∫ ω in (0 : ℝ)..x, f ω` is strictly convex on `Set.Ici 0`. -/
theorem strictConvexOn_intervalIntegral_of_strictMonoOn {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_strict : StrictMonoOn f (Set.Ici 0)) :
    StrictConvexOn ℝ (Set.Ici 0) (fun x ↦ ∫ ω in (0 : ℝ)..x, f ω) := by
  let l : Fin 2 → ℝ → ℝ := fun _ ↦ f
  have hl : ∀ e, ContinuousOn (l e) (Set.Ici 0) := fun _ ↦ hf_cont
  let F : ℝ → ℝ := fun x ↦ ∫ ω in (0 : ℝ)..x, lPos l 0 ω
  have hF_deriv : StrictMonoOn (deriv F) (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    intro x hx y hy hxy
    rw [(hasDerivAt_integral_lPos hl 0 x).deriv, lPos_eq_of_nonneg 0 hx.le,
      (hasDerivAt_integral_lPos hl 0 y).deriv, lPos_eq_of_nonneg 0 hy.le]
    exact hf_strict (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) hxy
  exact (StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0)
    (continuous_integral_lPos hl 0).continuousOn hF_deriv).congr
      fun x hx ↦ intervalIntegral_lPos_eq 0 hx

/-- Aggregate edge-flow uniqueness for convex-program minimizers under continuous, strictly
monotone latencies on `Set.Ici 0`, proved directly from strict convexity of the potential
integrals. -/
theorem eq_edgeFlow_of_isMinOn_convexProgramObj {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (hl_strict : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {τ : Fin T → ℝ} {B : ℝ}
    {y₁ y₂ : Flow GE GI T} (hy₁ : y₁ ∈ feasibleFlows GE GI τ B)
    (hy₂ : y₂ ∈ feasibleFlows GE GI τ B)
    (hmin₁ : IsMinOn (convexProgramObj v l τ) (feasibleFlows GE GI τ B) y₁)
    (hmin₂ : IsMinOn (convexProgramObj v l τ) (feasibleFlows GE GI τ B) y₂) :
    edgeFlow y₁ = edgeFlow y₂ := by
  by_contra hne
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum_half : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  let yMid : Flow GE GI T := (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂
  have hyMid : yMid ∈ feasibleFlows GE GI τ B :=
    convex_feasibleFlows GE GI τ B hy₁ hy₂ hhalf.le hhalf.le hsum_half
  have hsc : ∀ e : Fin 2, StrictConvexOn ℝ (Set.Ici 0) (fun x ↦ ∫ ω in (0 : ℝ)..x, l e ω) :=
    fun e ↦ strictConvexOn_intervalIntegral_of_strictMonoOn (hl_cont e) (hl_strict e)
  have hedge_mid : ∀ e t,
      edgeFlow yMid (e, t) = (1 / 2 : ℝ) • edgeFlow y₁ (e, t) + (1 / 2 : ℝ) • edgeFlow y₂ (e, t) :=
    fun e t ↦ by simpa [yMid, smul_eq_mul] using edgeFlow_convex_comb y₁ y₂ (1 / 2) (1 / 2) e t
  have hcoord_le : ∀ (t : Fin T) (e : Fin 2),
      (∫ ω in (0 : ℝ)..edgeFlow yMid (e, t), l e ω) ≤
        (1 / 2 : ℝ) * (∫ ω in (0 : ℝ)..edgeFlow y₁ (e, t), l e ω) +
          (1 / 2 : ℝ) * (∫ ω in (0 : ℝ)..edgeFlow y₂ (e, t), l e ω) := fun t e ↦ by
    rw [hedge_mid e t]
    simpa only [smul_eq_mul] using (hsc e).convexOn.2
      (edgeFlow_nonneg hy₁ e t) (edgeFlow_nonneg hy₂ e t) hhalf.le hhalf.le hsum_half
  obtain ⟨e₀, t₀, hne₀⟩ : ∃ (e₀ : Fin 2) (t₀ : Fin T),
      edgeFlow y₁ (e₀, t₀) ≠ edgeFlow y₂ (e₀, t₀) := by
    by_contra! heq
    exact hne (by ext ⟨e, t⟩; exact heq e t)
  have hcoord_lt : (∫ ω in (0 : ℝ)..edgeFlow yMid (e₀, t₀), l e₀ ω) <
      (1 / 2 : ℝ) * (∫ ω in (0 : ℝ)..edgeFlow y₁ (e₀, t₀), l e₀ ω) +
        (1 / 2 : ℝ) * (∫ ω in (0 : ℝ)..edgeFlow y₂ (e₀, t₀), l e₀ ω) := by
    rw [hedge_mid e₀ t₀]
    simpa only [smul_eq_mul] using (hsc e₀).2
      (edgeFlow_nonneg hy₁ e₀ t₀) (edgeFlow_nonneg hy₂ e₀ t₀) hne₀ hhalf hhalf hsum_half
  have hpot_lt :
      (∑ t : Fin T, ∑ e : Fin 2, ∫ ω in (0 : ℝ)..edgeFlow yMid (e, t), l e ω) <
        (1 / 2 : ℝ) * (∑ t : Fin T, ∑ e : Fin 2, ∫ ω in (0 : ℝ)..edgeFlow y₁ (e, t), l e ω) +
          (1 / 2 : ℝ) *
            (∑ t : Fin T, ∑ e : Fin 2, ∫ ω in (0 : ℝ)..edgeFlow y₂ (e, t), l e ω) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨t₀, Finset.mem_univ t₀, ?_⟩
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun e _ ↦ hcoord_le t e
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_lt_sum (fun e _ ↦ hcoord_le t₀ e) ⟨e₀, Finset.mem_univ _, hcoord_lt⟩
  have htoll_eq :
      (∑ t : Fin T, ∑ g : GI, yMid (.inr g, t, 0) * τ t / v t (.inr g)) =
        (1 / 2 : ℝ) * (∑ t : Fin T, ∑ g : GI, y₁ (.inr g, t, 0) * τ t / v t (.inr g)) +
          (1 / 2 : ℝ) * (∑ t : Fin T, ∑ g : GI, y₂ (.inr g, t, 0) * τ t / v t (.inr g)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ by
      simp only [yMid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hobj_lt : convexProgramObj v l τ yMid <
      (1 / 2 : ℝ) * convexProgramObj v l τ y₁ + (1 / 2 : ℝ) * convexProgramObj v l τ y₂ := by
    simp only [convexProgramObj_def, Finset.sum_add_distrib]
    linarith
  linarith [isMinOn_iff.mp hmin₁ yMid hyMid, isMinOn_iff.mp hmin₂ yMid hyMid]

/-- Aggregate edge-flow uniqueness for convex-program minimizers under continuous, monotone,
and strictly convex latencies on `Set.Ici 0`. -/
theorem eq_edgeFlow_of_isMinOn_convexProgramObj_of_strictConvexOn {GE GI : Type*} [Fintype GE]
    [Fintype GI] {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (hl_sc : ∀ e, StrictConvexOn ℝ (Set.Ici 0) (l e))
    (hl_mono : ∀ e, MonotoneOn (l e) (Set.Ici 0)) {τ : Fin T → ℝ} {B : ℝ}
    {y₁ y₂ : Flow GE GI T} (hy₁ : y₁ ∈ feasibleFlows GE GI τ B)
    (hy₂ : y₂ ∈ feasibleFlows GE GI τ B)
    (hmin₁ : IsMinOn (convexProgramObj v l τ) (feasibleFlows GE GI τ B) y₁)
    (hmin₂ : IsMinOn (convexProgramObj v l τ) (feasibleFlows GE GI τ B) y₂) :
    edgeFlow y₁ = edgeFlow y₂ :=
  eq_edgeFlow_of_isMinOn_convexProgramObj hl_cont
    (fun e ↦ strictMonoOn_of_strictConvexOn_monotoneOn (hl_sc e) (hl_mono e))
    hy₁ hy₂ hmin₁ hmin₂

/-- Aggregate edge-flow uniqueness for CBCP `(τ, B)`-equilibria under positive values of time,
time-invariant eligible values of time, and continuous, monotone, strictly convex latency functions
on `Set.Ici 0`, proved via convex-program potential strict convexity. -/
theorem eq_edgeFlow_of_isCBCPEquilibrium_of_timeInvariant {GE GI : Type*} [Fintype GE] [Fintype GI]
    {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g)
    (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g))
    {l : Fin 2 → ℝ → ℝ} (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (hl_sc : ∀ e, StrictConvexOn ℝ (Set.Ici 0) (l e))
    (hl_mono : ∀ e, MonotoneOn (l e) (Set.Ici 0)) {τ : Fin T → ℝ} {B : ℝ}
    {y₁ y₂ : Flow GE GI T} (hy₁ : IsCBCPEquilibrium v l τ B y₁)
    (hy₂ : IsCBCPEquilibrium v l τ B y₂) :
    edgeFlow y₁ = edgeFlow y₂ := by
  obtain ⟨hf₁, hm₁⟩ :=
    (isMinOn_convexProgramObj_iff_isCBCPEquilibrium hv_pos hv_time hl_cont hl_mono).mpr hy₁
  obtain ⟨hf₂, hm₂⟩ :=
    (isMinOn_convexProgramObj_iff_isCBCPEquilibrium hv_pos hv_time hl_cont hl_mono).mpr hy₂
  exact eq_edgeFlow_of_isMinOn_convexProgramObj_of_strictConvexOn hl_cont hl_sc hl_mono
    hf₁ hf₂ hm₁ hm₂

end EdgeUniquenessFromConvexProgram

end Papers.arxiv_2210_15907
