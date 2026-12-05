module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01055.WaveCauchy
public import Papers.arxiv_2205_01055.WaveClassicalUpgrade
public import Papers.arxiv_2205_01055.WaveConeUniqueness

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Backward-Cone Cutoff Localization and Classical Cone Duhamel Representation

Constructs local mild and classical backward-cone solutions without global boundedness hypotheses
via `ContDiffBump` cutoffs (`exists_isNormalizedMildWaveSolOn_cone_of_locC1`,
`exists_classicalConeSol_of_locC2C1`), defines the domain-restricted classical solution predicate
`IsClassicalConeWaveSol` and its rescaling and domain equivalences, and proves Duhamel
representation (`isNormalizedMildWaveSolOn_of_classicalCone`) and backward-cone uniqueness
(`eq_of_isClassicalConeWaveSol_cone`, `eq_of_isClassicalConeWaveSol_cone_general`) for classical
cone solutions (`main.tex`, Section 1 lines 308–317, Appendix B
lines 745–766).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace intervalIntegral
open scoped ContDiff Topology

/-! ### 1. Smooth Cutoff Localization and Classical Backward-Cone Predicate -/

section CutoffLocalization

private def smoothCutoffBump (x₀ r R : ℝ) (hr : 0 < r) (hR : r < R) : ContDiffBump x₀ where
  rIn := (r + R) / 2
  rOut := R
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

private lemma smoothCutoff_eventuallyEq_one {x₀ r R : ℝ} (hr : 0 < r) (hR : r < R) {y : ℝ}
    (hy : y ∈ Icc (x₀ - r) (x₀ + r)) :
    (smoothCutoffBump x₀ r R hr hR : ℝ → ℝ) =ᶠ[𝓝 y] 1 := by
  refine (smoothCutoffBump x₀ r R hr hR).eventuallyEq_one_of_mem_ball ?_
  rw [Metric.mem_ball, Real.dist_eq]
  change |y - x₀| < (r + R) / 2
  exact abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩

private lemma smoothCutoff_eventuallyEq_zero {x₀ r R : ℝ} (hr : 0 < r) (hR : r < R) {y : ℝ}
    (hy : R < |y - x₀|) :
    (smoothCutoffBump x₀ r R hr hR : ℝ → ℝ) =ᶠ[𝓝 y] 0 := by
  have hopen : IsOpen {z : ℝ | R < |z - x₀|} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
  filter_upwards [hopen.mem_nhds hy] with z hz
  exact (smoothCutoffBump x₀ r R hr hR).zero_of_le_dist (by rw [Real.dist_eq]; exact hz.le)

private lemma continuous_bound_of_compact_zero_outside {x₀ R' : ℝ} {h : ℝ → ℝ}
    (hc : Continuous h) (hzero : ∀ y, R' ≤ |y - x₀| → h y = 0) :
    ∃ M ≥ 0, ∀ y, |h y| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn h (Icc (x₀ - R') (x₀ + R')))
  refine ⟨max M₀ 0, le_max_right _ _, fun y ↦ ?_⟩
  by_cases hy : R' ≤ |y - x₀|
  · rw [hzero y hy, abs_zero]; exact le_max_right _ _
  · push Not at hy
    have hmem : y ∈ Icc (x₀ - R') (x₀ + R') := ⟨by linarith [(abs_lt.1 hy).1],
      by linarith [(abs_lt.1 hy).2]⟩
    exact ((Real.norm_eq_abs _).symm.trans_le (hM₀ y hmem)).trans (le_max_left _ _)

private lemma exists_bounded_cutoff_locC1 {x₀ r R : ℝ} (hr : 0 < r) (hR : r < R)
    {f f' g : ℝ → ℝ} (hf_deriv : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f')
    (hg : Continuous g) :
    ∃ fc fc' gc : ℝ → ℝ, (∀ y, HasDerivAt fc (fc' y) y) ∧ Continuous fc' ∧ Continuous gc ∧
      (∀ y ∈ Icc (x₀ - r) (x₀ + r), fc y = f y ∧ fc' y = f' y ∧ gc y = g y) ∧
      (∃ A B : ℝ, (∀ y, |fc' y| ≤ A) ∧ (∀ y, |gc y| ≤ B)) := by
  let χ := smoothCutoffBump x₀ r R hr hR
  have hχ_c : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf_deriv x).continuousAt
  let fc : ℝ → ℝ := fun y ↦ χ y * f y
  let fc' : ℝ → ℝ := fun y ↦ deriv (χ : ℝ → ℝ) y * f y + χ y * f' y
  let gc : ℝ → ℝ := fun y ↦ χ y * g y
  have hfc' : Continuous fc' :=
    ((hχ_c.of_le (by simp)).continuous_deriv_one.mul hf_cont).add (χ.continuous.mul hf')
  have hgc : Continuous gc := χ.continuous.mul hg
  have hloc : ∀ y ∈ Icc (x₀ - r) (x₀ + r), fc y = f y ∧ fc' y = f' y ∧ gc y = g y := fun y hy ↦ by
    have h1 := smoothCutoff_eventuallyEq_one hr hR hy
    have hd0 : deriv (χ : ℝ → ℝ) y = 0 := h1.deriv_eq.trans (hasDerivAt_const y (1 : ℝ)).deriv
    simp [fc, fc', gc, χ, h1.eq_of_nhds, hd0]
  have hfc'_0 : ∀ y, R + 1 ≤ |y - x₀| → fc' y = 0 := fun y hy ↦ by
    have h0 := smoothCutoff_eventuallyEq_zero hr hR (by linarith)
    have hd0 : deriv (χ : ℝ → ℝ) y = 0 := h0.deriv_eq.trans (hasDerivAt_const y (0 : ℝ)).deriv
    simp [fc', χ, h0.eq_of_nhds, hd0]
  have hgc_0 : ∀ y, R + 1 ≤ |y - x₀| → gc y = 0 := fun y hy ↦ by
    simp [gc, χ, (smoothCutoff_eventuallyEq_zero hr hR (by linarith)).eq_of_nhds]
  obtain ⟨A, _, hA⟩ := continuous_bound_of_compact_zero_outside hfc' hfc'_0
  obtain ⟨B, _, hB⟩ := continuous_bound_of_compact_zero_outside hgc hgc_0
  exact ⟨fc, fc', gc, fun y ↦ ((hχ_c.differentiable (by simp) y).hasDerivAt).mul (hf_deriv y),
    hfc', hgc, hloc, A, B, hA, hB⟩

/-- **Local mild backward-cone existence without global bounds**: for any `α x₀ : ℝ` and any
locally $C^1 \times C^0$ initial data `(f, f', g)` (no boundedness assumed), there exist `t₀ > 0`
and `(u, v)` solving `IsNormalizedMildWaveSolOn α (Wave1D.backwardLightCone 1 t₀ x₀) f g u v`. -/
theorem exists_isNormalizedMildWaveSolOn_cone_of_locC1 (α x₀ : ℝ) {f f' g : ℝ → ℝ}
    (hf_deriv : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') (hg : Continuous g) :
    ∃ t₀ > 0, ∃ u v : ℝ → ℝ → ℝ,
      IsNormalizedMildWaveSolOn α (Wave1D.backwardLightCone 1 t₀ x₀) f g u v := by
  obtain ⟨fc, fc', gc, hfc_d, hfc', hgc, hloc, A, B, hfc'b, hgcb⟩ :=
    exists_bounded_cutoff_locC1 (x₀ := x₀) zero_lt_one one_lt_two hf_deriv hf' hg
  obtain ⟨t_slab, ht_slab, u, v, hsol, _⟩ :=
    exists_isNormalizedMildWaveSolOn_slab α hfc_d hfc' hgc hfc'b hgcb
  set t₀ : ℝ := min t_slab 1
  have hD_sub : Wave1D.backwardLightCone 1 t₀ x₀ ⊆ Ico 0 t_slab ×ˢ univ := fun p hp ↦
    ⟨⟨hp.1, by have := abs_nonneg (p.2 - x₀); linarith [hp.2, min_le_left t_slab 1]⟩, trivial⟩
  have hm := hsol.mono hD_sub fun p hp q hq ↦
    Wave1D.backwardLightCone_downward_closed hp hq.1 hq.2.2
  refine ⟨t₀, lt_min ht_slab zero_lt_one, u, v, hm.1, hm.2.1, hm.2.2.1, fun p hp ↦ ?_,
    hm.2.2.2.2⟩
  rw [hm.2.2.2.1 p hp]
  have hpt : ∀ y, |y - p.2| ≤ p.1 → y ∈ Icc (x₀ - 1) (x₀ + 1) := fun y hy ↦ by
    have h1 := abs_sub_le y p.2 x₀
    have h2 : |y - x₀| < 1 := by linarith [hp.2, min_le_right t_slab 1]
    exact ⟨by linarith [(abs_lt.1 h2).1], by linarith [(abs_lt.1 h2).2]⟩
  have hint : ∫ y in (p.2 - p.1)..(p.2 + p.1), gc y = ∫ y in (p.2 - p.1)..(p.2 + p.1), g y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le (by linarith [hp.1])] at hy
      exact (hloc y (hpt y (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩))).2.2
  rw [dAlembert_def, dAlembert_def,
    (hloc _ (hpt _ (by simp [abs_of_nonneg hp.1]))).1,
    (hloc _ (hpt _ (by simp [abs_of_nonneg hp.1]))).1, hint]

/-- Classical cone/domain solution of $\partial_t^2 u = \alpha (\partial_x u)^2 +
\beta \partial_x^2 u$ on a space-time domain $D \subseteq [0, \infty) \times \mathbb{R}$. -/
@[expose] def IsClassicalConeWaveSol (α β : ℝ) (D : Set (ℝ × ℝ)) (f g : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  D ⊆ Ici 0 ×ˢ univ ∧ ContDiffOn ℝ 1 (uncurry u) D ∧
    ContDiffOn ℝ 2 (uncurry u) (D ∩ (Ioi 0 ×ˢ univ)) ∧
    (∀ x, (0, x) ∈ D → u 0 x = f x ∧ HasDerivWithinAt (fun t ↦ u t x) (g x) (Ici 0) 0) ∧
    ∀ p ∈ D ∩ (Ioi 0 ×ˢ univ), deriv (fun s ↦ deriv (fun r ↦ u r p.2) s) p.1 =
      α * (deriv (u p.1) p.2) ^ 2 + β * deriv (deriv (u p.1)) p.2

/-- Definitional unfolding of `IsClassicalConeWaveSol`. -/
theorem isClassicalConeWaveSol_def (α β : ℝ) (D : Set (ℝ × ℝ)) (f g : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsClassicalConeWaveSol α β D f g u ↔
      D ⊆ Ici 0 ×ˢ univ ∧ ContDiffOn ℝ 1 (uncurry u) D ∧
        ContDiffOn ℝ 2 (uncurry u) (D ∩ (Ioi 0 ×ˢ univ)) ∧
        (∀ x, (0, x) ∈ D → u 0 x = f x ∧ HasDerivWithinAt (fun t ↦ u t x) (g x) (Ici 0) 0) ∧
        ∀ p ∈ D ∩ (Ioi 0 ×ˢ univ), deriv (fun s ↦ deriv (fun r ↦ u r p.2) s) p.1 =
          α * (deriv (u p.1) p.2) ^ 2 + β * deriv (deriv (u p.1)) p.2 := by rfl

/-- Simp characterization of `IsClassicalConeWaveSol`. -/
@[simp, grind =]
theorem isClassicalConeWaveSol_iff {α β : ℝ} {D : Set (ℝ × ℝ)} {f g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} :
    IsClassicalConeWaveSol α β D f g u ↔
      D ⊆ Ici 0 ×ˢ univ ∧ ContDiffOn ℝ 1 (uncurry u) D ∧
        ContDiffOn ℝ 2 (uncurry u) (D ∩ (Ioi 0 ×ˢ univ)) ∧
        (∀ x, (0, x) ∈ D → u 0 x = f x ∧ HasDerivWithinAt (fun t ↦ u t x) (g x) (Ici 0) 0) ∧
        ∀ p ∈ D ∩ (Ioi 0 ×ˢ univ), deriv (fun s ↦ deriv (fun r ↦ u r p.2) s) p.1 =
          α * (deriv (u p.1) p.2) ^ 2 + β * deriv (deriv (u p.1)) p.2 := by rfl

/-- Normalized ($\beta = 1$) classical cone/domain solution of $u_{tt} - u_{xx} = \alpha u_x^2$. -/
@[expose] def IsClassicalNormalizedConeSol (α : ℝ) (D : Set (ℝ × ℝ)) (f g : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  IsClassicalConeWaveSol α 1 D f g u

/-- Definitional unfolding of `IsClassicalNormalizedConeSol`. -/
theorem isClassicalNormalizedConeSol_def (α : ℝ) (D : Set (ℝ × ℝ)) (f g : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsClassicalNormalizedConeSol α D f g u ↔ IsClassicalConeWaveSol α 1 D f g u := by rfl

/-- Simp characterization of `IsClassicalNormalizedConeSol`. -/
@[simp, grind =]
theorem isClassicalNormalizedConeSol_iff {α : ℝ} {D : Set (ℝ × ℝ)} {f g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} :
    IsClassicalNormalizedConeSol α D f g u ↔ IsClassicalConeWaveSol α 1 D f g u := by rfl

/-- Restricting a classical cone solution `IsClassicalConeWaveSol` to any subdomain `D' ⊆ D`. -/
theorem IsClassicalConeWaveSol.mono {α β : ℝ} {D D' : Set (ℝ × ℝ)} {f g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hsub : D' ⊆ D) (h : IsClassicalConeWaveSol α β D f g u) :
    IsClassicalConeWaveSol α β D' f g u :=
  ⟨hsub.trans h.1, h.2.1.mono hsub, h.2.2.1.mono (inter_subset_inter_left _ hsub),
    fun x hx ↦ h.2.2.2.1 x (hsub hx), fun p hp ↦ h.2.2.2.2 p ⟨hsub hp.1, hp.2⟩⟩

/-- Equivalence between `IsClassicalConeWaveSol` on `[0, ∞) × ℝ` and
`IsGlobalCosmologicalWaveSol`. -/
theorem isClassicalConeWaveSol_Ici_iff {α β : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsClassicalConeWaveSol α β (Ici 0 ×ˢ univ) f g u ↔ IsGlobalCosmologicalWaveSol α β f g u := by
  have hi : (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) ∩ (Ioi 0 ×ˢ (univ : Set ℝ)) = Ioi 0 ×ˢ univ :=
    inter_eq_right.2 (prod_mono Ioi_subset_Ici_self Subset.rfl)
  rw [isClassicalConeWaveSol_iff, isGlobalCosmologicalWaveSol_iff, hi]
  exact ⟨fun ⟨_, hc1, hc2, h0, hp⟩ ↦ ⟨hc1, hc2, fun x ↦ (h0 x ⟨le_rfl, trivial⟩).1,
      fun x ↦ (h0 x ⟨le_rfl, trivial⟩).2, fun t ht x ↦ hp (t, x) ⟨ht, trivial⟩⟩,
    fun ⟨hc1, hc2, hf, hg, hp⟩ ↦ ⟨Subset.rfl, hc1, hc2, fun x _ ↦ ⟨hf x, hg x⟩,
      fun p hq ↦ hp p.1 hq.1 p.2⟩⟩

/-- Equivalence between `IsClassicalConeWaveSol` on `[0, T) × ℝ` (`T > 0`) and
`IsCosmologicalWaveSolBefore`. -/
theorem isClassicalConeWaveSol_Ico_iff {α β T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} :
    IsClassicalConeWaveSol α β (Ico 0 T ×ˢ univ) f g u ↔
      IsCosmologicalWaveSolBefore α β T f g u := by
  have hi : (Ico (0 : ℝ) T ×ˢ (univ : Set ℝ)) ∩ (Ioi 0 ×ˢ (univ : Set ℝ)) =
      Ioo 0 T ×ˢ univ := by
    ext ⟨t, x⟩; simp only [mem_inter_iff, mem_prod, mem_Ico, mem_Ioi, mem_Ioo, mem_univ, and_true]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1⟩⟩
  rw [isClassicalConeWaveSol_iff, isCosmologicalWaveSolBefore_iff, hi]
  exact ⟨fun ⟨_, hc1, hc2, h0, hp⟩ ↦ ⟨hT, hc1, hc2, fun x ↦ (h0 x ⟨⟨le_rfl, hT⟩, trivial⟩).1,
      fun x ↦ (h0 x ⟨⟨le_rfl, hT⟩, trivial⟩).2, fun t ht x ↦ hp (t, x) ⟨ht, trivial⟩⟩,
    fun ⟨_, hc1, hc2, hf, hg, hp⟩ ↦ ⟨prod_mono Ico_subset_Ici_self Subset.rfl, hc1, hc2,
      fun x _ ↦ ⟨hf x, hg x⟩, fun p hq ↦ hp p.1 hq.1 p.2⟩⟩

/-- Equivalence between `IsClassicalConeWaveSol` on `Wave1D.coneLifespanDomain T` (for positive
$(1/\sqrt{\beta})$-Lipschitz `T`) and `IsConeLifespanWaveSol`. -/
theorem isClassicalConeWaveSol_lifespanDomain_iff {α β : ℝ} {T f g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hT : ∀ x, 0 < T x) (hLip : ∀ x y, Real.sqrt β * |T x - T y| ≤ |x - y|) :
    IsClassicalConeWaveSol α β (Wave1D.coneLifespanDomain T) f g u ↔
      IsConeLifespanWaveSol α β T f g u := by
  have hi : Wave1D.coneLifespanDomain T ∩ (Ioi 0 ×ˢ univ) = lifespanInterior T := by
    ext ⟨t, x⟩; simp only [mem_inter_iff, Wave1D.mem_coneLifespanDomain_iff, mem_prod, mem_Ioi,
      mem_univ, and_true, mem_lifespanInterior_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1⟩⟩
  rw [isClassicalConeWaveSol_iff, isConeLifespanWaveSol_iff, hi]
  exact ⟨fun ⟨_, hc1, hc2, h0, hp⟩ ↦ ⟨hT, hLip, hc1, hc2, fun x ↦ (h0 x ⟨le_rfl, hT x⟩).1,
      fun x ↦ (h0 x ⟨le_rfl, hT x⟩).2, hp⟩,
    fun ⟨_, _, hc1, hc2, hf, hg, hp⟩ ↦ ⟨fun p hq ↦ ⟨hq.1, trivial⟩, hc1, hc2,
      fun x _ ↦ ⟨hf x, hg x⟩, hp⟩⟩

/-- Spatial rescaling equivalence for `IsClassicalConeWaveSol` between `(α, β)` (`β > 0`) and
`(α / β, 1)` on any space-time domain `D`. -/
theorem isClassicalConeWaveSol_scale_iff {α β : ℝ} (hβ : 0 < β) {D : Set (ℝ × ℝ)}
    {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsClassicalConeWaveSol (α / β) 1
        ((fun p : ℝ × ℝ ↦ (p.1, Real.sqrt β * p.2)) ⁻¹' D)
        (fun x ↦ f (Real.sqrt β * x)) (fun x ↦ g (Real.sqrt β * x))
        (fun t x ↦ u t (Real.sqrt β * x)) ↔
      IsClassicalConeWaveSol α β D f g u := by
  set sβ := Real.sqrt β
  have hs : sβ ≠ 0 := (Real.sqrt_pos.2 hβ).ne'
  have hsq : sβ ^ 2 = β := Real.sq_sqrt hβ.le
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, sβ * p.2)
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 / sβ)
  have hΦc : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hΨc : ContDiff ℝ ∞ Ψ := contDiff_fst.prodMk (contDiff_snd.div_const sβ)
  have hΦΨ : ∀ p, Φ (Ψ p) = p := fun ⟨_, y⟩ ↦ by ext <;> simp [Φ, Ψ, mul_div_cancel₀ y hs]
  have hu_inv : uncurry u = uncurry (fun t x ↦ u t (sβ * x)) ∘ Ψ := by
    ext ⟨_, y⟩; simp [Ψ, mul_div_cancel₀ y hs]
  have hpre : (Φ ⁻¹' D) ∩ (Ioi 0 ×ˢ univ) = Φ ⁻¹' (D ∩ (Ioi 0 ×ˢ univ)) := by ext ⟨_, _⟩; simp [Φ]
  have hpde_pt : ∀ t x,
      (deriv (fun s ↦ deriv (fun r ↦ u r (sβ * x)) s) t =
        (α / β) * (deriv (fun y ↦ u t (sβ * y)) x) ^ 2 +
          1 * deriv (deriv fun y ↦ u t (sβ * y)) x) ↔
      (deriv (fun s ↦ deriv (fun r ↦ u r (sβ * x)) s) t =
        α * (deriv (u t) (sβ * x)) ^ 2 + β * deriv (deriv (u t)) (sβ * x)) := fun t x ↦ by
    have hd1 : deriv (fun y ↦ u t (sβ * y)) = fun y ↦ sβ * deriv (u t) (sβ * y) := funext fun y ↦ by
      rw [deriv_comp_mul_left (f := u t), smul_eq_mul]
    have hd2 : deriv (deriv fun y ↦ u t (sβ * y)) x = β * deriv (deriv (u t)) (sβ * x) := by
      rw [hd1, deriv_const_mul_field, deriv_comp_mul_left (f := deriv (u t)), smul_eq_mul,
        ← mul_assoc, ← sq, hsq]
    have hβ' : β ≠ 0 := hβ.ne'
    rw [hd2, hd1, show (α / β) * (sβ * deriv (u t) (sβ * x)) ^ 2 +
        1 * (β * deriv (deriv (u t)) (sβ * x)) =
        α * (deriv (u t) (sβ * x)) ^ 2 + β * deriv (deriv (u t)) (sβ * x) by
      calc (α / β) * (sβ * deriv (u t) (sβ * x)) ^ 2 +
            1 * (β * deriv (deriv (u t)) (sβ * x))
          = (α / β) * (sβ ^ 2 * (deriv (u t) (sβ * x)) ^ 2) +
              β * deriv (deriv (u t)) (sβ * x) := by ring
        _ = α * (deriv (u t) (sβ * x)) ^ 2 + β * deriv (deriv (u t)) (sβ * x) := by
            rw [hsq]; field_simp]
  rw [isClassicalConeWaveSol_iff, isClassicalConeWaveSol_iff, hpre]
  exact ⟨fun ⟨hsub, hc1, hc2, h0, hp⟩ ↦
      ⟨fun p hq ↦ ⟨(hsub (by simpa [Φ, Ψ, hΦΨ p] using hq : Ψ p ∈ Φ ⁻¹' D)).1, trivial⟩,
       hu_inv ▸ hc1.comp (hΨc.of_le (by simp)).contDiffOn
         (fun p hq ↦ by simpa [Φ, Ψ, hΦΨ p] using hq),
       hu_inv ▸ hc2.comp (hΨc.of_le (by simp)).contDiffOn
         (fun p hq ↦ by simpa [Φ, Ψ, hΦΨ p] using hq),
       fun y hy ↦ by
         simpa [mul_div_cancel₀ y hs] using
           h0 (y / sβ) (by simpa [Φ, mul_div_cancel₀ y hs] using hy),
       fun ⟨t, y⟩ ⟨hy, hy0⟩ ↦ by
         simpa [mul_div_cancel₀ y hs] using
           (hpde_pt t (y / sβ)).1 (hp (t, y / sβ) ⟨by simpa [Φ, mul_div_cancel₀ y hs] using hy,
             hy0.1, trivial⟩)⟩,
    fun ⟨hsub, hc1, hc2, h0, hp⟩ ↦
      ⟨fun p hq ↦ ⟨(hsub hq).1, trivial⟩,
       hc1.comp (hΦc.of_le (by simp)).contDiffOn (fun _ hq ↦ hq),
       hc2.comp (hΦc.of_le (by simp)).contDiffOn (fun _ hq ↦ hq),
       fun x hx ↦ h0 (sβ * x) hx, fun ⟨t, x⟩ ⟨hq, hq0⟩ ↦
         (hpde_pt t x).2 (hp (t, sβ * x) ⟨hq, hq0.1, trivial⟩)⟩⟩

/-- **Local classical backward-cone existence without global bounds**: for any `α x₀ : ℝ`,
`ContDiff ℝ 2 f`, and `ContDiff ℝ 1 g` (no boundedness assumed), there exist `t₀ > 0` and
`u : ℝ → ℝ → ℝ` solving `IsClassicalConeWaveSol α 1 (Wave1D.backwardLightCone 1 t₀ x₀) f g u`. -/
theorem exists_classicalConeSol_of_locC2C1 (α x₀ : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ∃ t₀ > 0, ∃ u : ℝ → ℝ → ℝ,
      IsClassicalConeWaveSol α 1 (Wave1D.backwardLightCone 1 t₀ x₀) f g u := by
  let χ := smoothCutoffBump x₀ 1 2 zero_lt_one one_lt_two
  let fc : ℝ → ℝ := fun y ↦ χ y * f y
  let gc : ℝ → ℝ := fun y ↦ χ y * g y
  have hfc : ContDiff ℝ 2 fc := (contDiff_infty.mp χ.contDiff 2).mul hf
  have hgc : ContDiff ℝ 1 gc := (contDiff_infty.mp χ.contDiff 1).mul hg
  have hzero : ∀ φ : ℝ → ℝ, ∀ y, 3 ≤ |y - x₀| → (fun z ↦ χ z * φ z) =ᶠ[𝓝 y] 0 := fun φ y hy ↦ by
    filter_upwards [smoothCutoff_eventuallyEq_zero zero_lt_one one_lt_two (by linarith)]
      with z hz; simp [χ, hz]
  obtain ⟨A₁, _, hA₁⟩ := continuous_bound_of_compact_zero_outside
    (hfc.of_le one_le_two).continuous_deriv_one
    fun y hy ↦ (hzero f y hy).deriv_eq.trans (hasDerivAt_const y (0 : ℝ)).deriv
  obtain ⟨A₂, _, hA₂⟩ := continuous_bound_of_compact_zero_outside
    (((contDiff_succ_iff_deriv (n := 1)).1 hfc).2.2.continuous_deriv_one)
    fun y hy ↦ by
      rw [(hzero f y hy).deriv.deriv_eq,
        show deriv (0 : ℝ → ℝ) = fun _ ↦ 0 from funext fun z ↦ (hasDerivAt_const z (0 : ℝ)).deriv]
      exact (hasDerivAt_const y (0 : ℝ)).deriv
  obtain ⟨B₀, _, hB₀⟩ := continuous_bound_of_compact_zero_outside hgc.continuous
    fun y hy ↦ (hzero g y hy).eq_of_nhds
  obtain ⟨B₁, _, hB₁⟩ := continuous_bound_of_compact_zero_outside hgc.continuous_deriv_one
    fun y hy ↦ (hzero g y hy).deriv_eq.trans (hasDerivAt_const y (0 : ℝ)).deriv
  obtain ⟨T, hT, u, hsol⟩ := isCosmologicalWaveSolBefore_of_cb2_cb1 α zero_lt_one hfc hgc
    hA₁ hA₂ hB₀ hB₁
  set t₀ : ℝ := min T 1
  have hsub : Wave1D.backwardLightCone 1 t₀ x₀ ⊆ Ico 0 T ×ˢ univ := fun p hp ↦
    ⟨⟨hp.1, by have := abs_nonneg (p.2 - x₀); linarith [hp.2, min_le_left T 1]⟩, trivial⟩
  have hc_cone := ((isClassicalConeWaveSol_Ico_iff hT).2 hsol).mono hsub
  refine ⟨t₀, lt_min hT zero_lt_one, u, hc_cone.1, hc_cone.2.1, hc_cone.2.2.1, fun x hx ↦ ?_,
    hc_cone.2.2.2.2⟩
  have hx_mem : x ∈ Icc (x₀ - 1) (x₀ + 1) := by
    have h1 : |x - x₀| < 1 := by
      simpa [mul_zero, zero_add, one_mul] using
        hx.2.trans_le (mul_le_mul_of_nonneg_left (min_le_right T 1) zero_le_one)
    exact ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩
  have h1 := (smoothCutoff_eventuallyEq_one zero_lt_one one_lt_two hx_mem).eq_of_nhds
  have h0 := hc_cone.2.2.2.1 x hx
  rwa [show fc x = f x by simp [fc, χ, h1], show gc x = g x by simp [gc, χ, h1]] at h0

end CutoffLocalization

/-! ### 2. Duhamel Representation and Classical Cone Uniqueness -/

section ConeDuhamel

private lemma uniqueDiffOn_backwardLightCone {c : ℝ} (hc : 0 < c) (t₀ x₀ : ℝ) :
    UniqueDiffOn ℝ (Wave1D.backwardLightCone c t₀ x₀) := by
  intro p hp
  rw [Wave1D.mem_backwardLightCone_iff] at hp
  set δ : ℝ := (c * t₀ - (c * p.1 + |p.2 - x₀|)) / (2 * (c + 1))
  have hδ : 0 < δ := div_pos (sub_pos.2 hp.2) (by positivity)
  have hsub : Ico p.1 (p.1 + δ) ×ˢ Ioo (p.2 - δ) (p.2 + δ) ⊆ Wave1D.backwardLightCone c t₀ x₀ := by
    rintro ⟨r, y⟩ ⟨hr, hy⟩
    have htri := abs_sub_le y p.2 x₀
    have hyp : |y - p.2| < δ := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hcδ : c * r ≤ c * (p.1 + δ) := mul_le_mul_of_nonneg_left hr.2.le hc.le
    have hmul : (c + 1) * δ = (c * t₀ - (c * p.1 + |p.2 - x₀|)) / 2 := by dsimp [δ]; field_simp
    exact ⟨hp.1.trans hr.1, by linarith⟩
  exact (((uniqueDiffOn_Ico p.1 (p.1 + δ)).prod isOpen_Ioo.uniqueDiffOn) p
    ⟨⟨le_rfl, lt_add_of_pos_right p.1 hδ⟩, ⟨by linarith, by linarith⟩⟩).mono hsub

private lemma cone_hasDerivAt_space {α t₀ x₀ : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalConeWaveSol α 1 (Wave1D.backwardLightCone 1 t₀ x₀) f g u)
    {t x : ℝ} (hp : (t, x) ∈ Wave1D.backwardLightCone 1 t₀ x₀) :
    HasDerivAt (u t) (fderivWithin ℝ (uncurry u) (Wave1D.backwardLightCone 1 t₀ x₀) (t, x) (0, 1))
      x := by
  have hp' := hp; rw [Wave1D.mem_backwardLightCone_iff, one_mul, one_mul] at hp'
  set δ : ℝ := (t₀ - (t + |x - x₀|)) / 2
  have hδ : 0 < δ := div_pos (sub_pos.2 hp'.2) two_pos
  have hcomp := (h.2.1.differentiableOn one_ne_zero (t,
    x) hp).hasFDerivWithinAt.comp_hasDerivWithinAt
    x ((TauCeti.hasDerivAt_prodMk_right t x).hasDerivWithinAt (s := Ioo (x - δ) (x + δ)))
    fun y hy ↦ ⟨hp'.1, by
      have htri := abs_sub_le y x x₀
      have hy_d : |y - x| < δ := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      dsimp only at hp' ⊢
      dsimp [δ] at hy_d
      rw [one_mul, one_mul]; linarith [hp'.2, htri, hy_d]⟩
  exact hcomp.hasDerivAt (Ioo_mem_nhds (by linarith) (by linarith))

private lemma fderivWithin_cone_zero_apply_one_zero {α t₀ x₀ : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalConeWaveSol α 1 (Wave1D.backwardLightCone 1 t₀ x₀) f g u)
    {x : ℝ} (hx : (0, x) ∈ Wave1D.backwardLightCone 1 t₀ x₀) :
    g x = fderivWithin ℝ (uncurry u) (Wave1D.backwardLightCone 1 t₀ x₀) (0, x) (1, 0) := by
  have hx' := hx; rw [Wave1D.mem_backwardLightCone_iff, mul_zero, zero_add, one_mul] at hx'
  set δ : ℝ := (t₀ - |x - x₀|) / 2
  have hδ : 0 < δ := div_pos (sub_pos.2 hx'.2) two_pos
  have hcomp : HasDerivWithinAt (fun t ↦ u t x)
      (fderivWithin ℝ (uncurry u) (Wave1D.backwardLightCone 1 t₀ x₀) (0, x) (1, 0))
      (Ico 0 δ) 0 :=
    ((h.2.1.differentiableOn one_ne_zero (0, x) hx).hasFDerivWithinAt.comp_hasDerivWithinAt
      0 ((TauCeti.hasDerivAt_prodMk_left (0 : ℝ) x).hasDerivWithinAt (s := Ico 0 δ))
      fun t ht ↦ Wave1D.mem_backwardLightCone_iff.2
        ⟨ht.1, by
          dsimp only at hx' ⊢
          dsimp [δ] at ht
          rw [one_mul, one_mul]; linarith [ht.2, hx'.2]⟩).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) rfl
  exact (uniqueDiffOn_Ico 0 δ 0 ⟨le_rfl, hδ⟩).eq_deriv (Ico 0 δ)
    (((h.2.2.2.1 x hx).2).mono Ico_subset_Ici_self) hcomp

private lemma eq_dAlembert_add_duhamel_eps_cone {α t₀ x₀ t x ε : ℝ} {f g : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ}
    (h : IsClassicalConeWaveSol α 1 (Wave1D.backwardLightCone 1 t₀ x₀) f g u)
    (hp : (t, x) ∈ Wave1D.backwardLightCone 1 t₀ x₀) (hε : ε ∈ Ioo 0 t) :
    u t x = (1 / 2) * (u ε (x + t - ε) + u ε (x - t + ε)) +
        (1 / 2) * (∫ y in (x - t + ε)..(x + t - ε),
          fderivWithin ℝ (uncurry u) (Wave1D.backwardLightCone 1 t₀ x₀) (ε, y) (1, 0)) +
        (α / 2) * ∫ r in ε..t, ∫ y in (x - t + r)..(x + t - r), (deriv (u r) y) ^ 2 := by
  let D := Wave1D.backwardLightCone 1 t₀ x₀
  let D₀ := D ∩ (Ioi 0 ×ˢ univ)
  let U := uncurry u
  have hD₀ : IsOpen D₀ := Wave1D.isOpen_backwardLightCone_inter_Ioi 1 t₀ x₀
  have huniqD : UniqueDiffOn ℝ D := uniqueDiffOn_backwardLightCone zero_lt_one t₀ x₀
  have hD1 : ContinuousOn (fderivWithin ℝ U D) D := h.2.1.continuousOn_fderivWithin huniqD le_rfl
  have hmem : ∀ r ∈ Icc ε t, ∀ y ∈ Icc (x - (t - r)) (x + (t - r)), (r, y) ∈ D₀ := fun r hr y hy ↦
    ⟨Wave1D.backwardLightCone_downward_closed hp (hε.1.le.trans hr.1)
      (by rw [one_mul]; exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩),
      ⟨hε.1.trans_le hr.1, trivial⟩⟩
  have hchar_sub : ∀ s ∈ Icc ε t, ∀ z, |z - x| ≤ t - s →
      fderivWithin ℝ U D (s, z) (1, 1) - fderivWithin ℝ U D (ε, z + s - ε) (1, 1) =
        α * ∫ r in ε..s, (deriv (u r) (z + s - r)) ^ 2 := by
    intro s hs z hz
    have hmem_s : ∀ r ∈ Icc ε s, (r, z + s - r) ∈ D₀ := fun r hr ↦ by
      have htri : |(z + s - r) - x| ≤ |z - x| + (s - r) := by
        rw [show (z + s - r) - x = (z - x) + (s - r) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (sub_nonneg.2 hr.2)])
      have htri' : |(z + s - r) - x| ≤ t - r := htri.trans (by linarith)
      exact hmem r ⟨hr.1, hr.2.trans hs.2⟩ (z + s - r)
        ⟨by linarith [(abs_le.1 htri').1], by linarith [(abs_le.1 htri').2]⟩
    have hφ_c : ContinuousOn (fun r ↦ fderivWithin ℝ U D (r, z + s - r) (1, 1)) (Icc ε s) :=
      (hD1.comp (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id))
        fun r hr ↦ (hmem_s r hr).1).clm_apply continuousOn_const
    have hφ_d : ∀ r ∈ Ioo ε s, HasDerivAt (fun r ↦ fderivWithin ℝ U D (r, z + s - r) (1, 1))
        (α * (deriv (u r) (z + s - r)) ^ 2) r := fun r hr ↦ by
      set y := z + s - r; set q : ℝ × ℝ := (r, y)
      have hq : q ∈ D₀ := hmem_s r (Ioo_subset_Icc_self hr)
      have hu2 : ContDiffAt ℝ 2 U q := h.2.2.1.contDiffAt (hD₀.mem_nhds hq)
      have hD_at : DifferentiableAt ℝ (fderiv ℝ U) q :=
        (hu2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have hpure : fderiv ℝ (fderiv ℝ U) q (1, 0) (1, 0) =
          α * (deriv (u r) y) ^ 2 + fderiv ℝ (fderiv ℝ U) q (0, 1) (0, 1) := by
        have ht_eq : deriv (fun b ↦ u b y) =ᶠ[𝓝 r] fun a ↦ fderiv ℝ U (a, y) (1, 0) := by
          filter_upwards [(hD₀.preimage (continuous_id.prodMk continuous_const)).mem_nhds hq]
            with a ha
          exact (TauCeti.hasDerivAt_parameterCurve_uncurry
            ((h.2.2.1.contDiffAt (hD₀.mem_nhds ha)).differentiableAt (by norm_num))).deriv
        have hx_eq : deriv (u r) =ᶠ[𝓝 y] fun y' ↦ fderiv ℝ U (r, y') (0, 1) := by
          filter_upwards [(hD₀.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq]
            with y' hy'
          exact (TauCeti.hasDerivAt_timeSlice_uncurry
            ((h.2.2.1.contDiffAt (hD₀.mem_nhds hy')).differentiableAt (by norm_num))).deriv
        have hpde := h.2.2.2.2 q hq; dsimp [q] at hpde
        rw [ht_eq.deriv_eq, hx_eq.deriv_eq, (TauCeti.hasDerivAt_fderiv_apply_fst hD_at (1,
          0)).deriv,
          (TauCeti.hasDerivAt_fderiv_apply_snd hD_at (0, 1)).deriv, one_mul] at hpde
        exact hpde
      have hsecond : fderiv ℝ (fderiv ℝ U) q (1, -1) (1, 1) = α * (deriv (u r) y) ^ 2 := by
        rw [show ((1, -1) : ℝ × ℝ) = (1, 0) - (0, 1) by simp,
          show ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) by simp, map_sub, map_add]
        simp only [sub_apply]
        rw [hpure, (hu2.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)]; ring
      have hq_eq : (0, z + s) + r • ((1, -1) : ℝ × ℝ) = q := by
        ext <;> simp [q, y, ← sub_eq_add_neg]
      have hline := TauCeti.hasDerivAt_fderiv_apply_line (hq_eq.symm ▸ hD_at) (1, 1)
      rw [hq_eq, hsecond] at hline
      have hev : (fun r ↦ fderivWithin ℝ U D (r, z + s - r) (1, 1)) =ᶠ[𝓝 r]
          fun a ↦ fderiv ℝ U ((0, z + s) + a • (1, -1)) (1, 1) := by
        filter_upwards [(hD₀.preimage (continuous_id.prodMk (continuous_const.sub
          continuous_id))).mem_nhds hq] with a ha
        have ha_eq : (0, z + s) + a • ((1, -1) : ℝ × ℝ) = (a, z + s - a) := by
          ext <;> simp [← sub_eq_add_neg]
        have ha1 : (a, z + s - a) ∈ D := ha.1
        rw [ha_eq, fderivWithin_eq_fderiv (huniqD _ ha1)
          ((h.2.2.1.contDiffAt (hD₀.mem_nhds ha)).differentiableAt (by norm_num))]
      exact hline.congr_of_eventuallyEq hev
    have hint : IntervalIntegrable (fun r ↦ (deriv (u r) (z + s - r)) ^ 2) volume ε s :=
      (((hD1.clm_apply continuousOn_const).comp (continuousOn_id.prodMk (continuousOn_const.sub
        continuousOn_id)) fun r hr ↦ (hmem_s r hr).1).congr fun r hr ↦
          (cone_hasDerivAt_space h (hmem_s r hr).1).deriv).pow 2 |>.intervalIntegrable_of_Icc hs.1
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hφ_c hφ_d
      (hint.const_mul α)
    rw [intervalIntegral.integral_const_mul, add_sub_cancel_right] at hFTC; exact hFTC.symm
  have hψ_cont : ContinuousOn (fun s ↦ u s (x - t + s)) (Icc ε t) :=
    h.2.1.continuousOn.comp (continuousOn_id.prodMk (continuousOn_const.add continuousOn_id))
      fun s hs ↦ (hmem s hs (x - t + s) ⟨by linarith [hs.2], by linarith [hs.2]⟩).1
  have hψ_deriv : ∀ s ∈ Ioo ε t,
      HasDerivAt (fun r ↦ u r (x - t + r))
        (fderivWithin ℝ U D (ε, x - t + 2 * s - ε) (1, 1) +
          α * ∫ r in ε..s, (deriv (u r) (x - t + 2 * s - r)) ^ 2) s := fun s hs ↦ by
    have hs_mem := hmem s (Ioo_subset_Icc_self hs) (x - t + s) ⟨by linarith [hs.2],
      by linarith [hs.2]⟩
    have hU_at : DifferentiableAt ℝ U (s, x - t + s) :=
      (h.2.2.1.contDiffAt (hD₀.mem_nhds hs_mem)).differentiableAt (by norm_num)
    have hd : HasDerivAt (U ∘ fun x_1 ↦ (id x_1, x - t + id x_1))
        (fderiv ℝ U (s, x - t + s) (1, 1)) s :=
      (hU_at.hasFDerivAt.comp s
        ((hasDerivAt_id s).prodMk ((hasDerivAt_id s).const_add (x - t)))).hasDerivAt.congr_deriv
        (by simp)
    rw [← fderivWithin_eq_fderiv (huniqD _ hs_mem.1) hU_at] at hd
    have hsub := hchar_sub s (Ioo_subset_Icc_self hs) (x - t + s)
      (by rw [show x - t + s - x = -(t - s) by ring, abs_neg, abs_of_nonneg (sub_nonneg.2 hs.2.le)])
    rw [eq_add_of_sub_eq hsub, show x - t + s + s - ε = x - t + 2 * s - ε by ring] at hd
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [show ∀ r, x - t + s + s - r = x - t + 2 * s - r by intro r; ring]; ring)
  have hD1_ε : ContinuousOn (fun y ↦ fderivWithin ℝ U D (ε, y)) (Icc (x - t + ε) (x + t - ε)) :=
    hD1.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy ↦ (hmem ε ⟨le_rfl, hε.2.le⟩ y ⟨by linarith [hy.1], by linarith [hy.2]⟩).1
  have hint_char : IntervalIntegrable
      (fun s ↦ fderivWithin ℝ U D (ε, x - t + 2 * s - ε) (1, 1)) volume ε t :=
    ((hD1_ε.comp ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).sub
      continuousOn_const) fun s hs ↦ by
        change x - t + 2 * s - ε ∈ _
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩).clm_apply
      continuousOn_const).intervalIntegrable_of_Icc hε.2.le
  let w : ℝ → ℝ → ℝ := fun r y ↦ (deriv (u r) y) ^ 2
  let φ : ℝ × ℝ → ℝ × ℝ := fun q ↦
    (q.2, max (x - (t - q.2)) (min (x - t + 2 * q.1 - q.2) (x + (t - q.2))))
  have hφ_mem : ∀ q ∈ Icc ε t ×ˢ Icc ε t, φ q ∈ D₀ := fun ⟨s, r⟩ ⟨_, hr⟩ ↦ by
    refine hmem r hr _ ⟨le_max_left _ _, max_le (by linarith [hr.2]) (min_le_right _ _)⟩
  have hφ_eq : ∀ q : ℝ × ℝ, q ∈ Icc ε t ×ˢ Icc ε t → q.2 ≤ q.1 →
      φ q = (q.2, x - t + 2 * q.1 - q.2) := fun ⟨s, r⟩ ⟨hs, hr⟩ hrs ↦ by
    dsimp [φ]
    rw [min_eq_left (by linarith [hs.2]), max_eq_right (by linarith)]
  let G : ℝ → ℝ → ℝ := fun s r ↦ if r ≤ s then w r (x - t + 2 * s - r) else 0
  have hG_int : Integrable (uncurry G)
      ((volume.restrict (Icc ε t)).prod (volume.restrict (Icc ε t))) := by
    rw [Measure.prod_restrict]
    change Integrable (uncurry G) (volume.restrict (Icc ε t ×ˢ Icc ε t))
    have hwc : ContinuousOn (fun q : ℝ × ℝ ↦ (fderivWithin ℝ U D (φ q) (0, 1)) ^ 2)
        (Icc ε t ×ˢ Icc ε t) := by
      have hφ_cont : Continuous φ :=
        continuous_snd.prodMk ((continuous_const.sub (continuous_const.sub continuous_snd)).max
          (((continuous_const.add (continuous_const.mul continuous_fst)).sub continuous_snd).min
            (continuous_const.add (continuous_const.sub continuous_snd))))
      exact ((hD1.clm_apply continuousOn_const).comp hφ_cont.continuousOn
        fun q hq ↦ (hφ_mem q hq).1).pow 2
    have hind : Integrable (uncurry G) (volume.restrict (Icc ε t ×ˢ Icc ε t)) ↔
        Integrable ({q : ℝ × ℝ | q.2 ≤ q.1}.indicator
          (fun q ↦ (fderivWithin ℝ U D (φ q) (0, 1)) ^ 2))
          (volume.restrict (Icc ε t ×ˢ Icc ε t)) := by
      refine integrable_congr (ae_restrict_of_forall_mem
        (measurableSet_Icc.prod measurableSet_Icc) fun ⟨s, r⟩ hq ↦ ?_)
      by_cases hrs : r ≤ s
      · simp only [uncurry, G, hrs, ↓reduceIte, indicator, mem_ofPred_eq, hφ_eq (s, r) hq hrs]
        dsimp [w]
        have hsr : (r, x - t + 2 * s - r) ∈ D := by
          simpa [hφ_eq (s, r) hq hrs] using (hφ_mem (s, r) hq).1
        rw [(cone_hasDerivAt_space h hsr).deriv]
      · simp [uncurry, G, hrs, indicator]
    rw [hind]
    exact (hwc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet
  have hinner_eq : EqOn (fun s ↦ ∫ r in ε..s, w r (x - t + 2 * s - r))
      (fun s ↦ ∫ r in Icc ε t, G s r) (Icc ε t) := fun s hs ↦ by
    dsimp only; rw [integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc]
    have hset : Icc ε t ∩ Iic s = Icc ε s := by
      ext r; simp only [mem_inter_iff, mem_Icc, mem_Iic]
      exact ⟨fun h1 ↦ ⟨h1.1.1, h1.2⟩, fun h1 ↦ ⟨⟨h1.1, h1.2.trans hs.2⟩, h1.2⟩⟩
    simp_rw [show ∀ r, G s r = (Iic s).indicator (fun r ↦ w r (x - t + 2 * s - r)) r from
      fun r ↦ by simp [G, indicator], setIntegral_indicator measurableSet_Iic, hset]
  have hint_nl_s : IntervalIntegrable (fun s ↦ α * ∫ r in ε..s, w r (x - t + 2 * s - r))
      volume ε t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε.2.le,
      ← integrableOn_Icc_iff_integrableOn_Ioc]
    have hleft : IntegrableOn (fun s ↦ ∫ r in Icc ε t, G s r) (Icc ε t) volume :=
      hG_int.integral_prod_left
    exact (hleft.congr_fun (fun s hs ↦ (hinner_eq hs).symm) measurableSet_Icc).const_mul α
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le hψ_cont hψ_deriv
    (hint_char.add hint_nl_s)
  simp only [sub_add_cancel] at hFTC
  rw [intervalIntegral.integral_add hint_char hint_nl_s] at hFTC
  have hchar_eval : (∫ s in ε..t, fderivWithin ℝ U D (ε, x - t + 2 * s - ε) (1, 1)) =
      (1 / 2) * (∫ y in (x - t + ε)..(x + t - ε), fderivWithin ℝ U D (ε, y) (1, 0)) +
        (1 / 2) * (u ε (x + t - ε) - u ε (x - t + ε)) := by
    rw [show (fun s ↦ fderivWithin ℝ U D (ε, x - t + 2 * s - ε) (1, 1)) =
        fun s ↦ fderivWithin ℝ U D (ε, 2 * s + (x - t - ε)) (1, 1) from
          funext fun s ↦ congrArg (fun z ↦ fderivWithin ℝ U D (ε, z) (1, 1)) (by ring),
      intervalIntegral.integral_comp_mul_add (fun y ↦ fderivWithin ℝ U D (ε, y) (1, 1))
        two_ne_zero (x - t - ε),
      show 2 * ε + (x - t - ε) = x - t + ε by ring, show 2 * t + (x - t - ε) = x + t - ε by ring,
      show (fun y ↦ fderivWithin ℝ U D (ε, y) (1, 1)) =
        fun y ↦ fderivWithin ℝ U D (ε, y) (1, 0) + fderivWithin ℝ U D (ε, y) (0, 1) from by
        ext y; rw [← map_add, Prod.mk_add_mk, add_zero, zero_add],
      intervalIntegral.integral_add
        ((hD1_ε.clm_apply continuousOn_const).intervalIntegrable_of_Icc (by linarith [hε.2]))
        ((hD1_ε.clm_apply continuousOn_const).intervalIntegrable_of_Icc (by linarith [hε.2])),
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [hε.2])
        (h.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun y hy ↦ (hmem ε ⟨le_rfl, hε.2.le⟩ y ⟨by linarith [hy.1], by linarith [hy.2]⟩).1)
        (fun y hy ↦ cone_hasDerivAt_space h
          (hmem ε ⟨le_rfl, hε.2.le⟩ y ⟨by linarith [hy.1], by linarith [hy.2]⟩).1)
        ((hD1_ε.clm_apply continuousOn_const).intervalIntegrable_of_Icc (by linarith [hε.2])),
      smul_eq_mul]
    dsimp only [Function.comp_def, uncurry, id_eq]
    ring
  have hnl_eval : (∫ s in ε..t, α * ∫ r in ε..s, w r (x - t + 2 * s - r)) =
      (α / 2) * ∫ r in ε..t, ∫ y in (x - t + r)..(x + t - r), w r y := by
    rw [intervalIntegral.integral_const_mul, integral_of_le hε.2.le, ← integral_Icc_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Icc hinner_eq,
      MeasureTheory.integral_integral_swap hG_int]
    have hrhs : (∫ r in Icc ε t, ∫ s in Icc ε t, G s r) =
        ∫ r in ε..t, (2 : ℝ)⁻¹ * ∫ y in (x - t + r)..(x + t - r), w r y := by
      rw [integral_of_le hε.2.le, ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
      have hset : Icc ε t ∩ Ici r = Icc r t := by
        ext s; simp only [mem_inter_iff, mem_Icc, mem_Ici]
        exact ⟨fun h1 ↦ ⟨h1.2, h1.1.2⟩, fun h1 ↦ ⟨⟨hr.1.trans h1.1, h1.2⟩, h1.1⟩⟩
      simp_rw [show ∀ s, G s r = (Ici r).indicator (fun s ↦ w r (x - t + 2 * s - r)) s from
          fun s ↦ by simp [G, indicator], setIntegral_indicator measurableSet_Ici, hset,
        integral_Icc_eq_integral_Ioc, ← integral_of_le hr.2,
        show (fun s ↦ w r (x - t + 2 * s - r)) = fun s ↦ w r (2 * s + (x - t - r)) from by
          ext s; ring_nf,
        intervalIntegral.integral_comp_mul_add (w r) two_ne_zero (x - t - r), smul_eq_mul,
        show 2 * r + (x - t - r) = x - t + r by ring, show 2 * t + (x - t - r) = x + t - r by ring]
    rw [hrhs, intervalIntegral.integral_const_mul]; ring
  rw [hchar_eval, hnl_eval] at hFTC; linarith

/-- **Duhamel representation for classical backward-cone solutions**: every
`IsClassicalConeWaveSol α 1 (Wave1D.backwardLightCone 1 t₀ x₀) f g u` gives a normalized mild
solution `IsNormalizedMildWaveSolOn α (Wave1D.backwardLightCone 1 t₀ x₀) f g u` with spatial
velocity `fun t x ↦ deriv (u t) x`. -/
theorem isNormalizedMildWaveSolOn_of_classicalCone {α t₀ x₀ : ℝ}
    {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalConeWaveSol α 1 (Wave1D.backwardLightCone 1 t₀ x₀) f g u) :
    IsNormalizedMildWaveSolOn α (Wave1D.backwardLightCone 1 t₀ x₀) f g u
      (fun t x ↦ deriv (u t) x) := by
  let D := Wave1D.backwardLightCone 1 t₀ x₀; let U := uncurry u
  have hD1 : ContinuousOn (fderivWithin ℝ U D) D :=
    h.2.1.continuousOn_fderivWithin (uniqueDiffOn_backwardLightCone zero_lt_one t₀ x₀) le_rfl
  have hv_cont : ContinuousOn (uncurry fun t x ↦ deriv (u t) x) D :=
    (hD1.clm_apply continuousOn_const).congr fun q hq ↦ (cone_hasDerivAt_space h hq).deriv
  refine ⟨h.1, fun p hp q hq ↦ Wave1D.backwardLightCone_downward_closed hp hq.1 hq.2.2,
    fun p hp ↦ hv_cont.mono fun q hq ↦
      Wave1D.backwardLightCone_downward_closed hp hq.1 hq.2.2, ?_, ?_⟩
  · rintro ⟨t, x⟩ hp
    rcases eq_or_lt_of_le (h.1 hp).1 with rfl | ht_pos
    · simp [(h.2.2.2.1 x hp).1]
    have hcone_sub : Wave1D.closedBackwardLightCone 1 t x ⊆ D := fun q hq ↦
      Wave1D.backwardLightCone_downward_closed hp hq.1 hq.2.2
    have hm1 : MapsTo (fun ε ↦ x - t + ε) (Icc 0 t) (Icc (x - t) (x + t)) :=
      fun ε hε ↦ ⟨by linarith [hε.1], by linarith [hε.2]⟩
    have hm2 : MapsTo (fun ε ↦ x + t - ε) (Icc 0 t) (Icc (x - t) (x + t)) :=
      fun ε hε ↦ ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 t] 0 := nhdsWithin_le_iff.2
      (mem_nhdsWithin.2 ⟨Iio t, isOpen_Iio, ht_pos, fun _ hy ↦ ⟨hy.2.le, hy.1.le⟩⟩)
    have h0_mem : ∀ z ∈ Icc (x - t) (x + t), (0, z) ∈ D := fun z hz ↦ by
      refine hcone_sub ⟨le_rfl, ht_pos.le, ?_⟩
      rw [one_mul, sub_zero]
      exact abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hlim_u1 : Tendsto (fun ε ↦ u ε (x + t - ε)) (𝓝[>] 0) (𝓝 (f (x + t))) := by
      have hc := (h.2.1.continuousOn.comp (continuousOn_id.prodMk (continuousOn_const.sub
        continuousOn_id) : ContinuousOn (fun ε ↦ (ε, x + t - ε)) (Icc 0 t)) fun ε hε ↦ by
        refine hcone_sub ⟨hε.1, hε.2, ?_⟩
        dsimp only
        rw [id_eq, one_mul, show x + t - ε - x = t - ε by ring,
          abs_of_nonneg (sub_nonneg.2 hε.2)]) 0 ⟨le_rfl, ht_pos.le⟩
      simpa [Function.comp_def, (h.2.2.2.1 (x + t) (h0_mem _ ⟨by linarith, le_rfl⟩)).1] using
        hc.tendsto.mono_left hnhds
    have hlim_u2 : Tendsto (fun ε ↦ u ε (x - t + ε)) (𝓝[>] 0) (𝓝 (f (x - t))) := by
      have hc := (h.2.1.continuousOn.comp (continuousOn_id.prodMk (continuousOn_const.add
        continuousOn_id) : ContinuousOn (fun ε ↦ (ε, x - t + ε)) (Icc 0 t)) fun ε hε ↦ by
        refine hcone_sub ⟨hε.1, hε.2, ?_⟩
        dsimp only
        rw [id_eq, one_mul, show x - t + ε - x = -(t - ε) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.2 hε.2)]) 0 ⟨le_rfl, ht_pos.le⟩
      simpa [Function.comp_def, (h.2.2.2.1 (x - t) (h0_mem _ ⟨le_rfl, by linarith⟩)).1] using
        hc.tendsto.mono_left hnhds
    have hQ_cont : ContinuousOn
        (fun ε ↦ ∫ y in (x - t + ε)..(x + t - ε), fderivWithin ℝ U D (ε, y) (1, 0)) (Icc 0 t) := by
      have hFc : ContinuousOn (uncurry fun y ε : ℝ ↦
            fderivWithin ℝ U D (ε, max (x - t + ε) (min y (x + t - ε))) (1, 0))
          (Icc (x - t) (x + t) ×ˢ Icc 0 t) := by
        have hmap : Continuous (fun q : ℝ × ℝ ↦
            (q.2, max (x - t + q.2) (min q.1 (x + t - q.2)))) :=
          continuous_snd.prodMk ((continuous_const.add continuous_snd).max
            (continuous_fst.min (continuous_const.sub continuous_snd)))
        refine (hD1.clm_apply continuousOn_const).comp hmap.continuousOn fun q hq ↦ ?_
        refine hcone_sub ⟨hq.2.1, hq.2.2, ?_⟩
        dsimp only; rw [one_mul]
        have h_lo : x - t + q.2 ≤ max (x - t + q.2) (min q.1 (x + t - q.2)) := le_max_left _ _
        have h_hi : max (x - t + q.2) (min q.1 (x + t - q.2)) ≤ x + t - q.2 :=
          max_le (by linarith [hq.2.2]) (min_le_right _ _)
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hc := intervalIntegral.continuousOn_integral_of_continuousOn hFc
        (continuous_const.add continuous_id).continuousOn
        (continuous_const.sub continuous_id).continuousOn
        (fun r hr ↦ by change x - t + r ∈ _; exact hm1 hr)
        (fun r hr ↦ by change x + t - r ∈ _; exact hm2 hr)
      refine hc.congr fun ε hε ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (by linarith [hε.2])] at hy
      rw [min_eq_left hy.2, max_eq_right hy.1]
    have hlim_Q : Tendsto
        (fun ε ↦ ∫ y in (x - t + ε)..(x + t - ε), fderivWithin ℝ U D (ε, y) (1, 0))
        (𝓝[>] 0) (𝓝 (∫ y in (x - t)..(x + t), g y)) := by
      have hcongr : ∫ y in (x - t)..(x + t), fderivWithin ℝ U D (0, y) (1, 0) =
          ∫ y in (x - t)..(x + t), g y := intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le (by linarith [ht_pos.le])] at hy
        exact (fderivWithin_cone_zero_apply_one_zero h (h0_mem y hy)).symm
      simpa [hcongr] using (hQ_cont 0 ⟨le_rfl, ht_pos.le⟩).tendsto.mono_left hnhds
    have hG_cont : ContinuousOn (fun r ↦ ∫ y in (x - t + r)..(x + t - r), (deriv (u r) y) ^ 2)
        (Icc 0 t) := by
      have hFc : ContinuousOn (uncurry fun y r : ℝ ↦
            (deriv (u r) (max (x - t + r) (min y (x + t - r)))) ^ 2)
          (Icc (x - t) (x + t) ×ˢ Icc 0 t) := by
        have hmap : Continuous (fun q : ℝ × ℝ ↦
            (q.2, max (x - t + q.2) (min q.1 (x + t - q.2)))) :=
          continuous_snd.prodMk ((continuous_const.add continuous_snd).max
            (continuous_fst.min (continuous_const.sub continuous_snd)))
        refine (hv_cont.pow 2).comp hmap.continuousOn fun q hq ↦ ?_
        refine hcone_sub ⟨hq.2.1, hq.2.2, ?_⟩
        dsimp only; rw [one_mul]
        have h_lo : x - t + q.2 ≤ max (x - t + q.2) (min q.1 (x + t - q.2)) := le_max_left _ _
        have h_hi : max (x - t + q.2) (min q.1 (x + t - q.2)) ≤ x + t - q.2 :=
          max_le (by linarith [hq.2.2]) (min_le_right _ _)
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hc := intervalIntegral.continuousOn_integral_of_continuousOn hFc
        (continuous_const.add continuous_id).continuousOn
        (continuous_const.sub continuous_id).continuousOn
        (fun r hr ↦ by change x - t + r ∈ _; exact hm1 hr)
        (fun r hr ↦ by change x + t - r ∈ _; exact hm2 hr)
      refine hc.congr fun r hr ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (by linarith [hr.2])] at hy
      rw [min_eq_left hy.2, max_eq_right hy.1]
    have hlim_nl : Tendsto
        (fun ε ↦ ∫ r in ε..t, ∫ y in (x - t + r)..(x + t - r), (deriv (u r) y) ^ 2) (𝓝[>] 0)
        (𝓝 (∫ r in (0 : ℝ)..t, ∫ y in (x - t + r)..(x + t - r), (deriv (u r) y) ^ 2)) :=
      ((intervalIntegral.continuousOn_integral_of_continuousOn
        (F := fun r _ ↦ ∫ y in (x - t + r)..(x + t - r), (deriv (u r) y) ^ 2) (A := 0) (B := t)
        (hG_cont.comp continuousOn_fst fun _ hq ↦ hq.1) continuousOn_id continuousOn_const
        (fun _ hr ↦ hr) (fun _ _ ↦ ⟨ht_pos.le, le_rfl⟩)) 0
        ⟨le_rfl, ht_pos.le⟩).tendsto.mono_left hnhds
    have hlim_rhs : Tendsto (fun ε ↦
        (1 / 2) * (u ε (x + t - ε) + u ε (x - t + ε)) +
          (1 / 2) * (∫ y in (x - t + ε)..(x + t - ε), fderivWithin ℝ U D (ε, y) (1, 0)) +
          (α / 2) * ∫ r in ε..t, ∫ y in (x - t + r)..(x + t - r), (deriv (u r) y) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (dAlembert f g t x + (α / 2) *
          ∫ r in (0 : ℝ)..t, ∫ y in (x - t + r)..(x + t - r), (deriv (u r) y) ^ 2)) := by
      rw [show dAlembert f g t x = (1 / 2) * (f (x + t) + f (x - t)) +
          (1 / 2) * ∫ y in (x - t)..(x + t), g y by rw [dAlembert_def]; simp [smul_eq_mul]]
      exact (((hlim_u1.add hlim_u2).const_mul (1 / 2)).add (hlim_Q.const_mul (1 / 2))).add
        (hlim_nl.const_mul (α / 2))
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
      exact eq_dAlembert_add_duhamel_eps_cone h hp hε)) hlim_rhs
  · intro t a b hab hsub
    have hvc : ContinuousOn (deriv (u t)) (Icc a b) :=
      hv_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ hsub ⟨rfl, hy⟩
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (h.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ hsub ⟨rfl, hy⟩)
      (fun y hy ↦ (cone_hasDerivAt_space h
        (hsub ⟨rfl, Ioo_subset_Icc_self hy⟩)).differentiableAt.hasDerivAt)
      (hvc.intervalIntegrable_of_Icc hab)).symm

/-- **Backward-cone uniqueness for classical cone solutions ($\beta = 1$)**: any two classical
solutions on backward light cones sharing `(f, g)` agree identically on their intersection. -/
theorem eq_of_isClassicalConeWaveSol_cone {α t₁ x₁ t₂ x₂ : ℝ} {f g : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (h₁ : IsClassicalConeWaveSol α 1 (Wave1D.backwardLightCone 1 t₁ x₁) f g u₁)
    (h₂ : IsClassicalConeWaveSol α 1 (Wave1D.backwardLightCone 1 t₂ x₂) f g u₂)
    {p : ℝ × ℝ}
    (hp : p ∈ Wave1D.backwardLightCone 1 t₁ x₁ ∩ Wave1D.backwardLightCone 1 t₂ x₂) :
    u₁ p.1 p.2 = u₂ p.1 p.2 := by
  have hm₁ := isNormalizedMildWaveSolOn_of_classicalCone h₁
  have hm₂ := isNormalizedMildWaveSolOn_of_classicalCone h₂
  have hcone₁₂ : ∀ q ∈ Wave1D.backwardLightCone 1 t₁ x₁ ∩ Wave1D.backwardLightCone 1 t₂ x₂,
      Wave1D.closedBackwardLightCone 1 q.1 q.2 ⊆
        Wave1D.backwardLightCone 1 t₁ x₁ ∩ Wave1D.backwardLightCone 1 t₂ x₂ := fun q hq r hr ↦
    ⟨Wave1D.backwardLightCone_downward_closed hq.1 hr.1 hr.2.2,
      Wave1D.backwardLightCone_downward_closed hq.2 hr.1 hr.2.2⟩
  exact (eq_of_isNormalizedMildWaveSolOn_cone (hm₁.mono inter_subset_left hcone₁₂)
    (hm₂.mono inter_subset_right hcone₁₂) hp p ⟨(h₁.1 hp.1).1, le_rfl, by simp⟩).1

/-- **Backward-cone uniqueness for general classical cone solutions ($\beta > 0$)**: any two
classical solutions on speed-$\sqrt{\beta}$ backward light cones agree identically on their
intersection. -/
theorem eq_of_isClassicalConeWaveSol_cone_general {α β t₁ x₁ t₂ x₂ : ℝ} (hβ : 0 < β)
    {f g : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (h₁ : IsClassicalConeWaveSol α β (Wave1D.backwardLightCone (Real.sqrt β) t₁ x₁) f g u₁)
    (h₂ : IsClassicalConeWaveSol α β (Wave1D.backwardLightCone (Real.sqrt β) t₂ x₂) f g u₂)
    {p : ℝ × ℝ}
    (hp : p ∈ Wave1D.backwardLightCone (Real.sqrt β) t₁ x₁ ∩
      Wave1D.backwardLightCone (Real.sqrt β) t₂ x₂) :
    u₁ p.1 p.2 = u₂ p.1 p.2 := by
  set sβ := Real.sqrt β
  have hs_pos : 0 < sβ := Real.sqrt_pos.2 hβ
  have hs : sβ ≠ 0 := hs_pos.ne'
  have hpre : ∀ t₀ y₀, (fun q : ℝ × ℝ ↦ (q.1, sβ * q.2)) ⁻¹'
      Wave1D.backwardLightCone sβ t₀ y₀ = Wave1D.backwardLightCone 1 t₀ (y₀ / sβ) := fun t₀ y₀ ↦ by
    ext ⟨t, x⟩; simp only [mem_preimage, Wave1D.mem_backwardLightCone_iff, one_mul]
    have hscale : sβ * |x - y₀ / sβ| = |sβ * x - y₀| := by
      calc sβ * |x - y₀ / sβ| = |sβ| * |x - y₀ / sβ| := by rw [abs_of_pos hs_pos]
        _ = |sβ * (x - y₀ / sβ)| := (abs_mul _ _).symm
        _ = |sβ * x - y₀| := by rw [mul_sub, mul_div_cancel₀ y₀ hs]
    exact ⟨fun ⟨ht, hlt⟩ ↦ ⟨ht, lt_of_mul_lt_mul_left (by
        calc sβ * (t + |x - y₀ / sβ|) = sβ * t + |sβ * x - y₀| := by rw [mul_add, hscale]
          _ < sβ * t₀ := hlt) hs_pos.le⟩,
      fun ⟨ht, hlt⟩ ↦ ⟨ht, by
        calc sβ * t + |sβ * x - y₀| = sβ * (t + |x - y₀ / sβ|) := by rw [mul_add, hscale]
          _ < sβ * t₀ := mul_lt_mul_of_pos_left hlt hs_pos⟩⟩
  have h₁' := (isClassicalConeWaveSol_scale_iff hβ).2 h₁
  have h₂' := (isClassicalConeWaveSol_scale_iff hβ).2 h₂
  rw [hpre t₁ x₁] at h₁'; rw [hpre t₂ x₂] at h₂'
  have hp' : (p.1, p.2 / sβ) ∈ Wave1D.backwardLightCone 1 t₁ (x₁ / sβ) ∩
      Wave1D.backwardLightCone 1 t₂ (x₂ / sβ) := by
    rw [← hpre t₁ x₁, ← hpre t₂ x₂]
    exact ⟨by simpa [mul_div_cancel₀ p.2 hs] using hp.1,
      by simpa [mul_div_cancel₀ p.2 hs] using hp.2⟩
  simpa [sβ, mul_div_cancel₀ p.2 hs] using eq_of_isClassicalConeWaveSol_cone h₁' h₂' hp'

end ConeDuhamel

end Papers.arxiv_2205_01055

end

end
