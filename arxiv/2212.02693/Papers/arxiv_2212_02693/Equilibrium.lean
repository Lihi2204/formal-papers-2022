module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Killian Wood and Emiliano Dall'Anese, "Online Saddle Point Tracking with Decision-Dependent Data",
arXiv:2212.02693, https://arxiv.org/abs/2212.02693. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_02693.Basic

import PaperLib.Optimization.GameTheory.Kakutani
import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Existence and Uniqueness of Equilibrium Points

Formalization of the existence and uniqueness theorems for decision-dependent saddle point
equilibria from *Online Saddle Point Tracking with Decision-Dependent Data* (`arXiv:2212.02693`),
Section 2 (`preprint.tex`; no separate version metadata file is
present in `arXiv:2212.02693`):

* **Repaired Theorem 2.1 (`Papers.arxiv_2212_02693.nonempty_and_isCompact_equilibriumPoints`)**:
  existence and compactness of the equilibrium point set under compact convex feasible sets,
  convex-concave separately continuous stage objectives, `W₁`-continuous finite-first-moment
  distributional maps, and an explicit uniform `w`-Lipschitz regularity hypothesis repairing the
  missing data-dependence assumption via Kakutani's fixed-point theorem
  (`GameTheory.kakutani_fixed_point`).
* **Theorem 2.1 counterexample
  (`Papers.arxiv_2212_02693.exists_counterexample_thm_existence`)**: explicit
  finite-dimensional strongly convex-concave `C^∞` saddle kernel `f x y w = x^2 - y^2 - x * w^2`
  with a globally `3`-`W₁`-Lipschitz finite-first-moment distributional map admitting no equilibrium
  point when `w`-Lipschitz regularity is omitted.
* **Theorem 2.2 (`Papers.arxiv_2212_02693.existsUnique_isEquilibriumPoint`)**: unique existence
  of an equilibrium point in arbitrary real Hilbert spaces under Assumptions 1–4 and `ε * L < γ`,
  proved via the variational inequality equivalence
  (`Papers.arxiv_2212_02693.isEquilibriumPoint_iff_isVariationalInequalitySol`), Lemma 2.3, and
  the Lions–Stampacchia theorem
  (`GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone`).

## Main declarations

* `Papers.arxiv_2212_02693.w1ContinuousOn_of_isEpsilonSensitive`: helper deriving
  `W₁`-continuity on `Papers.arxiv_2212_02693.saddleProdSet` from
  `Performative.IsEpsilonSensitive`.
* `Papers.arxiv_2212_02693.nonempty_and_isCompact_equilibriumPoints`: repaired Theorem 2.1.
* `Papers.arxiv_2212_02693.exists_counterexample_thm_existence`: counterexample showing
  necessity of the `w`-regularity repair in Theorem 2.1.
* `Papers.arxiv_2212_02693.existsUnique_isEquilibriumPoint`: Theorem 2.2.

## Source correspondence

* Section 2, Theorem 2.1:
  `Papers.arxiv_2212_02693.nonempty_and_isCompact_equilibriumPoints`,
  `Papers.arxiv_2212_02693.exists_counterexample_thm_existence`.
* Section 2.1, Theorem 2.2 (`preprint.tex` line 266):
  `Papers.arxiv_2212_02693.existsUnique_isEquilibriumPoint`.

## Formalization Notes

* Section 2, Theorem 2.1 (`preprint.tex` lines 204–219): the stated assumptions require continuity
  only in `(x, y)` for fixed `w` and `W₁`-continuity of `D`, without regularity of `w ↦ f x y w`.
  Because `W₁` controls expectations only of Lipschitz/linear-growth observables, quadratic growth
  in `w` violates existence (`Papers.arxiv_2212_02693.exists_counterexample_thm_existence`).
  Adding uniform `w`-Lipschitz regularity restores both existence and compactness
  (`Papers.arxiv_2212_02693.nonempty_and_isCompact_equilibriumPoints`).
-/

@[expose] public section

namespace Papers.arxiv_2212_02693

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

open Optimization

section ExistenceBridge

/-- Any `ε`-sensitive distributional map (`Performative.IsEpsilonSensitive D ε`) is `W₁`-continuous
on any product constraint set `saddleProdSet X Y`. -/
theorem w1ContinuousOn_of_isEpsilonSensitive {E F M : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [PseudoMetricSpace M] [MeasurableSpace M]
    {X : Set E} {Y : Set F} {D : WithLp 2 (E × F) → Measure M} {ε : ℝ}
    (hD : Performative.IsEpsilonSensitive D ε) :
    ∀ z ∈ saddleProdSet X Y, ∀ δ > 0, ∃ η > 0, ∀ z' ∈ saddleProdSet X Y,
      dist z' z < η → TauCeti.wassersteinEDist 1 (D z') (D z) ≤ ENNReal.ofReal δ := by
  intro z _ δ hδ
  refine ⟨δ / (ε + 1), div_pos hδ (by linarith [hD.nonneg]), fun z' _ hdist ↦ ?_⟩
  refine (hD.wassersteinEDist_le z' z).trans (ENNReal.ofReal_le_ofReal ?_)
  calc ε * dist z' z ≤ (ε + 1) * dist z' z :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ ≤ (ε + 1) * (δ / (ε + 1)) :=
        mul_le_mul_of_nonneg_left hdist.le (by linarith [hD.nonneg])
    _ = δ := mul_div_cancel₀ δ (by linarith [hD.nonneg])

end ExistenceBridge

/-! ### Repaired Theorem 2.1: Existence and compactness via Kakutani's fixed-point theorem -/

section Existence

private lemma integrable_of_w_lipschitz {E F M : Type*}
    [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {X : Set E} {Y : Set F} {f : E → F → M → ℝ} {μ : Measure M} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) {L_w : ℝ} (hL_w : 0 ≤ L_w)
    (hf_w : ∀ x ∈ X, ∀ y ∈ Y, ∀ w₁ w₂ : M, |f x y w₁ - f x y w₂| ≤ L_w * dist w₁ w₂)
    {x : E} (hx : x ∈ X) {y : F} (hy : y ∈ Y) :
    Integrable (fun w ↦ f x y w) μ := by
  rw [TauCeti.hasFiniteMoment_def] at hμ
  obtain ⟨w₀, hw₀⟩ := hμ
  have hdist : Integrable (fun w ↦ dist w w₀) μ :=
    memLp_one_iff_integrable.mp (memLp_dist_iff_memLp_edist.mpr hw₀)
  have hcont : Continuous (fun w ↦ f x y w) :=
    continuous_iff_continuousAt.mpr fun w₁ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε / (L_w + 1), div_pos hε (by linarith), fun {w₂} hw ↦ by
        rw [Real.dist_eq]
        calc |f x y w₂ - f x y w₁| ≤ L_w * dist w₂ w₁ := hf_w x hx y hy w₂ w₁
          _ ≤ (L_w + 1) * dist w₂ w₁ :=
              mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
          _ < (L_w + 1) * (ε / (L_w + 1)) :=
              mul_lt_mul_of_pos_left hw (by linarith)
          _ = ε := mul_div_cancel₀ ε (by linarith)⟩
  refine ((integrable_const |f x y w₀|).add (hdist.const_mul L_w)).mono'
    hcont.stronglyMeasurable.aestronglyMeasurable (.of_forall fun w ↦ ?_)
  calc ‖f x y w‖ ≤ ‖f x y w - f x y w₀‖ + ‖f x y w₀‖ := norm_le_norm_sub_add _ _
    _ = |f x y w - f x y w₀| + |f x y w₀| := by simp only [Real.norm_eq_abs]
    _ ≤ L_w * dist w w₀ + |f x y w₀| := add_le_add (hf_w x hx y hy w w₀) le_rfl
    _ = |f x y w₀| + L_w * dist w w₀ := add_comm _ _

private lemma continuousOn_expectedObj_single {E F M : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {X : Set E} {Y : Set F} {f : E → F → M → ℝ} {D : WithLp 2 (E × F) → Measure M}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hf_cont : ∀ w : M,
      ContinuousOn (fun z : WithLp 2 (E × F) ↦ f z.fst z.snd w) (saddleProdSet X Y))
    {z' : WithLp 2 (E × F)} [IsProbabilityMeasure (D z')]
    (hD_mom : TauCeti.HasFiniteMoment 1 (D z'))
    {L_w : ℝ} (hL_w : 0 ≤ L_w)
    (hf_w : ∀ x ∈ X, ∀ y ∈ Y, ∀ w₁ w₂ : M, |f x y w₁ - f x y w₂| ≤ L_w * dist w₁ w₂) :
    ContinuousOn (fun q : E × F ↦ expectedObj f D z' q.1 q.2) (X ×ˢ Y) := by
  have hXY_comp : IsCompact (X ×ˢ Y) := hX_comp.prod hY_comp
  have hXY_ne : (X ×ˢ Y).Nonempty := hX_ne.prod hY_ne
  have hcont_pt : ∀ w : M, ContinuousOn (fun q : E × F ↦ f q.1 q.2 w) (X ×ˢ Y) := by
    intro w
    have hcomp_eq : (fun q : E × F ↦ f q.1 q.2 w) =
        (fun z : WithLp 2 (E × F) ↦ f z.fst z.snd w) ∘ (WithLp.homeomorphProd 2 E F).symm :=
      rfl
    rw [hcomp_eq]
    exact (hf_cont w).comp (WithLp.homeomorphProd 2 E F).symm.continuous.continuousOn
      fun _ hq ↦ hq
  obtain ⟨w₀, hw₀⟩ := TauCeti.hasFiniteMoment_def.mp hD_mom
  have hdist : Integrable (fun w ↦ dist w w₀) (D z') :=
    memLp_one_iff_integrable.mp (memLp_dist_iff_memLp_edist.mpr hw₀)
  obtain ⟨q_max, _, hq_max⟩ := hXY_comp.exists_isMaxOn hXY_ne (hcont_pt w₀).norm
  set C₀ : ℝ := ‖f q_max.1 q_max.2 w₀‖
  have hC₀ : ∀ q ∈ X ×ˢ Y, |f q.1 q.2 w₀| ≤ C₀ := fun q hq ↦ by
    have hle : ‖f q.1 q.2 w₀‖ ≤ C₀ := by convert hq_max hq
    rwa [Real.norm_eq_abs] at hle
  intro q₀ hq₀
  change Tendsto (fun q : E × F ↦ expectedObj f D z' q.1 q.2) (𝓝[X ×ˢ Y] q₀)
    (𝓝 (expectedObj f D z' q₀.1 q₀.2))
  refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ C₀ + L_w * dist w w₀)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq ↦
      (integrable_of_w_lipschitz (TauCeti.hasFiniteMoment_def.mpr ⟨w₀, hw₀⟩)
        hL_w hf_w hq.1 hq.2).aestronglyMeasurable)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun q hq ↦ Eventually.of_forall fun w ↦ by
      calc ‖f q.1 q.2 w‖ ≤ ‖f q.1 q.2 w - f q.1 q.2 w₀‖ + ‖f q.1 q.2 w₀‖ :=
            norm_le_norm_sub_add _ _
        _ = |f q.1 q.2 w - f q.1 q.2 w₀| + |f q.1 q.2 w₀| := by simp only [Real.norm_eq_abs]
        _ ≤ L_w * dist w w₀ + C₀ := add_le_add (hf_w q.1 hq.1 q.2 hq.2 w w₀) (hC₀ q hq)
        _ = C₀ + L_w * dist w w₀ := add_comm _ _)
    ((integrable_const C₀).add (hdist.const_mul L_w))
    (Eventually.of_forall fun w ↦ hcont_pt w q₀ hq₀)

private lemma continuousOn_expectedObj_joint {E F M : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
    {X : Set E} {Y : Set F} {f : E → F → M → ℝ} {D : WithLp 2 (E × F) → Measure M}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hf_cont : ∀ w : M,
      ContinuousOn (fun z : WithLp 2 (E × F) ↦ f z.fst z.snd w) (saddleProdSet X Y))
    (hprob : ∀ z, IsProbabilityMeasure (D z))
    (hD_mom : ∀ z, TauCeti.HasFiniteMoment 1 (D z))
    (hD_cont : ∀ z ∈ saddleProdSet X Y, ∀ δ > 0, ∃ η > 0, ∀ z' ∈ saddleProdSet X Y,
      dist z' z < η → TauCeti.wassersteinEDist 1 (D z') (D z) ≤ ENNReal.ofReal δ)
    {L_w : ℝ} (hL_w : 0 ≤ L_w)
    (hf_w : ∀ x ∈ X, ∀ y ∈ Y, ∀ w₁ w₂ : M, |f x y w₁ - f x y w₂| ≤ L_w * dist w₁ w₂) :
    ContinuousOn
      (fun pq : (E × F) × (E × F) ↦ expectedObj f D (WithLp.toLp 2 pq.1) pq.2.1 pq.2.2)
      ((X ×ˢ Y) ×ˢ (X ×ˢ Y)) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨p₀, q₀⟩ ⟨hp₀, hq₀⟩ ε hε
  set δ_W : ℝ := ε / (4 * (L_w + 1))
  have hδ_W : 0 < δ_W := by positivity
  obtain ⟨η₁, hη₁, hW₁⟩ := hD_cont (WithLp.toLp 2 p₀) hp₀ δ_W hδ_W
  have hcont_toLp : ContinuousAt (fun p : E × F ↦ WithLp.toLp 2 p) p₀ :=
    (WithLp.homeomorphProd 2 E F).symm.continuous.continuousAt
  obtain ⟨δ₁, hδ₁, htoLp⟩ := Metric.continuousAt_iff.mp hcont_toLp η₁ hη₁
  have := hprob (WithLp.toLp 2 p₀)
  have hcont_single := continuousOn_expectedObj_single hX_ne hX_comp hY_ne hY_comp
    hf_cont (hD_mom (WithLp.toLp 2 p₀)) hL_w hf_w q₀ hq₀
  obtain ⟨δ₂, hδ₂, hsingle⟩ := Metric.continuousWithinAt_iff.mp hcont_single (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨p, q⟩ ⟨hp, hq⟩ hdist
  have hdist_p : dist p p₀ < δ₁ :=
    (le_max_left _ _).trans_lt (lt_of_lt_of_le hdist (min_le_left _ _))
  have hdist_q : dist q q₀ < δ₂ :=
    (le_max_right _ _).trans_lt (lt_of_lt_of_le hdist (min_le_right _ _))
  have hW_pq : TauCeti.wassersteinEDist 1 (D (WithLp.toLp 2 p)) (D (WithLp.toLp 2 p₀)) ≤
      ENNReal.ofReal δ_W := hW₁ (WithLp.toLp 2 p) hp (htoLp hdist_p)
  have := hprob (WithLp.toLp 2 p)
  have hint_p := integrable_of_w_lipschitz (hD_mom (WithLp.toLp 2 p)) hL_w hf_w hq.1 hq.2
  have hint_p₀ := integrable_of_w_lipschitz (hD_mom (WithLp.toLp 2 p₀)) hL_w hf_w hq.1 hq.2
  have hkr : |expectedObj f D (WithLp.toLp 2 p) q.1 q.2 -
      expectedObj f D (WithLp.toLp 2 p₀) q.1 q.2| ≤ L_w * δ_W :=
    Performative.abs_integral_sub_integral_le_of_lipschitz hL_w hδ_W.le
      (hf_w q.1 hq.1 q.2 hq.2) hint_p hint_p₀ measurable_edist hW_pq
  have hterm1 : L_w * δ_W < ε / 2 := by
    have hfrac : L_w / (4 * (L_w + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      linarith
    calc L_w * δ_W = (L_w / (4 * (L_w + 1))) * ε := by dsimp only [δ_W]; ring
      _ < (1 / 2) * ε := mul_lt_mul_of_pos_right hfrac hε
      _ = ε / 2 := by ring
  have hterm2 : |expectedObj f D (WithLp.toLp 2 p₀) q.1 q.2 -
      expectedObj f D (WithLp.toLp 2 p₀) q₀.1 q₀.2| < ε / 2 := by
    simpa only [Real.dist_eq] using hsingle hq hdist_q
  rw [Real.dist_eq]
  calc |expectedObj f D (WithLp.toLp 2 p) q.1 q.2 -
        expectedObj f D (WithLp.toLp 2 p₀) q₀.1 q₀.2|
      ≤ |expectedObj f D (WithLp.toLp 2 p) q.1 q.2 -
          expectedObj f D (WithLp.toLp 2 p₀) q.1 q.2| +
        |expectedObj f D (WithLp.toLp 2 p₀) q.1 q.2 -
          expectedObj f D (WithLp.toLp 2 p₀) q₀.1 q₀.2| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hkr.trans_lt hterm1) hterm2
    _ = ε := add_halves ε

private lemma continuousOn_sSup_of_continuousOn {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {X : Set E} {Y : Set F}
    (hX_comp : IsCompact X) (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    {Φ : (E × F) → E → F → ℝ}
    (hΦ : ContinuousOn (fun pq : (E × F) × E × F ↦ Φ pq.1 pq.2.1 pq.2.2) ((X ×ˢ Y) ×ˢ (X ×ˢ Y))) :
    ContinuousOn (fun px : (E × F) × E ↦ sSup ((fun y ↦ Φ px.1 px.2 y) '' Y)) ((X ×ˢ Y) ×ˢ X) := by
  have hcomp : IsCompact ((X ×ˢ Y) ×ˢ (X ×ˢ Y)) :=
    (hX_comp.prod hY_comp).prod (hX_comp.prod hY_comp)
  have hunif : UniformContinuousOn (fun pq : (E × F) × E × F ↦ Φ pq.1 pq.2.1 pq.2.2)
      ((X ×ˢ Y) ×ˢ (X ×ˢ Y)) := hcomp.uniformContinuousOn_of_continuous hΦ
  rw [Metric.continuousOn_iff]
  rintro ⟨p₀, x₀⟩ ⟨hp₀, hx₀⟩ ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun ⟨p, x⟩ ⟨hp, hx⟩ hdist ↦ ?_⟩
  have hpt : ∀ y ∈ Y, |Φ p x y - Φ p₀ x₀ y| < ε / 2 := by
    intro y hy
    have hdist' : dist (p, (x, y)) (p₀, (x₀, y)) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdist
    simpa only [Real.dist_eq] using
      hδ_unif (p, (x, y)) ⟨hp, hx, hy⟩ (p₀, (x₀, y)) ⟨hp₀, hx₀, hy⟩ hdist'
  have hbdd : ∀ (p' : E × F) (x' : E), p' ∈ X ×ˢ Y → x' ∈ X →
      BddAbove ((fun y ↦ Φ p' x' y) '' Y) := by
    intro p' x' hp' hx'
    refine (hY_comp.image_of_continuousOn ?_).bddAbove
    exact hΦ.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      fun y hy ↦ ⟨hp', hx', hy⟩
  have hle₁ : sSup ((fun y ↦ Φ p x y) '' Y) ≤ sSup ((fun y ↦ Φ p₀ x₀ y) '' Y) + ε / 2 := by
    refine csSup_le (hY_ne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 := (abs_lt.mp (hpt y hy)).2
    have h2 : Φ p₀ x₀ y ≤ sSup ((fun y ↦ Φ p₀ x₀ y) '' Y) :=
      le_csSup (hbdd p₀ x₀ hp₀ hx₀) ⟨y, hy, rfl⟩
    linarith
  have hle₂ : sSup ((fun y ↦ Φ p₀ x₀ y) '' Y) ≤ sSup ((fun y ↦ Φ p x y) '' Y) + ε / 2 := by
    refine csSup_le (hY_ne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 := (abs_lt.mp (hpt y hy)).1
    have h2 : Φ p x y ≤ sSup ((fun y ↦ Φ p x y) '' Y) :=
      le_csSup (hbdd p x hp hx) ⟨y, hy, rfl⟩
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma continuousOn_sInf_of_continuousOn {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {X : Set E} {Y : Set F}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hY_comp : IsCompact Y)
    {Φ : (E × F) → E → F → ℝ}
    (hΦ : ContinuousOn (fun pq : (E × F) × E × F ↦ Φ pq.1 pq.2.1 pq.2.2) ((X ×ˢ Y) ×ˢ (X ×ˢ Y))) :
    ContinuousOn (fun py : (E × F) × F ↦ sInf ((fun x ↦ Φ py.1 x py.2) '' X)) ((X ×ˢ Y) ×ˢ Y) := by
  have hcomp : IsCompact ((X ×ˢ Y) ×ˢ (X ×ˢ Y)) :=
    (hX_comp.prod hY_comp).prod (hX_comp.prod hY_comp)
  have hunif : UniformContinuousOn (fun pq : (E × F) × E × F ↦ Φ pq.1 pq.2.1 pq.2.2)
      ((X ×ˢ Y) ×ˢ (X ×ˢ Y)) := hcomp.uniformContinuousOn_of_continuous hΦ
  rw [Metric.continuousOn_iff]
  rintro ⟨p₀, y₀⟩ ⟨hp₀, hy₀⟩ ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun ⟨p, y⟩ ⟨hp, hy⟩ hdist ↦ ?_⟩
  have hpt : ∀ x ∈ X, |Φ p x y - Φ p₀ x y₀| < ε / 2 := by
    intro x hx
    have hdist' : dist (p, (x, y)) (p₀, (x, y₀)) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hdist
    simpa only [Real.dist_eq] using
      hδ_unif (p, (x, y)) ⟨hp, hx, hy⟩ (p₀, (x, y₀)) ⟨hp₀, hx, hy₀⟩ hdist'
  have hbdd : ∀ (p' : E × F) (y' : F), p' ∈ X ×ˢ Y → y' ∈ Y →
      BddBelow ((fun x ↦ Φ p' x y') '' X) := by
    intro p' y' hp' hy'
    refine (hX_comp.image_of_continuousOn ?_).bddBelow
    exact hΦ.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
      fun x hx ↦ ⟨hp', hx, hy'⟩
  have hle₁ : sInf ((fun x ↦ Φ p₀ x y₀) '' X) - ε / 2 ≤ sInf ((fun x ↦ Φ p x y) '' X) := by
    refine le_csInf (hX_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 := (abs_lt.mp (hpt x hx)).1
    have h2 : sInf ((fun x ↦ Φ p₀ x y₀) '' X) ≤ Φ p₀ x y₀ :=
      csInf_le (hbdd p₀ y₀ hp₀ hy₀) ⟨x, hx, rfl⟩
    linarith
  have hle₂ : sInf ((fun x ↦ Φ p x y) '' X) - ε / 2 ≤ sInf ((fun x ↦ Φ p₀ x y₀) '' X) := by
    refine le_csInf (hX_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 := (abs_lt.mp (hpt x hx)).2
    have h2 : sInf ((fun x ↦ Φ p x y) '' X) ≤ Φ p x y :=
      csInf_le (hbdd p y hp hy) ⟨x, hx, rfl⟩
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Repaired Theorem 2.1 (Existence and Compactness of Equilibrium Points)**:
in finite-dimensional Euclidean spaces, when `X` and `Y` are nonempty, compact, and convex,
`f` is convex in `x`, concave in `y`, continuous on `X × Y` for each `w`, and uniformly
`L_w`-Lipschitz in `w` on `X × Y`, and `D` is a `W₁`-continuous map into finite-first-moment
probability measures, the set of equilibrium points is nonempty and compact. -/
theorem nonempty_and_isCompact_equilibriumPoints {E F M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
    {X : Set E} {Y : Set F} {f : E → F → M → ℝ} {D : WithLp 2 (E × F) → Measure M}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (hconv_x : ∀ y ∈ Y, ∀ w : M, ConvexOn ℝ X (fun x ↦ f x y w))
    (hconc_y : ∀ x ∈ X, ∀ w : M, ConcaveOn ℝ Y (fun y ↦ f x y w))
    (hf_cont : ∀ w : M,
      ContinuousOn (fun z : WithLp 2 (E × F) ↦ f z.fst z.snd w) (saddleProdSet X Y))
    (hprob : ∀ z, IsProbabilityMeasure (D z))
    (hD_mom : ∀ z, TauCeti.HasFiniteMoment 1 (D z))
    (hD_cont : ∀ z ∈ saddleProdSet X Y, ∀ δ > 0, ∃ η > 0, ∀ z' ∈ saddleProdSet X Y,
      dist z' z < η → TauCeti.wassersteinEDist 1 (D z') (D z) ≤ ENNReal.ofReal δ)
    (L_w : ℝ) (hL_w : 0 ≤ L_w)
    (hf_w : ∀ x ∈ X, ∀ y ∈ Y, ∀ w₁ w₂ : M, |f x y w₁ - f x y w₂| ≤ L_w * dist w₁ w₂) :
    {zBar : WithLp 2 (E × F) | IsEquilibriumPoint X Y f D zBar}.Nonempty ∧
      IsCompact {zBar : WithLp 2 (E × F) | IsEquilibriumPoint X Y f D zBar} := by
  let Φ : (E × F) → E → F → ℝ := fun p x y ↦ expectedObj f D (WithLp.toLp 2 p) x y
  have hΦ_cont : ContinuousOn (fun pq : (E × F) × E × F ↦ Φ pq.1 pq.2.1 pq.2.2)
      ((X ×ˢ Y) ×ˢ (X ×ˢ Y)) :=
    continuousOn_expectedObj_joint hX_ne hX_comp hY_ne hY_comp hf_cont hprob hD_mom hD_cont
      hL_w hf_w
  let valX : (E × F) → E → ℝ := fun p x ↦ sSup ((fun y ↦ Φ p x y) '' Y)
  let valY : (E × F) → F → ℝ := fun p y ↦ sInf ((fun x ↦ Φ p x y) '' X)
  have hvalX_cont : ContinuousOn (Function.uncurry valX) ((X ×ˢ Y) ×ˢ X) :=
    continuousOn_sSup_of_continuousOn hX_comp hY_ne hY_comp hΦ_cont
  have hvalY_cont : ContinuousOn (Function.uncurry valY) ((X ×ˢ Y) ×ˢ Y) :=
    continuousOn_sInf_of_continuousOn hX_ne hX_comp hY_comp hΦ_cont
  have hneg_valX_cont : ContinuousOn (Function.uncurry fun p x ↦ -valX p x) ((X ×ˢ Y) ×ˢ X) :=
    continuous_neg.comp_continuousOn hvalX_cont
  let T : (E × F) → Set (E × F) :=
    fun p ↦ GameTheory.argmaxOn X (fun p' x ↦ -valX p' x) p ×ˢ GameTheory.argmaxOn Y valY p
  have hT_closed : GameTheory.HasClosedGraphOn (X ×ˢ Y) (X ×ˢ Y) T :=
    (GameTheory.hasClosedGraphOn_argmaxOn hneg_valX_cont).prod
      (GameTheory.hasClosedGraphOn_argmaxOn hvalY_cont)
  have hT_sub : ∀ p ∈ X ×ˢ Y, T p ⊆ X ×ˢ Y :=
    fun _ _ ↦ Set.prod_mono GameTheory.argmaxOn_subset GameTheory.argmaxOn_subset
  have hT_ne : ∀ p ∈ X ×ˢ Y, (T p).Nonempty := by
    intro p hp
    have hx_cont : ContinuousOn (fun x ↦ -valX p x) X :=
      hneg_valX_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨hp, hx⟩
    have hy_cont : ContinuousOn (valY p) Y :=
      hvalY_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hp, hy⟩
    exact (GameTheory.nonempty_argmaxOn hX_ne hX_comp hx_cont).prod
      (GameTheory.nonempty_argmaxOn hY_ne hY_comp hy_cont)
  have hT_conv : ∀ p ∈ X ×ˢ Y, Convex ℝ (T p) := by
    intro p hp
    have := hprob (WithLp.toLp 2 p)
    have hΦ_bdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ Φ p x y) '' Y) := fun x hx ↦
      (hY_comp.image_of_continuousOn
        (hΦ_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
          fun _ hy ↦ ⟨hp, hx, hy⟩)).bddAbove
    have hΦ_bdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ Φ p x y) '' X) := fun y hy ↦
      (hX_comp.image_of_continuousOn
        (hΦ_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
          fun _ hx ↦ ⟨hp, hx, hy⟩)).bddBelow
    have hconv_valX : ConvexOn ℝ X (valX p) := by
      refine ⟨hX_conv, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
      refine csSup_le (hY_ne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hconv_y : ConvexOn ℝ X (fun x ↦ Φ p x y) := by
        refine ⟨hX_conv, fun x'₁ hx'₁ x'₂ hx'₂ a' b' ha' hb' hab' ↦ ?_⟩
        have hint₁ := integrable_of_w_lipschitz (hD_mom (WithLp.toLp 2 p)) hL_w hf_w hx'₁ hy
        have hint₂ := integrable_of_w_lipschitz (hD_mom (WithLp.toLp 2 p)) hL_w hf_w hx'₂ hy
        have hmem_c : a' • x'₁ + b' • x'₂ ∈ X := hX_conv hx'₁ hx'₂ ha' hb' hab'
        have hint_c := integrable_of_w_lipschitz (hD_mom (WithLp.toLp 2 p)) hL_w hf_w hmem_c hy
        have hint_sum : Integrable (fun w ↦ a' * f x'₁ y w + b' * f x'₂ y w)
            (D (WithLp.toLp 2 p)) :=
          (hint₁.const_mul a').add (hint₂.const_mul b')
        calc (fun x ↦ Φ p x y) (a' • x'₁ + b' • x'₂)
            = ∫ w, f (a' • x'₁ + b' • x'₂) y w ∂(D (WithLp.toLp 2 p)) := rfl
          _ ≤ ∫ w, (a' * f x'₁ y w + b' * f x'₂ y w) ∂(D (WithLp.toLp 2 p)) :=
              integral_mono hint_c hint_sum fun w ↦ by
                simpa only [smul_eq_mul] using (hconv_x y hy w).2 hx'₁ hx'₂ ha' hb' hab'
          _ = a' • (fun x ↦ Φ p x y) x'₁ + b' • (fun x ↦ Φ p x y) x'₂ := by
              rw [integral_add (hint₁.const_mul a') (hint₂.const_mul b'), integral_const_mul,
                integral_const_mul]
              rfl
      have h1 := hconv_y.2 hx₁ hx₂ ha hb hab
      have hle₁ : Φ p x₁ y ≤ valX p x₁ := le_csSup (hΦ_bdd_above x₁ hx₁) ⟨y, hy, rfl⟩
      have hle₂ : Φ p x₂ y ≤ valX p x₂ := le_csSup (hΦ_bdd_above x₂ hx₂) ⟨y, hy, rfl⟩
      have hcomb : a * Φ p x₁ y + b * Φ p x₂ y ≤ a * valX p x₁ + b * valX p x₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hle₁ ha) (mul_le_mul_of_nonneg_left hle₂ hb)
      simpa only [smul_eq_mul] using h1.trans hcomb
    have hconc_valY : ConcaveOn ℝ Y (valY p) := by
      refine ⟨hY_conv, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
      refine le_csInf (hX_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hconc_x : ConcaveOn ℝ Y (fun y ↦ Φ p x y) := by
        refine ⟨hY_conv, fun y'₁ hy'₁ y'₂ hy'₂ a' b' ha' hb' hab' ↦ ?_⟩
        have hint₁ := integrable_of_w_lipschitz (hD_mom (WithLp.toLp 2 p)) hL_w hf_w hx hy'₁
        have hint₂ := integrable_of_w_lipschitz (hD_mom (WithLp.toLp 2 p)) hL_w hf_w hx hy'₂
        have hmem_c : a' • y'₁ + b' • y'₂ ∈ Y := hY_conv hy'₁ hy'₂ ha' hb' hab'
        have hint_c := integrable_of_w_lipschitz (hD_mom (WithLp.toLp 2 p)) hL_w hf_w hx hmem_c
        have hint_sum : Integrable (fun w ↦ a' * f x y'₁ w + b' * f x y'₂ w)
            (D (WithLp.toLp 2 p)) :=
          (hint₁.const_mul a').add (hint₂.const_mul b')
        calc a' • (fun y ↦ Φ p x y) y'₁ + b' • (fun y ↦ Φ p x y) y'₂
            = ∫ w, (a' * f x y'₁ w + b' * f x y'₂ w) ∂(D (WithLp.toLp 2 p)) := by
              rw [integral_add (hint₁.const_mul a') (hint₂.const_mul b'), integral_const_mul,
                integral_const_mul]
              rfl
          _ ≤ ∫ w, f x (a' • y'₁ + b' • y'₂) w ∂(D (WithLp.toLp 2 p)) :=
              integral_mono hint_sum hint_c fun w ↦ by
                simpa only [smul_eq_mul] using (hconc_y x hx w).2 hy'₁ hy'₂ ha' hb' hab'
          _ = (fun y ↦ Φ p x y) (a' • y'₁ + b' • y'₂) := rfl
      have h1 := hconc_x.2 hy₁ hy₂ ha hb hab
      have hle₁ : valY p y₁ ≤ Φ p x y₁ := csInf_le (hΦ_bdd_below y₁ hy₁) ⟨x, hx, rfl⟩
      have hle₂ : valY p y₂ ≤ Φ p x y₂ := csInf_le (hΦ_bdd_below y₂ hy₂) ⟨x, hx, rfl⟩
      have hcomb : a * valY p y₁ + b * valY p y₂ ≤ a * Φ p x y₁ + b * Φ p x y₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hle₁ ha) (mul_le_mul_of_nonneg_left hle₂ hb)
      simpa only [smul_eq_mul] using hcomb.trans h1
    exact (GameTheory.convex_argmaxOn hconv_valX.neg.quasiconcaveOn).prod
      (GameTheory.convex_argmaxOn hconc_valY.quasiconcaveOn)
  have hXY_ne : (X ×ˢ Y).Nonempty := hX_ne.prod hY_ne
  have hXY_comp : IsCompact (X ×ˢ Y) := hX_comp.prod hY_comp
  have hXY_conv : Convex ℝ (X ×ˢ Y) := hX_conv.prod hY_conv
  have heq_fix : ∀ p : E × F,
      (p ∈ X ×ˢ Y ∧ p ∈ T p) ↔ IsEquilibriumPoint X Y f D (WithLp.toLp 2 p) := by
    intro p
    simp only [T, Set.mem_prod, GameTheory.mem_argmaxOn_iff, neg_le_neg_iff, valX, valY, Φ,
      isEquilibriumPoint_iff, isMinOn_iff, isMaxOn_iff]
    tauto
  obtain ⟨p_fix, hp_mem, hp_T⟩ :=
    GameTheory.kakutani_fixed_point hXY_ne hXY_comp hXY_conv hT_sub hT_ne hT_conv hT_closed
  refine ⟨⟨WithLp.toLp 2 p_fix, (heq_fix p_fix).mp ⟨hp_mem, hp_T⟩⟩, ?_⟩
  have hgraph_closed : IsClosed (GameTheory.correspondenceGraph (X ×ˢ Y) (X ×ˢ Y) T) :=
    (GameTheory.hasClosedGraphOn_iff_isClosed_correspondenceGraph
      hXY_comp.isClosed hXY_comp.isClosed).mp hT_closed
  have hfix_closed : IsClosed {p : E × F | p ∈ X ×ˢ Y ∧ p ∈ T p} := by
    have heq_set : {p : E × F | p ∈ X ×ˢ Y ∧ p ∈ T p} =
        (fun p : E × F ↦ (p, p)) ⁻¹' GameTheory.correspondenceGraph (X ×ˢ Y) (X ×ˢ Y) T := by
      ext p
      simp only [Set.mem_preimage, GameTheory.mem_correspondenceGraph_iff, Set.mem_ofPred_eq]
      tauto
    rw [heq_set]
    exact hgraph_closed.preimage (continuous_id.prodMk continuous_id)
  have hfix_comp : IsCompact {p : E × F | p ∈ X ×ˢ Y ∧ p ∈ T p} :=
    hXY_comp.of_isClosed_subset hfix_closed fun _ h ↦ h.1
  have himg : (WithLp.homeomorphProd 2 E F).symm '' {p : E × F | p ∈ X ×ˢ Y ∧ p ∈ T p} =
      {zBar : WithLp 2 (E × F) | IsEquilibriumPoint X Y f D zBar} := by
    ext zBar
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (heq_fix p).mp hp
    · intro hzBar
      refine ⟨(zBar.fst, zBar.snd), (heq_fix (zBar.fst, zBar.snd)).mpr hzBar, rfl⟩
  rw [← himg]
  exact hfix_comp.image (WithLp.homeomorphProd 2 E F).symm.continuous

end Existence

/-! ### Counterexample to un-repaired Theorem 2.1 without `w`-regularity -/

section CounterexampleExistence

private noncomputable def cexRadius (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  min |z.fst - 1 / 2| (1 / 2)

private lemma cexRadius_nonneg (z : WithLp 2 (ℝ × ℝ)) : 0 ≤ cexRadius z :=
  le_min (abs_nonneg _) (by norm_num)

private lemma cexRadius_le_half (z : WithLp 2 (ℝ × ℝ)) : cexRadius z ≤ 1 / 2 :=
  min_le_right _ _

private lemma abs_cexRadius_sub_le (z₁ z₂ : WithLp 2 (ℝ × ℝ)) :
    |cexRadius z₁ - cexRadius z₂| ≤ dist z₁ z₂ := by
  have h1 : |cexRadius z₁ - cexRadius z₂| ≤ |(|z₁.fst - 1 / 2| - |z₂.fst - 1 / 2|)| := by
    dsimp only [cexRadius]
    let a := |z₁.fst - 1 / 2|
    let b := |z₂.fst - 1 / 2|
    change |min a (1 / 2) - min b (1 / 2)| ≤ |a - b|
    rcases le_total a (1 / 2) with ha | ha <;> rcases le_total b (1 / 2) with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]
      exact abs_nonneg _
  have h2 : |(|z₁.fst - 1 / 2| - |z₂.fst - 1 / 2|)| ≤ |z₁.fst - z₂.fst| := by
    calc |(|z₁.fst - 1 / 2| - |z₂.fst - 1 / 2|)|
        ≤ |(z₁.fst - 1 / 2) - (z₂.fst - 1 / 2)| := abs_abs_sub_abs_le _ _
      _ = |z₁.fst - z₂.fst| := by ring_nf
  have h3 : |z₁.fst - z₂.fst| ≤ dist z₁ z₂ := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact WithLp.norm_fst_le ℝ (z₁ - z₂)
  exact h1.trans (h2.trans h3)

private noncomputable def cexDist (z : WithLp 2 (ℝ × ℝ)) : Measure ℝ :=
  if cexRadius z = 0 then Measure.dirac 0
  else ENNReal.ofReal (1 - cexRadius z ^ 2) • Measure.dirac 0 +
    ENNReal.ofReal (cexRadius z ^ 2) • Measure.dirac (1 / cexRadius z)

private lemma isProbabilityMeasure_cexDist (z : WithLp 2 (ℝ × ℝ)) :
    IsProbabilityMeasure (cexDist z) := by
  refine ⟨?_⟩
  dsimp only [cexDist]
  split_ifs with hr
  · exact measure_univ
  · have h1 : 0 ≤ 1 - cexRadius z ^ 2 := by nlinarith [cexRadius_nonneg z, cexRadius_le_half z]
    have h2 : 0 ≤ cexRadius z ^ 2 := sq_nonneg _
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h1 h2]
    norm_num

private lemma wassersteinEDist_cexDist_aux {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂)
    (hr₂ : r₂ ≤ 1 / 2) :
    TauCeti.wassersteinEDist 1
        (if r₁ = 0 then Measure.dirac 0 else ENNReal.ofReal (1 - r₁ ^ 2) • Measure.dirac 0 +
          ENNReal.ofReal (r₁ ^ 2) • Measure.dirac (1 / r₁))
        (if r₂ = 0 then Measure.dirac 0 else ENNReal.ofReal (1 - r₂ ^ 2) • Measure.dirac 0 +
          ENNReal.ofReal (r₂ ^ 2) • Measure.dirac (1 / r₂)) ≤
      ENNReal.ofReal (3 * (r₂ - r₁)) := by
  by_cases hr₁_zero : r₁ = 0
  · subst hr₁_zero
    simp only [↓reduceIte]
    by_cases hr₂_zero : r₂ = 0
    · subst hr₂_zero
      simp
    · simp only [hr₂_zero, ↓reduceIte]
      have hprob : IsProbabilityMeasure
          (ENNReal.ofReal (1 - r₂ ^ 2) • Measure.dirac 0 +
            ENNReal.ofReal (r₂ ^ 2) • Measure.dirac (1 / r₂)) := by
        refine ⟨?_⟩
        have h1 : 0 ≤ 1 - r₂ ^ 2 := by nlinarith
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          measure_univ, mul_one]
        rw [← ENNReal.ofReal_add h1 (sq_nonneg r₂)]
        norm_num
      have hm_ed : AEStronglyMeasurable (fun y : ℝ ↦ edist (0 : ℝ) y)
          (ENNReal.ofReal (1 - r₂ ^ 2) • Measure.dirac 0 +
            ENNReal.ofReal (r₂ ^ 2) • Measure.dirac (1 / r₂)) :=
        (measurable_const.edist measurable_id).aestronglyMeasurable
      rw [TauCeti.wassersteinEDist_dirac_left measurable_edist,
        eLpNorm_one_eq_lintegral_eNorm hm_ed]
      have hl : ∫⁻ y : ℝ, ‖edist (0 : ℝ) y‖ₑ ∂(ENNReal.ofReal (1 - r₂ ^ 2) • Measure.dirac 0 +
          ENNReal.ofReal (r₂ ^ 2) • Measure.dirac (1 / r₂)) = ENNReal.ofReal r₂ := by
        rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          lintegral_dirac, lintegral_dirac]
        have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hle (Ne.symm hr₂_zero)
        simp only [eNorm_eq_self, smul_eq_mul, edist_self, mul_zero, zero_add, edist_dist,
          dist_zero_left, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr₂_pos)]
        rw [← ENNReal.ofReal_mul (sq_nonneg r₂)]
        congr 1
        field_simp [hr₂_pos.ne']
      rw [hl]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁ (Ne.symm hr₁_zero)
    have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le hle
    have hr₂_zero : r₂ ≠ 0 := hr₂_pos.ne'
    simp only [hr₁_zero, ↓reduceIte, hr₂_zero]
    let a : ℝ := 1 - r₂ ^ 2
    let b : ℝ := r₂ ^ 2 - r₁ ^ 2
    let c : ℝ := r₁ ^ 2
    have ha : 0 ≤ a := by nlinarith
    have hb : 0 ≤ b := by nlinarith
    have hc : 0 ≤ c := sq_nonneg r₁
    let π : Measure (ℝ × ℝ) :=
      ENNReal.ofReal a • Measure.dirac (0, 0) +
        ENNReal.ofReal b • Measure.dirac (0, 1 / r₂) +
        ENNReal.ofReal c • Measure.dirac (1 / r₁, 1 / r₂)
    have hcoup : TauCeti.IsCoupling π
        (ENNReal.ofReal (1 - r₁ ^ 2) • Measure.dirac 0 +
          ENNReal.ofReal (r₁ ^ 2) • Measure.dirac (1 / r₁))
        (ENNReal.ofReal (1 - r₂ ^ 2) • Measure.dirac 0 +
          ENNReal.ofReal (r₂ ^ 2) • Measure.dirac (1 / r₂)) := by
      constructor
      · dsimp only [π]
        rw [Measure.fst, Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_fst,
          Measure.map_smul, Measure.map_smul, Measure.map_smul,
          Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst,
          Measure.map_dirac' measurable_fst, ← add_smul, ← ENNReal.ofReal_add ha hb]
        · have hab : a + b = 1 - r₁ ^ 2 := by dsimp only [a, b]; ring
          rw [hab]
        all_goals exact measurable_fst.aemeasurable
      · dsimp only [π]
        rw [Measure.snd, Measure.map_add _ _ measurable_snd, Measure.map_add _ _ measurable_snd,
          Measure.map_smul, Measure.map_smul, Measure.map_smul,
          Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd,
          Measure.map_dirac' measurable_snd, add_assoc, ← add_smul, ← ENNReal.ofReal_add hb hc]
        · have hbc : b + c = r₂ ^ 2 := by dsimp only [b, c]; ring
          rw [hbc]
        all_goals exact measurable_snd.aemeasurable
    refine (TauCeti.wassersteinEDist_le hcoup 1).trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
    have hl : ∫⁻ z : ℝ × ℝ, ‖edist z.1 z.2‖ₑ ∂π =
        ENNReal.ofReal (b * (1 / r₂) + c * (1 / r₁ - 1 / r₂)) := by
      simp only [π, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, eNorm_eq_self,
        smul_eq_mul, edist_dist, dist_self, ENNReal.ofReal_zero, mul_zero, zero_add]
      have hd1 : dist (0 : ℝ) (1 / r₂) = 1 / r₂ := by
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (one_div_pos.mpr hr₂_pos)]
      have hd2 : dist (1 / r₁) (1 / r₂) = 1 / r₁ - 1 / r₂ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hr₁_pos hle))]
      rw [hd1, hd2, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul hc,
        ← ENNReal.ofReal_add (mul_nonneg hb (one_div_nonneg.mpr hr₂_pos.le))
          (mul_nonneg hc (sub_nonneg.mpr (one_div_le_one_div_of_le hr₁_pos hle)))]
    rw [hl]
    refine ENNReal.ofReal_le_ofReal ?_
    have halg : b * (1 / r₂) + c * (1 / r₁ - 1 / r₂) = (r₂ - r₁) * (r₂ + 2 * r₁) / r₂ := by
      dsimp only [b, c]
      field_simp [hr₁_pos.ne', hr₂_pos.ne']
      ring
    rw [halg]
    have hnum : (r₂ - r₁) * (r₂ + 2 * r₁) ≤ (r₂ - r₁) * (3 * r₂) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hle)
    calc (r₂ - r₁) * (r₂ + 2 * r₁) / r₂ ≤ (r₂ - r₁) * (3 * r₂) / r₂ :=
          div_le_div_of_nonneg_right hnum hr₂_pos.le
      _ = 3 * (r₂ - r₁) := by field_simp [hr₂_pos.ne']

private lemma isEpsilonSensitive_cexDist : Performative.IsEpsilonSensitive cexDist 3 := by
  refine ⟨by norm_num, fun z₁ z₂ ↦ ?_⟩
  rcases le_total (cexRadius z₁) (cexRadius z₂) with hle | hle
  · refine (wassersteinEDist_cexDist_aux (cexRadius_nonneg z₁) hle
      (cexRadius_le_half z₂)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsub : 3 * (cexRadius z₂ - cexRadius z₁) ≤ 3 * |cexRadius z₁ - cexRadius z₂| := by
      nlinarith [le_abs_self (cexRadius z₂ - cexRadius z₁),
        abs_sub_comm (cexRadius z₁) (cexRadius z₂)]
    exact hsub.trans (mul_le_mul_of_nonneg_left (abs_cexRadius_sub_le z₁ z₂) (by norm_num))
  · rw [TauCeti.wassersteinEDist_comm measurable_edist]
    refine (wassersteinEDist_cexDist_aux (cexRadius_nonneg z₂) hle
      (cexRadius_le_half z₁)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hsub : 3 * (cexRadius z₁ - cexRadius z₂) ≤ 3 * |cexRadius z₁ - cexRadius z₂| := by
      nlinarith [le_abs_self (cexRadius z₁ - cexRadius z₂)]
    exact hsub.trans (mul_le_mul_of_nonneg_left (abs_cexRadius_sub_le z₁ z₂) (by norm_num))

/-- **Counterexample to un-repaired Theorem 2.1**: without `w`-Lipschitz or linear-growth
regularity, there exist nonempty compact convex `X, Y ⊆ ℝ`, a `C^∞` `2`-strongly convex-concave
kernel `f : ℝ → ℝ → ℝ → ℝ`, and a `3`-`W₁`-Lipschitz finite-first-moment distributional map
`D : WithLp 2 (ℝ × ℝ) → Measure ℝ` satisfying every stated condition of Theorem 2.1 (including
`W₁`-continuity on `saddleProdSet X Y` and everywhere `D z'`-integrability of `f x y`, as well as
Assumptions 1, 3, and 4) for which `{zBar | IsEquilibriumPoint X Y f D zBar} = ∅`. -/
theorem exists_counterexample_thm_existence :
    ∃ (X Y : Set ℝ) (f : ℝ → ℝ → ℝ → ℝ) (D : WithLp 2 (ℝ × ℝ) → Measure ℝ),
      X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧
      Y.Nonempty ∧ IsCompact Y ∧ Convex ℝ Y ∧
      IsStronglyConvexConcave 2 f ∧
      (∀ y ∈ Y, ∀ w : ℝ, ConvexOn ℝ X (fun x ↦ f x y w)) ∧
      (∀ x ∈ X, ∀ w : ℝ, ConcaveOn ℝ Y (fun y ↦ f x y w)) ∧
      (∀ w : ℝ, ContinuousOn (fun z : WithLp 2 (ℝ × ℝ) ↦ f z.fst z.snd w) (saddleProdSet X Y)) ∧
      (∀ z, IsProbabilityMeasure (D z)) ∧
      (∀ z, TauCeti.HasFiniteMoment 1 (D z)) ∧
      (∀ z ∈ saddleProdSet X Y, ∀ δ > 0, ∃ η > 0, ∀ z' ∈ saddleProdSet X Y,
        dist z' z < η → TauCeti.wassersteinEDist 1 (D z') (D z) ≤ ENNReal.ofReal δ) ∧
      (∀ (z' : WithLp 2 (ℝ × ℝ)) (x y : ℝ), Integrable (fun w ↦ f x y w) (D z')) ∧
      Performative.IsEpsilonSensitive D 3 ∧
      {zBar : WithLp 2 (ℝ × ℝ) | IsEquilibriumPoint X Y f D zBar} = ∅ := by
  let X : Set ℝ := Set.Icc 0 1
  let Y : Set ℝ := Set.Icc 0 1
  let f : ℝ → ℝ → ℝ → ℝ := fun x y w ↦ x ^ 2 - y ^ 2 - x * w ^ 2
  have hX_ne : X.Nonempty := ⟨0, by norm_num [X]⟩
  have hY_ne : Y.Nonempty := ⟨0, by norm_num [Y]⟩
  have hf_sc : IsStronglyConvexConcave 2 f := by
    refine ⟨fun w ↦ ?_, fun y w ↦ ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩,
      fun x w ↦ ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩⟩
    · have hfn : (fun z : WithLp 2 (ℝ × ℝ) ↦ f z.fst z.snd w) =
          fun z ↦ (WithLp.fstL 2 ℝ ℝ ℝ z) ^ 2 - (WithLp.sndL 2 ℝ ℝ ℝ z) ^ 2 -
            (WithLp.fstL 2 ℝ ℝ ℝ z) * w ^ 2 := rfl
      rw [hfn]
      have hf1 : ContDiff ℝ 1 (WithLp.fstL 2 ℝ ℝ ℝ) := ContinuousLinearMap.contDiff _
      have hf2 : ContDiff ℝ 1 (WithLp.sndL 2 ℝ ℝ ℝ) := ContinuousLinearMap.contDiff _
      exact ((hf1.pow 2).sub (hf2.pow 2)).sub (hf1.mul contDiff_const)
    · simp only [f, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      rw [show b = 1 - a by linarith]
      apply le_of_eq
      ring
    · simp only [f, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      rw [show b = 1 - a by linarith]
      apply le_of_eq
      ring
  have hD_mom : ∀ z, TauCeti.HasFiniteMoment 1 (cexDist z) := by
    intro z
    have := isProbabilityMeasure_cexDist z
    rw [TauCeti.hasFiniteMoment_iff_exists_wassersteinEDist_dirac_ne_top measurable_edist]
    refine ⟨0, ?_⟩
    let z₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1 / 2, 0)
    have hD0 : cexDist z₀ = Measure.dirac 0 := by
      have hr0 : cexRadius z₀ = 0 := by simp [cexRadius, z₀]
      simp [cexDist, hr0]
    rw [← hD0]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (isEpsilonSensitive_cexDist.2 z₀ z)
  have hint_f : ∀ (z' : WithLp 2 (ℝ × ℝ)) (x y : ℝ),
      Integrable (fun w ↦ f x y w) (cexDist z') := by
    intro z' x y
    dsimp only [cexDist]
    split_ifs
    · exact integrable_dirac (by simp)
    · refine Integrable.add_measure ?_ ?_
      · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨X, Y, f, cexDist, hX_ne, isCompact_Icc, convex_Icc 0 1, hY_ne, isCompact_Icc,
    convex_Icc 0 1, hf_sc,
    fun y _ w ↦ (hf_sc.2.1 y w).convexOn (fun _ ↦ by positivity) |>.subset (subset_univ X)
      (convex_Icc 0 1),
    fun x _ w ↦ (hf_sc.2.2 x w).concaveOn (fun _ ↦ by positivity) |>.subset (subset_univ Y)
      (convex_Icc 0 1),
    fun w ↦ ((hf_sc.1 w).continuous).continuousOn,
    isProbabilityMeasure_cexDist, hD_mom,
    w1ContinuousOn_of_isEpsilonSensitive isEpsilonSensitive_cexDist, hint_f,
    isEpsilonSensitive_cexDist, ?_⟩
  ext zBar
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx_mem, -, hmin, -⟩
  have hF_eval : ∀ x y : ℝ,
      expectedObj f cexDist zBar x y =
        x ^ 2 - y ^ 2 - (if cexRadius zBar = 0 then 0 else 1) * x := by
    intro x y
    rw [expectedObj_def]
    dsimp only [cexDist, f]
    split_ifs with hr0
    · simp [integral_dirac]
    · have hint1 : Integrable (fun w : ℝ ↦ x ^ 2 - y ^ 2 - x * w ^ 2)
          (ENNReal.ofReal (1 - cexRadius zBar ^ 2) • Measure.dirac 0) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hint2 : Integrable (fun w : ℝ ↦ x ^ 2 - y ^ 2 - x * w ^ 2)
          (ENNReal.ofReal (cexRadius zBar ^ 2) • Measure.dirac (1 / cexRadius zBar)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      have h1 : 0 ≤ 1 - cexRadius zBar ^ 2 := by
        nlinarith [cexRadius_nonneg zBar, cexRadius_le_half zBar]
      rw [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal (sq_nonneg _)]
      simp only [smul_eq_mul]
      field_simp [hr0]
      ring
  have hsup_eval : ∀ x : ℝ,
      sSup ((fun y ↦ expectedObj f cexDist zBar x y) '' Y) =
        x ^ 2 - (if cexRadius zBar = 0 then 0 else 1) * x := by
    intro x
    refine le_antisymm ?_ ?_
    · refine csSup_le (hY_ne.image _) ?_
      rintro _ ⟨y, _, rfl⟩
      dsimp only
      rw [hF_eval x y]
      linarith [sq_nonneg y]
    · refine le_csSup ?_ ⟨0, by norm_num [Y], ?_⟩
      · refine ⟨x ^ 2 - (if cexRadius zBar = 0 then 0 else 1) * x, ?_⟩
        rintro _ ⟨y, _, rfl⟩
        dsimp only
        rw [hF_eval x y]
        linarith [sq_nonneg y]
      · dsimp only
        rw [hF_eval x 0]
        ring
  by_cases hx_half : zBar.fst = 1 / 2
  · have hr0 : cexRadius zBar = 0 := by simp [cexRadius, hx_half]
    have hle := hmin (show (0 : ℝ) ∈ X by norm_num [X])
    simp only [hsup_eval, hr0, ↓reduceIte, zero_mul, sub_zero, hx_half] at hle
    norm_num at hle
  · have hr_ne : cexRadius zBar ≠ 0 := by
      have habs : |zBar.fst - 1 / 2| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hx_half)
      exact (lt_min (lt_of_le_of_ne (abs_nonneg _) habs.symm) (by norm_num)).ne'
    have hle := hmin (show (1 / 2 : ℝ) ∈ X by norm_num [X])
    simp only [hsup_eval, hr_ne, ↓reduceIte, one_mul] at hle
    norm_num at hle
    have hsq : (zBar.fst - 1 / 2) ^ 2 ≤ 0 := by nlinarith
    have hzero : zBar.fst - 1 / 2 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    exact hx_half (sub_eq_zero.mp hzero)

end CounterexampleExistence

/-! ### Theorem 2.2: Uniqueness of equilibrium points in Hilbert spaces -/

section Uniqueness

/-- **Theorem 2.2 (Equilibrium Point Uniqueness)**: under Assumptions 1–4 and `ε * L < γ`, there
exists a unique equilibrium point in `saddleProdSet X Y` over arbitrary real Hilbert spaces `E` and
`F`. -/
theorem existsUnique_isEquilibriumPoint {E F M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
    {γ L ε : ℝ} {X : Set E} {Y : Set F} {f : E → F → M → ℝ}
    {D : WithLp 2 (E × F) → Measure M}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (hf₁ : IsStronglyConvexConcave γ f) (hf₂ : IsJointlySmoothSaddleGrad L f)
    (hD : Performative.IsEpsilonSensitive D ε)
    (hprob : ∀ z, IsProbabilityMeasure (D z))
    (hD_mom : ∀ z, TauCeti.HasFiniteMoment 1 (D z))
    (hintf : ∀ (z' : WithLp 2 (E × F)) (x : E) (y : F), Integrable (fun w ↦ f x y w) (D z'))
    (hlt : ε * L < γ) :
    ∃! zBar : WithLp 2 (E × F), IsEquilibriumPoint X Y f D zBar := by
  have hμ_pos : 0 < γ - ε * L := sub_pos.mpr hlt
  have hγ : 0 ≤ γ := (mul_nonneg hD.nonneg hf₂.1).trans hlt.le
  simp_rw [isEquilibriumPoint_iff_isVariationalInequalitySol hX_ne hX_comp hX_conv hY_ne hY_comp
    hY_conv hf₁ hf₂ hγ hprob hD_mom hintf]
  by_cases hnt : Nontrivial (WithLp 2 (E × F))
  · have hK_ne : (saddleProdSet X Y).Nonempty := saddleProdSet_nonempty_iff.mpr ⟨hX_ne, hY_ne⟩
    have hK_comp : IsComplete (saddleProdSet X Y) :=
      (isCompact_saddleProdSet hX_comp hY_comp).isComplete
    have hK_conv : Convex ℝ (saddleProdSet X Y) := convex_saddleProdSet hX_conv hY_conv
    have hmono : GameTheory.IsStronglyMonotoneOperatorOn (saddleProdSet X Y) (γ - ε * L)
        (gradMap f D) := by
      intro z₁ _ z₂ _
      exact isStronglyMonotoneOperatorOn_gradMap hf₁ hf₂ hD hD_mom hprob z₁ (mem_univ z₁)
        z₂ (mem_univ z₂)
    have hlip : ∀ z₁ ∈ saddleProdSet X Y, ∀ z₂ ∈ saddleProdSet X Y,
        ‖gradMap f D z₁ - gradMap f D z₂‖ ≤ (L + ε * L) * ‖z₁ - z₂‖ :=
      fun z₁ _ z₂ _ ↦ gradMap_lipschitz hf₂ hD hD_mom hprob z₁ z₂
    have hμ_le : γ - ε * L ≤ L + ε * L :=
      strongMonotone_le_lipschitz
        (isStronglyMonotoneOperatorOn_gradMap hf₁ hf₂ hD hD_mom hprob)
        (gradMap_lipschitz hf₂ hD hD_mom hprob)
    exact GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      hK_ne hK_comp hK_conv hμ_pos hμ_le hmono hlip
  · have hsub : Subsingleton (WithLp 2 (E × F)) := not_nontrivial_iff_subsingleton.mp hnt
    obtain ⟨x₀, hx₀⟩ := hX_ne
    obtain ⟨y₀, hy₀⟩ := hY_ne
    refine ⟨WithLp.toLp 2 (x₀, y₀), ⟨⟨hx₀, hy₀⟩, fun u _ ↦ ?_⟩, fun z _ ↦ Subsingleton.elim z _⟩
    have hu : u - WithLp.toLp 2 (x₀, y₀) = 0 := Subsingleton.elim _ 0
    rw [hu, inner_zero_right]

end Uniqueness

end Papers.arxiv_2212_02693
