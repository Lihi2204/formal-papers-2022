module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of
   mean field type control system with major agent", arXiv:2212.05736,
   https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of mean
field type control system with major agent", arXiv:2212.05736 (v1),
https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 Yurii Averboukh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Papers.arxiv_2212_05736.EulerBounds
public import Papers.arxiv_2212_05736.MajorStability
public import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness

/-!
# Tightness of Euler Approximations and Picard Trajectory Operators

This module formalizes Lemma 5.6 and the well-posedness and continuity
of the minor-agent trajectory operator $\mathscr{T}_0[f, m, y, x_0, \xi, \zeta]$ from Section 5
of Yurii Averboukh, *"Stability analysis of mean field type control
system with major agent"* (`arXiv:2212.05736v1`,
`averboukh-stability_DI_ab.tex`):

1. **Tightness and $p$-Wasserstein precompactness of $\{\hat{\chi}^N\}$ (Lemma 5.6)**:
   `isCompact_boundedLipschitzCurves` (via Arzelà–Ascoli), `isTightMeasureSet_eulerApproxLaw`,
   `eulerApproxWass`, and `isCompact_closure_eulerApproxWass`.
2. **Picard existence, uniqueness, and continuity for $\mathscr{T}_0$**:
   `exists_isMinorTraj`, `isMinorTraj_unique`, `minorTrajOp`, `isMinorTraj_minorTrajOp`, and
   `continuous_minorTrajOp`.

## Source correspondence

Source file: `averboukh-stability_DI_ab.tex` (`arXiv:2212.05736v1`).

* Section 5 (`\label{lm:chi_N_tight}`, Lemma 5.6): `isTightMeasureSet_eulerApproxLaw`,
  `isCompact_closure_eulerApproxWass`.
* Section 3 / Section 5: `exists_isMinorTraj`, `isMinorTraj_unique`,
  `minorTrajOp`, `continuous_minorTrajOp`.
-/

public section

noncomputable section

open Filter Set MeasureTheory TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_05736

section ArzelaAscoliCurves

/-- Compactness of uniformly bounded, uniformly Lipschitz subsets of `CurveSpace T d` by
Arzelà–Ascoli (`BoundedContinuousFunction.arzela_ascoli₂`). -/
theorem isCompact_boundedLipschitzCurves {T : ℝ} {d : ℕ} {M : ℝ} (L : ℝ≥0) :
    IsCompact {x : CurveSpace T d | (∀ t : TimeInterval T, ‖x t‖ ≤ M) ∧ LipschitzWith L x} := by
  let e : CurveSpace T d ≃ BoundedContinuousFunction (TimeInterval T) (StateSpace d) :=
    ContinuousMap.equivBoundedOfCompact (TimeInterval T) (StateSpace d)
  have he_iso : Isometry e := fun _ _ ↦ rfl
  have he_emb : Topology.IsClosedEmbedding e := he_iso.isClosedEmbedding
  let K : Set (CurveSpace T d) :=
    {x : CurveSpace T d | (∀ t : TimeInterval T, ‖x t‖ ≤ M) ∧ LipschitzWith L x}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {x : CurveSpace T d | ∀ t : TimeInterval T, ‖x t‖ ≤ M} := by
      have heq : {x : CurveSpace T d | ∀ t : TimeInterval T, ‖x t‖ ≤ M} =
          ⋂ t : TimeInterval T, {x : CurveSpace T d | ‖x t‖ ≤ M} := by ext; simp
      rw [heq]
      exact isClosed_iInter fun t ↦
        isClosed_le (continuous_norm.comp ((continuous_eval (X := TimeInterval T)
          (Y := StateSpace d)).comp (continuous_id.prodMk continuous_const))) continuous_const
    have h2 : IsClosed {x : CurveSpace T d | LipschitzWith L x} := by
      have heq : {x : CurveSpace T d | LipschitzWith L x} =
          ⋂ t₁ : TimeInterval T, ⋂ t₂ : TimeInterval T,
            {x : CurveSpace T d | dist (x t₁) (x t₂) ≤ L * dist t₁ t₂} := by
        ext x
        simp only [mem_ofPred_eq, mem_iInter, lipschitzWith_iff_dist_le_mul]
      rw [heq]
      exact isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦
        isClosed_le
          (((continuous_eval (X := TimeInterval T) (Y := StateSpace d)).comp
              (continuous_id.prodMk continuous_const)).dist
            ((continuous_eval (X := TimeInterval T) (Y := StateSpace d)).comp
              (continuous_id.prodMk continuous_const)))
          continuous_const
    exact h1.inter h2
  have h_img : IsCompact (e '' K) := by
    refine BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall (0 : StateSpace d) M)
      (isCompact_closedBall 0 M) (e '' K) (he_emb.isClosedMap K hK_closed) ?_ ?_
    · intro f t hf
      obtain ⟨x, hx, rfl⟩ := hf
      simpa [e, Metric.mem_closedBall, dist_zero_right] using hx.1 t
    · intro t U hU
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
      rw [Metric.eventually_nhds_iff]
      by_cases hL0 : (L : ℝ) = 0
      · refine ⟨1, zero_lt_one, fun t' _ f ↦ hεU ?_⟩
        obtain ⟨x, hx, hxf⟩ := f.2
        have h1 : f.1 t' = x t' := by rw [← hxf]; rfl
        have h2 : f.1 t = x t := by rw [← hxf]; rfl
        dsimp only
        rw [h1, h2]
        have hLip0 : dist (x t) (x t') ≤ 0 := by simpa [hL0] using hx.2.dist_le_mul t t'
        rw [dist_le_zero.mp hLip0, dist_self]
        exact hε
      · have hLpos : 0 < (L : ℝ) := lt_of_le_of_ne L.2 (Ne.symm hL0)
        refine ⟨ε / (2 * (L : ℝ)), by positivity, fun t' ht' f ↦ hεU ?_⟩
        obtain ⟨x, hx, hxf⟩ := f.2
        have h1 : f.1 t' = x t' := by rw [← hxf]; rfl
        have h2 : f.1 t = x t := by rw [← hxf]; rfl
        dsimp only
        calc dist (f.1 t) (f.1 t')
            = dist (x t) (x t') := by rw [h1, h2]
          _ ≤ (L : ℝ) * dist t t' := hx.2.dist_le_mul t t'
          _ = (L : ℝ) * dist t' t := by rw [dist_comm]
          _ < (L : ℝ) * (ε / (2 * (L : ℝ))) := mul_lt_mul_of_pos_left ht' hLpos
          _ = ε / 2 := by field_simp
          _ < ε := half_lt_self hε
  change IsCompact K
  rw [← e.preimage_image K]
  exact he_emb.isCompact_preimage h_img

end ArzelaAscoliCurves

section EulerTightness

variable {T A : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
  {f : MinorDynamics T p d d' U V} {g : MajorDynamics T p d d' V}

/-- **Lemma 5.6**: Tightness of the Euler-delay path laws
$\{\hat{\chi}^N\}_{N \ge 1}$ in $\mathcal{P}(C([0, T]; \mathbb{R}^d))$. -/
theorem isTightMeasureSet_eulerApproxLaw (hA : 0 ≤ A)
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp : p ≠ ∞) (hT : 0 < T)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) :
    IsTightMeasureSet
      {μ : Measure (CurveSpace T d) |
        ∃ (N : ℕ) (hN : 0 < N),
          μ = ((eulerApproxLaw hT hN f g y₀ α ζ :
            ProbabilityMeasure (CurveSpace T d)) : Measure (CurveSpace T d))} := by
  let m₀M : Measure (StateSpace d) :=
    ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d))
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨S₀, hS₀_comp, hS₀_meas⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (MeasureTheory.isTightMeasureSet_singleton (μ := m₀M))) ε hε
  obtain ⟨R₀, hR₀⟩ := hS₀_comp.isBounded.subset_closedBall (0 : StateSpace d)
  let C : ℝ := max R₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hS₀_sub : S₀ ⊆ Metric.closedBall (0 : StateSpace d) C :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let M_C : ℝ := (C + A * T) * Real.exp (A * T) +
    (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)
  let L_C : ℝ≥0 := ⟨2 * A * (1 + (C + A * T) * Real.exp (A * T) +
      2 * (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)),
    by have := momentNorm_nonneg p m₀; positivity⟩
  let K_C : Set (CurveSpace T d) :=
    {x : CurveSpace T d | (∀ t : TimeInterval T, ‖x t‖ ≤ M_C) ∧ LipschitzWith L_C x}
  refine ⟨K_C, isCompact_boundedLipschitzCurves L_C, ?_⟩
  rintro μ ⟨N, hN, rfl⟩
  rw [eulerApproxLaw_toMeasure]
  let Φ : StateSpace d × RelaxedControl T U → CurveSpace T d :=
    eulerApproxCurve hT hN f g y₀ α ζ
  have hΦ_meas : Measurable Φ := measurable_eulerApproxCurve hT hN f g y₀ α ζ
  have hK_meas : MeasurableSet K_C :=
    (isCompact_boundedLipschitzCurves L_C).isClosed.measurableSet
  rw [Measure.map_apply hΦ_meas hK_meas.compl]
  have hpre_sub : Φ ⁻¹' K_Cᶜ ⊆ (Metric.closedBall (0 : StateSpace d) C)ᶜ ×ˢ Set.univ := by
    rintro ⟨x₀, ξ⟩ hmem
    simp only [mem_preimage, mem_compl_iff, mem_prod, mem_univ, and_true] at hmem ⊢
    intro hx₀_ball
    apply hmem
    have hx₀_le : ‖x₀‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hx₀_ball
    refine ⟨fun t ↦ ?_, lipschitzWith_eulerApproxMinor_of_norm_le hA hC hf hg hp hT hN y₀ α ζ
      hx₀_le ξ⟩
    have hb := norm_eulerApproxMinor_le hA hf hg hp hT hN y₀ α ζ t x₀ ξ
    rw [eulerApproxCurve_apply]
    have h1 : (‖x₀‖ + A * t.1) * Real.exp (A * t.1) ≤ (C + A * T) * Real.exp (A * T) :=
      mul_le_mul (by nlinarith [t.2.2]) (Real.exp_le_exp.mpr (by nlinarith [t.2.2]))
        (Real.exp_nonneg _) (by have := t.2.1; positivity)
    have h2 : (2 * A * t.1 + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * t.1) ≤
        (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T) :=
      mul_le_mul (by nlinarith [t.2.2]) (Real.exp_le_exp.mpr (by nlinarith [t.2.2]))
        (Real.exp_nonneg _) (by have := t.2.1; have := momentNorm_nonneg p m₀; positivity)
    dsimp only [M_C]; linarith
  let αM : Measure (StateSpace d × RelaxedControl T U) :=
    ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _)
  have hfst : αM.map Prod.fst = m₀M := congrArg ProbabilityMeasure.toMeasure α.fst_eq
  calc αM (Φ ⁻¹' K_Cᶜ)
      ≤ αM ((Metric.closedBall (0 : StateSpace d) C)ᶜ ×ˢ (Set.univ : Set (RelaxedControl T U))) :=
        measure_mono hpre_sub
    _ = m₀M (Metric.closedBall (0 : StateSpace d) C)ᶜ := by
        have hpre2 : (Metric.closedBall (0 : StateSpace d) C)ᶜ ×ˢ
            (Set.univ : Set (RelaxedControl T U)) =
            Prod.fst ⁻¹' (Metric.closedBall (0 : StateSpace d) C)ᶜ := by ext z; simp
        rw [hpre2, ← Measure.map_apply measurable_fst measurableSet_closedBall.compl, hfst]
    _ ≤ m₀M S₀ᶜ := measure_mono (Set.compl_subset_compl.mpr hS₀_sub)
    _ ≤ ε := hS₀_meas m₀M rfl

/-- Uniform-in-$N$ affine-in-$\|x_0\|$ path supremum bound for `eulerApproxCurve`. -/
theorem norm_eulerApproxCurve_le_linear (hA : 0 ≤ A)
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp : p ≠ ∞) (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V)
    (z : StateSpace d × RelaxedControl T U) :
    ‖eulerApproxCurve hT hN f g y₀ α ζ z‖ ≤
      (A * T * Real.exp (A * T) +
        (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)) +
      Real.exp (A * T) * ‖z.1‖ := by
  rw [ContinuousMap.norm_le _ (by have := momentNorm_nonneg p m₀; positivity)]
  intro t
  rcases z with ⟨x₀, ξ⟩
  rw [eulerApproxCurve_apply]
  have hb := norm_eulerApproxMinor_le hA hf hg hp hT hN y₀ α ζ t x₀ ξ
  have h1 : (‖x₀‖ + A * t.1) * Real.exp (A * t.1) ≤ (‖x₀‖ + A * T) * Real.exp (A * T) :=
    mul_le_mul (by nlinarith [t.2.2]) (Real.exp_le_exp.mpr (by nlinarith [t.2.2]))
      (Real.exp_nonneg _) (by have := t.2.1; positivity)
  have h2 : (2 * A * t.1 + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * t.1) ≤
      (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T) :=
    mul_le_mul (by nlinarith [t.2.2]) (Real.exp_le_exp.mpr (by nlinarith [t.2.2]))
      (Real.exp_nonneg _) (by have := t.2.1; have := momentNorm_nonneg p m₀; positivity)
  have hring : (‖x₀‖ + A * T) * Real.exp (A * T) +
      (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T) =
      (A * T * Real.exp (A * T) +
        (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)) +
      Real.exp (A * T) * ‖x₀‖ := by ring
  linarith

/-- Embedding of the Euler-delay path distribution $\hat{\chi}^N$ into
$\mathcal{P}^p(C([0, T]; \mathbb{R}^d))$. -/
def eulerApproxWass (hA : 0 ≤ A) (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) :
    TauCeti.WassersteinSpace p (CurveSpace T d) :=
  TauCeti.WassersteinSpace.mk (eulerApproxLaw hT hN f g y₀ α ζ) (by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp (0 : CurveSpace T d),
      eulerApproxLaw_toMeasure]
    let Φ : StateSpace d × RelaxedControl T U → CurveSpace T d :=
      eulerApproxCurve hT hN f g y₀ α ζ
    rw [lintegral_map (by fun_prop) (measurable_eulerApproxCurve hT hN f g y₀ α ζ)]
    have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    let K₀ : ℝ := A * T * Real.exp (A * T) +
      (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)
    let K₁ : ℝ := Real.exp (A * T)
    have hK₀ : 0 ≤ K₀ := by have := momentNorm_nonneg p m₀; positivity
    have hK₁ : 0 ≤ K₁ := Real.exp_nonneg _
    let αM : Measure (StateSpace d × RelaxedControl T U) :=
      ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _)
    have hfst : αM.map Prod.fst =
        ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) :=
      congrArg ProbabilityMeasure.toMeasure α.fst_eq
    have hm₀_fin : ∫⁻ x : StateSpace d, edist (0 : StateSpace d) x ^ p.toReal ∂
        ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp (0 : StateSpace d) _).mp
        (TauCeti.WassersteinSpace.hasFiniteMoment m₀)
    have hpt : ∀ z : StateSpace d × RelaxedControl T U,
        edist (0 : CurveSpace T d) (Φ z) ^ p.toReal ≤
          (2 : ℝ≥0∞) ^ p.toReal *
            (ENNReal.ofReal K₀ ^ p.toReal +
              ENNReal.ofReal K₁ ^ p.toReal * edist (0 : StateSpace d) z.1 ^ p.toReal) := by
      intro z
      have h1 : edist (0 : CurveSpace T d) (Φ z) ≤
          2 * max (ENNReal.ofReal K₀) (ENNReal.ofReal K₁ * edist (0 : StateSpace d) z.1) := by
        rw [edist_zero_left, edist_zero_left, ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq,
          coe_nnNorm, coe_nnNorm]
        refine (ENNReal.ofReal_le_ofReal (norm_eulerApproxCurve_le_linear hA hf hg hp hT hN y₀ α ζ
          z)).trans ?_
        rw [ENNReal.ofReal_add hK₀ (mul_nonneg hK₁ (norm_nonneg _)), ENNReal.ofReal_mul hK₁]
        calc ENNReal.ofReal K₀ + ENNReal.ofReal K₁ * ENNReal.ofReal ‖z.1‖
            ≤ max (ENNReal.ofReal K₀) (ENNReal.ofReal K₁ * ENNReal.ofReal ‖z.1‖) +
                max (ENNReal.ofReal K₀) (ENNReal.ofReal K₁ * ENNReal.ofReal ‖z.1‖) :=
              add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max (ENNReal.ofReal K₀) (ENNReal.ofReal K₁ * ENNReal.ofReal ‖z.1‖) :=
              (two_mul _).symm
      calc edist (0 : CurveSpace T d) (Φ z) ^ p.toReal
          ≤ (2 * max (ENNReal.ofReal K₀) (ENNReal.ofReal K₁ * edist (0 : StateSpace d) z.1)) ^
              p.toReal := ENNReal.rpow_le_rpow h1 hq_pos.le
        _ = (2 : ℝ≥0∞) ^ p.toReal *
              max (ENNReal.ofReal K₀) (ENNReal.ofReal K₁ * edist (0 : StateSpace d) z.1) ^
                p.toReal := ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le
        _ ≤ (2 : ℝ≥0∞) ^ p.toReal *
              (ENNReal.ofReal K₀ ^ p.toReal +
                (ENNReal.ofReal K₁ * edist (0 : StateSpace d) z.1) ^ p.toReal) := by
            gcongr
            rcases le_total (ENNReal.ofReal K₀) (ENNReal.ofReal K₁ * edist (0 : StateSpace d) z.1)
              with hle | hle
            · rw [max_eq_right hle]; exact le_add_of_nonneg_left bot_le
            · rw [max_eq_left hle]; exact le_add_of_nonneg_right bot_le
        _ = (2 : ℝ≥0∞) ^ p.toReal *
              (ENNReal.ofReal K₀ ^ p.toReal +
                ENNReal.ofReal K₁ ^ p.toReal * edist (0 : StateSpace d) z.1 ^ p.toReal) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
    have hmap_eq : (∫⁻ z : StateSpace d × RelaxedControl T U,
          edist (0 : StateSpace d) z.1 ^ p.toReal ∂αM) =
        ∫⁻ x : StateSpace d, edist (0 : StateSpace d) x ^ p.toReal ∂(αM.map Prod.fst) :=
      (lintegral_map (by fun_prop : Measurable fun x : StateSpace d ↦
        edist (0 : StateSpace d) x ^ p.toReal) measurable_fst).symm
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
    rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
      lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (by fun_prop),
      hmap_eq, hfst]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq_pos.le (by norm_num))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top)
          hm₀_fin⟩))

@[simp]
theorem coe_eulerApproxWass (hA : 0 ≤ A) (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) :
    (eulerApproxWass hA hf hg hp0 hp hT hN y₀ α ζ : ProbabilityMeasure (CurveSpace T d)) =
      eulerApproxLaw hT hN f g y₀ α ζ :=
  TauCeti.WassersteinSpace.coe_mk _ _

/-- Precompactness of $\{\hat{\chi}^{N+1}\}_{N \in \mathbb{N}}$ in
$\mathcal{P}^p(C([0, T]; \mathbb{R}^d))$ via Lemma 5.6 and uniform $p$-th moment tail bounds. -/
theorem isCompact_closure_eulerApproxWass (hA : 0 ≤ A)
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (hT : 0 < T)
    {m₀ : WassSpace p d} (y₀ : StateSpace d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) :
    IsCompact (closure (Set.range fun N : ℕ ↦
      eulerApproxWass hA hf hg hp0 hp hT (Nat.succ_pos N) y₀ α ζ)) := by
  refine
    WassersteinSpace.isCompact_closure_of_isTightMeasureSet_of_exists_setLIntegral_edist_rpow_le
      (p := p) hp (0 : CurveSpace T d) ?_ ?_
  · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hKU⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_eulerApproxLaw hA hf hg hp hT y₀ α ζ)) ε hε
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
    exact hKU _ ⟨N + 1, Nat.succ_pos N, by rw [coe_eulerApproxWass]⟩
  · intro ε hε
    have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    let K₀ : ℝ := A * T * Real.exp (A * T) +
      (2 * A * T + ‖y₀‖ + momentNorm p m₀) * Real.exp (3 * A * T)
    let K₁ : ℝ := Real.exp (A * T)
    have hK₀ : 0 ≤ K₀ := by have := momentNorm_nonneg p m₀; positivity
    have hK₁ : 1 ≤ K₁ := Real.one_le_exp (by positivity)
    have hK₁_pos : 0 < K₁ := zero_lt_one.trans_le hK₁
    let C_mul : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p.toReal * ENNReal.ofReal K₁ ^ p.toReal
    have hC_pos : 0 < C_mul := by
      dsimp only [C_mul]
      exact ENNReal.mul_pos (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hK₁_pos) ENNReal.ofReal_ne_top).ne'
    have hC_ne : C_mul ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq_pos.le (by norm_num))
        (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top)
    obtain ⟨R₀, hR₀⟩ := TauCeti.WassersteinSpace.exists_setLIntegral_edist_rpow_le
      (tendsto_const_nhds : Tendsto (fun _ : Unit ↦ m₀) ⊤ (𝓝 m₀)) (0 : StateSpace d)
      (ENNReal.div_pos hε.ne' hC_ne)
    rw [Filter.eventually_top] at hR₀
    have hR₀' := hR₀ ()
    let R₁ : ℝ≥0 := ⟨max (R₀ : ℝ) (K₀ / K₁), le_max_of_le_left R₀.2⟩
    have hR₀_le_R₁ : (R₀ : ℝ) ≤ (R₁ : ℝ) := le_max_left _ _
    have hK₀_le_R₁ : K₀ ≤ K₁ * (R₁ : ℝ) :=
      (div_le_iff₀' hK₁_pos).mp (le_max_right _ _)
    let R : ℝ≥0 := ⟨2 * K₁ * (R₁ : ℝ) + 1, by positivity⟩
    refine ⟨R, ?_⟩
    rintro _ ⟨N, rfl⟩
    rw [coe_eulerApproxWass]
    change ∫⁻ x in {x : CurveSpace T d | R ≤ nndist 0 x},
      edist (0 : CurveSpace T d) x ^ p.toReal ∂
        ((eulerApproxLaw hT (Nat.succ_pos N) f g y₀ α ζ :
          ProbabilityMeasure (CurveSpace T d)) : Measure _) ≤ ε
    rw [eulerApproxLaw_toMeasure]
    let Φ : StateSpace d × RelaxedControl T U → CurveSpace T d :=
      eulerApproxCurve hT (Nat.succ_pos N) f g y₀ α ζ
    have hΦ_meas : Measurable Φ := measurable_eulerApproxCurve hT (Nat.succ_pos N) f g y₀ α ζ
    have hset_meas : MeasurableSet {x : CurveSpace T d | R ≤ nndist 0 x} :=
      isClosed_le continuous_const (continuous_const.nndist continuous_id) |>.measurableSet
    rw [setLIntegral_map hset_meas (by fun_prop) hΦ_meas]
    let B₁ : Set (StateSpace d × RelaxedControl T U) :=
      {z : StateSpace d × RelaxedControl T U | R₁ ≤ nndist (0 : StateSpace d) z.1}
    have hB₁_meas : MeasurableSet B₁ :=
      isClosed_le continuous_const
        ((continuous_const.nndist continuous_id).comp continuous_fst) |>.measurableSet
    have hsub : Φ ⁻¹' {x : CurveSpace T d | R ≤ nndist 0 x} ⊆ B₁ := by
      intro z hz
      simp only [mem_preimage, mem_ofPred_eq, B₁, ← NNReal.coe_le_coe, nndist_zero_left,
        coe_nnNorm] at hz ⊢
      have hb : ‖Φ z‖ ≤ K₀ + K₁ * ‖z.1‖ :=
        norm_eulerApproxCurve_le_linear hA hf hg hp hT (Nat.succ_pos N) y₀ α ζ z
      by_contra! hlt
      have hmul : K₁ * ‖z.1‖ < K₁ * (R₁ : ℝ) := mul_lt_mul_of_pos_left hlt hK₁_pos
      have hR_eq : (R : ℝ) = 2 * K₁ * (R₁ : ℝ) + 1 := rfl
      linarith
    have hpt_on : ∀ z ∈ B₁,
        edist (0 : CurveSpace T d) (Φ z) ^ p.toReal ≤
          C_mul * edist (0 : StateSpace d) z.1 ^ p.toReal := by
      intro z hz
      simp only [B₁, mem_ofPred_eq, ← NNReal.coe_le_coe, nndist_zero_left, coe_nnNorm] at hz
      have hb : ‖Φ z‖ ≤ K₀ + K₁ * ‖z.1‖ :=
        norm_eulerApproxCurve_le_linear hA hf hg hp hT (Nat.succ_pos N) y₀ α ζ z
      have hmul : K₁ * (R₁ : ℝ) ≤ K₁ * ‖z.1‖ := mul_le_mul_of_nonneg_left hz hK₁_pos.le
      have hed : edist (0 : CurveSpace T d) (Φ z) ≤
          2 * (ENNReal.ofReal K₁ * edist (0 : StateSpace d) z.1) := by
        rw [edist_zero_left, edist_zero_left, ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq,
          coe_nnNorm, coe_nnNorm, ← ENNReal.ofReal_mul hK₁_pos.le]
        have h2eq : (2 : ℝ≥0∞) * ENNReal.ofReal (K₁ * ‖z.1‖) =
            ENNReal.ofReal (2 * (K₁ * ‖z.1‖)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        rw [h2eq]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc edist (0 : CurveSpace T d) (Φ z) ^ p.toReal
          ≤ (2 * (ENNReal.ofReal K₁ * edist (0 : StateSpace d) z.1)) ^ p.toReal :=
            ENNReal.rpow_le_rpow hed hq_pos.le
        _ = C_mul * edist (0 : StateSpace d) z.1 ^ p.toReal := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
              ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
            dsimp only [C_mul]; ring
    let αM : Measure (StateSpace d × RelaxedControl T U) :=
      ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _)
    have hfst : αM.map Prod.fst =
        ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) :=
      congrArg ProbabilityMeasure.toMeasure α.fst_eq
    have htail_sub : {x₀ : StateSpace d | R₁ ≤ nndist 0 x₀} ⊆
        {x₀ : StateSpace d | R₀ ≤ nndist 0 x₀} := fun x₀ hx₀ ↦
      le_trans hR₀_le_R₁ hx₀
    calc ∫⁻ z in Φ ⁻¹' {x | R ≤ nndist 0 x}, edist (0 : CurveSpace T d) (Φ z) ^ p.toReal ∂αM
        ≤ ∫⁻ z in B₁, edist (0 : CurveSpace T d) (Φ z) ^ p.toReal ∂αM :=
          lintegral_mono_set hsub
      _ ≤ ∫⁻ z in B₁, C_mul * edist (0 : StateSpace d) z.1 ^ p.toReal ∂αM :=
          setLIntegral_mono' hB₁_meas hpt_on
      _ = C_mul * ∫⁻ z in B₁, edist (0 : StateSpace d) z.1 ^ p.toReal ∂αM :=
          lintegral_const_mul _ (by fun_prop)
      _ = C_mul * ∫⁻ x₀ in {x₀ : StateSpace d | R₁ ≤ nndist 0 x₀},
            edist (0 : StateSpace d) x₀ ^ p.toReal ∂
              ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) := by
          congr 1
          have hB₁_eq : B₁ = Prod.fst ⁻¹' {x₀ : StateSpace d | R₁ ≤ nndist 0 x₀} := rfl
          have hmeas_R₁ : MeasurableSet {x₀ : StateSpace d | R₁ ≤ nndist 0 x₀} :=
            isClosed_le continuous_const (continuous_const.nndist continuous_id) |>.measurableSet
          rw [hB₁_eq, ← @setLIntegral_map (StateSpace d × RelaxedControl T U) (StateSpace d) _ _
            αM (fun x₀ : StateSpace d ↦ edist (0 : StateSpace d) x₀ ^ p.toReal) Prod.fst
            {x₀ : StateSpace d | R₁ ≤ nndist 0 x₀} hmeas_R₁ (by fun_prop) measurable_fst, hfst]
      _ ≤ C_mul * ∫⁻ x₀ in {x₀ : StateSpace d | R₀ ≤ nndist 0 x₀},
            edist (0 : StateSpace d) x₀ ^ p.toReal ∂
              ((m₀ : ProbabilityMeasure (StateSpace d)) : Measure (StateSpace d)) :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set htail_sub) bot_le
      _ ≤ C_mul * (ε / C_mul) := mul_le_mul_of_nonneg_left hR₀' bot_le
      _ = ε := ENNReal.mul_div_cancel hC_pos.ne' hC_ne

end EulerTightness

section PicardTrajectories

variable {T A : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]

private def picardMinorStep (hT : 0 < T) (f : MinorDynamics T p d d' U V)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d')
    (x₀ : StateSpace d) (ξ : RelaxedControl T U) (ζ : RelaxedControl T V)
    (x : CurveSpace T d) : CurveSpace T d where
  toFun t := x₀ +
    (∫ q : TimeInterval T × U in {q | q.1.1 ≤ t.1},
      f.fI q.1 (x q.1) (m q.1) (y q.1) q.2 ∂ξ.measure) +
    (∫ q : TimeInterval T × V in {q | q.1.1 ≤ t.1},
      f.fII q.1 (x q.1) (m q.1) (y q.1) q.2 ∂ζ.measure)
  continuous_toFun := by
    let φI : TimeInterval T × U → StateSpace d := fun q ↦ f.fI q.1 (x q.1) (m q.1) (y q.1) q.2
    let φII : TimeInterval T × V → StateSpace d := fun q ↦ f.fII q.1 (x q.1) (m q.1) (y q.1) q.2
    have hφI_c : Continuous φI :=
      f.continuous_fI.comp (continuous_fst.prodMk ((x.continuous.comp continuous_fst).prodMk
        ((m.continuous.comp continuous_fst).prodMk
          ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
    have hφII_c : Continuous φII :=
      f.continuous_fII.comp (continuous_fst.prodMk ((x.continuous.comp continuous_fst).prodMk
        ((m.continuous.comp continuous_fst).prodMk
          ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
    obtain ⟨MI, hMI⟩ := (isCompact_range (continuous_norm.comp hφI_c)).bddAbove
    obtain ⟨MII, hMII⟩ := (isCompact_range (continuous_norm.comp hφII_c)).bddAbove
    let M : ℝ := max MI 0 + max MII 0
    have hM : 0 ≤ M := by positivity
    refine LipschitzWith.continuous (K := ⟨M, hM⟩) (LipschitzWith.of_dist_le_mul fun t₂ t₁ ↦ ?_)
    rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, RelaxedControl.measure_def,
      RelaxedControl.measure_def]
    have hI := norm_setIntegral_relaxedControl_sub_le hT.le ξ hφI_c (le_max_right MI 0)
      (fun q ↦ (hMI ⟨q, rfl⟩).trans (le_max_left _ _)) t₁ t₂
    have hII := norm_setIntegral_relaxedControl_sub_le hT.le ζ hφII_c (le_max_right MII 0)
      (fun q ↦ (hMII ⟨q, rfl⟩).trans (le_max_left _ _)) t₁ t₂
    have heq : ∀ (a b c d_e e_e : StateSpace d),
        (a + b + c) - (a + d_e + e_e) = (b - d_e) + (c - e_e) := fun _ _ _ _ _ ↦ by abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    calc ‖(∫ q in {q : TimeInterval T × U | q.1.1 ≤ t₂.1}, φI q ∂↑↑ξ) -
            (∫ q in {q : TimeInterval T × U | q.1.1 ≤ t₁.1}, φI q ∂↑↑ξ)‖ +
          ‖(∫ q in {q : TimeInterval T × V | q.1.1 ≤ t₂.1}, φII q ∂↑↑ζ) -
            (∫ q in {q : TimeInterval T × V | q.1.1 ≤ t₁.1}, φII q ∂↑↑ζ)‖
        ≤ max MI 0 * |t₂.1 - t₁.1| + max MII 0 * |t₂.1 - t₁.1| := add_le_add hI hII
      _ = M * |t₂.1 - t₁.1| := by dsimp only [M]; ring

private lemma picardMinorStep_sub_norm_le {f : MinorDynamics T p d d' U V}
    (hf : IsSLLL0 A f) (hT : 0 < T)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d')
    (x₀ : StateSpace d) (ζ : RelaxedControl T V) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (ξ : RelaxedControl T U) (x₁ x₂ : CurveSpace T d) (t : TimeInterval T),
        ‖picardMinorStep hT f m y x₀ ξ ζ x₁ t - picardMinorStep hT f m y x₀ ξ ζ x₂ t‖ ≤
          L * ∫ s in (0 : ℝ)..t.1,
            ‖x₁ (clampTime hT.le s) - x₂ (clampTime hT.le s)‖ := by
  have : Nonempty (TimeInterval T) := ⟨⟨0, ⟨le_rfl, hT.le⟩⟩⟩
  have hm_c : Continuous fun r : TimeInterval T ↦ momentNorm p (m r) := by
    simp_rw [momentNorm_eq_dist_dirac]; exact continuous_const.dist m.continuous
  obtain ⟨cm, hcm⟩ := (isCompact_range hm_c).bddAbove
  obtain ⟨cy, hcy⟩ := (isCompact_range (continuous_norm.comp y.continuous)).bddAbove
  let c : ℝ := max cm cy
  obtain ⟨BI, BII, hBI, hBII, hLip_fI, hLip_fII⟩ := hf.2 c
  refine ⟨BI + BII, add_nonneg hBI hBII, fun ξ x₁ x₂ t ↦ ?_⟩
  have hm_b : ∀ r : TimeInterval T, momentNorm p (m r) ≤ c := fun r ↦
    (hcm ⟨r, rfl⟩).trans (le_max_left _ _)
  have hy_b : ∀ r : TimeInterval T, ‖y r‖ ≤ c := fun r ↦
    (hcy ⟨r, rfl⟩).trans (le_max_right _ _)
  let φI₁ : TimeInterval T × U → StateSpace d := fun q ↦ f.fI q.1 (x₁ q.1) (m q.1) (y q.1) q.2
  let φI₂ : TimeInterval T × U → StateSpace d := fun q ↦ f.fI q.1 (x₂ q.1) (m q.1) (y q.1) q.2
  let φII₁ : TimeInterval T × V → StateSpace d := fun q ↦ f.fII q.1 (x₁ q.1) (m q.1) (y q.1) q.2
  let φII₂ : TimeInterval T × V → StateSpace d := fun q ↦ f.fII q.1 (x₂ q.1) (m q.1) (y q.1) q.2
  have hφI₁_c : Continuous φI₁ :=
    f.continuous_fI.comp (continuous_fst.prodMk ((x₁.continuous.comp continuous_fst).prodMk
      ((m.continuous.comp continuous_fst).prodMk
        ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
  have hφI₂_c : Continuous φI₂ :=
    f.continuous_fI.comp (continuous_fst.prodMk ((x₂.continuous.comp continuous_fst).prodMk
      ((m.continuous.comp continuous_fst).prodMk
        ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
  have hφII₁_c : Continuous φII₁ :=
    f.continuous_fII.comp (continuous_fst.prodMk ((x₁.continuous.comp continuous_fst).prodMk
      ((m.continuous.comp continuous_fst).prodMk
        ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
  have hφII₂_c : Continuous φII₂ :=
    f.continuous_fII.comp (continuous_fst.prodMk ((x₂.continuous.comp continuous_fst).prodMk
      ((m.continuous.comp continuous_fst).prodMk
        ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
  let dI : TimeInterval T × U → StateSpace d := fun q ↦ φI₁ q - φI₂ q
  let dII : TimeInterval T × V → StateSpace d := fun q ↦ φII₁ q - φII₂ q
  have hdI_c : Continuous dI := hφI₁_c.sub hφI₂_c
  have hdII_c : Continuous dII := hφII₁_c.sub hφII₂_c
  have hmeas_set : MeasurableSet {q : TimeInterval T × U | q.1.1 ≤ t.1} :=
    isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const |>.measurableSet
  have hmeas_setV : MeasurableSet {q : TimeInterval T × V | q.1.1 ≤ t.1} :=
    isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const |>.measurableSet
  have hsubI : (∫ q in {q : TimeInterval T × U | q.1.1 ≤ t.1}, φI₁ q ∂ξ.measure) -
      (∫ q in {q : TimeInterval T × U | q.1.1 ≤ t.1}, φI₂ q ∂ξ.measure) =
      ∫ q in {q : TimeInterval T × U | q.1.1 ≤ t.1}, dI q ∂ξ.measure :=
    (integral_sub (integrable_of_continuous_relaxedControl ξ hφI₁_c).integrableOn
      (integrable_of_continuous_relaxedControl ξ hφI₂_c).integrableOn).symm
  have hsubII : (∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1}, φII₁ q ∂ζ.measure) -
      (∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1}, φII₂ q ∂ζ.measure) =
      ∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1}, dII q ∂ζ.measure :=
    (integral_sub (integrable_of_continuous_relaxedControl ζ hφII₁_c).integrableOn
      (integrable_of_continuous_relaxedControl ζ hφII₂_c).integrableOn).symm
  have hbndI : ∀ q : TimeInterval T × U, ‖dI q‖ ≤ BI * ‖x₁ q.1 - x₂ q.1‖ := fun q ↦ by
    have h1 := hLip_fI q.1 (x₁ q.1) (x₂ q.1) (m q.1) (m q.1) (y q.1) (y q.1) q.2
      (hm_b q.1) (hm_b q.1) (hy_b q.1) (hy_b q.1)
    simp only [dist_self, sub_self, norm_zero, add_zero] at h1
    exact h1
  have hbndII : ∀ q : TimeInterval T × V, ‖dII q‖ ≤ BII * ‖x₁ q.1 - x₂ q.1‖ := fun q ↦ by
    have h1 := hLip_fII q.1 (x₁ q.1) (x₂ q.1) (m q.1) (m q.1) (y q.1) (y q.1) q.2
      (hm_b q.1) (hm_b q.1) (hy_b q.1) (hy_b q.1)
    simp only [dist_self, sub_self, norm_zero, add_zero] at h1
    exact h1
  have hint_c : Continuous fun r : TimeInterval T ↦ ‖x₁ r - x₂ r‖ :=
    continuous_norm.comp (x₁.continuous.sub x₂.continuous)
  have hI_le : ‖∫ q in {q : TimeInterval T × U | q.1.1 ≤ t.1}, dI q ∂ξ.measure‖ ≤
      BI * ∫ s in (0 : ℝ)..t.1, ‖x₁ (clampTime hT.le s) - x₂ (clampTime hT.le s)‖ := by
    calc ‖∫ q in {q : TimeInterval T × U | q.1.1 ≤ t.1}, dI q ∂ξ.measure‖
        ≤ ∫ q in {q : TimeInterval T × U | q.1.1 ≤ t.1}, ‖dI q‖ ∂ξ.measure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ q in {q : TimeInterval T × U | q.1.1 ≤ t.1}, BI * ‖x₁ q.1 - x₂ q.1‖ ∂ξ.measure :=
          setIntegral_mono_on (integrable_of_continuous_relaxedControl ξ hdI_c.norm).integrableOn
            (integrable_of_continuous_relaxedControl ξ
              (continuous_const.mul (hint_c.comp continuous_fst))).integrableOn hmeas_set
            fun q _ ↦ hbndI q
      _ = BI * ∫ q in {q : TimeInterval T × U | q.1.1 ≤ t.1}, ‖x₁ q.1 - x₂ q.1‖ ∂ξ.measure :=
          integral_const_mul _ _
      _ = BI * ∫ s in (0 : ℝ)..t.1, ‖x₁ (clampTime hT.le s) - x₂ (clampTime hT.le s)‖ := by
          rw [RelaxedControl.measure_def, setIntegral_relaxedControl_fst hT.le ξ t hint_c]
  have hII_le : ‖∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1}, dII q ∂ζ.measure‖ ≤
      BII * ∫ s in (0 : ℝ)..t.1, ‖x₁ (clampTime hT.le s) - x₂ (clampTime hT.le s)‖ := by
    calc ‖∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1}, dII q ∂ζ.measure‖
        ≤ ∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1}, ‖dII q‖ ∂ζ.measure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1}, BII * ‖x₁ q.1 - x₂ q.1‖ ∂ζ.measure :=
          setIntegral_mono_on (integrable_of_continuous_relaxedControl ζ hdII_c.norm).integrableOn
            (integrable_of_continuous_relaxedControl ζ
              (continuous_const.mul (hint_c.comp continuous_fst))).integrableOn hmeas_setV
            fun q _ ↦ hbndII q
      _ = BII * ∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1}, ‖x₁ q.1 - x₂ q.1‖ ∂ζ.measure :=
          integral_const_mul _ _
      _ = BII * ∫ s in (0 : ℝ)..t.1, ‖x₁ (clampTime hT.le s) - x₂ (clampTime hT.le s)‖ := by
          rw [RelaxedControl.measure_def, setIntegral_relaxedControl_fst hT.le ζ t hint_c]
  dsimp only [picardMinorStep, ContinuousMap.coe_mk]
  have heq : ∀ (a b c d_e e_e : StateSpace d),
      (a + b + c) - (a + d_e + e_e) = (b - d_e) + (c - e_e) := fun _ _ _ _ _ ↦ by abel
  rw [heq, hsubI, hsubII]
  refine (norm_add_le _ _).trans ?_
  calc ‖∫ q in {q : TimeInterval T × U | q.1.1 ≤ t.1}, dI q ∂ξ.measure‖ +
        ‖∫ q in {q : TimeInterval T × V | q.1.1 ≤ t.1}, dII q ∂ζ.measure‖
      ≤ BI * (∫ s in (0 : ℝ)..t.1, ‖x₁ (clampTime hT.le s) - x₂ (clampTime hT.le s)‖) +
          BII * (∫ s in (0 : ℝ)..t.1, ‖x₁ (clampTime hT.le s) - x₂ (clampTime hT.le s)‖) :=
        add_le_add hI_le hII_le
    _ = (BI + BII) * ∫ s in (0 : ℝ)..t.1, ‖x₁ (clampTime hT.le s) - x₂ (clampTime hT.le s)‖ := by
        ring

/-- Existence of a solution $x = \mathscr{T}_0[f, m, y, x_0, \xi, \zeta]$ to the minor-agent
integral equation via Picard iteration. -/
theorem exists_isMinorTraj {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f) (hT : 0 < T)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d')
    (x₀ : StateSpace d) (ξ : RelaxedControl T U) (ζ : RelaxedControl T V) :
    ∃ x : CurveSpace T d, IsMinorTraj f m y x₀ ξ ζ x := by
  let F := picardMinorStep hT f m y x₀ ξ ζ
  let init : CurveSpace T d := ContinuousMap.const _ x₀
  obtain ⟨L, hL, hF_step_all⟩ := picardMinorStep_sub_norm_le hf hT m y x₀ ζ
  let hF_step := hF_step_all ξ
  let M₀ : ℝ := dist (F init) init
  have hM₀ : 0 ≤ M₀ := dist_nonneg
  have h_iter : ∀ (k : ℕ) (t : TimeInterval T),
      ‖(F^[k + 1] init) t - (F^[k] init) t‖ ≤ M₀ * (L * t.1) ^ k / (Nat.factorial k : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro t
      simp only [Function.iterate_zero, id_eq, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one]
      rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist t
    | succ k ih =>
      intro t
      rw [Function.iterate_succ_apply' F (k + 1), Function.iterate_succ_apply' F k]
      have h1 := hF_step (F (F^[k] init)) (F^[k] init) t
      have h2 : (∫ s in (0 : ℝ)..t.1,
            ‖(F (F^[k] init)) (clampTime hT.le s) - (F^[k] init) (clampTime hT.le s)‖) ≤
          ∫ s in (0 : ℝ)..t.1, M₀ * (L * s) ^ k / (Nat.factorial k : ℝ) := by
        have hcont_lhs : Continuous fun s : ℝ ↦
            ‖(F (F^[k] init)) (clampTime hT.le s) - (F^[k] init) (clampTime hT.le s)‖ :=
          (continuous_norm.comp ((F (F^[k] init)).continuous.sub
            (F^[k] init).continuous)).comp (continuous_clampTime hT.le)
        have hcont_rhs : Continuous fun s : ℝ ↦ M₀ * (L * s) ^ k / (Nat.factorial k : ℝ) :=
          (continuous_const.mul ((continuous_const.mul continuous_id).pow k)).div_const _
        refine intervalIntegral.integral_mono_on t.2.1
          (hcont_lhs.intervalIntegrable (μ := volume) _ _)
          (hcont_rhs.intervalIntegrable (μ := volume) _ _) fun s hs ↦ ?_
        have hcl : (clampTime hT.le s).1 = s :=
          congrArg Subtype.val (clampTime_of_mem hT.le ⟨hs.1, hs.2.trans t.2.2⟩)
        rw [Function.iterate_succ_apply'] at ih
        simpa [hcl] using ih (clampTime hT.le s)
      have h3 : (∫ s in (0 : ℝ)..t.1, M₀ * (L * s) ^ k / (Nat.factorial k : ℝ)) =
          (M₀ * L ^ k / (Nat.factorial k : ℝ)) * (t.1 ^ (k + 1) / (k + 1 : ℝ)) := by
        have hrw : (fun s : ℝ ↦ M₀ * (L * s) ^ k / (Nat.factorial k : ℝ)) =
            fun s : ℝ ↦ (M₀ * L ^ k / (Nat.factorial k : ℝ)) * s ^ k := by
          ext s; rw [mul_pow]; ring
        rw [hrw, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
          sub_zero]
      calc ‖F (F (F^[k] init)) t - F (F^[k] init) t‖
          ≤ L * ∫ s in (0 : ℝ)..t.1,
              ‖(F (F^[k] init)) (clampTime hT.le s) - (F^[k] init) (clampTime hT.le s)‖ := h1
        _ ≤ L * ∫ s in (0 : ℝ)..t.1, M₀ * (L * s) ^ k / (Nat.factorial k : ℝ) :=
            mul_le_mul_of_nonneg_left h2 hL
        _ = L * ((M₀ * L ^ k / (Nat.factorial k : ℝ)) * (t.1 ^ (k + 1) / (k + 1 : ℝ))) := by
            rw [h3]
        _ = M₀ * (L * t.1) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
            have hne1 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            have hne2 : (k + 1 : ℝ) ≠ 0 := by positivity
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ L k,
              pow_succ t.1 k]
            field_simp
  have h_dist : ∀ k : ℕ,
      dist (F^[k + 1] init) (F^[k] init) ≤ M₀ * (L * T) ^ k / (Nat.factorial k : ℝ) := by
    intro k
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    rw [dist_eq_norm]
    refine (h_iter k t).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by have := t.2.1; positivity) (by nlinarith [t.2.2]) k) hM₀)
      (Nat.cast_nonneg _)
  have h_sum : Summable fun k : ℕ ↦ M₀ * (L * T) ^ k / (Nat.factorial k : ℝ) := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (L * T)).mul_left M₀
  have h_cauchy : CauchySeq fun k : ℕ ↦ F^[k] init :=
    cauchySeq_of_dist_le_of_summable (fun k ↦ M₀ * (L * T) ^ k / (Nat.factorial k : ℝ))
      (fun k ↦ by rw [dist_comm]; exact h_dist k) h_sum
  obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete h_cauchy
  have hF_lip : LipschitzWith ⟨L * T, mul_nonneg hL hT.le⟩ F := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    have hnn : 0 ≤ L * T * dist x₁ x₂ :=
      mul_nonneg (mul_nonneg hL hT.le) dist_nonneg
    change dist (F x₁) (F x₂) ≤ (L * T) * dist x₁ x₂
    rw [ContinuousMap.dist_le hnn]
    intro t
    rw [dist_eq_norm]
    refine (hF_step x₁ x₂ t).trans ?_
    have hcont_u : Continuous fun s : ℝ ↦
        ‖x₁ (clampTime hT.le s) - x₂ (clampTime hT.le s)‖ :=
      (continuous_norm.comp (x₁.continuous.sub x₂.continuous)).comp (continuous_clampTime hT.le)
    have hint_le : (∫ s in (0 : ℝ)..t.1, ‖x₁ (clampTime hT.le s) - x₂ (clampTime hT.le s)‖) ≤
        ∫ _ in (0 : ℝ)..t.1, dist x₁ x₂ :=
      intervalIntegral.integral_mono_on t.2.1
        (hcont_u.intervalIntegrable (μ := volume) _ _)
        (intervalIntegrable_const) fun s _ ↦ by
          rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
    calc L * ∫ s in (0 : ℝ)..t.1, ‖x₁ (clampTime hT.le s) - x₂ (clampTime hT.le s)‖
        ≤ L * (t.1 * dist x₁ x₂) := mul_le_mul_of_nonneg_left hint_le hL
      _ ≤ L * (T * dist x₁ x₂) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t.2.2 dist_nonneg) hL
      _ = (L * T) * dist x₁ x₂ := by ring
  have hFx : F x = x := tendsto_nhds_unique
    ((hF_lip.continuous.tendsto x).comp hx_lim)
    (by
      have h1 : Tendsto (fun k : ℕ ↦ F^[k + 1] init) atTop (𝓝 x) :=
        (tendsto_add_atTop_iff_nat 1).mpr hx_lim
      simpa only [Function.comp_def, Function.iterate_succ_apply'] using h1)
  refine ⟨x, fun t ↦ ?_⟩
  have ht := congrArg (fun c : CurveSpace T d ↦ c t) hFx
  dsimp only [F, picardMinorStep, ContinuousMap.coe_mk] at ht
  rw [← RelaxedControl.measure_def, ← RelaxedControl.measure_def]
  exact ht.symm

/-- Uniqueness of solutions to the minor-agent integral equation. -/
theorem isMinorTraj_unique {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f) (hT : 0 < T)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d')
    (x₀ : StateSpace d) (ξ : RelaxedControl T U) (ζ : RelaxedControl T V)
    {x₁ x₂ : CurveSpace T d}
    (hx₁ : IsMinorTraj f m y x₀ ξ ζ x₁) (hx₂ : IsMinorTraj f m y x₀ ξ ζ x₂) :
    x₁ = x₂ := by
  obtain ⟨L, hL, hF_step_all⟩ := picardMinorStep_sub_norm_le hf hT m y x₀ ζ
  let hF_step := hF_step_all ξ
  have hfix₁ : ∀ t : TimeInterval T, picardMinorStep hT f m y x₀ ξ ζ x₁ t = x₁ t := fun t ↦ by
    simpa only [picardMinorStep, ContinuousMap.coe_mk, RelaxedControl.measure_def] using
      (hx₁ t).symm
  have hfix₂ : ∀ t : TimeInterval T, picardMinorStep hT f m y x₀ ξ ζ x₂ t = x₂ t := fun t ↦ by
    simpa only [picardMinorStep, ContinuousMap.coe_mk, RelaxedControl.measure_def] using
      (hx₂ t).symm
  let u : ℝ → ℝ := fun s ↦ ‖x₁ (clampTime hT.le s) - x₂ (clampTime hT.le s)‖
  have hu_c : Continuous u :=
    (continuous_norm.comp (x₁.continuous.sub x₂.continuous)).comp (continuous_clampTime hT.le)
  have hgron : ∀ s ∈ Set.Icc (0 : ℝ) T, u s ≤ 0 + L * ∫ τ in (0 : ℝ)..s, u τ := by
    intro s hs
    dsimp only [u]
    rw [clampTime_of_mem hT.le hs, zero_add, ← hfix₁ ⟨s, hs⟩, ← hfix₂ ⟨s, hs⟩]
    exact hF_step x₁ x₂ ⟨s, hs⟩
  have hu0 := TauCeti.le_mul_exp_of_le_add_mul_integral hu_c.continuousOn hL hgron
  refine ContinuousMap.ext fun t ↦ ?_
  have h1 := hu0 t.1 t.2
  dsimp only [u] at h1
  rw [clampTime_of_mem hT.le t.2, zero_mul] at h1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)

/-- Canonical minor-agent trajectory map
$(x_0, \xi) \mapsto \mathscr{T}_0[f, m, y, x_0, \xi, \zeta]$. -/
def minorTrajOp {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f) (hT : 0 < T)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d') (ζ : RelaxedControl T V)
    (q : StateSpace d × RelaxedControl T U) : CurveSpace T d :=
  Classical.choose (exists_isMinorTraj hf hT m y q.1 q.2 ζ)

theorem isMinorTraj_minorTrajOp {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f) (hT : 0 < T)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d') (ζ : RelaxedControl T V)
    (q : StateSpace d × RelaxedControl T U) :
    IsMinorTraj f m y q.1 q.2 ζ (minorTrajOp hf hT m y ζ q) :=
  Classical.choose_spec (exists_isMinorTraj hf hT m y q.1 q.2 ζ)

/-- Continuity (hence measurability) of $(x_0, \xi) \mapsto \mathscr{T}_0[f, m, y, x_0, \xi, \zeta]$
on $\mathbb{R}^d \times \mathcal{U}$. -/
theorem continuous_minorTrajOp {f : MinorDynamics T p d d' U V} (hf : IsSLLL0 A f) (hT : 0 < T)
    (m : C(TimeInterval T, WassSpace p d)) (y : CurveSpace T d') (ζ : RelaxedControl T V) :
    Continuous (minorTrajOp hf hT m y ζ) := by
  have : Nonempty (TimeInterval T) := ⟨⟨0, ⟨le_rfl, hT.le⟩⟩⟩
  rw [continuous_iff_seqContinuous]
  intro qs q hqs
  let x : CurveSpace T d := minorTrajOp hf hT m y ζ q
  let xs : ℕ → CurveSpace T d := fun k ↦ minorTrajOp hf hT m y ζ (qs k)
  let φ : TimeInterval T × U → StateSpace d := fun r ↦ f.fI r.1 (x r.1) (m r.1) (y r.1) r.2
  have hφ_c : Continuous φ :=
    f.continuous_fI.comp (continuous_fst.prodMk ((x.continuous.comp continuous_fst).prodMk
      ((m.continuous.comp continuous_fst).prodMk
        ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
  let δ : ℕ → ℝ := fun k ↦ ‖(qs k).1 - q.1‖ +
    ⨆ t : TimeInterval T,
      ‖(∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂(qs k).2.measure) -
        (∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂q.2.measure)‖
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ‖(qs k).1 - q.1‖) atTop (𝓝 0) := by
      simp_rw [← dist_eq_norm]
      exact tendsto_iff_dist_tendsto_zero.mp (continuous_fst.continuousAt.tendsto.comp hqs)
    have h2 : Tendsto (fun k ↦ ⨆ t : TimeInterval T,
        ‖(∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂(qs k).2.measure) -
          (∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂q.2.measure)‖) atTop (𝓝 0) := by
      have hξ_lim : Tendsto (fun k ↦ ((qs k).2 : FiniteMeasure (TimeInterval T × U)))
          atTop (𝓝 (q.2 : FiniteMeasure (TimeInterval T × U))) :=
        continuous_subtype_val.continuousAt.tendsto.comp
          (continuous_snd.continuousAt.tendsto.comp hqs)
      simpa only [RelaxedControl.measure_def, norm_sub_rev] using
        tendsto_setIntegral_major_narrow hT hφ_c hξ_lim
    simpa only [δ, add_zero] using h1.add h2
  obtain ⟨L, hL, hF_step_all⟩ := picardMinorStep_sub_norm_le hf hT m y q.1 ζ
  have hgron_k : ∀ (k : ℕ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) T →
      ‖xs k (clampTime hT.le s) - x (clampTime hT.le s)‖ ≤
        δ k + L * ∫ τ in (0 : ℝ)..s,
          ‖xs k (clampTime hT.le τ) - x (clampTime hT.le τ)‖ := by
    intro k s hs
    let t : TimeInterval T := ⟨s, hs⟩
    have hxt_k : xs k t = (qs k).1 +
        (∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1},
          f.fI r.1 (xs k r.1) (m r.1) (y r.1) r.2 ∂(qs k).2.measure) +
        (∫ r in {r : TimeInterval T × V | r.1.1 ≤ t.1},
          f.fII r.1 (xs k r.1) (m r.1) (y r.1) r.2 ∂ζ.measure) := by
      simpa only [RelaxedControl.measure_def] using isMinorTraj_minorTrajOp hf hT m y ζ (qs k) t
    have hxt : x t = q.1 +
        (∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂q.2.measure) +
        (∫ r in {r : TimeInterval T × V | r.1.1 ≤ t.1},
          f.fII r.1 (x r.1) (m r.1) (y r.1) r.2 ∂ζ.measure) := by
      simpa only [RelaxedControl.measure_def, φ] using isMinorTraj_minorTrajOp hf hT m y ζ q t
    have hstep_k : ‖(∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1},
          f.fI r.1 (xs k r.1) (m r.1) (y r.1) r.2 ∂(qs k).2.measure) +
        (∫ r in {r : TimeInterval T × V | r.1.1 ≤ t.1},
          f.fII r.1 (xs k r.1) (m r.1) (y r.1) r.2 ∂ζ.measure) -
        ((∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂(qs k).2.measure) +
        (∫ r in {r : TimeInterval T × V | r.1.1 ≤ t.1},
          f.fII r.1 (x r.1) (m r.1) (y r.1) r.2 ∂ζ.measure))‖ ≤
        L * ∫ τ in (0 : ℝ)..s, ‖xs k (clampTime hT.le τ) - x (clampTime hT.le τ)‖ := by
      have h1 := hF_step_all (qs k).2 (xs k) x t
      dsimp only [picardMinorStep, ContinuousMap.coe_mk, φ] at h1 ⊢
      rw [add_assoc q.1, add_assoc q.1, add_sub_add_left_eq_sub] at h1
      exact h1
    rw [clampTime_of_mem hT.le hs, hxt_k, hxt]
    have hsplit : ((qs k).1 +
          (∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1},
            f.fI r.1 (xs k r.1) (m r.1) (y r.1) r.2 ∂(qs k).2.measure) +
          (∫ r in {r : TimeInterval T × V | r.1.1 ≤ t.1},
            f.fII r.1 (xs k r.1) (m r.1) (y r.1) r.2 ∂ζ.measure)) -
        (q.1 + (∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂q.2.measure) +
          (∫ r in {r : TimeInterval T × V | r.1.1 ≤ t.1},
            f.fII r.1 (x r.1) (m r.1) (y r.1) r.2 ∂ζ.measure)) =
        ((qs k).1 - q.1) +
        ((∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂(qs k).2.measure) -
          (∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂q.2.measure)) +
        ((∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1},
            f.fI r.1 (xs k r.1) (m r.1) (y r.1) r.2 ∂(qs k).2.measure) +
          (∫ r in {r : TimeInterval T × V | r.1.1 ≤ t.1},
            f.fII r.1 (xs k r.1) (m r.1) (y r.1) r.2 ∂ζ.measure) -
          ((∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂(qs k).2.measure) +
          (∫ r in {r : TimeInterval T × V | r.1.1 ≤ t.1},
            f.fII r.1 (x r.1) (m r.1) (y r.1) r.2 ∂ζ.measure))) := by abel
    rw [hsplit]
    have hsup : ‖(∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂(qs k).2.measure) -
          (∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂q.2.measure)‖ ≤
        ⨆ r : TimeInterval T,
          ‖(∫ w in {w : TimeInterval T × U | w.1.1 ≤ r.1}, φ w ∂(qs k).2.measure) -
            (∫ w in {w : TimeInterval T × U | w.1.1 ≤ r.1}, φ w ∂q.2.measure)‖ := by
      have hbdd : BddAbove (range fun r : TimeInterval T ↦
          ‖(∫ w in {w : TimeInterval T × U | w.1.1 ≤ r.1}, φ w ∂(qs k).2.measure) -
            (∫ w in {w : TimeInterval T × U | w.1.1 ≤ r.1}, φ w ∂q.2.measure)‖) := by
        simpa only [RelaxedControl.measure_def] using
          (isCompact_range (continuous_norm_setIntegral_sub hT (qs k).2 q.2 hφ_c)).bddAbove
      exact le_ciSup_of_le hbdd t le_rfl
    calc ‖((qs k).1 - q.1) +
          ((∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂(qs k).2.measure) -
            (∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂q.2.measure)) +
          ((∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1},
              f.fI r.1 (xs k r.1) (m r.1) (y r.1) r.2 ∂(qs k).2.measure) +
            (∫ r in {r : TimeInterval T × V | r.1.1 ≤ t.1},
              f.fII r.1 (xs k r.1) (m r.1) (y r.1) r.2 ∂ζ.measure) -
            ((∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂(qs k).2.measure) +
            (∫ r in {r : TimeInterval T × V | r.1.1 ≤ t.1},
              f.fII r.1 (x r.1) (m r.1) (y r.1) r.2 ∂ζ.measure)))‖
        ≤ ‖(qs k).1 - q.1‖ +
            ‖(∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂(qs k).2.measure) -
              (∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂q.2.measure)‖ +
            ‖(∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1},
                f.fI r.1 (xs k r.1) (m r.1) (y r.1) r.2 ∂(qs k).2.measure) +
              (∫ r in {r : TimeInterval T × V | r.1.1 ≤ t.1},
                f.fII r.1 (xs k r.1) (m r.1) (y r.1) r.2 ∂ζ.measure) -
              ((∫ r in {r : TimeInterval T × U | r.1.1 ≤ t.1}, φ r ∂(qs k).2.measure) +
              (∫ r in {r : TimeInterval T × V | r.1.1 ≤ t.1},
                f.fII r.1 (x r.1) (m r.1) (y r.1) r.2 ∂ζ.measure))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ δ k + L * ∫ τ in (0 : ℝ)..s,
            ‖xs k (clampTime hT.le τ) - x (clampTime hT.le τ)‖ := by
          dsimp only [δ]; linarith [hsup, hstep_k]
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
    (by simpa using hδ_lim.mul_const (Real.exp (L * T)))
  have hδ_nn : 0 ≤ δ k := by
    have h1 : 0 ≤ ‖(qs k).1 - q.1‖ := norm_nonneg _
    have hbdd : BddAbove (range fun r : TimeInterval T ↦
        ‖(∫ w in {w : TimeInterval T × U | w.1.1 ≤ r.1}, φ w ∂(qs k).2.measure) -
          (∫ w in {w : TimeInterval T × U | w.1.1 ≤ r.1}, φ w ∂q.2.measure)‖) := by
      simpa only [RelaxedControl.measure_def] using
        (isCompact_range (continuous_norm_setIntegral_sub hT (qs k).2 q.2 hφ_c)).bddAbove
    have h2 : 0 ≤ ⨆ r : TimeInterval T,
        ‖(∫ w in {w : TimeInterval T × U | w.1.1 ≤ r.1}, φ w ∂(qs k).2.measure) -
          (∫ w in {w : TimeInterval T × U | w.1.1 ≤ r.1}, φ w ∂q.2.measure)‖ :=
      le_ciSup_of_le hbdd ⟨0, ⟨le_rfl, hT.le⟩⟩ (norm_nonneg _)
    dsimp only [δ]; linarith
  rw [ContinuousMap.dist_le (mul_nonneg hδ_nn (Real.exp_nonneg _))]
  intro t
  change ‖xs k t - x t‖ ≤ δ k * Real.exp (L * T)
  have hu_c : Continuous fun s : ℝ ↦
      ‖xs k (clampTime hT.le s) - x (clampTime hT.le s)‖ :=
    (continuous_norm.comp ((xs k).continuous.sub x.continuous)).comp (continuous_clampTime hT.le)
  have h1 := TauCeti.le_mul_exp_of_le_add_mul_integral hu_c.continuousOn hL (hgron_k k) t.1 t.2
  rw [clampTime_of_mem hT.le t.2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [t.2.2])) hδ_nn)

end PicardTrajectories

end Papers.arxiv_2212_05736
