module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fakhr-dine Nhari, Mohamed Rossafi,
   "Continuous relay fusion frame in Hilbert spaces", arXiv:2212.14708v1,
   https://arxiv.org/abs/2212.14708. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.GavrutaProjection
public import PaperLib.Analysis.InnerProductSpace.WeakIntegral
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2212_14708.FrameOperators

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Duality of Continuous Relay Fusion Frames: Global and Local Relay Duals

Găvruță's closed-image projection identity together with the global and local continuous relay
dual constructions and weak-integral reconstruction formulas from
`main.tex` (`arXiv:2212.14708v1`):

* Găvruță's projection identity `π_V A^* = π_V A^* π_{\overline{A V}}`
  (`gavruta_projection_lemma`).
* Global continuous relay dual `(W_w, globalDualSubspace S_FK V, globalDualOp S_FK V Λ, α)` for a
  fiberwise-decomposable frame operator `S_FK` with uniform bounds `0 < C₁ ≤ C₂`, generalized
  relay fusion frame bounds `(A / C₂ ^ 2, B / C₁ ^ 2)`, weak-integral reconstruction formulas,
  and the canonical counting-measure isometric fiber embedding `ambientSliceToAmbientL2`.
* Local continuous relay dual `(W_w, localDualSubspace hF_frame V, localDualOp hF_frame V Λ, α)`
  for a countable measurable family of local Hilbert frames with uniform bounds `0 < C₁ ≤ C₂`,
  measurability of local frame operators and dual subspaces, frame bounds `(A / C₂ ^ 2,
  B / C₁ ^ 2)`, and weak-integral reconstruction formulas.

## Source correspondence

From `main.tex`:

* Section 3, Lemma 3.1 (`main.tex:269-274`, Găvruță 2007): `gavruta_projection_lemma`.
* Subsection 3.1, Theorem 3.2 (`main.tex:275-299`): `globalDualSubspace`, `globalDualOp`,
  `globalDual_isGenContinuousRelayFusionFrameWithBounds`, `globalDual_reconstruction_left`,
  `globalDual_reconstruction_right`, `ambientSliceToAmbientL2`.
* Subsection 3.2, Theorem 3.3 (`main.tex:300-322`): `localFrameEquiv`, `localDualSubspace`,
  `localDualOp`, `localDual_isGenContinuousRelayFusionFrameWithBounds`,
  `localDual_reconstruction_left`, `localDual_reconstruction_right`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal ComplexConjugate lp GavrutaProjection

namespace Papers.arxiv_2212_14708

/-! ### Găvruță's Closed-Image Projection Identity -/

section GavrutaLemma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Orthogonal projection identity `π_V ∘ A^* = (π_V ∘ A^*) ∘ π_{\overline{A V}}` for a bounded
linear operator `A : H →L[ℂ] H` and closed subspace `V : ClosedSubmodule ℂ H`. -/
theorem gavruta_projection_lemma (A : H →L[ℂ] H) (V : ClosedSubmodule ℂ H) :
    (V : Submodule ℂ H).starProjection.comp A.adjoint =
      ((V : Submodule ℂ H).starProjection.comp A.adjoint).comp
        (Submodule.topologicalClosure
          ((V : Submodule ℂ H).map (A : H →ₗ[ℂ] H))).starProjection := by
  rw [ContinuousLinearMap.comp_assoc]
  exact ContinuousLinearMap.gavruta_starProjection_adjoint A (V : Submodule ℂ H)

end GavrutaLemma

/-! ### Fiberwise Measurability and Weak-Integral Reconstruction Helpers -/

section DualityHelpers

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)]

private def ratGaussianComb (eK : ℕ → ∀ w : Ω, K w) (xs : List (ℕ × ℚ × ℚ)) (w : Ω) : K w :=
  (xs.map fun q ↦ (((q.2.1 : ℝ) : ℂ) + ((q.2.2 : ℝ) : ℂ) * Complex.I) • eK q.1 w).sum

omit [∀ w, CompleteSpace (K w)] in
private lemma dense_range_ratGaussianComb {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) (w : Ω) :
    Dense (Set.range fun xs : List (ℕ × ℚ × ℚ) ↦ ratGaussianComb eK xs w) := by
  let qC : ℚ × ℚ → ℂ := fun q ↦ (q.1 : ℝ) + (q.2 : ℝ) * Complex.I
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨y, hy_dist, hy_mem⟩ :=
    Metric.dense_iff.mp (((isFundamentalMeasurableSeq_iff eK).mp heK).1 w) x (ε / 2) (half_pos hε)
  rw [Metric.mem_ball] at hy_dist
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy_mem
  have hq : ∀ n : ℕ, ∃ q : ℚ × ℚ,
      ‖l n - qC q‖ * ‖eK n w‖ < (ε / 2) / (l.support.card + 1) := fun n ↦ by
    set δ : ℝ := (ε / 2) / ((l.support.card + 1) * (‖eK n w‖ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨q₁, hq₁⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (l n).re (δ / 2) (half_pos hδ)
    obtain ⟨q₂, hq₂⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast (l n).im (δ / 2) (half_pos hδ)
    refine ⟨(q₁, q₂), ?_⟩
    have hdiff : l n - qC (q₁, q₂) =
        (((l n).re - (q₁ : ℝ) : ℝ) : ℂ) + (((l n).im - (q₂ : ℝ) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [qC]
    have hnorm : ‖l n - qC (q₁, q₂)‖ < δ := by
      have hle : ‖l n - qC (q₁, q₂)‖ ≤ |(l n).re - q₁| + |(l n).im - q₂| := by
        rw [hdiff]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
      rw [Real.dist_eq] at hq₁ hq₂
      linarith
    calc
      ‖l n - qC (q₁, q₂)‖ * ‖eK n w‖ ≤ ‖l n - qC (q₁, q₂)‖ * (‖eK n w‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < δ * (‖eK n w‖ + 1) := mul_lt_mul_of_pos_right hnorm (by positivity)
      _ = (ε / 2) / (l.support.card + 1) := by
        dsimp only [δ]
        have hne : (‖eK n w‖ + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hne]
  choose q hq using hq
  let xs : List (ℕ × ℚ × ℚ) := l.support.toList.map fun n ↦ (n, q n)
  have hxs : ratGaussianComb eK xs w = ∑ n ∈ l.support, qC (q n) • eK n w := by
    simp only [ratGaussianComb, qC, xs, List.map_map, Function.comp_def]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  refine ⟨ratGaussianComb eK xs w, ?_, Set.mem_range_self xs⟩
  rw [Metric.mem_ball]
  have hdist_y : dist (ratGaussianComb eK xs w) y < ε / 2 := by
    rw [dist_eq_norm, hxs, ← hl, Finsupp.sum, ← Finset.sum_sub_distrib]
    calc
      ‖∑ n ∈ l.support, (qC (q n) • eK n w - l n • eK n w)‖
          ≤ ∑ n ∈ l.support, ‖qC (q n) • eK n w - l n • eK n w‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ l.support, ‖l n - qC (q n)‖ * ‖eK n w‖ :=
        Finset.sum_le_sum fun n _ ↦ by rw [← sub_smul, norm_smul, norm_sub_rev]
      _ ≤ ∑ _n ∈ l.support, (ε / 2) / (l.support.card + 1) :=
        Finset.sum_le_sum fun n _ ↦ (hq n).le
      _ = l.support.card * ((ε / 2) / (l.support.card + 1)) := by simp
      _ < ε / 2 := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith
  exact (dist_triangle _ y x).trans_lt (by linarith)

omit [∀ w, CompleteSpace (K w)] in
private lemma isMeasurableSection_ratGaussianComb {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) (xs : List (ℕ × ℚ × ℚ)) :
    IsMeasurableSection eK (ratGaussianComb eK xs) := by
  induction xs with
  | nil => exact isMeasurableSection_zero eK
  | cons q tl ih =>
    have hhead : IsMeasurableSection eK
        (fun w ↦ (((q.2.1 : ℝ) : ℂ) + ((q.2.2 : ℝ) : ℂ) * Complex.I) • eK q.1 w) :=
      (heK.isMeasurableSection_apply q.1).smul measurable_const
    simpa [ratGaussianComb, List.map_cons, List.sum_cons, Pi.add_apply] using hhead.add ih

omit [∀ w, CompleteSpace (K w)] in
/-- Measurability of the fiberwise operator norm `w ↦ ‖T w‖` for any operator field `T` preserving
`eK`-measurable sections. -/
theorem measurable_opNorm_of_isMeasurableSection {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {T : ∀ w : Ω, K w →L[ℂ] K w}
    (hT : ∀ s : ∀ w, K w, IsMeasurableSection eK s → IsMeasurableSection eK (fun w ↦ T w (s w))) :
    Measurable fun w : Ω ↦ ‖T w‖ := by
  let g : List (ℕ × ℚ × ℚ) → Ω → ℝ≥0∞ := fun xs w ↦
    ENNReal.ofReal (‖T w (ratGaussianComb eK xs w)‖ / ‖ratGaussianComb eK xs w‖)
  have hg_meas : ∀ xs, Measurable (g xs) := fun xs ↦ by
    have hs := isMeasurableSection_ratGaussianComb heK xs
    exact ENNReal.continuous_ofReal.measurable.comp
      ((heK.measurable_norm (hT _ hs)).div (heK.measurable_norm hs))
  have heq : (fun w : Ω ↦ ‖T w‖) = fun w ↦ (⨆ xs, g xs w).toReal := by
    ext w
    have hle : (⨆ xs, g xs w) ≤ ENNReal.ofReal ‖T w‖ := iSup_le fun xs ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases h0 : ‖ratGaussianComb eK xs w‖ = 0
      · simp [h0, norm_nonneg (T w)]
      · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mpr
          ((T w).le_opNorm _)
    have hfin : (⨆ xs, g xs w) ≠ ⊤ := (hle.trans_lt ENNReal.ofReal_lt_top).ne
    refine le_antisymm ?_ (ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) hle)
    refine (T w).opNorm_le_bound ENNReal.toReal_nonneg fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨u, hu_mem, hu_lim⟩ :=
        mem_closure_iff_seq_limit.mp (dense_range_ratGaussianComb heK w x)
      choose idx hidx using hu_mem
      have hlim_div : Tendsto (fun k : ℕ ↦ ‖T w (u k)‖ / ‖u k‖) atTop (𝓝 (‖T w x‖ / ‖x‖)) :=
        (((continuous_norm.comp (T w).continuous).tendsto x).comp hu_lim).div
          ((continuous_norm.tendsto x).comp hu_lim) (norm_ne_zero_iff.mpr hx)
      have hterm_le : ∀ k : ℕ, ‖T w (u k)‖ / ‖u k‖ ≤ (⨆ xs, g xs w).toReal := fun k ↦ by
        rw [← hidx k]
        refine (ENNReal.ofReal_le_iff_le_toReal hfin).mp ?_
        exact le_iSup (fun xs ↦ g xs w) (idx k)
      exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mp
        (le_of_tendsto hlim_div (Eventually.of_forall hterm_le))
  rw [heq]
  exact ENNReal.measurable_toReal.comp (.iSup hg_meas)

/-- Adjoint preservation of `eK`-measurable sections derived from forward preservation via
`⟪eK m w, T w† (s w)⟫_ℂ = ⟪T w (eK m w), s w⟫_ℂ`. -/
theorem isMeasurableSection_adjoint_of_isMeasurableSection {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {T : ∀ w : Ω, K w →L[ℂ] K w}
    (hT : ∀ s : ∀ w, K w, IsMeasurableSection eK s → IsMeasurableSection eK (fun w ↦ T w (s w)))
    {s : ∀ w : Ω, K w} (hs : IsMeasurableSection eK s) :
    IsMeasurableSection eK (fun w ↦ (T w).adjoint (s w)) := fun m ↦ by
  have heq : (fun w : Ω ↦ ⟪eK m w, (T w).adjoint (s w)⟫_ℂ) =
      fun w ↦ ⟪T w (eK m w), s w⟫_ℂ := by
    ext w
    exact ContinuousLinearMap.adjoint_inner_right (T w) (eK m w) (s w)
  rw [heq]
  exact heK.measurable_inner (hT (eK m) (heK.isMeasurableSection_apply m)) hs

private lemma isMeasurableSection_lift_of_adjoint {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {T : ∀ w : Ω, K w →L[ℂ] K w}
    (hT_adj : ∀ s : ∀ w, K w, IsMeasurableSection eK s →
      IsMeasurableSection eK (fun w ↦ (T w).adjoint (s w)))
    {s : ∀ p : Ω × Ω₁, K p.1} (hs : IsMeasurableSection (liftFiberSeq eK) s) :
    IsMeasurableSection (liftFiberSeq eK) (fun p ↦ T p.1 (s p)) := by
  intro m
  have hu : IsMeasurableSection (liftFiberSeq (Ω₁ := Ω₁) eK)
      (fun p ↦ (T p.1).adjoint (eK m p.1)) :=
    isMeasurableSection_liftFiberSeq_comp_fst (hT_adj (eK m) (heK.isMeasurableSection_apply m))
  have heq : (fun p : Ω × Ω₁ ↦ ⟪liftFiberSeq eK m p, T p.1 (s p)⟫_ℂ) =
      fun p ↦ ⟪(T p.1).adjoint (eK m p.1), s p⟫_ℂ := by
    ext p
    rw [liftFiberSeq_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [heq]
  exact (isFundamentalMeasurableSeq_liftFiberSeq heK).measurable_inner hu hs

/-- Joint fiber-subspace measurability of `(w, v) ↦ Q w (V w v)` under a family of fiberwise
topological linear isomorphisms `Q` preserving `eK`-measurable sections. -/
theorem stronglyMeasurableFiberSubspace_map_equiv {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) (Q : ∀ w : Ω, K w ≃L[ℂ] K w)
    (hQ : ∀ s : ∀ w, K w, IsMeasurableSection eK s → IsMeasurableSection eK (fun w ↦ Q w (s w)))
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} (hV : StronglyMeasurableFiberSubspace eK V) :
    StronglyMeasurableFiberSubspace eK
      (fun w v ↦ ⟨(V w v : Submodule ℂ (K w)).map (Q w : K w →ₗ[ℂ] K w),
        (Q w).isClosed_map (V w v).isClosed'⟩) := by
  rw [stronglyMeasurableFiberSubspace_iff]
  intro m n
  let A : ∀ p : Ω × Ω₁, K p.1 →L[ℂ] K p.1 :=
    fun p ↦ (Q p.1).gavrutaIterOp (V p.1 p.2 : Submodule ℂ (K p.1))
  have hQ_adj : ∀ s : ∀ w, K w, IsMeasurableSection eK s →
      IsMeasurableSection eK (fun w ↦ (Q w : K w →L[ℂ] K w).adjoint (s w)) :=
    fun _ hs ↦ isMeasurableSection_adjoint_of_isMeasurableSection heK hQ hs
  have hQ_norm_base : Measurable fun p : Ω × Ω₁ ↦ ‖(Q p.1 : K p.1 →L[ℂ] K p.1)‖ :=
    (measurable_opNorm_of_isMeasurableSection (T := fun w ↦ (Q w : K w →L[ℂ] K w)) heK hQ).comp
      (measurable_fst (β := Ω₁))
  have hQ_norm : Measurable fun p : Ω × Ω₁ ↦
      (((‖(Q p.1 : K p.1 →L[ℂ] K p.1)‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (((hQ_norm_base.pow_const 2).add_const 1).inv)
  have hQ_lift : ∀ {s : ∀ p : Ω × Ω₁, K p.1}, IsMeasurableSection (liftFiberSeq eK) s →
      IsMeasurableSection (liftFiberSeq eK) (fun p ↦ Q p.1 (s p)) :=
    fun hs ↦ isMeasurableSection_lift_of_adjoint heK hQ_adj hs
  have hQadj_lift : ∀ {s : ∀ p : Ω × Ω₁, K p.1}, IsMeasurableSection (liftFiberSeq eK) s →
      IsMeasurableSection (liftFiberSeq eK)
        (fun p ↦ (Q p.1 : K p.1 →L[ℂ] K p.1).adjoint (s p)) :=
    fun hs ↦ isMeasurableSection_lift_of_adjoint
      (T := fun w ↦ (Q w : K w →L[ℂ] K w).adjoint) heK
      (fun u hu ↦ by
        simpa only [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearEquiv.coe_coe]
          using hQ u hu)
      hs
  have hA_lift : ∀ {s : ∀ p : Ω × Ω₁, K p.1}, IsMeasurableSection (liftFiberSeq eK) s →
      IsMeasurableSection (liftFiberSeq eK) (fun p ↦ A p (s p)) := fun {s} hs ↦ by
    have hsm := (hQ_lift (hV.isMeasurableSection_starProjection_lift heK (hQadj_lift hs))).smul
      hQ_norm
    exact fun m ↦ by
      have heq : (fun p : Ω × Ω₁ ↦ ⟪liftFiberSeq eK m p, A p (s p)⟫_ℂ) =
          fun p ↦ ⟪liftFiberSeq eK m p,
            (((‖(Q p.1 : K p.1 →L[ℂ] K p.1)‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ) •
              Q p.1 ((V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
                ((Q p.1 : K p.1 →L[ℂ] K p.1).adjoint (s p)))⟫_ℂ := by
        ext p; simp [A, ContinuousLinearEquiv.gavrutaIterOp_apply]
      rw [heq]
      exact hsm m
  have hpow : ∀ k : ℕ, IsMeasurableSection (liftFiberSeq eK)
      (fun p : Ω × Ω₁ ↦ ((1 - A p) ^ k) (eK n p.1)) := by
    intro k
    induction k with
    | zero =>
      simpa using isMeasurableSection_liftFiberSeq_comp_fst (heK.isMeasurableSection_apply n)
    | succ k ih =>
      have hstep := ih.sub (hA_lift ih)
      exact fun m ↦ by
        simpa only [pow_succ', mul_apply_eq_comp, sub_apply, one_apply_eq_self, Pi.sub_apply]
          using hstep m
  have hsum_meas : ∀ N : ℕ, Measurable fun p : Ω × Ω₁ ↦
      ⟪eK m p.1, ∑ k ∈ Finset.range N, (A p ∘L (1 - A p) ^ k) (eK n p.1)⟫_ℂ := fun N ↦ by
    have heq : (fun p : Ω × Ω₁ ↦
          ⟪eK m p.1, ∑ k ∈ Finset.range N, (A p ∘L (1 - A p) ^ k) (eK n p.1)⟫_ℂ) =
        fun p ↦
          ∑ k ∈ Finset.range N, ⟪liftFiberSeq eK m p, A p (((1 - A p) ^ k) (eK n p.1))⟫_ℂ := by
      ext p; simp [inner_sum]
    rw [heq]
    exact Finset.measurable_sum (Finset.range N) fun k _ ↦ hA_lift (hpow k) m
  refine measurable_of_tendsto_metrizable hsum_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  exact (continuous_const.inner continuous_id).tendsto _ |>.comp
    ((Q p.1).tendsto_sum_gavrutaIterOp_starProjection_map (V p.1 p.2 : Submodule ℂ (K p.1))
      (eK n p.1))

private lemma symm_eq_ringInverse_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : E ≃L[ℂ] E) : (Q.symm : E →L[ℂ] E) = Ring.inverse (Q : E →L[ℂ] E) := by
  let u : (E →L[ℂ] E)ˣ :=
    ⟨(Q : E →L[ℂ] E), (Q.symm : E →L[ℂ] E), Q.coe_comp_coe_symm, Q.coe_symm_comp_coe⟩
  exact (Ring.inverse_unit u).symm

/-- Section measurability of pointwise `Ring.inverse (S w)` under measurable upper bounds `c₂`. -/
theorem isMeasurableSection_ringInverse_of_pointwise_bounds {eK : ℕ → ∀ w : Ω, K w}
    (_heK : IsFundamentalMeasurableSeq eK) {S : ∀ w : Ω, K w →L[ℂ] K w}
    (hS_sa : ∀ w : Ω, IsSelfAdjoint (S w))
    (hS_meas : ∀ s : ∀ w, K w, IsMeasurableSection eK s →
      IsMeasurableSection eK (fun w ↦ S w (s w)))
    {c₁ c₂ : Ω → ℝ} (hc₁ : ∀ w : Ω, 0 < c₁ w) (hc₁₂ : ∀ w : Ω, c₁ w ≤ c₂ w)
    (hc₂_meas : Measurable c₂)
    (hS_lo : ∀ w : Ω, c₁ w • (1 : K w →L[ℂ] K w) ≤ S w)
    (hS_hi : ∀ w : Ω, S w ≤ c₂ w • (1 : K w →L[ℂ] K w))
    {s : ∀ w, K w} (hs : IsMeasurableSection eK s) :
    IsMeasurableSection eK (fun w ↦ Ring.inverse (S w) (s w)) := by
  intro m
  let invc₂ : Ω → ℂ := fun w ↦ (((c₂ w)⁻¹ : ℝ) : ℂ)
  have hinvc₂_meas : Measurable invc₂ := Complex.continuous_ofReal.measurable.comp hc₂_meas.inv
  let R : ∀ w : Ω, K w →L[ℂ] K w := fun w ↦ 1 - invc₂ w • S w
  have hpow : ∀ k : ℕ, IsMeasurableSection eK (fun w ↦ (R w ^ k) (s w)) := by
    intro k
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      have hstep := ih.sub ((hS_meas _ ih).smul hinvc₂_meas)
      exact fun m' ↦ by
        simpa only [R, pow_succ', mul_apply_eq_comp, sub_apply, one_apply_eq_self, smul_apply,
          Pi.sub_apply, Pi.smul_apply] using hstep m'
  have hsum_meas : ∀ N : ℕ, Measurable fun w : Ω ↦
      ⟪eK m w, invc₂ w • ∑ k ∈ Finset.range N, (R w ^ k) (s w)⟫_ℂ := fun N ↦ by
    have heq : (fun w : Ω ↦ ⟪eK m w, invc₂ w • ∑ k ∈ Finset.range N, (R w ^ k) (s w)⟫_ℂ) =
        fun w ↦ invc₂ w * ∑ k ∈ Finset.range N, ⟪eK m w, (R w ^ k) (s w)⟫_ℂ := by
      ext w; simp [inner_smul_right, inner_sum]
    rw [heq]
    exact hinvc₂_meas.mul (Finset.measurable_sum (Finset.range N) fun k _ ↦ hpow k m)
  refine measurable_of_tendsto_metrizable hsum_meas (tendsto_pi_nhds.mpr fun w ↦ ?_)
  have hc₂ : 0 < c₂ w := (hc₁ w).trans_le (hc₁₂ w)
  have hR_eq : R w = 1 - ((c₂ w : ℂ)⁻¹) • S w := by simp [R, invc₂]
  have htsum_eq : Ring.inverse (S w) = invc₂ w • ∑' k : ℕ, R w ^ k := by
    rw [hR_eq]
    simpa [invc₂] using ContinuousLinearMap.ringInverse_eq_smul_tsum_pow_of_re_inner_bounds
      (hS_sa w) (hc₁ w) (hc₁₂ w)
      ((ContinuousLinearMap.smul_one_le_iff_re_inner (hS_sa w) (c₁ w)).mp (hS_lo w))
      ((ContinuousLinearMap.le_smul_one_iff_re_inner (hS_sa w) (c₂ w)).mp (hS_hi w))
  have hR_lt : ‖R w‖ < 1 := by
    have hlo := (ContinuousLinearMap.smul_one_le_iff_re_inner (hS_sa w) (c₁ w)).mp (hS_lo w)
    have hhi := (ContinuousLinearMap.le_smul_one_iff_re_inner (hS_sa w) (c₂ w)).mp (hS_hi w)
    have hRsa : IsSelfAdjoint (R w) := by
      rw [hR_eq, IsSelfAdjoint, star_sub, star_one, star_smul, RCLike.star_def, map_inv₀,
        Complex.conj_ofReal, (hS_sa w).star_eq]
    have hRre : ∀ x : K w, RCLike.re ⟪R w x, x⟫_ℂ =
        ‖x‖ ^ 2 - (c₂ w)⁻¹ * RCLike.re ⟪S w x, x⟫_ℂ := fun x ↦ by
      simp [hR_eq, inner_sub_left, inner_smul_left, ← Complex.ofReal_pow]
    have hRpos : ∀ x : K w, 0 ≤ RCLike.re ⟪R w x, x⟫_ℂ := fun x ↦ by
      rw [hRre x, sub_nonneg]
      exact (mul_le_mul_of_nonneg_left (hhi x) (inv_nonneg.mpr hc₂.le)).trans_eq
        (by field_simp [hc₂.ne'])
    have hRup : ∀ x : K w, RCLike.re ⟪R w x, x⟫_ℂ ≤ (1 - c₁ w / c₂ w) * ‖x‖ ^ 2 := fun x ↦ by
      rw [hRre x]
      have h1 : c₁ w / c₂ w * ‖x‖ ^ 2 ≤ (c₂ w)⁻¹ * RCLike.re ⟪S w x, x⟫_ℂ := by
        calc c₁ w / c₂ w * ‖x‖ ^ 2 = (c₂ w)⁻¹ * (c₁ w * ‖x‖ ^ 2) := by ring
          _ ≤ (c₂ w)⁻¹ * RCLike.re ⟪S w x, x⟫_ℂ :=
            mul_le_mul_of_nonneg_left (hlo x) (inv_nonneg.mpr hc₂.le)
      linarith
    have h10 : 0 ≤ 1 - c₁ w / c₂ w := sub_nonneg.mpr ((div_le_one hc₂).mpr (hc₁₂ w))
    exact (hRsa.opNorm_le_of_nonneg_re_inner_le h10 hRpos hRup).trans_lt
      (by linarith [div_pos (hc₁ w) hc₂])
  have hsum_op : HasSum (fun k : ℕ ↦ R w ^ k) (∑' k : ℕ, R w ^ k) :=
    (summable_geometric_of_norm_lt_one hR_lt).hasSum
  let heval : (K w →L[ℂ] K w) →L[ℂ] K w := ContinuousLinearMap.apply ℂ (K w) (s w)
  have hsum_vec : HasSum (fun k : ℕ ↦ (R w ^ k) (s w)) ((∑' k : ℕ, R w ^ k) (s w)) := by
    simpa only [heval, ContinuousLinearMap.apply_apply] using heval.hasSum hsum_op
  have htend : Tendsto (fun N : ℕ ↦ invc₂ w • ∑ k ∈ Finset.range N, (R w ^ k) (s w))
      atTop (𝓝 (Ring.inverse (S w) (s w))) := by
    have hEq : Ring.inverse (S w) (s w) = invc₂ w • ((∑' k : ℕ, R w ^ k) (s w)) := by
      simpa only [smul_apply] using DFunLike.congr_fun htsum_eq (s w)
    rw [hEq]
    exact (continuous_const_smul (invc₂ w)).tendsto _ |>.comp hsum_vec.tendsto_sum_nat
  exact ((continuous_const.inner continuous_id).tendsto _).comp htend

private lemma isMeasurableSection_symm_of_smul_one_bounds {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) (S_FK : ∀ w : Ω, K w ≃L[ℂ] K w)
    (hS_meas : ∀ s : ∀ w, K w, IsMeasurableSection eK s →
      IsMeasurableSection eK (fun w ↦ S_FK w (s w)))
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hS_lo : ∀ w : Ω, C₁ • (1 : K w →L[ℂ] K w) ≤ (S_FK w : K w →L[ℂ] K w))
    (hS_hi : ∀ w : Ω, (S_FK w : K w →L[ℂ] K w) ≤ C₂ • (1 : K w →L[ℂ] K w)) :
    (∀ w : Ω, IsSelfAdjoint ((S_FK w).symm : K w →L[ℂ] K w)) ∧
    (∀ w : Ω, ‖(S_FK w : K w →L[ℂ] K w)‖ ≤ C₂) ∧
    (∀ w : Ω, ‖((S_FK w).symm : K w →L[ℂ] K w)‖ ≤ C₁⁻¹) ∧
    (∀ s : ∀ w, K w, IsMeasurableSection eK s →
      IsMeasurableSection eK (fun w ↦ (S_FK w).symm (s w))) := by
  have hC₂ : 0 < C₂ := hC₁.trans_le hC₁₂
  have hS_sa : ∀ w : Ω, IsSelfAdjoint (S_FK w : K w →L[ℂ] K w) :=
    fun w ↦ ContinuousLinearMap.isSelfAdjoint_of_smul_one_le (hS_lo w)
  have hsymm_sa : ∀ w : Ω, IsSelfAdjoint ((S_FK w).symm : K w →L[ℂ] K w) := fun w ↦ by
    rw [symm_eq_ringInverse_coe]
    exact ContinuousLinearMap.isSelfAdjoint_ringInverse (hS_sa w)
  have hnorm_S : ∀ w : Ω, ‖(S_FK w : K w →L[ℂ] K w)‖ ≤ C₂ := fun w ↦ by
    have hnonneg : (0 : K w →L[ℂ] K w) ≤ (S_FK w : K w →L[ℂ] K w) := by
      rw [← zero_smul ℝ (1 : K w →L[ℂ] K w),
        ContinuousLinearMap.smul_one_le_iff_re_inner (hS_sa w)]
      intro x; rw [zero_mul]
      exact (by positivity : 0 ≤ C₁ * ‖x‖ ^ 2).trans
        (((ContinuousLinearMap.smul_one_le_iff_re_inner (hS_sa w) C₁).mp (hS_lo w)) x)
    exact ContinuousLinearMap.opNorm_le_of_nonneg_of_le_smul_one hnonneg hC₂.le (hS_hi w)
  have hnorm_symm : ∀ w : Ω, ‖((S_FK w).symm : K w →L[ℂ] K w)‖ ≤ C₁⁻¹ := fun w ↦ by
    rw [symm_eq_ringInverse_coe]
    exact ContinuousLinearMap.opNorm_ringInverse_le_of_smul_one_bounds hC₁ hC₁₂ (hS_lo w) (hS_hi w)
  refine ⟨hsymm_sa, hnorm_S, hnorm_symm, fun s hs ↦ ?_⟩
  simpa only [← symm_eq_ringInverse_coe, ContinuousLinearEquiv.coe_coe] using
    isMeasurableSection_ringInverse_of_pointwise_bounds heK hS_sa hS_meas
      (fun _ ↦ hC₁) (fun _ ↦ hC₁₂) measurable_const hS_lo hS_hi hs

private lemma genRelayFrame_isUnit_and_weakIntegral {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V' : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ' : ∀ w : Ω, Ω₁ → H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {A' B' : ℝ}
    (hR' : IsGenContinuousRelayFusionFrameWithBounds eK W V' Λ' α μ κ A' B')
    (hproj : ∀ w v x, (V' w v : Submodule ℂ (K w)).starProjection (Λ' w v x) = Λ' w v x) :
    let S := genRelayFrameCLM heK hR'.toBessel
    IsUnit S ∧ ∀ g : H,
      InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ)
        (fun p : Ω × Ω₁ ↦ (α p.1 p.2 ^ 2 : ℂ) • (W p.1 : Submodule ℂ H).starProjection
          ((Λ' p.1 p.2).adjoint (Λ' p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection g)))) ∧
      S g = InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ)
        (fun p : Ω × Ω₁ ↦ (α p.1 p.2 ^ 2 : ℂ) • (W p.1 : Submodule ℂ H).starProjection
          ((Λ' p.1 p.2).adjoint (Λ' p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection g)))) := by
  intro S
  have hS_sa : IsSelfAdjoint S := isSelfAdjoint_genRelayFrameCLM heK hR'.toBessel
  have hS_unit : IsUnit S := ContinuousLinearMap.isUnit_of_re_inner_bounds hS_sa hR'.lower_pos
    hR'.le (fun x ↦ by rw [re_inner_genRelayFrameCLM_self]; exact hR'.lower_le x)
    (fun x ↦ by rw [re_inner_genRelayFrameCLM_self]; exact hR'.toBessel.integral_le x)
  refine ⟨hS_unit, fun g ↦ ?_⟩
  let Ψ : Ω × Ω₁ → H := fun p ↦ (α p.1 p.2 ^ 2 : ℂ) • (W p.1 : Submodule ℂ H).starProjection
    ((Λ' p.1 p.2).adjoint (Λ' p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection g)))
  have hpair_eq : ∀ h : H, (fun p : Ω × Ω₁ ↦ ⟪Ψ p, h⟫_ℂ) =
      fun p ↦ ⟪genRelaySection W V' Λ' α g p, genRelaySection W V' Λ' α h p⟫_ℂ := fun h ↦ by
    ext p
    change ⟪Ψ p, h⟫_ℂ =
      ⟪((genRelaySection W V' Λ' α g p : (V' p.1 p.2 : Submodule ℂ (K p.1))) : K p.1),
        ((genRelaySection W V' Λ' α h p : (V' p.1 p.2 : Submodule ℂ (K p.1))) : K p.1)⟫_ℂ
    rw [coe_genRelaySection, coe_genRelaySection, hproj, hproj]
    simp only [Ψ, inner_smul_left, inner_smul_right, map_pow, Complex.conj_ofReal]
    rw [Submodule.inner_starProjection_left_eq_right, ContinuousLinearMap.adjoint_inner_left]
    ring
  have hint : ∀ h : H, Integrable (fun p : Ω × Ω₁ ↦ ⟪Ψ p, h⟫_ℂ) (μ ⊗ₘ κ) := fun h ↦ by
    rw [hpair_eq h]
    exact (isFundamentalMeasurableSeq_fiberSubspaceSeq heK
      hR'.toBessel.stronglyMeasurableFiberSubspace).integrable_inner
      (hR'.toBessel.isSquareIntegrableSection heK g)
      (hR'.toBessel.isSquareIntegrableSection heK h)
  have hint_eq : ∀ h : H, (∫ p : Ω × Ω₁, ⟪Ψ p, h⟫_ℂ ∂(μ ⊗ₘ κ)) = ⟪S g, h⟫_ℂ := fun h ↦ by
    rw [hpair_eq h, inner_genRelayFrameCLM_left, genRelayAnalysisCLM_apply,
      genRelayAnalysisCLM_apply, inner_mk_mk]
  have hw_bd : InnerProductSpace.WeaklyIntegrableWithBound ℂ (μ ⊗ₘ κ) Ψ ‖S g‖ :=
    ⟨norm_nonneg _, hint, fun h ↦ by rw [hint_eq h]; exact norm_inner_le_norm (S g) h⟩
  exact ⟨hw_bd.weaklyIntegrable,
    InnerProductSpace.eq_weakIntegral_of_forall_inner_eq ℂ hw_bd.weaklyIntegrable
      fun h ↦ (hint_eq h).symm⟩

end DualityHelpers

/-! ### Global Continuous Relay Dual of Continuous Relay Fusion Frames -/

section GlobalRelayDual

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)]

/-- Global relay dual closed subspaces `\widetilde{V}_{w,v} := S_{F_K}(w)⁻¹ V_{w,v}` in `K w`
associated to a fiberwise-decomposable global frame operator `S_FK`. -/
def globalDualSubspace (S_FK : ∀ w : Ω, K w ≃L[ℂ] K w)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (w : Ω) (v : Ω₁) : ClosedSubmodule ℂ (K w) :=
  ⟨(V w v : Submodule ℂ (K w)).map ((S_FK w).symm : K w →ₗ[ℂ] K w),
    (S_FK w).symm.isClosed_map (V w v).isClosed'⟩

omit [MeasurableSpace Ω] [MeasurableSpace Ω₁] [∀ w, CompleteSpace (K w)] in
/-- Underlying submodule of `globalDualSubspace`. -/
@[simp, grind =]
theorem coe_globalDualSubspace (S_FK : ∀ w : Ω, K w ≃L[ℂ] K w)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (w : Ω) (v : Ω₁) :
    (globalDualSubspace S_FK V w v : Submodule ℂ (K w)) =
      (V w v : Submodule ℂ (K w)).map ((S_FK w).symm : K w →ₗ[ℂ] K w) := by rfl

/-- Global relay dual operators `\widetilde{Λ}_{w,v} := S_{F_K}(w)⁻¹ ∘ P_{V_{w,v}} ∘ Λ_w`. -/
def globalDualOp (S_FK : ∀ w : Ω, K w ≃L[ℂ] K w)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (Λ : ∀ w : Ω, H →L[ℂ] K w)
    (w : Ω) (v : Ω₁) : H →L[ℂ] K w :=
  ((S_FK w).symm : K w →L[ℂ] K w).comp ((V w v : Submodule ℂ (K w)).starProjection.comp (Λ w))

omit [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
/-- Definitional equation for `globalDualOp`. -/
theorem globalDualOp_def (S_FK : ∀ w : Ω, K w ≃L[ℂ] K w)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (Λ : ∀ w : Ω, H →L[ℂ] K w)
    (w : Ω) (v : Ω₁) :
    globalDualOp S_FK V Λ w v =
      ((S_FK w).symm : K w →L[ℂ] K w).comp
        ((V w v : Submodule ℂ (K w)).starProjection.comp (Λ w)) := by rfl

omit [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
/-- Pointwise evaluation of `globalDualOp`. -/
@[simp, grind =]
theorem globalDualOp_apply (S_FK : ∀ w : Ω, K w ≃L[ℂ] K w)
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (Λ : ∀ w : Ω, H →L[ℂ] K w)
    (w : Ω) (v : Ω₁) (x : H) :
    globalDualOp S_FK V Λ w v x =
      (S_FK w).symm ((V w v : Submodule ℂ (K w)).starProjection (Λ w x)) := by rfl

omit [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
/-- Orthogonal projection onto `globalDualSubspace` acts as the identity on the range of
`globalDualOp`. -/
theorem starProjection_globalDualSubspace_globalDualOp_apply
    (S_FK : ∀ w : Ω, K w ≃L[ℂ] K w) (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w))
    (Λ : ∀ w : Ω, H →L[ℂ] K w) (w : Ω) (v : Ω₁) (x : H) :
    (globalDualSubspace S_FK V w v : Submodule ℂ (K w)).starProjection
        (globalDualOp S_FK V Λ w v x) =
      globalDualOp S_FK V Λ w v x := by
  refine Submodule.starProjection_eq_self_iff.mpr ?_
  rw [coe_globalDualSubspace, globalDualOp_apply]
  exact ⟨(V w v : Submodule ℂ (K w)).starProjection (Λ w x),
    Submodule.starProjection_apply_mem _ _, rfl⟩

/-- The global continuous relay dual `(W_w, \widetilde{V}_{w,v}, \widetilde{Λ}_{w,v}, α_{w,v})` of
an `(A, B)`-continuous relay fusion frame under a fiberwise-decomposable global frame operator
`S_FK` with Loewner bounds `C₁ • 1 ≤ S_FK w ≤ C₂ • 1` (`0 < C₁ ≤ C₂`) is a generalized continuous
relay fusion frame with bounds `(A / C₂ ^ 2, B / C₁ ^ 2)`. -/
theorem globalDual_isGenContinuousRelayFusionFrameWithBounds {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {A B C₁ C₂ : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B)
    (S_FK : ∀ w : Ω, K w ≃L[ℂ] K w)
    (hS_meas : ∀ s : ∀ w, K w, IsMeasurableSection eK s →
      IsMeasurableSection eK (fun w ↦ S_FK w (s w)))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hS_lo : ∀ w : Ω, C₁ • (1 : K w →L[ℂ] K w) ≤ (S_FK w : K w →L[ℂ] K w))
    (hS_hi : ∀ w : Ω, (S_FK w : K w →L[ℂ] K w) ≤ C₂ • (1 : K w →L[ℂ] K w)) :
    IsGenContinuousRelayFusionFrameWithBounds eK W (globalDualSubspace S_FK V)
      (globalDualOp S_FK V Λ) α μ κ (A / C₂ ^ 2) (B / C₁ ^ 2) := by
  have hC₂ : 0 < C₂ := hC₁.trans_le hC₁₂
  obtain ⟨hsymm_sa, hnorm_S, hnorm_symm, hsymm_meas⟩ :=
    isMeasurableSection_symm_of_smul_one_bounds heK S_FK hS_meas hC₁ hC₁₂ hS_lo hS_hi
  have hsymm_adj_meas : ∀ s : ∀ w, K w, IsMeasurableSection eK s →
      IsMeasurableSection eK (fun w ↦ ((S_FK w).symm : K w →L[ℂ] K w).adjoint (s w)) :=
    fun s hs ↦ by
      simpa only [(hsymm_sa _).adjoint_eq, ContinuousLinearEquiv.coe_coe] using hsymm_meas s hs
  have hV_dual : StronglyMeasurableFiberSubspace eK (globalDualSubspace S_FK V) :=
    stronglyMeasurableFiberSubspace_map_equiv heK (fun w ↦ (S_FK w).symm) hsymm_meas
      hR.stronglyMeasurableFiberSubspace
  have hΛ_dual : ∀ f : H, IsMeasurableSection (liftFiberSeq eK)
      (fun p : Ω × Ω₁ ↦ globalDualOp S_FK V Λ p.1 p.2 f) := fun f ↦ by
    have hproj := hR.stronglyMeasurableFiberSubspace.isMeasurableSection_starProjection_lift heK
      (isMeasurableSection_liftFiberSeq_comp_fst (hR.isMeasurableSection_apply f))
    exact isMeasurableSection_lift_of_adjoint heK hsymm_adj_meas hproj
  have hAB_dual : A / C₂ ^ 2 ≤ B / C₁ ^ 2 := by
    calc
      A / C₂ ^ 2 ≤ B / C₂ ^ 2 := div_le_div_of_nonneg_right hR.le (sq_nonneg C₂)
      _ ≤ B / C₁ ^ 2 := div_le_div_of_nonneg_left hR.upper_pos.le (sq_pos_of_pos hC₁)
          (pow_le_pow_left₀ hC₁.le hC₁₂ 2)
  rw [isGenContinuousRelayFusionFrameWithBounds_iff]
  refine ⟨hR.sfinite, hR.isSFiniteKernel, hΛ_dual, hR.stronglyMeasurableSubspace, hV_dual,
    hR.measurable_weight, hR.weight_pos, div_pos hR.lower_pos (sq_pos_of_pos hC₂), hAB_dual,
    fun f ↦ ?_⟩
  simp_rw [starProjection_globalDualSubspace_globalDualOp_apply]
  let φ₀ : Ω × Ω₁ → ℝ := fun p ↦ α p.1 p.2 ^ 2 *
    ‖(V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
      (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))‖ ^ 2
  let φ₁ : Ω × Ω₁ → ℝ := fun p ↦ α p.1 p.2 ^ 2 *
    ‖globalDualOp S_FK V Λ p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f)‖ ^ 2
  have hpt_up : ∀ p : Ω × Ω₁, φ₁ p ≤ C₁⁻¹ ^ 2 * φ₀ p := fun p ↦ by
    dsimp only [φ₀, φ₁]
    set y := (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
      (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))
    have h1 : ‖(S_FK p.1).symm y‖ ≤ C₁⁻¹ * ‖y‖ :=
      (((S_FK p.1).symm : K p.1 →L[ℂ] K p.1).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (hnorm_symm p.1) (norm_nonneg y))
    have hsq : ‖(S_FK p.1).symm y‖ ^ 2 ≤ C₁⁻¹ ^ 2 * ‖y‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc
      α p.1 p.2 ^ 2 * ‖(S_FK p.1).symm y‖ ^ 2 ≤
          α p.1 p.2 ^ 2 * (C₁⁻¹ ^ 2 * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = C₁⁻¹ ^ 2 * (α p.1 p.2 ^ 2 * ‖y‖ ^ 2) := by ring
  have hpt_lo : ∀ p : Ω × Ω₁, C₂⁻¹ ^ 2 * φ₀ p ≤ φ₁ p := fun p ↦ by
    dsimp only [φ₀, φ₁]
    set y := (V p.1 p.2 : Submodule ℂ (K p.1)).starProjection
      (Λ p.1 ((W p.1 : Submodule ℂ H).starProjection f))
    have hy : ‖y‖ ≤ C₂ * ‖(S_FK p.1).symm y‖ := by
      calc
        ‖y‖ = ‖S_FK p.1 ((S_FK p.1).symm y)‖ := by rw [(S_FK p.1).apply_symm_apply]
        _ ≤ ‖(S_FK p.1 : K p.1 →L[ℂ] K p.1)‖ * ‖(S_FK p.1).symm y‖ :=
          (S_FK p.1 : K p.1 →L[ℂ] K p.1).le_opNorm _
        _ ≤ C₂ * ‖(S_FK p.1).symm y‖ :=
          mul_le_mul_of_nonneg_right (hnorm_S p.1) (norm_nonneg _)
    have hsq : C₂⁻¹ ^ 2 * ‖y‖ ^ 2 ≤ ‖(S_FK p.1).symm y‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
      rw [mul_pow] at h2
      calc
        C₂⁻¹ ^ 2 * ‖y‖ ^ 2 ≤ C₂⁻¹ ^ 2 * (C₂ ^ 2 * ‖(S_FK p.1).symm y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = ‖(S_FK p.1).symm y‖ ^ 2 := by field_simp [hC₂.ne']
    calc
      C₂⁻¹ ^ 2 * (α p.1 p.2 ^ 2 * ‖y‖ ^ 2) = α p.1 p.2 ^ 2 * (C₂⁻¹ ^ 2 * ‖y‖ ^ 2) := by ring
      _ ≤ α p.1 p.2 ^ 2 * ‖(S_FK p.1).symm y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hφ₁_meas : Measurable φ₁ := by
    have hsec : IsMeasurableSection (liftFiberSeq eK)
        (fun p : Ω × Ω₁ ↦ globalDualOp S_FK V Λ p.1 p.2
          ((W p.1 : Submodule ℂ H).starProjection f)) :=
      isMeasurableSection_liftFiberSeq_apply hΛ_dual
        ((hR.stronglyMeasurableSubspace.stronglyMeasurable f).comp_measurable measurable_fst)
    exact (hR.measurable_weight.pow_const 2).mul
      (((isFundamentalMeasurableSeq_liftFiberSeq heK).measurable_norm hsec).pow_const 2)
  have hint_φ₁ : Integrable φ₁ (μ ⊗ₘ κ) :=
    ((hR.integrable f).const_mul (C₁⁻¹ ^ 2)).mono' hφ₁_meas.stronglyMeasurable.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact hpt_up p)
  refine ⟨hint_φ₁, ?_, ?_⟩
  · calc
      A / C₂ ^ 2 * ‖f‖ ^ 2 = C₂⁻¹ ^ 2 * (A * ‖f‖ ^ 2) := by ring
      _ ≤ C₂⁻¹ ^ 2 * ∫ p, φ₀ p ∂(μ ⊗ₘ κ) :=
        mul_le_mul_of_nonneg_left (hR.lower_le f) (sq_nonneg _)
      _ = ∫ p, C₂⁻¹ ^ 2 * φ₀ p ∂(μ ⊗ₘ κ) := (integral_const_mul _ _).symm
      _ ≤ ∫ p, φ₁ p ∂(μ ⊗ₘ κ) :=
        integral_mono ((hR.integrable f).const_mul _) hint_φ₁ hpt_lo
  · calc
      ∫ p, φ₁ p ∂(μ ⊗ₘ κ) ≤ ∫ p, C₁⁻¹ ^ 2 * φ₀ p ∂(μ ⊗ₘ κ) :=
        integral_mono hint_φ₁ ((hR.integrable f).const_mul _) hpt_up
      _ = C₁⁻¹ ^ 2 * ∫ p, φ₀ p ∂(μ ⊗ₘ κ) := integral_const_mul _ _
      _ ≤ C₁⁻¹ ^ 2 * (B * ‖f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hR.le_upper f) (sq_nonneg _)
      _ = B / C₁ ^ 2 * ‖f‖ ^ 2 := by ring

/-- Left weak-integral reconstruction identity for the global continuous relay dual:
`f = Ring.inverse S_{\widetilde{R}} (S_{\widetilde{R}} f)` equals the weak integral of
`α_{w,v}^2 S_{\widetilde{R}}⁻¹ π_{W_w} \widetilde{Λ}_{w,v}^* \widetilde{Λ}_{w,v} π_{W_w} f`. -/
theorem globalDual_reconstruction_left {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {A B C₁ C₂ : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B)
    (S_FK : ∀ w : Ω, K w ≃L[ℂ] K w)
    (hS_meas : ∀ s : ∀ w, K w, IsMeasurableSection eK s →
      IsMeasurableSection eK (fun w ↦ S_FK w (s w)))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hS_lo : ∀ w : Ω, C₁ • (1 : K w →L[ℂ] K w) ≤ (S_FK w : K w →L[ℂ] K w))
    (hS_hi : ∀ w : Ω, (S_FK w : K w →L[ℂ] K w) ≤ C₂ • (1 : K w →L[ℂ] K w)) (f : H) :
    let hDual := globalDual_isGenContinuousRelayFusionFrameWithBounds heK hR S_FK hS_meas hC₁ hC₁₂
      hS_lo hS_hi
    let S_dual := genRelayFrameCLM heK hDual.toBessel
    let Λ_dual := globalDualOp S_FK V Λ
    f = Ring.inverse S_dual (S_dual f) ∧
    InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ)
      (fun p : Ω × Ω₁ ↦ (α p.1 p.2 ^ 2 : ℂ) • Ring.inverse S_dual
        ((W p.1 : Submodule ℂ H).starProjection ((Λ_dual p.1 p.2).adjoint
          (Λ_dual p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))))) ∧
    f = InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ)
      (fun p : Ω × Ω₁ ↦ (α p.1 p.2 ^ 2 : ℂ) • Ring.inverse S_dual
        ((W p.1 : Submodule ℂ H).starProjection ((Λ_dual p.1 p.2).adjoint
          (Λ_dual p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))))) := by
  intro hDual S_dual Λ_dual
  obtain ⟨hunit, hw⟩ := genRelayFrame_isUnit_and_weakIntegral heK hDual
    (starProjection_globalDualSubspace_globalDualOp_apply S_FK V Λ)
  obtain ⟨hw_f, hSf⟩ := hw f
  have hinv : f = Ring.inverse S_dual (S_dual f) := by
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel S_dual hunit, one_apply_eq_self]
  have hw_comp := (Ring.inverse S_dual).weaklyIntegrable_comp hw_f
  have hmap := (Ring.inverse S_dual).map_weakIntegral hw_f
  have hfun_eq : (fun p : Ω × Ω₁ ↦ Ring.inverse S_dual
      ((α p.1 p.2 ^ 2 : ℂ) • (W p.1 : Submodule ℂ H).starProjection
        ((Λ_dual p.1 p.2).adjoint (Λ_dual p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))))) =
      fun p : Ω × Ω₁ ↦ (α p.1 p.2 ^ 2 : ℂ) • Ring.inverse S_dual
        ((W p.1 : Submodule ℂ H).starProjection ((Λ_dual p.1 p.2).adjoint
          (Λ_dual p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f)))) := by
    ext p; exact map_smul (Ring.inverse S_dual) _ _
  rw [hfun_eq] at hw_comp hmap
  exact ⟨hinv, hw_comp, hinv.trans ((congrArg (fun x ↦ Ring.inverse S_dual x) hSf).trans hmap)⟩

/-- Right weak-integral reconstruction identity for the global continuous relay dual:
`f = S_{\widetilde{R}} (Ring.inverse S_{\widetilde{R}} f)` equals the weak integral of
`α_{w,v}^2 π_{W_w} \widetilde{Λ}_{w,v}^* \widetilde{Λ}_{w,v} π_{W_w} S_{\widetilde{R}}⁻¹ f`. -/
theorem globalDual_reconstruction_right {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {W : Ω → ClosedSubmodule ℂ H}
    {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)} {Λ : ∀ w : Ω, H →L[ℂ] K w}
    {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁} {A B C₁ C₂ : ℝ}
    (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B)
    (S_FK : ∀ w : Ω, K w ≃L[ℂ] K w)
    (hS_meas : ∀ s : ∀ w, K w, IsMeasurableSection eK s →
      IsMeasurableSection eK (fun w ↦ S_FK w (s w)))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hS_lo : ∀ w : Ω, C₁ • (1 : K w →L[ℂ] K w) ≤ (S_FK w : K w →L[ℂ] K w))
    (hS_hi : ∀ w : Ω, (S_FK w : K w →L[ℂ] K w) ≤ C₂ • (1 : K w →L[ℂ] K w)) (f : H) :
    let hDual := globalDual_isGenContinuousRelayFusionFrameWithBounds heK hR S_FK hS_meas hC₁ hC₁₂
      hS_lo hS_hi
    let S_dual := genRelayFrameCLM heK hDual.toBessel
    let Λ_dual := globalDualOp S_FK V Λ
    f = S_dual (Ring.inverse S_dual f) ∧
    InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ)
      (fun p : Ω × Ω₁ ↦ (α p.1 p.2 ^ 2 : ℂ) • (W p.1 : Submodule ℂ H).starProjection
        ((Λ_dual p.1 p.2).adjoint (Λ_dual p.1 p.2
          ((W p.1 : Submodule ℂ H).starProjection (Ring.inverse S_dual f))))) ∧
    f = InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ)
      (fun p : Ω × Ω₁ ↦ (α p.1 p.2 ^ 2 : ℂ) • (W p.1 : Submodule ℂ H).starProjection
        ((Λ_dual p.1 p.2).adjoint (Λ_dual p.1 p.2
          ((W p.1 : Submodule ℂ H).starProjection (Ring.inverse S_dual f))))) := by
  intro hDual S_dual Λ_dual
  obtain ⟨hunit, hw⟩ := genRelayFrame_isUnit_and_weakIntegral heK hDual
    (starProjection_globalDualSubspace_globalDualOp_apply S_FK V Λ)
  obtain ⟨hw_g, hSg⟩ := hw (Ring.inverse S_dual f)
  have hinv : f = S_dual (Ring.inverse S_dual f) := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel S_dual hunit, one_apply_eq_self]
  exact ⟨hinv, hw_g, hinv.trans hSg⟩

/-! #### Discrete Counting-Measure Fiber Embedding and Subsection 3.1 Counterexample -/

private def kroneckerSliceSection (w₀ : Ω) (v₀ : Ω₁) (y : K w₀) (p : Ω × Ω₁) : K p.1 := by
  classical
  exact if h : p.1 = w₀ ∧ p.2 = v₀ then h.1 ▸ y else 0

omit [∀ w, CompleteSpace (K w)] in
private lemma isSquareIntegrableSection_kroneckerSlice [Countable Ω] [MeasurableSingletonClass Ω]
    [Countable Ω₁] [MeasurableSingletonClass Ω₁] {eK : ℕ → ∀ w : Ω, K w}
    (_heK : IsFundamentalMeasurableSeq eK) (w₀ : Ω) (v₀ : Ω₁) (y : K w₀) :
    IsSquareIntegrableSection (liftFiberSeq (Ω₁ := Ω₁) eK)
      ((Measure.count : Measure Ω) ⊗ₘ Kernel.const Ω (Measure.count : Measure Ω₁))
      (kroneckerSliceSection w₀ v₀ y) ∧
    (∫ p : Ω × Ω₁, ‖kroneckerSliceSection w₀ v₀ y p‖ ^ 2
        ∂((Measure.count : Measure Ω) ⊗ₘ Kernel.const Ω (Measure.count : Measure Ω₁))) =
      ‖y‖ ^ 2 := by
  have hs_meas : MeasurableSet ({(w₀, v₀)} : Set (Ω × Ω₁)) := measurableSet_singleton (w₀, v₀)
  have hmeas : IsMeasurableSection (liftFiberSeq (Ω₁ := Ω₁) eK)
      (kroneckerSliceSection w₀ v₀ y) := fun n ↦ by
    have heq : (fun p : Ω × Ω₁ ↦ ⟪liftFiberSeq eK n p, kroneckerSliceSection w₀ v₀ y p⟫_ℂ) =
        Set.indicator {(w₀, v₀)} (fun _ ↦ ⟪eK n w₀, y⟫_ℂ) := by
      ext ⟨w, v⟩
      classical
      by_cases hw : w = w₀
      · subst hw
        by_cases hv : v = v₀
        · subst hv; simp [kroneckerSliceSection]
        · simp [kroneckerSliceSection, hv]
      · simp [kroneckerSliceSection, hw]
    rw [heq]
    exact measurable_const.indicator hs_meas
  have hnorm_eq : (fun p : Ω × Ω₁ ↦ ‖kroneckerSliceSection w₀ v₀ y p‖ ^ 2) =
      Set.indicator {(w₀, v₀)} (fun _ ↦ ‖y‖ ^ 2) := by
    ext ⟨w, v⟩
    classical
    by_cases hw : w = w₀
    · subst hw
      by_cases hv : v = v₀
      · subst hv; simp [kroneckerSliceSection]
      · simp [kroneckerSliceSection, hv]
    · simp [kroneckerSliceSection, hw]
  set ν := (Measure.count : Measure Ω) ⊗ₘ Kernel.const Ω (Measure.count : Measure Ω₁)
  have hν_one : ν {(w₀, v₀)} = 1 := by
    rw [Measure.compProd_apply hs_meas]
    have hslice : (fun w : Ω ↦ Kernel.const Ω (Measure.count : Measure Ω₁) w
        (Prod.mk w ⁻¹' {(w₀, v₀)})) = Set.indicator {w₀} (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext w
      by_cases hw : w = w₀
      · subst hw
        have hpre : Prod.mk w ⁻¹' ({(w, v₀)} : Set (Ω × Ω₁)) = {v₀} := by ext v; simp
        simp [hpre]
      · have hpre : Prod.mk w ⁻¹' ({(w₀, v₀)} : Set (Ω × Ω₁)) = ∅ := by ext v; simp [hw]
        simp [hpre, hw]
    rw [hslice, lintegral_indicator (measurableSet_singleton w₀), setLIntegral_const,
      Measure.count_singleton, mul_one]
  have hint : Integrable (fun p : Ω × Ω₁ ↦ ‖kroneckerSliceSection w₀ v₀ y p‖ ^ 2) ν := by
    rw [hnorm_eq]
    exact (integrableOn_const (by rw [hν_one]; exact ENNReal.one_ne_top)).integrable_indicator
      hs_meas
  refine ⟨⟨hmeas, hint⟩, ?_⟩
  rw [hnorm_eq, integral_indicator_const _ hs_meas, Measure.real_def, hν_one,
    ENNReal.toReal_one, one_smul]

/-- Canonical linear isometric embedding of a single fiber `K w₀` into the counting-measure
ambient space `AmbientL2Space heK Measure.count (Kernel.const Ω Measure.count)` along the
Kronecker-delta slice at `(w₀, v₀)`. -/
def ambientSliceToAmbientL2 [Countable Ω] [MeasurableSingletonClass Ω]
    [Countable Ω₁] [MeasurableSingletonClass Ω₁] {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) (w₀ : Ω) (v₀ : Ω₁) :
    K w₀ →ₗᵢ[ℂ] AmbientL2Space heK (Measure.count : Measure Ω)
      (Kernel.const Ω (Measure.count : Measure Ω₁)) where
  toFun y := DirectIntegralL2.mk (isFundamentalMeasurableSeq_liftFiberSeq heK)
    ((Measure.count : Measure Ω) ⊗ₘ Kernel.const Ω (Measure.count : Measure Ω₁))
    (kroneckerSliceSection w₀ v₀ y)
    (isSquareIntegrableSection_kroneckerSlice heK w₀ v₀ y).1
  map_add' y₁ y₂ := by
    rw [DirectIntegralL2.mk_add]
    refine Quotient.sound (Eventually.of_forall fun (p : Ω × Ω₁) ↦ ?_)
    rcases p with ⟨w, v⟩
    change kroneckerSliceSection w₀ v₀ (y₁ + y₂) (w, v) =
      kroneckerSliceSection w₀ v₀ y₁ (w, v) + kroneckerSliceSection w₀ v₀ y₂ (w, v)
    classical
    by_cases hw : w = w₀
    · subst hw; by_cases hv : v = v₀ <;> simp [kroneckerSliceSection, hv]
    · simp [kroneckerSliceSection, hw]
  map_smul' c y := by
    change DirectIntegralL2.mk _ _ _ _ = c • DirectIntegralL2.mk _ _ _ _
    rw [DirectIntegralL2.mk_smul]
    refine Quotient.sound (Eventually.of_forall fun (p : Ω × Ω₁) ↦ ?_)
    rcases p with ⟨w, v⟩
    change kroneckerSliceSection w₀ v₀ (c • y) (w, v) =
      c • kroneckerSliceSection w₀ v₀ y (w, v)
    classical
    by_cases hw : w = w₀
    · subst hw; by_cases hv : v = v₀ <;> simp [kroneckerSliceSection, hv]
    · simp [kroneckerSliceSection, hw]
  norm_map' y := by
    change ‖DirectIntegralL2.mk _ _ _ _‖ = ‖y‖
    rw [norm_mk, (isSquareIntegrableSection_kroneckerSlice heK w₀ v₀ y).2,
      Real.sqrt_sq (norm_nonneg y)]

omit [∀ w, CompleteSpace (K w)] in
/-- Orthogonal slices `(w₀, v₀) ≠ (w₁, v₁)` in `AmbientL2Space` under counting measures have zero
inner product. -/
theorem inner_ambientSliceToAmbientL2_of_ne [Countable Ω] [MeasurableSingletonClass Ω]
    [Countable Ω₁] [MeasurableSingletonClass Ω₁] {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {w₀ w₁ : Ω} {v₀ v₁ : Ω₁}
    (hne : (w₀, v₀) ≠ (w₁, v₁)) (y₀ : K w₀) (y₁ : K w₁) :
    ⟪ambientSliceToAmbientL2 heK w₀ v₀ y₀, ambientSliceToAmbientL2 heK w₁ v₁ y₁⟫_ℂ = 0 := by
  change ⟪DirectIntegralL2.mk _ _ _ _, DirectIntegralL2.mk _ _ _ _⟫_ℂ = 0
  rw [inner_mk_mk]
  have hzero : (fun p : Ω × Ω₁ ↦
      ⟪kroneckerSliceSection w₀ v₀ y₀ p, kroneckerSliceSection w₁ v₁ y₁ p⟫_ℂ) = 0 := by
    ext ⟨w, v⟩
    classical
    by_cases h0 : w = w₀ ∧ v = v₀
    · rcases h0 with ⟨rfl, rfl⟩
      have h1 : ¬ (w = w₁ ∧ v = v₁) := fun ⟨hw, hv⟩ ↦ hne (Prod.ext hw hv)
      simp [kroneckerSliceSection, h1]
    · simp [kroneckerSliceSection, h0]
  rw [hzero, Pi.zero_def, integral_zero]

/-- Compressing the frame operator of any global `(A_F, B_F)`-Hilbert frame `F` on the discrete
`AmbientL2Space` to the `(w₀, v₀)` fiber yields a self-adjoint invertible operator on `K w₀` with
Loewner bounds `A_F • 1 ≤ S_{w₀, v₀} ≤ B_F • 1`. -/
theorem isUnit_compressedGlobalFrame_of_isHilbertFrame [Countable Ω] [MeasurableSingletonClass Ω]
    [Countable Ω₁] [MeasurableSingletonClass Ω₁] {eK : ℕ → ∀ w : Ω, K w}
    (heK : IsFundamentalMeasurableSeq eK) {ι : Type*}
    {F : ι → AmbientL2Space heK (Measure.count : Measure Ω)
      (Kernel.const Ω (Measure.count : Measure Ω₁))} {A_F B_F : ℝ}
    (hF : InnerProductSpace.IsHilbertFrame ℂ F A_F B_F) (w₀ : Ω) (v₀ : Ω₁) :
    let _ := completeSpace_directIntegralL2 (isFundamentalMeasurableSeq_liftFiberSeq (Ω₁ := Ω₁) heK)
      ((Measure.count : Measure Ω) ⊗ₘ Kernel.const Ω (Measure.count : Measure Ω₁))
    let J := (ambientSliceToAmbientL2 heK w₀ v₀).toContinuousLinearMap
    let S_comp : K w₀ →L[ℂ] K w₀ := J.adjoint.comp ((hF.frameEquiv : _ →L[ℂ] _).comp J)
    IsSelfAdjoint S_comp ∧ A_F • (1 : K w₀ →L[ℂ] K w₀) ≤ S_comp ∧
      S_comp ≤ B_F • (1 : K w₀ →L[ℂ] K w₀) ∧ IsUnit S_comp := by
  intro _ J S_comp
  have hS_sa : IsSelfAdjoint S_comp := by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
    simp only [S_comp, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      InnerProductSpace.IsHilbertFrame.coe_frameEquiv]
    exact hF.isBesselFamily.isSelfAdjoint_frameCLM.isSymmetric (J x) (J y)
  have hre : ∀ x : K w₀, RCLike.re ⟪S_comp x, x⟫_ℂ = ∑' i : ι, ‖⟪F i, J x⟫_ℂ‖ ^ 2 := fun x ↦ by
    simp only [S_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      InnerProductSpace.IsHilbertFrame.coe_frameEquiv]
    exact hF.isBesselFamily.re_inner_frameCLM_self (J x)
  have hJ_norm : ∀ x : K w₀, ‖J x‖ = ‖x‖ := (ambientSliceToAmbientL2 heK w₀ v₀).norm_map
  have hlo : A_F • (1 : K w₀ →L[ℂ] K w₀) ≤ S_comp := by
    rw [ContinuousLinearMap.smul_one_le_iff_re_inner hS_sa]
    intro x
    rw [hre x, ← hJ_norm x]
    exact ((InnerProductSpace.isHilbertFrame_iff.mp hF).2.2 (J x)).2.1
  have hhi : S_comp ≤ B_F • (1 : K w₀ →L[ℂ] K w₀) := by
    rw [ContinuousLinearMap.le_smul_one_iff_re_inner hS_sa]
    intro x
    rw [hre x, ← hJ_norm x]
    exact ((InnerProductSpace.isHilbertFrame_iff.mp hF).2.2 (J x)).2.2
  exact ⟨hS_sa, hlo, hhi,
    ContinuousLinearMap.isUnit_of_smul_one_le_and_le_smul_one
      (InnerProductSpace.isHilbertFrame_iff.mp hF).1
      (InnerProductSpace.isHilbertFrame_iff.mp hF).2.1 hlo hhi⟩

/-- Concrete two-part counterexample for the global relay dual construction:
1. On a `(1, 1)`-continuous relay fusion frame over `Unit × Fin 2` with `V () 0 = ⊤` and
   `V () 1 = ⊥`, `globalDualOp S_FK V Λ () 0 ≠ globalDualOp S_FK V Λ () 1`, so `\widetilde{Λ}`
   genuinely depends on `v` even when `Λ` does not.
2. On `AmbientL2Space` over `Fin 2 × Unit` (`ℂ²`), there exists a `(2, 8)`-Hilbert frame `F` whose
   inverse global frame operator `hF.frameEquiv.symm` maps the `w = 0` fiber outside
   `Set.range (ambientSliceToAmbientL2 heK 0 ())`. -/
theorem counterexample_sec3_1_v_dependence_and_embedding :
    (let eK₁ : ℕ → ∀ _ : Unit, ℂ := fun _ _ ↦ 1
     let W₁ : Unit → ClosedSubmodule ℂ ℂ := fun _ ↦ ⊤
     let V₁ : ∀ _ : Unit, Fin 2 → ClosedSubmodule ℂ ℂ := fun _ v ↦ if v = 0 then ⊤ else ⊥
     let Λ₁ : ∀ _ : Unit, ℂ →L[ℂ] ℂ := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
     let α₁ : Unit → Fin 2 → ℝ := fun _ _ ↦ 1
     let S₁ : ∀ _ : Unit, ℂ ≃L[ℂ] ℂ := fun _ ↦ ContinuousLinearEquiv.refl ℂ ℂ
     IsContinuousRelayFusionFrameWithBounds eK₁ W₁ V₁ Λ₁ α₁ (Measure.dirac ())
       (Kernel.const Unit (Measure.count : Measure (Fin 2))) 1 1 ∧
     globalDualOp S₁ V₁ Λ₁ () 0 ≠ globalDualOp S₁ V₁ Λ₁ () 1) ∧
    (let heK₂ : IsFundamentalMeasurableSeq (fun (_ : ℕ) (_ : Fin 2) ↦ (1 : ℂ)) :=
       isFundamentalMeasurableSeq_const_complex (Fin 2)
     let _ := completeSpace_directIntegralL2 (isFundamentalMeasurableSeq_liftFiberSeq (Ω₁ := Unit)
       heK₂) ((Measure.count : Measure (Fin 2)) ⊗ₘ
         Kernel.const (Fin 2) (Measure.count : Measure Unit))
     let ι₀ := ambientSliceToAmbientL2 heK₂ (0 : Fin 2) ()
     ∃ (F : Fin 2 → AmbientL2Space heK₂ (Measure.count : Measure (Fin 2))
         (Kernel.const (Fin 2) (Measure.count : Measure Unit)))
       (hF : InnerProductSpace.IsHilbertFrame ℂ F 2 8),
       hF.frameEquiv.symm (ι₀ 1) ∉ Set.range ι₀) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    let eK₁ : ℕ → ∀ _ : Unit, ℂ := fun _ _ ↦ 1
    let heK₁ : IsFundamentalMeasurableSeq eK₁ := isFundamentalMeasurableSeq_const_complex Unit
    let V₁ : ∀ _ : Unit, Fin 2 → ClosedSubmodule ℂ ℂ := fun _ v ↦ if v = 0 then ⊤ else ⊥
    have hW₁ : InnerProductSpace.StronglyMeasurableSubspace
        (fun _ : Unit ↦ (⊤ : ClosedSubmodule ℂ ℂ)) := by
      rw [InnerProductSpace.stronglyMeasurableSubspace_iff]
      intro f; exact stronglyMeasurable_const
    have hV₁ : StronglyMeasurableFiberSubspace eK₁ V₁ := by
      rw [stronglyMeasurableFiberSubspace_iff]
      intro m n; exact Measurable.of_discrete
    have hframe : IsContinuousRelayFusionFrameWithBounds eK₁ (fun _ ↦ ⊤) V₁
        (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (fun _ _ ↦ 1) (Measure.dirac ())
        (Kernel.const Unit (Measure.count : Measure (Fin 2))) 1 1 := by
      rw [isContinuousRelayFusionFrameWithBounds_iff_iterated heK₁]
      refine ⟨inferInstance, inferInstance, fun _ _ ↦ Measurable.of_discrete, hW₁, hV₁,
        measurable_const, fun _ _ ↦ zero_lt_one, zero_lt_one, le_rfl, fun f ↦ ?_⟩
      dsimp only
      have hinner_int : ∀ w : Unit, (∫ v : Fin 2, (1 : ℝ) ^ 2 *
          ‖(V₁ w v : Submodule ℂ ℂ).starProjection
            ((ContinuousLinearMap.id ℂ ℂ)
              (((⊤ : ClosedSubmodule ℂ ℂ) : Submodule ℂ ℂ).starProjection f))‖ ^ 2
          ∂Kernel.const Unit (Measure.count : Measure (Fin 2)) w) = ‖f‖ ^ 2 := fun w ↦ by
        rw [Kernel.const_apply, integral_count, Fin.sum_univ_two]
        simp [V₁, Submodule.starProjection_top]
      simp_rw [hinner_int]
      refine ⟨Eventually.of_forall fun _ ↦ Integrable.of_finite, Integrable.of_finite, ?_, ?_⟩ <;>
        simp
    refine ⟨hframe, fun hEq ↦ ?_⟩
    have h10 := DFunLike.congr_fun hEq (1 : ℂ)
    simp [Submodule.starProjection_top] at h10
  · let heK₂ : IsFundamentalMeasurableSeq (fun (_ : ℕ) (_ : Fin 2) ↦ (1 : ℂ)) :=
      isFundamentalMeasurableSeq_const_complex (Fin 2)
    let ν₂ := (Measure.count : Measure (Fin 2)) ⊗ₘ
      Kernel.const (Fin 2) (Measure.count : Measure Unit)
    let _ : CompleteSpace (AmbientL2Space heK₂ (Measure.count : Measure (Fin 2))
        (Kernel.const (Fin 2) (Measure.count : Measure Unit))) :=
      completeSpace_directIntegralL2 (isFundamentalMeasurableSeq_liftFiberSeq (Ω₁ := Unit) heK₂) ν₂
    let ι₀ := ambientSliceToAmbientL2 heK₂ (0 : Fin 2) ()
    let ι₁ := ambientSliceToAmbientL2 heK₂ (1 : Fin 2) ()
    have h00 : ⟪ι₀ 1, ι₀ 1⟫_ℂ = 1 := by rw [ι₀.inner_map_map]; simp
    have h11 : ⟪ι₁ 1, ι₁ 1⟫_ℂ = 1 := by rw [ι₁.inner_map_map]; simp
    have h01 : ⟪ι₀ 1, ι₁ 1⟫_ℂ = 0 :=
      inner_ambientSliceToAmbientL2_of_ne heK₂ (by decide) 1 1
    have h10 : ⟪ι₁ 1, ι₀ 1⟫_ℂ = 0 :=
      inner_ambientSliceToAmbientL2_of_ne heK₂ (by decide) 1 1
    have hdecomp : ∀ u : AmbientL2Space heK₂ (Measure.count : Measure (Fin 2))
        (Kernel.const (Fin 2) (Measure.count : Measure Unit)),
        ‖u‖ ^ 2 = ‖⟪ι₀ 1, u⟫_ℂ‖ ^ 2 + ‖⟪ι₁ 1, u⟫_ℂ‖ ^ 2 := fun u ↦ by
      refine Quotient.inductionOn u fun ⟨s, hs⟩ ↦ ?_
      have hu_eq : DirectIntegralL2.mk (isFundamentalMeasurableSeq_liftFiberSeq heK₂) ν₂ s hs =
          s (0, ()) • ι₀ 1 + s (1, ()) • ι₁ 1 := by
        change DirectIntegralL2.mk _ _ s hs =
          s (0, ()) • DirectIntegralL2.mk _ _ _ _ + s (1, ()) • DirectIntegralL2.mk _ _ _ _
        rw [DirectIntegralL2.mk_smul, DirectIntegralL2.mk_smul, DirectIntegralL2.mk_add]
        refine Quotient.sound (Eventually.of_forall fun ⟨i, u0⟩ ↦ ?_)
        rcases u0 with ⟨⟩
        fin_cases i <;> simp [kroneckerSliceSection]
      change ‖DirectIntegralL2.mk (isFundamentalMeasurableSeq_liftFiberSeq heK₂) ν₂ s hs‖ ^ 2 =
        ‖⟪ι₀ 1, DirectIntegralL2.mk (isFundamentalMeasurableSeq_liftFiberSeq heK₂) ν₂ s hs⟫_ℂ‖ ^ 2 +
        ‖⟪ι₁ 1, DirectIntegralL2.mk (isFundamentalMeasurableSeq_liftFiberSeq heK₂) ν₂ s hs⟫_ℂ‖ ^ 2
      rw [hu_eq]
      have hc0 : ⟪ι₀ 1, s (0, ()) • ι₀ 1 + s (1, ()) • ι₁ 1⟫_ℂ = s (0, ()) := by
        simp [inner_add_right, inner_smul_right, h01]
      have hc1 : ⟪ι₁ 1, s (0, ()) • ι₀ 1 + s (1, ()) • ι₁ 1⟫_ℂ = s (1, ()) := by
        simp [inner_add_right, inner_smul_right, h10]
      rw [hc0, hc1]
      have horth_smul : ⟪s (0, ()) • ι₀ 1, s (1, ()) • ι₁ 1⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, h01, mul_zero, mul_zero]
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_smul,
        norm_smul, norm_smul, ι₀.norm_map, ι₁.norm_map, norm_one, mul_one, mul_one, ← sq, ← sq]
    let F : Fin 2 → AmbientL2Space heK₂ (Measure.count : Measure (Fin 2))
        (Kernel.const (Fin 2) (Measure.count : Measure Unit))
      | 0 => ι₀ 1 + ι₁ 1
      | 1 => (2 : ℂ) • (ι₀ 1 - ι₁ 1)
    have hF : InnerProductSpace.IsHilbertFrame ℂ F 2 8 := by
      rw [InnerProductSpace.isHilbertFrame_iff]
      refine ⟨by norm_num, by norm_num, fun u ↦ ⟨Summable.of_finite, ?_⟩⟩
      rw [tsum_fintype, Fin.sum_univ_two, hdecomp u]
      set a := ⟪ι₀ 1, u⟫_ℂ
      set b := ⟪ι₁ 1, u⟫_ℂ
      have hf0 : ⟪F 0, u⟫_ℂ = a + b := by simp [F, a, b, inner_add_left]
      have hf1 : ‖⟪F 1, u⟫_ℂ‖ ^ 2 = 4 * ‖a - b‖ ^ 2 := by
        simp only [F, inner_smul_left, inner_sub_left, map_ofNat, norm_mul, RCLike.norm_ofNat,
          mul_pow]
        ring
      have hpara : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]
        ring
      rw [hf0, hf1]
      exact ⟨by nlinarith [sq_nonneg ‖a - b‖], by nlinarith [sq_nonneg ‖a + b‖]⟩
    refine ⟨F, hF, ?_⟩
    have hSF0 : hF.frameEquiv (F 0) = (2 : ℂ) • F 0 := by
      refine ext_inner_right ℂ fun u ↦ ?_
      rw [InnerProductSpace.IsHilbertFrame.frameEquiv_apply, hF.isBesselFamily.inner_frameCLM_left,
        lp.inner_eq_tsum, tsum_fintype, Fin.sum_univ_two]
      simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply, RCLike.inner_apply, F,
        inner_add_left, inner_add_right, inner_sub_left, inner_smul_left, h00, h11, h01, h10]
      simp [← RCLike.star_def]
      ring
    have hSF1 : hF.frameEquiv (F 1) = (8 : ℂ) • F 1 := by
      refine ext_inner_right ℂ fun u ↦ ?_
      rw [InnerProductSpace.IsHilbertFrame.frameEquiv_apply, hF.isBesselFamily.inner_frameCLM_left,
        lp.inner_eq_tsum, tsum_fintype, Fin.sum_univ_two]
      simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply, RCLike.inner_apply, F,
        inner_add_left, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h00,
        h11, h01, h10]
      simp [← RCLike.star_def]
      ring
    have hsymm0 : hF.frameEquiv.symm (F 0) = (2⁻¹ : ℂ) • F 0 := by
      apply hF.frameEquiv.injective
      rw [hF.frameEquiv.apply_symm_apply, map_smul, hSF0, smul_smul]
      norm_num
    have hsymm1 : hF.frameEquiv.symm (F 1) = (8⁻¹ : ℂ) • F 1 := by
      apply hF.frameEquiv.injective
      rw [hF.frameEquiv.apply_symm_apply, map_smul, hSF1, smul_smul]
      norm_num
    have hlin : (4 : ℂ) • ι₀ 1 = (2 : ℂ) • F 0 + F 1 := by
      dsimp only [F]
      module
    rintro ⟨y, hy⟩
    have h4 : ⟪ι₁ 1, (4 : ℂ) • hF.frameEquiv.symm (ι₀ 1)⟫_ℂ = 3 / 4 := by
      rw [← map_smul, hlin, map_add, map_smul, hsymm0, hsymm1]
      simp [F, inner_add_right, inner_sub_right, inner_smul_right, h10]
      norm_num
    have h0_rhs : ⟪ι₁ 1, (4 : ℂ) • hF.frameEquiv.symm (ι₀ 1)⟫_ℂ = 0 := by
      rw [← hy, inner_smul_right, inner_ambientSliceToAmbientL2_of_ne heK₂ (by decide) 1 y,
        mul_zero]
    rw [h0_rhs] at h4
    norm_num at h4

end GlobalRelayDual

/-! ### Local Continuous Relay Dual of Continuous Relay Fusion Frames -/

section LocalRelayDual

variable {H Ω Ω₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace ℂ (K w)] [∀ w, CompleteSpace (K w)]

/-- Fiberwise topological linear isomorphism `S_w : K w ≃L[ℂ] K w` induced by a family of local
Hilbert frames `F_loc w` on each fiber `K w`. -/
def localFrameEquiv {ι : Type*} {F_loc : ∀ w : Ω, ι → K w} {C₁ C₂ : Ω → ℝ}
    (hF_frame : ∀ w : Ω, InnerProductSpace.IsHilbertFrame ℂ (F_loc w) (C₁ w) (C₂ w)) (w : Ω) :
    K w ≃L[ℂ] K w :=
  (hF_frame w).frameEquiv

omit [MeasurableSpace Ω] in
/-- Underlying continuous linear map of `localFrameEquiv`. -/
@[simp]
theorem coe_localFrameEquiv {ι : Type*} {F_loc : ∀ w : Ω, ι → K w} {C₁ C₂ : Ω → ℝ}
    (hF_frame : ∀ w : Ω, InnerProductSpace.IsHilbertFrame ℂ (F_loc w) (C₁ w) (C₂ w)) (w : Ω) :
    (localFrameEquiv hF_frame w : K w →L[ℂ] K w) = (hF_frame w).isBesselFamily.frameCLM :=
  (hF_frame w).coe_frameEquiv

omit [MeasurableSpace Ω] in
/-- Pointwise evaluation of `localFrameEquiv`. -/
@[simp, grind =]
theorem localFrameEquiv_apply {ι : Type*} {F_loc : ∀ w : Ω, ι → K w} {C₁ C₂ : Ω → ℝ}
    (hF_frame : ∀ w : Ω, InnerProductSpace.IsHilbertFrame ℂ (F_loc w) (C₁ w) (C₂ w)) (w : Ω)
    (y : K w) :
    localFrameEquiv hF_frame w y = (hF_frame w).isBesselFamily.frameCLM y :=
  DFunLike.congr_fun (coe_localFrameEquiv hF_frame w) y

/-- Local relay dual closed subspaces `\widehat{V}_{w,v} := S_w⁻¹ V_{w,v}` in `K w`. -/
def localDualSubspace {ι : Type*} {F_loc : ∀ w : Ω, ι → K w} {C₁ C₂ : Ω → ℝ}
    (hF_frame : ∀ w : Ω, InnerProductSpace.IsHilbertFrame ℂ (F_loc w) (C₁ w) (C₂ w))
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (w : Ω) (v : Ω₁) : ClosedSubmodule ℂ (K w) :=
  ⟨(V w v : Submodule ℂ (K w)).map ((localFrameEquiv hF_frame w).symm : K w →ₗ[ℂ] K w),
    (localFrameEquiv hF_frame w).symm.isClosed_map (V w v).isClosed'⟩

omit [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
/-- Underlying submodule of `localDualSubspace`. -/
@[simp, grind =]
theorem coe_localDualSubspace {ι : Type*} {F_loc : ∀ w : Ω, ι → K w} {C₁ C₂ : Ω → ℝ}
    (hF_frame : ∀ w : Ω, InnerProductSpace.IsHilbertFrame ℂ (F_loc w) (C₁ w) (C₂ w))
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (w : Ω) (v : Ω₁) :
    (localDualSubspace hF_frame V w v : Submodule ℂ (K w)) =
      (V w v : Submodule ℂ (K w)).map ((localFrameEquiv hF_frame w).symm : K w →ₗ[ℂ] K w) := by
  rfl

/-- Local relay dual operators `\widehat{Λ}_{w,v} := S_w⁻¹ ∘ P_{V_{w,v}} ∘ Λ_w`. -/
def localDualOp {ι : Type*} {F_loc : ∀ w : Ω, ι → K w} {C₁ C₂ : Ω → ℝ}
    (hF_frame : ∀ w : Ω, InnerProductSpace.IsHilbertFrame ℂ (F_loc w) (C₁ w) (C₂ w))
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (Λ : ∀ w : Ω, H →L[ℂ] K w)
    (w : Ω) (v : Ω₁) : H →L[ℂ] K w :=
  ((localFrameEquiv hF_frame w).symm : K w →L[ℂ] K w).comp
    ((V w v : Submodule ℂ (K w)).starProjection.comp (Λ w))

omit [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
/-- Definitional equation for `localDualOp`. -/
theorem localDualOp_def {ι : Type*} {F_loc : ∀ w : Ω, ι → K w} {C₁ C₂ : Ω → ℝ}
    (hF_frame : ∀ w : Ω, InnerProductSpace.IsHilbertFrame ℂ (F_loc w) (C₁ w) (C₂ w))
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (Λ : ∀ w : Ω, H →L[ℂ] K w)
    (w : Ω) (v : Ω₁) :
    localDualOp hF_frame V Λ w v =
      ((localFrameEquiv hF_frame w).symm : K w →L[ℂ] K w).comp
        ((V w v : Submodule ℂ (K w)).starProjection.comp (Λ w)) := by rfl

omit [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
/-- Pointwise evaluation of `localDualOp`. -/
@[simp, grind =]
theorem localDualOp_apply {ι : Type*} {F_loc : ∀ w : Ω, ι → K w} {C₁ C₂ : Ω → ℝ}
    (hF_frame : ∀ w : Ω, InnerProductSpace.IsHilbertFrame ℂ (F_loc w) (C₁ w) (C₂ w))
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (Λ : ∀ w : Ω, H →L[ℂ] K w)
    (w : Ω) (v : Ω₁) (x : H) :
    localDualOp hF_frame V Λ w v x =
      (localFrameEquiv hF_frame w).symm
        ((V w v : Submodule ℂ (K w)).starProjection (Λ w x)) := by rfl

omit [CompleteSpace H] [MeasurableSpace Ω] [MeasurableSpace Ω₁] in
/-- Orthogonal projection onto `localDualSubspace` acts as the identity on the range of
`localDualOp`. -/
theorem starProjection_localDualSubspace_localDualOp_apply {ι : Type*}
    {F_loc : ∀ w : Ω, ι → K w} {C₁ C₂ : Ω → ℝ}
    (hF_frame : ∀ w : Ω, InnerProductSpace.IsHilbertFrame ℂ (F_loc w) (C₁ w) (C₂ w))
    (V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)) (Λ : ∀ w : Ω, H →L[ℂ] K w)
    (w : Ω) (v : Ω₁) (x : H) :
    (localDualSubspace hF_frame V w v : Submodule ℂ (K w)).starProjection
        (localDualOp hF_frame V Λ w v x) =
      localDualOp hF_frame V Λ w v x :=
  starProjection_globalDualSubspace_globalDualOp_apply (localFrameEquiv hF_frame) V Λ w v x

/-- Countable local frame measurability transfers to `eK`-section measurability of
`localFrameEquiv`. -/
theorem isMeasurableSection_localFrameEquiv {ι : Type*} [Countable ι]
    {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {F_loc : ∀ w : Ω, ι → K w} {C₁ C₂ : Ω → ℝ}
    (hF_meas : ∀ (i : ι) (s : ∀ w, K w), IsMeasurableSection eK s →
      Measurable (fun w ↦ ⟪F_loc w i, s w⟫_ℂ))
    (hF_frame : ∀ w : Ω, InnerProductSpace.IsHilbertFrame ℂ (F_loc w) (C₁ w) (C₂ w))
    {s : ∀ w : Ω, K w} (hs : IsMeasurableSection eK s) :
    IsMeasurableSection eK (fun w ↦ localFrameEquiv hF_frame w (s w)) := by
  let _ : Encodable ι := Encodable.ofCountable ι
  intro m
  let term : ℕ → Ω → ℂ := fun k w ↦
    match Encodable.decode₂ ι k with
    | some i => ⟪F_loc w i, s w⟫_ℂ * starRingEnd ℂ ⟪F_loc w i, eK m w⟫_ℂ
    | none => 0
  have hterm_meas : ∀ k : ℕ, Measurable (term k) := fun k ↦ by
    dsimp only [term]
    cases Encodable.decode₂ ι k with
    | none => exact measurable_const
    | some i =>
      exact (hF_meas i s hs).mul
        (continuous_star.measurable.comp (hF_meas i (eK m) (heK.isMeasurableSection_apply m)))
  have hsum_meas : ∀ N : ℕ, Measurable (fun w : Ω ↦ ∑ k ∈ Finset.range N, term k w) :=
    fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦ hterm_meas k
  refine measurable_of_tendsto_metrizable hsum_meas (tendsto_pi_nhds.mpr fun w ↦ ?_)
  have hhas_vec := (hF_frame w).isBesselFamily.hasSum_synthesisCLM
    ((hF_frame w).isBesselFamily.analysisCLM (s w))
  have hhas_sc : HasSum (fun i : ι ↦
      ⟪eK m w, ⟪F_loc w i, s w⟫_ℂ • F_loc w i⟫_ℂ)
      ⟪eK m w, localFrameEquiv hF_frame w (s w)⟫_ℂ := by
    have h0 := (innerSL ℂ (eK m w)).hasSum hhas_vec
    simpa only [innerSL_apply_apply, InnerProductSpace.IsBesselFamily.analysisCLM_apply,
      localFrameEquiv_apply, InnerProductSpace.IsBesselFamily.frameCLM_apply] using h0
  have hhas_nat : HasSum (fun k : ℕ ↦ term k w)
      ⟪eK m w, localFrameEquiv hF_frame w (s w)⟫_ℂ := by
    refine ((Encodable.encode_injective (α := ι)).hasSum_iff ?_).mp ?_
    · intro k hk
      dsimp only [term]
      cases hdec : Encodable.decode₂ ι k with
      | none => rfl
      | some i => exact (hk ⟨i, Encodable.decode₂_eq_some.mp hdec⟩).elim
    · refine hhas_sc.congr_fun fun i ↦ ?_
      simp [term, Encodable.decode₂_encode, inner_smul_right, inner_conj_symm]
  exact hhas_nat.tendsto_sum_nat

omit [MeasurableSpace Ω] in
private lemma localFrameEquiv_loewner_bounds {ι : Type*} {F_loc : ∀ w : Ω, ι → K w}
    {C₁ C₂ : ℝ} (hF_frame : ∀ w : Ω, InnerProductSpace.IsHilbertFrame ℂ (F_loc w) C₁ C₂)
    (w : Ω) :
    C₁ • (1 : K w →L[ℂ] K w) ≤ (localFrameEquiv hF_frame w : K w →L[ℂ] K w) ∧
      (localFrameEquiv hF_frame w : K w →L[ℂ] K w) ≤ C₂ • (1 : K w →L[ℂ] K w) := by
  have hsa : IsSelfAdjoint (localFrameEquiv hF_frame w : K w →L[ℂ] K w) := by
    rw [coe_localFrameEquiv]
    exact (hF_frame w).isBesselFamily.isSelfAdjoint_frameCLM
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.smul_one_le_iff_re_inner hsa]
    intro y
    rw [coe_localFrameEquiv, (hF_frame w).isBesselFamily.re_inner_frameCLM_self]
    exact ((InnerProductSpace.isHilbertFrame_iff.mp (hF_frame w)).2.2 y).2.1
  · rw [ContinuousLinearMap.le_smul_one_iff_re_inner hsa]
    intro y
    rw [coe_localFrameEquiv, (hF_frame w).isBesselFamily.re_inner_frameCLM_self]
    exact ((InnerProductSpace.isHilbertFrame_iff.mp (hF_frame w)).2.2 y).2.2

/-- The local continuous relay dual `(W_w, \widehat{V}_{w,v}, \widehat{Λ}_{w,v}, α_{w,v})` of an
`(A, B)`-continuous relay fusion frame under a countable measurable family of local Hilbert frames
`F_loc` with uniform bounds `0 < C₁ ≤ C₂` is a generalized continuous relay fusion frame with
bounds `(A / C₂ ^ 2, B / C₁ ^ 2)`. -/
theorem localDual_isGenContinuousRelayFusionFrameWithBounds {ι : Type*} [Countable ι]
    {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {A B C₁ C₂ : ℝ} (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B)
    {F_loc : ∀ w : Ω, ι → K w}
    (hF_meas : ∀ (i : ι) (s : ∀ w, K w), IsMeasurableSection eK s →
      Measurable (fun w ↦ ⟪F_loc w i, s w⟫_ℂ))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hF_frame : ∀ w : Ω, InnerProductSpace.IsHilbertFrame ℂ (F_loc w) C₁ C₂) :
    IsGenContinuousRelayFusionFrameWithBounds eK W
      (localDualSubspace (C₁ := fun _ ↦ C₁) (C₂ := fun _ ↦ C₂) hF_frame V)
      (localDualOp (C₁ := fun _ ↦ C₁) (C₂ := fun _ ↦ C₂) hF_frame V Λ)
      α μ κ (A / C₂ ^ 2) (B / C₁ ^ 2) :=
  globalDual_isGenContinuousRelayFusionFrameWithBounds heK hR
    (localFrameEquiv (C₁ := fun _ ↦ C₁) (C₂ := fun _ ↦ C₂) hF_frame)
    (fun _ hs ↦ isMeasurableSection_localFrameEquiv heK hF_meas hF_frame hs)
    hC₁ hC₁₂
    (fun w ↦ (localFrameEquiv_loewner_bounds hF_frame w).1)
    (fun w ↦ (localFrameEquiv_loewner_bounds hF_frame w).2)

/-- Left weak-integral reconstruction identity for the local continuous relay dual:
`f = Ring.inverse S_{\widehat{R}} (S_{\widehat{R}} f)` equals the weak integral of
`α_{w,v}^2 S_{\widehat{R}}⁻¹ π_{W_w} \widehat{Λ}_{w,v}^* \widehat{Λ}_{w,v} π_{W_w} f`. -/
theorem localDual_reconstruction_left {ι : Type*} [Countable ι]
    {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {A B C₁ C₂ : ℝ} (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B)
    {F_loc : ∀ w : Ω, ι → K w}
    (hF_meas : ∀ (i : ι) (s : ∀ w, K w), IsMeasurableSection eK s →
      Measurable (fun w ↦ ⟪F_loc w i, s w⟫_ℂ))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hF_frame : ∀ w : Ω, InnerProductSpace.IsHilbertFrame ℂ (F_loc w) C₁ C₂) (f : H) :
    let hDual := localDual_isGenContinuousRelayFusionFrameWithBounds heK hR hF_meas hC₁ hC₁₂
      hF_frame
    let S_dual := genRelayFrameCLM heK hDual.toBessel
    let Λ_dual := localDualOp (C₁ := fun _ ↦ C₁) (C₂ := fun _ ↦ C₂) hF_frame V Λ
    f = Ring.inverse S_dual (S_dual f) ∧
    InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ)
      (fun p : Ω × Ω₁ ↦ (α p.1 p.2 ^ 2 : ℂ) • Ring.inverse S_dual
        ((W p.1 : Submodule ℂ H).starProjection ((Λ_dual p.1 p.2).adjoint
          (Λ_dual p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))))) ∧
    f = InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ)
      (fun p : Ω × Ω₁ ↦ (α p.1 p.2 ^ 2 : ℂ) • Ring.inverse S_dual
        ((W p.1 : Submodule ℂ H).starProjection ((Λ_dual p.1 p.2).adjoint
          (Λ_dual p.1 p.2 ((W p.1 : Submodule ℂ H).starProjection f))))) :=
  globalDual_reconstruction_left heK hR
    (localFrameEquiv (C₁ := fun _ ↦ C₁) (C₂ := fun _ ↦ C₂) hF_frame)
    (fun _ hs ↦ isMeasurableSection_localFrameEquiv heK hF_meas hF_frame hs)
    hC₁ hC₁₂
    (fun w ↦ (localFrameEquiv_loewner_bounds hF_frame w).1)
    (fun w ↦ (localFrameEquiv_loewner_bounds hF_frame w).2) f

/-- Right weak-integral reconstruction identity for the local continuous relay dual:
`f = S_{\widehat{R}} (Ring.inverse S_{\widehat{R}} f)` equals the weak integral of
`α_{w,v}^2 π_{W_w} \widehat{Λ}_{w,v}^* \widehat{Λ}_{w,v} π_{W_w} S_{\widehat{R}}⁻¹ f`. -/
theorem localDual_reconstruction_right {ι : Type*} [Countable ι]
    {eK : ℕ → ∀ w : Ω, K w} (heK : IsFundamentalMeasurableSeq eK)
    {W : Ω → ClosedSubmodule ℂ H} {V : ∀ w : Ω, Ω₁ → ClosedSubmodule ℂ (K w)}
    {Λ : ∀ w : Ω, H →L[ℂ] K w} {α : Ω → Ω₁ → ℝ} {μ : Measure Ω} {κ : Kernel Ω Ω₁}
    {A B C₁ C₂ : ℝ} (hR : IsContinuousRelayFusionFrameWithBounds eK W V Λ α μ κ A B)
    {F_loc : ∀ w : Ω, ι → K w}
    (hF_meas : ∀ (i : ι) (s : ∀ w, K w), IsMeasurableSection eK s →
      Measurable (fun w ↦ ⟪F_loc w i, s w⟫_ℂ))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂)
    (hF_frame : ∀ w : Ω, InnerProductSpace.IsHilbertFrame ℂ (F_loc w) C₁ C₂) (f : H) :
    let hDual := localDual_isGenContinuousRelayFusionFrameWithBounds heK hR hF_meas hC₁ hC₁₂
      hF_frame
    let S_dual := genRelayFrameCLM heK hDual.toBessel
    let Λ_dual := localDualOp (C₁ := fun _ ↦ C₁) (C₂ := fun _ ↦ C₂) hF_frame V Λ
    f = S_dual (Ring.inverse S_dual f) ∧
    InnerProductSpace.WeaklyIntegrable ℂ (μ ⊗ₘ κ)
      (fun p : Ω × Ω₁ ↦ (α p.1 p.2 ^ 2 : ℂ) • (W p.1 : Submodule ℂ H).starProjection
        ((Λ_dual p.1 p.2).adjoint (Λ_dual p.1 p.2
          ((W p.1 : Submodule ℂ H).starProjection (Ring.inverse S_dual f))))) ∧
    f = InnerProductSpace.weakIntegral ℂ (μ ⊗ₘ κ)
      (fun p : Ω × Ω₁ ↦ (α p.1 p.2 ^ 2 : ℂ) • (W p.1 : Submodule ℂ H).starProjection
        ((Λ_dual p.1 p.2).adjoint (Λ_dual p.1 p.2
          ((W p.1 : Submodule ℂ H).starProjection (Ring.inverse S_dual f))))) :=
  globalDual_reconstruction_right heK hR
    (localFrameEquiv (C₁ := fun _ ↦ C₁) (C₂ := fun _ ↦ C₂) hF_frame)
    (fun _ hs ↦ isMeasurableSection_localFrameEquiv heK hF_meas hF_frame hs)
    hC₁ hC₁₂
    (fun w ↦ (localFrameEquiv_loewner_bounds hF_frame w).1)
    (fun w ↦ (localFrameEquiv_loewner_bounds hF_frame w).2) f

/-- Counterexample showing that pointwise local Hilbert frames without uniform bounds across
`w ∈ Ω` need not produce a continuous relay fusion frame: on `H = ℓ²(ℕ, ℂ)` with `(Ω, μ) =
(ℕ, Measure.count)` and `F_loc n () = (n + 1 : ℂ)`, `(W, V, Λ, α)` is a `(1, 1)`-Parseval
continuous relay fusion frame and every `F_loc n` is an `((n + 1) ^ 2, (n + 1) ^ 2)`-Hilbert frame
on `ℂ` with `⨅ n : ℕ, (‖(localFrameEquiv hF_frame n : ℂ →L[ℂ] ℂ)‖ ^ 2)⁻¹ = 0`, yet the resulting
local relay dual is not a generalized continuous relay fusion frame. -/
theorem counterexample_sec3_2_nonuniform_local_bounds :
    let eK : ℕ → ∀ _ : ℕ, ℂ := fun _ _ ↦ 1
    let W : ℕ → ClosedSubmodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun _ ↦ ⊤
    let V : ∀ _ : ℕ, Unit → ClosedSubmodule ℂ ℂ := fun _ _ ↦ ⊤
    let Λ : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] ℂ :=
      fun n ↦ lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n
    let α : ℕ → Unit → ℝ := fun _ _ ↦ 1
    let F_loc : ∀ _ : ℕ, Unit → ℂ := fun n _ ↦ (n + 1 : ℂ)
    ∃ hF_frame : ∀ n : ℕ,
        InnerProductSpace.IsHilbertFrame ℂ (F_loc n) ((n + 1 : ℝ) ^ 2) ((n + 1 : ℝ) ^ 2),
      IsContinuousRelayFusionFrameWithBounds eK W V Λ α Measure.count
        (Kernel.const ℕ (Measure.dirac ())) 1 1 ∧
      (⨅ n : ℕ, (‖(localFrameEquiv hF_frame n : ℂ →L[ℂ] ℂ)‖ ^ 2)⁻¹) = 0 ∧
      ¬ IsGenContinuousRelayFusionFrame eK W (localDualSubspace hF_frame V)
        (localDualOp hF_frame V Λ) α Measure.count (Kernel.const ℕ (Measure.dirac ())) := by
  intro eK W V Λ α F_loc
  have hΛ_apply : ∀ (n : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2), Λ n f = f n := fun _ _ ↦ rfl
  have hF_frame : ∀ n : ℕ,
      InnerProductSpace.IsHilbertFrame ℂ (F_loc n) ((n + 1 : ℝ) ^ 2) ((n + 1 : ℝ) ^ 2) := by
    intro n
    rw [InnerProductSpace.isHilbertFrame_iff]
    refine ⟨by positivity, le_rfl, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype, Fintype.sum_unique]
    have hnorm : ‖⟪F_loc n (), x⟫_ℂ‖ ^ 2 = (n + 1 : ℝ) ^ 2 * ‖x‖ ^ 2 := by
      have hc : (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
      simp only [F_loc, RCLike.inner_apply, hc, Complex.conj_ofReal, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1), mul_pow]
      ring
    rw [hnorm]
    exact ⟨le_rfl, le_rfl⟩
  refine ⟨hF_frame, ?_, ?_, ?_⟩
  · have heK : IsFundamentalMeasurableSeq eK := isFundamentalMeasurableSeq_const_complex ℕ
    have hW : InnerProductSpace.StronglyMeasurableSubspace W := by
      rw [InnerProductSpace.stronglyMeasurableSubspace_iff]
      intro f; exact StronglyMeasurable.of_discrete
    have hV : StronglyMeasurableFiberSubspace eK V := by
      rw [stronglyMeasurableFiberSubspace_iff]
      intro m n; exact Measurable.of_discrete
    rw [isContinuousRelayFusionFrameWithBounds_iff_iterated heK]
    refine ⟨inferInstance, inferInstance, fun _ _ ↦ Measurable.of_discrete, hW, hV,
      measurable_const, fun _ _ ↦ zero_lt_one, zero_lt_one, le_rfl, fun f ↦ ?_⟩
    dsimp only
    have hinner_int : ∀ n : ℕ, (∫ u : Unit, (α n u) ^ 2 *
        ‖(V n u : Submodule ℂ ℂ).starProjection
          (Λ n ((W n : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).starProjection f))‖ ^ 2
        ∂Kernel.const ℕ (Measure.dirac ()) n) = ‖f n‖ ^ 2 := fun n ↦ by
      simp [α, V, W, Submodule.starProjection_top, hΛ_apply]
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum : Summable (fun n : ℕ ↦ ‖f n‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp f).summable (by rw [h2]; positivity)
    have htsum : (∑' n : ℕ, ‖f n‖ ^ 2) = ‖f‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) f
      rw [h2] at hn
      simpa [Real.rpow_two] using hn.symm
    have hint_outer : Integrable (fun n : ℕ ↦ ‖f n‖ ^ 2) Measure.count :=
      integrable_count_iff.mpr (by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hsum)
    simp_rw [hinner_int]
    refine ⟨Eventually.of_forall fun _ ↦ Integrable.of_finite, hint_outer, ?_, ?_⟩ <;>
      · rw [MeasureTheory.integral_countable hint_outer]
        simp_rw [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
        rw [htsum, one_mul]
  · have hSn_apply : ∀ (n : ℕ) (x : ℂ),
        localFrameEquiv hF_frame n x = ((n + 1 : ℝ) ^ 2 : ℂ) * x := fun n x ↦ by
      refine ext_inner_right ℂ fun z ↦ ?_
      rw [localFrameEquiv_apply, (hF_frame n).isBesselFamily.inner_frameCLM_left,
        lp.inner_eq_tsum, tsum_fintype, Fintype.sum_unique]
      have hc : (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
      simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply, RCLike.inner_apply, F_loc,
        hc, Complex.conj_ofReal, map_mul, map_pow]
      ring
    have hSn_norm : ∀ n : ℕ, ‖(localFrameEquiv hF_frame n : ℂ →L[ℂ] ℂ)‖ = (n + 1 : ℝ) ^ 2 := by
      intro n
      refine le_antisymm
        (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_) ?_
      · change ‖localFrameEquiv hF_frame n x‖ ≤ (n + 1 : ℝ) ^ 2 * ‖x‖
        rw [hSn_apply, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      · have h1 := (localFrameEquiv hF_frame n : ℂ →L[ℂ] ℂ).le_opNorm 1
        change ‖localFrameEquiv hF_frame n 1‖ ≤ _ at h1
        rw [hSn_apply, mul_one, norm_one, mul_one, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)] at h1
        exact h1
    refine le_antisymm ?_ (le_ciInf fun n ↦ by positivity)
    have hinv_tend0 : Tendsto (fun n : ℕ ↦ (‖(localFrameEquiv hF_frame n : ℂ →L[ℂ] ℂ)‖ ^ 2)⁻¹)
        atTop (𝓝 0) := by
      simp_rw [hSn_norm, ← pow_mul]
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _
      simpa [inv_pow] using h1.pow 4
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hinv_tend0 (Eventually.of_forall fun n ↦
      ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ by positivity⟩ n)
  · rw [isGenContinuousRelayFusionFrame_iff]
    rintro ⟨A', B', hDual⟩
    have hA' : 0 < A' := hDual.lower_pos
    have hSn_symm_one : ∀ n : ℕ,
        (localFrameEquiv hF_frame n).symm 1 = (((n + 1 : ℝ) ^ 2)⁻¹ : ℂ) := fun n ↦ by
      apply (localFrameEquiv hF_frame n).injective
      rw [(localFrameEquiv hF_frame n).apply_symm_apply]
      refine ext_inner_right ℂ fun z ↦ ?_
      rw [localFrameEquiv_apply, (hF_frame n).isBesselFamily.inner_frameCLM_left,
        lp.inner_eq_tsum, tsum_fintype, Fintype.sum_unique]
      have hc : (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
      have hne : ((n + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply, RCLike.inner_apply, F_loc,
        hc, Complex.conj_ofReal, map_mul, map_pow, map_inv₀, map_one]
      field_simp [hne]
    have hbound_N : ∀ N : ℕ, A' ≤ ((N + 1 : ℝ) ^ 4)⁻¹ := fun N ↦ by
      let fN : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 N 1
      have hfN_norm : ‖fN‖ = 1 := by simp [fN, lp.norm_single]
      have hlo := hDual.lower_le fN
      rw [hfN_norm, one_pow, mul_one] at hlo
      have hint := hDual.toBessel.integrable fN
      let _ : SFinite (Measure.count : Measure ℕ) := inferInstance
      let _ : IsSFiniteKernel (Kernel.const ℕ (Measure.dirac ())) := inferInstance
      rw [Measure.integral_compProd hint] at hlo
      have hslice : (fun n : ℕ ↦ ∫ u : Unit, α n u ^ 2 *
          ‖(localDualSubspace hF_frame V n u : Submodule ℂ ℂ).starProjection
            (localDualOp hF_frame V Λ n u
              ((W n : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).starProjection fN))‖ ^ 2
          ∂Kernel.const ℕ (Measure.dirac ()) n) =
          Set.indicator {N} (fun _ ↦ ((N + 1 : ℝ) ^ 4)⁻¹) := by
        ext n
        rw [Kernel.const_apply, integral_dirac,
          starProjection_localDualSubspace_localDualOp_apply]
        have hW_top : (W n : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).starProjection fN = fN :=
          DFunLike.congr_fun Submodule.starProjection_top fN
        have hV_top : ∀ z : ℂ, (V n () : Submodule ℂ ℂ).starProjection z = z :=
          fun z ↦ DFunLike.congr_fun Submodule.starProjection_top z
        rw [hW_top, localDualOp_apply, hV_top, hΛ_apply]
        by_cases hn : n = N
        · subst hn
          have hfN_self : fN n = 1 := by simp [fN]
          rw [hfN_self, hSn_symm_one, Set.indicator_of_mem (Set.mem_singleton _)]
          simp only [α, one_pow, one_mul]
          rw [norm_inv, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), inv_pow, ← pow_mul]
        · have hfN_ne : fN n = 0 := by simp [fN, hn]
          rw [hfN_ne, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hn)]
      rw [hslice, integral_indicator_const _ (measurableSet_singleton N), Measure.real_def,
        Measure.count_singleton, ENNReal.toReal_one, one_smul] at hlo
      exact hlo
    have hinv_tend : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) ^ 4)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun N ↦ one_div _
      simpa [inv_pow] using h1.pow 4
    linarith [ge_of_tendsto hinv_tend (Eventually.of_forall hbound_N)]

end LocalRelayDual

end Papers.arxiv_2212_14708
