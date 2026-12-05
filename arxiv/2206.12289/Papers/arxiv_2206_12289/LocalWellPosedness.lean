module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Zagour, "Mathematical modeling of
   multilane vehicular traffic by discrete kinetic theory approach", arXiv:2206.12289 (v1),
   https://arxiv.org/abs/2206.12289, DOI: https://doi.org/10.1142/S0218202523500252. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12289.Operators
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Well-Posedness of the Spatially Homogeneous Cauchy Problem

This module proves local-in-time existence, uniqueness, non-negativity, and mass conservation for
the spatially homogeneous discrete kinetic Cauchy problem (`sn-article.tex`, Eq. `\label{SptialP}`)
via Banach fixed-point theory (`sn-article.tex`, Section 4.1, Lemmas 3–4 and Theorem 1).

## Main declarations

- `mildOp`: the mild integral operator `𝒩(f)(t) = f_0 + ∫_0^t 𝒥(f)(s) ds` (`sn-article.tex`,
  Eq. `\label{MS}`).
- `mildOp_maps_closedBall`: `𝒩` maps the closed ball `B_{X_T}(0, 2 ‖f_0‖_1)` into itself when
  `T C₁ (2 ‖f_0‖_1) ≤ 1/2` (`sn-article.tex`, Lemma 3, line 641).
- `mildOp_contractingWith`: `𝒩` is a strict contraction on `B_{X_T}(0, 2 ‖f_0‖_1)` when
  `T C₁ (4 ‖f_0‖_1) < 1` (`sn-article.tex`, Lemma 4, line 656).
- `IsLocalHomogSolution`: continuously differentiable solution predicate on `[0, T]` for the
  density-clamped spatially homogeneous Cauchy problem.
- `IsRawLocalHomogSolution`: exact unclamped continuously differentiable solution predicate on
  `[0, T]` using `rawHomogCollision` (`sn-article.tex`, Eq. `\label{SptialP}`, line 589).
- `isRawLocalHomogSolution_iff_isLocalHomogSolution`: equivalence between `IsRawLocalHomogSolution`
  and `IsLocalHomogSolution` along trajectories whose lane densities remain in `[0, 1]^L`.
- `local_solution_unique`: uniqueness of solutions on `[0, T]` via Gronwall's inequality.
- `local_solution_mass_conserved`: conservation of total density `∑_{ℓ, i} f_i^ℓ(t) = ρ_0`
  (`sn-article.tex`, Eq. `\label{Mass}`).
- `local_solution_nonneg`: entrywise non-negativity `0 ≤ f_i^ℓ(t)` proved via the integrating-factor
  monotonicity identity (`sn-article.tex`, Eqs. `\label{*}`–`\label{**}`).
- `localTimeHorizon`, `existsUnique_local_solution`, `existsUnique_local_raw_solution`: Theorem 1
  (`sn-article.tex`, line 615), yielding a unique non-negative mass-conserving
  local solution on `[0, T]` (in both clamped and exact unclamped `rawHomogCollision` forms)
  with an explicit uniform horizon `T*(K, ρ_0) > 0`.

## Source correspondence

- `sn-article.tex`, Section 4.1 (Theorem 1 `\label{Therm1}`, lines 615–619)
- `sn-article.tex`, Section 4.1 (Mild formulation `\label{MS}`, Lemma 3,
  Lemma 4, lines 634–665)
- `sn-article.tex`, Section 4.1 (Mass conservation `\label{Mass}` and integrating-factor
  non-negativity `\label{*}`–`\label{**}`, lines 666–680)

## Formalization Notes

See `README.md#formalization-notes` for the `ρ_0 = 0` division guard in `T < 1 / (4 C₁ ‖f_0‖)`
and the missing `exp(-λ(t))` factor in Eq. `\label{**}` (line 677).
-/

@[expose] public section

namespace Papers.arxiv_2206_12289

open Filter Topology MeasureTheory intervalIntegral
open scoped NNReal ENNReal

/-- Mild integral operator `𝒩(f)(t) = f_0 + ∫_0^t 𝒥(f)(s) ds` on `X_T`
(`sn-article.tex`, Eq. `\label{MS}`). -/
noncomputable def mildOp {L n : ℕ} (K : HomogeneousKernel L n) {T : ℝ} (hT : 0 ≤ T)
    (f₀ : StateSpace L n) (f : PathSpace L n T) : PathSpace L n T :=
  ContinuousMap.const (Set.Icc (0 : ℝ) T) f₀ + integralOp K hT f

lemma mildOp_apply {L n : ℕ} (K : HomogeneousKernel L n) {T : ℝ} (hT : 0 ≤ T)
    (f₀ : StateSpace L n) (f : PathSpace L n T) (t : Set.Icc (0 : ℝ) T) :
    mildOp K hT f₀ f t = f₀ + integralOp K hT f t :=
  rfl

private lemma const_path_norm_le {L n : ℕ} {T : ℝ} (hT : 0 ≤ T) (f₀ : StateSpace L n) :
    ‖ContinuousMap.const (Set.Icc (0 : ℝ) T) f₀‖ ≤ ‖f₀‖ := by
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, Set.left_mem_Icc.mpr hT⟩⟩
  rw [ContinuousMap.norm_le _ (norm_nonneg f₀)]
  intro _
  exact le_rfl

/-- Lemma 3 (`sn-article.tex`, line 641): `𝒩` maps the closed ball
`B_{X_T}(0, 2 ‖f_0‖_1)` into itself whenever `T C₁ (2 ‖f_0‖_1) ≤ 1 / 2`. -/
theorem mildOp_maps_closedBall {L n : ℕ} (K : HomogeneousKernel L n) {T : ℝ} (hT : 0 ≤ T)
    (f₀ : StateSpace L n)
    (hstep : T * collisionConst L n K (2 * ‖f₀‖) * (2 * ‖f₀‖) ≤ 1 / 2)
    {f : PathSpace L n T} (hf : f ∈ Metric.closedBall (0 : PathSpace L n T) (2 * ‖f₀‖)) :
    mildOp K hT f₀ f ∈ Metric.closedBall (0 : PathSpace L n T) (2 * ‖f₀‖) := by
  rw [Metric.mem_closedBall, dist_zero_right] at hf ⊢
  let R := 2 * ‖f₀‖
  let C₁ := collisionConst L n K R
  have hC₁ : 0 ≤ C₁ := (collisionConst_pos L n K R).le
  have hR : 0 ≤ R := by positivity
  calc ‖mildOp K hT f₀ f‖
      ≤ ‖ContinuousMap.const (Set.Icc (0 : ℝ) T) f₀‖ + ‖integralOp K hT f‖ := norm_add_le _ _
    _ ≤ ‖f₀‖ + (T * C₁) * ‖f‖ ^ 2 :=
        add_le_add (const_path_norm_le hT f₀) (integralOp_norm_le K hT R f)
    _ ≤ ‖f₀‖ + (T * C₁) * R ^ 2 := by
        gcongr
    _ = ‖f₀‖ + (T * C₁ * R) * R := by ring
    _ ≤ ‖f₀‖ + (1 / 2 : ℝ) * R := by
        gcongr
    _ = 2 * ‖f₀‖ := by simp [R]; ring

/-- Lemma 4 (`sn-article.tex`, line 656): `𝒩` is a strict contraction on the
closed ball `B_{X_T}(0, 2 ‖f_0‖_1)` whenever `T C₁ (4 ‖f_0‖_1) < 1`. -/
theorem mildOp_contractingWith {L n : ℕ} (K : HomogeneousKernel L n) {T : ℝ} (hT : 0 ≤ T)
    (f₀ : StateSpace L n)
    (hstep : T * collisionConst L n K (2 * ‖f₀‖) * (4 * ‖f₀‖) < 1) :
    ContractingWith
      ⟨T * collisionConst L n K (2 * ‖f₀‖) * (4 * ‖f₀‖), by
        have hC := (collisionConst_pos L n K (2 * ‖f₀‖)).le
        positivity⟩
      (fun f : Metric.closedBall (0 : PathSpace L n T) (2 * ‖f₀‖) ↦
        (⟨mildOp K hT f₀ f.1, mildOp_maps_closedBall K hT f₀ (by linarith) f.2⟩ :
          Metric.closedBall (0 : PathSpace L n T) (2 * ‖f₀‖))) := by
  refine ⟨Subtype.mk_lt_mk.mpr hstep, fun f g ↦ ?_⟩
  rw [edist_dist, edist_dist]
  have hdist_nonneg : 0 ≤ dist (f : PathSpace L n T) (g : PathSpace L n T) := dist_nonneg
  have hconst_nonneg : 0 ≤ T * collisionConst L n K (2 * ‖f₀‖) * (4 * ‖f₀‖) := by
    have hC := (collisionConst_pos L n K (2 * ‖f₀‖)).le
    positivity
  let k : ℝ≥0 := ⟨T * collisionConst L n K (2 * ‖f₀‖) * (4 * ‖f₀‖), hconst_nonneg⟩
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := k.2
  change ENNReal.ofReal (dist (mildOp K hT f₀ f.1) (mildOp K hT f₀ g.1)) ≤
    (k : ℝ≥0∞) * ENNReal.ofReal (dist f.1 g.1)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hk0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hf : ‖(f : PathSpace L n T)‖ ≤ 2 * ‖f₀‖ := by
    rw [← dist_zero_right]; exact Metric.mem_closedBall.mp f.2
  have hg : ‖(g : PathSpace L n T)‖ ≤ 2 * ‖f₀‖ := by
    rw [← dist_zero_right]; exact Metric.mem_closedBall.mp g.2
  have hC := (collisionConst_pos L n K (2 * ‖f₀‖)).le
  calc dist (mildOp K hT f₀ f.1) (mildOp K hT f₀ g.1)
      = ‖mildOp K hT f₀ f.1 - mildOp K hT f₀ g.1‖ := dist_eq_norm _ _
    _ = ‖integralOp K hT f.1 - integralOp K hT g.1‖ := by
        congr 1
        simp only [mildOp]
        abel
    _ ≤ (T * collisionConst L n K (2 * ‖f₀‖)) * (‖f.1‖ + ‖g.1‖) * ‖f.1 - g.1‖ :=
        integralOp_sub_norm_le K hT hf hg
    _ ≤ (T * collisionConst L n K (2 * ‖f₀‖)) * (4 * ‖f₀‖) * ‖f.1 - g.1‖ := by
        have hsum : ‖f.1‖ + ‖g.1‖ ≤ 4 * ‖f₀‖ := by linarith
        gcongr
    _ = (k : ℝ) * dist f.1 g.1 := by
        rw [dist_eq_norm]
        rfl

/-- Local continuously differentiable solution predicate on `[0, T]` for the spatially
homogeneous Cauchy problem (`sn-article.tex`, Eq. `\label{SptialP}`). -/
def IsLocalHomogSolution {L n : ℕ} (K : HomogeneousKernel L n) (T : ℝ)
    (f₀ : StateSpace L n) (f : ℝ → StateSpace L n) : Prop :=
  f 0 = f₀ ∧
  ContinuousOn f (Set.Icc 0 T) ∧
  ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (homogCollision K (f t)) (Set.Icc 0 T) t

/-- Exact unclamped local continuously differentiable solution predicate on `[0, T]` for the
spatially homogeneous Cauchy problem (`sn-article.tex`, Eq. `\label{SptialP}`, line 589). -/
def IsRawLocalHomogSolution {L n : ℕ} (K : HomogeneousKernel L n) (T : ℝ)
    (f₀ : StateSpace L n) (f : ℝ → StateSpace L n) : Prop :=
  f 0 = f₀ ∧
  ContinuousOn f (Set.Icc 0 T) ∧
  ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (rawHomogCollision K (f t)) (Set.Icc 0 T) t

/-- On trajectories whose lane densities remain in `[0, 1]^L` throughout `[0, T]`, exact unclamped
solutions (`IsRawLocalHomogSolution`) coincide with clamped solutions (`IsLocalHomogSolution`). -/
theorem isRawLocalHomogSolution_iff_isLocalHomogSolution {L n : ℕ} (K : HomogeneousKernel L n)
    {T : ℝ} {f₀ : StateSpace L n} {f : ℝ → StateSpace L n}
    (hphys : ∀ t ∈ Set.Icc 0 T, ∀ q : Fin L, 0 ≤ laneDensity (f t) q ∧ laneDensity (f t) q ≤ 1) :
    IsRawLocalHomogSolution K T f₀ f ↔ IsLocalHomogSolution K T f₀ f := by
  simp only [IsRawLocalHomogSolution, IsLocalHomogSolution]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  rw [homogCollision_eq_rawHomogCollision K (hphys t ht)]

/-- Every fixed point of the mild operator `𝒩` yields a local classical solution on `[0, T]`. -/
lemma isLocalHomogSolution_of_mild_fixedPt {L n : ℕ} (K : HomogeneousKernel L n)
    {T : ℝ} (hT : 0 ≤ T) (f₀ : StateSpace L n) {f : PathSpace L n T}
    (hfix : mildOp K hT f₀ f = f) :
    IsLocalHomogSolution K T f₀ (extendOnIcc hT f) := by
  have h0 : extendOnIcc hT f 0 = f₀ := by
    rw [extendOnIcc_of_mem hT f (Set.left_mem_Icc.mpr hT), ← hfix, mildOp_apply,
      integralOp_zero, add_zero]
  have hcont : Continuous fun s : ℝ ↦ homogCollision K (extendOnIcc hT f s) :=
    (homogCollision_continuous K).comp (extendOnIcc_continuous hT f)
  refine ⟨h0, (extendOnIcc_continuous hT f).continuousOn, fun t ht ↦ ?_⟩
  have hderiv : HasDerivAt
      (fun u : ℝ ↦ f₀ + ∫ s in (0 : ℝ)..u, homogCollision K (extendOnIcc hT f s))
      (homogCollision K (extendOnIcc hT f t)) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
      hcont.continuousAt).const_add f₀
  have hagree : ∀ u ∈ Set.Icc 0 T,
      extendOnIcc hT f u = f₀ + ∫ s in (0 : ℝ)..u, homogCollision K (extendOnIcc hT f s) := by
    intro u hu
    rw [extendOnIcc_of_mem hT f hu]
    exact (congrArg (fun g : PathSpace L n T ↦ g ⟨u, hu⟩) hfix).symm
  exact hderiv.hasDerivWithinAt.congr hagree (hagree t ht)

/-- Uniqueness of local solutions on `[0, T]` via Gronwall's inequality. -/
theorem local_solution_unique {L n : ℕ} (K : HomogeneousKernel L n) {T : ℝ}
    (f₀ : StateSpace L n) {f₁ f₂ : ℝ → StateSpace L n}
    (hf₁ : IsLocalHomogSolution K T f₀ f₁) (hf₂ : IsLocalHomogSolution K T f₀ f₂) :
    ∀ t ∈ Set.Icc 0 T, f₁ t = f₂ t := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₁.2.1
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₂.2.1
  let R := max (max M₁ M₂) 0
  have hR0 : 0 ≤ R := le_max_right _ _
  let Lgron := collisionConst L n K R * (2 * R)
  have hLgron : 0 ≤ Lgron := mul_nonneg (collisionConst_pos L n K R).le (by positivity)
  have hdiff_cont : ContinuousOn (fun t ↦ f₁ t - f₂ t) (Set.Icc 0 T) :=
    hf₁.2.1.sub hf₂.2.1
  have hdiff_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt (fun u ↦ f₁ u - f₂ u)
        (homogCollision K (f₁ t) - homogCollision K (f₂ t)) (Set.Ici t) t := by
    intro t ht
    have hsub_nhds : Set.Icc 0 T ∈ 𝓝[Set.Ici t] t := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Iio T, isOpen_Iio, ht.2, fun x hx ↦ ⟨ht.1.trans hx.2, hx.1.le⟩⟩
    exact ((hf₁.2.2 t ⟨ht.1, ht.2.le⟩).sub
      (hf₂.2.2 t ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin hsub_nhds
  have hdiff_bound : ∀ t ∈ Set.Ico 0 T,
      ‖homogCollision K (f₁ t) - homogCollision K (f₂ t)‖ ≤ Lgron * ‖f₁ t - f₂ t‖ := by
    intro t ht
    have htIcc : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.le⟩
    have hf₁R : ‖f₁ t‖ ≤ R := (hM₁ t htIcc).trans ((le_max_left M₁ M₂).trans (le_max_left _ 0))
    have hf₂R : ‖f₂ t‖ ≤ R := (hM₂ t htIcc).trans ((le_max_right M₁ M₂).trans (le_max_left _ 0))
    calc ‖homogCollision K (f₁ t) - homogCollision K (f₂ t)‖
        ≤ collisionConst L n K R * (‖f₁ t‖ + ‖f₂ t‖) * ‖f₁ t - f₂ t‖ :=
          homogCollision_sub_norm_le K hf₁R hf₂R
      _ ≤ Lgron * ‖f₁ t - f₂ t‖ := by
          unfold Lgron
          have hsum : ‖f₁ t‖ + ‖f₂ t‖ ≤ 2 * R := by linarith
          have hC := (collisionConst_pos L n K R).le
          gcongr
  have h0 : ‖f₁ 0 - f₂ 0‖ ≤ 0 := by
    simp [hf₁.1, hf₂.1]
  intro t ht
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hdiff_cont hdiff_deriv h0
    (fun x hx ↦ (hdiff_bound x hx).trans (le_add_of_nonneg_right le_rfl)) t ht
  rw [gronwallBound_ε0_δ0] at hgron
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgron)

private noncomputable def coordCLM {L n : ℕ} (p : Fin L × Fin n) : StateSpace L n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L × Fin n ↦ ℝ) p).comp
    (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin L × Fin n ↦ ℝ)).toContinuousLinearMap

/-- Conservation of total mass `∑_{ℓ, i} f_i^ℓ(t) = ∑_{ℓ, i} f_{i,0}^ℓ` along any local
solution (`sn-article.tex`, Eq. `\label{Mass}`). -/
theorem local_solution_mass_conserved {L n : ℕ} (K : HomogeneousKernel L n) {T : ℝ}
    (f₀ : StateSpace L n) {f : ℝ → StateSpace L n}
    (hf : IsLocalHomogSolution K T f₀ f) :
    ∀ t ∈ Set.Icc 0 T,
      ∑ ℓ : Fin L, ∑ i : Fin n, f t (ℓ, i) = ∑ ℓ : Fin L, ∑ i : Fin n, f₀ (ℓ, i) := by
  let mass : ℝ → ℝ := fun t ↦ ∑ ℓ : Fin L, ∑ i : Fin n, f t (ℓ, i)
  have hcont : ContinuousOn mass (Set.Icc 0 T) := by
    change ContinuousOn (fun t ↦ ∑ ℓ : Fin L, ∑ i : Fin n, f t (ℓ, i)) (Set.Icc 0 T)
    refine Finset.induction_on Finset.univ (by simp [continuousOn_const]) fun ℓ _ hℓ ih ↦ ?_
    simp_rw [Finset.sum_insert hℓ]
    refine ContinuousOn.add ?_ ih
    refine Finset.induction_on Finset.univ (by simp [continuousOn_const]) fun i _ hi ihi ↦ ?_
    simp_rw [Finset.sum_insert hi]
    exact ((PiLp.continuous_apply 1 _ (ℓ, i)).comp_continuousOn hf.2.1).add ihi
  have hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt mass 0 t := by
    intro t ht
    have hnhds : Set.Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hcomp : ∀ (ℓ : Fin L) (i : Fin n),
        HasDerivAt (fun u ↦ f u (ℓ, i)) (homogCollision K (f t) (ℓ, i)) t := fun ℓ i ↦
      (coordCLM (ℓ, i)).hasFDerivAt.comp_hasDerivAt t
        ((hf.2.2 t (Set.Ioo_subset_Icc_self ht)).hasDerivAt hnhds)
    have hsum : HasDerivAt mass (∑ ℓ : Fin L, ∑ i : Fin n, homogCollision K (f t) (ℓ, i)) t := by
      have hs := HasDerivAt.sum (u := Finset.univ) fun ℓ _ ↦
        HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hcomp ℓ i
      have heq : (∑ ℓ : Fin L, ∑ i : Fin n, fun u ↦ f u (ℓ, i)) = mass := by
        ext u
        simp only [mass, Finset.sum_apply]
      rwa [heq] at hs
    rwa [homogCollision_sum_eq_zero] at hsum
  have hmono1 : MonotoneOn mass (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hcont
      (fun x hx ↦ (hderiv x (by rwa [interior_Icc] at hx)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
  have hmono2 : MonotoneOn (fun x ↦ -mass x) (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hcont.neg
      (fun x hx ↦ (hderiv x (by rwa [interior_Icc] at hx)).neg.hasDerivWithinAt)
      (fun _ _ ↦ by simp)
  intro t ht
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr (ht.1.trans ht.2)
  have hle : mass 0 ≤ mass t := hmono1 h0 ht ht.1
  have hge : -mass 0 ≤ -mass t := hmono2 h0 ht ht.1
  have heq : mass t = mass 0 := by linarith
  simpa [mass, hf.1] using heq

/-- Positive-part projection `f ↦ (max 0 (f p))_p` used to establish entrywise non-negativity via
the integrating-factor differential inequality (`sn-article.tex`, Eqs. `\label{*}`–`\label{**}`). -/
private def posPart {L n : ℕ} (f : StateSpace L n) : StateSpace L n :=
  WithLp.toLp 1 fun p ↦ max 0 (f p)

private lemma posPart_nonneg {L n : ℕ} (f : StateSpace L n) : IsNonneg (posPart f) :=
  fun ℓ i ↦ le_max_left 0 (f (ℓ, i))

private lemma posPart_eq_self {L n : ℕ} {f : StateSpace L n} (hf : IsNonneg f) :
    posPart f = f := by
  ext ⟨ℓ, i⟩
  exact max_eq_right (hf ℓ i)

private lemma posPart_norm_le {L n : ℕ} (f : StateSpace L n) : ‖posPart f‖ ≤ ‖f‖ := by
  rw [stateSpace_norm_eq_sum, stateSpace_norm_eq_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  change |max 0 (f (ℓ, i))| ≤ |f (ℓ, i)|
  rcases le_total 0 (f (ℓ, i)) with h | h
  · rw [max_eq_right h, abs_of_nonneg h]
  · rw [max_eq_left h, abs_zero]
    exact abs_nonneg _

private lemma posPart_sub_norm_le {L n : ℕ} (f g : StateSpace L n) :
    ‖posPart f - posPart g‖ ≤ ‖f - g‖ := by
  rw [stateSpace_norm_eq_sum, stateSpace_norm_eq_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  change |max 0 (f (ℓ, i)) - max 0 (g (ℓ, i))| ≤ |f (ℓ, i) - g (ℓ, i)|
  rw [abs_sub_le_iff]
  rcases le_total 0 (f (ℓ, i)) with hf | hf <;> rcases le_total 0 (g (ℓ, i)) with hg | hg <;>
    simp only [max_eq_left, max_eq_right, *] <;>
    constructor <;>
    linarith [le_abs_self (f (ℓ, i) - g (ℓ, i)), neg_le_abs (f (ℓ, i) - g (ℓ, i))]

private def homogCollisionPos {L n : ℕ} (K : HomogeneousKernel L n) (f : StateSpace L n) :
    StateSpace L n :=
  homogGain K (posPart f) -
    WithLp.toLp 1 fun p : Fin L × Fin n ↦ homogLossRate K (posPart f) p.1 * f p

private lemma homogCollisionPos_eq_of_nonneg {L n : ℕ} (K : HomogeneousKernel L n)
    {f : StateSpace L n} (hf : IsNonneg f) :
    homogCollisionPos K f = homogCollision K f := by
  unfold homogCollisionPos
  rw [homogCollision_def, posPart_eq_self hf]
  rfl

private lemma sum_lane_abs_sq_le_norm_sq {L n : ℕ} (f : StateSpace L n) :
    ∑ ℓ : Fin L, (∑ h : Fin n, |f (ℓ, h)|) * (∑ i : Fin n, |f (ℓ, i)|) ≤ ‖f‖ ^ 2 := by
  rw [stateSpace_norm_eq_sum, sq]
  calc ∑ ℓ : Fin L, (∑ h : Fin n, |f (ℓ, h)|) * (∑ i : Fin n, |f (ℓ, i)|)
      ≤ ∑ ℓ : Fin L, (∑ h : Fin n, |f (ℓ, h)|) * (∑ m : Fin L, ∑ i : Fin n, |f (m, i)|) := by
        refine Finset.sum_le_sum fun ℓ _ ↦
          mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        exact Finset.single_le_sum (f := fun m : Fin L ↦ ∑ i : Fin n, |f (m, i)|)
          (fun m _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ℓ)
    _ = (∑ ℓ : Fin L, ∑ h : Fin n, |f (ℓ, h)|) * (∑ m : Fin L, ∑ i : Fin n, |f (m, i)|) :=
        (Finset.sum_mul _ _ _).symm

private lemma homogCollisionPos_norm_le {L n : ℕ} (K : HomogeneousKernel L n) (R : ℝ)
    (f : StateSpace L n) :
    ‖homogCollisionPos K f‖ ≤ collisionConst L n K R * ‖f‖ ^ 2 := by
  have h2e : 2 * K.encounter_bound ≤ collisionConst L n K R := by
    rw [collisionConst_def]
    have ha := K.encounter_lip_nonneg
    have hb := K.encounter_bound_pos.le
    have hc := K.table_lip_nonneg
    have hnonneg : 0 ≤ (2 * K.encounter_lip +
        (L : ℝ) ^ 2 * (n : ℝ) * K.encounter_bound * K.table_lip) * max R 0 := by positivity
    linarith
  have hgain : ‖homogGain K (posPart f)‖ ≤ K.encounter_bound * ‖f‖ ^ 2 := by
    calc ‖homogGain K (posPart f)‖ ≤ K.encounter_bound * ‖posPart f‖ ^ 2 :=
          homogGain_norm_le K (posPart f)
      _ ≤ K.encounter_bound * ‖f‖ ^ 2 := by
          have h1 := posPart_norm_le f
          have h2 := K.encounter_bound_pos.le
          gcongr
  have hloss : ‖WithLp.toLp 1 fun p : Fin L × Fin n ↦
      homogLossRate K (posPart f) p.1 * f p‖ ≤ K.encounter_bound * ‖f‖ ^ 2 := by
    rw [stateSpace_norm_eq_sum]
    have hρ := clampedDensityProfile_mem_Icc (posPart f)
    calc ∑ ℓ : Fin L, ∑ i : Fin n, |homogLossRate K (posPart f) ℓ * f (ℓ, i)|
        = ∑ ℓ : Fin L, K.encounter ℓ (clampedDensityProfile (posPart f) ℓ) *
            |laneDensity (posPart f) ℓ| * ∑ i : Fin n, |f (ℓ, i)| := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          simp_rw [homogLossRate_def, abs_mul,
            abs_of_pos (K.encounter_pos ℓ _ (hρ ℓ).1 (hρ ℓ).2), ← Finset.mul_sum]
      _ ≤ ∑ ℓ : Fin L, K.encounter_bound *
            ((∑ h : Fin n, |f (ℓ, h)|) * (∑ i : Fin n, |f (ℓ, i)|)) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          have h1 : K.encounter ℓ (clampedDensityProfile (posPart f) ℓ) *
              |laneDensity (posPart f) ℓ| ≤ K.encounter_bound * ∑ h : Fin n, |f (ℓ, h)| := by
            have hd : |laneDensity (posPart f) ℓ| ≤ ∑ h : Fin n, |f (ℓ, h)| := by
              calc |laneDensity (posPart f) ℓ|
                  ≤ ∑ h : Fin n, |posPart f (ℓ, h)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ h : Fin n, |f (ℓ, h)| := by
                    refine Finset.sum_le_sum fun h _ ↦ ?_
                    change |max 0 (f (ℓ, h))| ≤ |f (ℓ, h)|
                    rcases le_total 0 (f (ℓ, h)) with hh | hh
                    · rw [max_eq_right hh, abs_of_nonneg hh]
                    · rw [max_eq_left hh, abs_zero]; exact abs_nonneg _
            exact mul_le_mul (K.encounter_le ℓ _ (hρ ℓ).1 (hρ ℓ).2) hd (abs_nonneg _)
              K.encounter_bound_pos.le
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
      _ = K.encounter_bound *
            ∑ ℓ : Fin L, (∑ h : Fin n, |f (ℓ, h)|) * (∑ i : Fin n, |f (ℓ, i)|) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ K.encounter_bound * ‖f‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_lane_abs_sq_le_norm_sq f) K.encounter_bound_pos.le
  calc ‖homogCollisionPos K f‖
      ≤ ‖homogGain K (posPart f)‖ +
          ‖WithLp.toLp 1 fun p : Fin L × Fin n ↦ homogLossRate K (posPart f) p.1 * f p‖ :=
        norm_sub_le _ _
    _ ≤ K.encounter_bound * ‖f‖ ^ 2 + K.encounter_bound * ‖f‖ ^ 2 := add_le_add hgain hloss
    _ = (2 * K.encounter_bound) * ‖f‖ ^ 2 := by ring
    _ ≤ collisionConst L n K R * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right h2e (sq_nonneg _)

private lemma homogCollisionPos_sub_norm_le {L n : ℕ} (K : HomogeneousKernel L n) {R : ℝ}
    {f g : StateSpace L n} (hf : ‖f‖ ≤ R) (hg : ‖g‖ ≤ R) :
    ‖homogCollisionPos K f - homogCollisionPos K g‖ ≤
      collisionConst L n K R * (‖f‖ + ‖g‖) * ‖f - g‖ := by
  have hR : max R 0 = R := max_eq_left ((norm_nonneg f).trans hf)
  have hKpos := K.encounter_bound_pos.le
  have hKlip := K.encounter_lip_nonneg
  have hpfR : ‖posPart f‖ ≤ R := (posPart_norm_le f).trans hf
  have hpgR : ‖posPart g‖ ≤ R := (posPart_norm_le g).trans hg
  have hgain : ‖homogGain K (posPart f) - homogGain K (posPart g)‖ ≤
      (K.encounter_lip + (L : ℝ) ^ 2 * (n : ℝ) * K.encounter_bound * K.table_lip) *
        R * (‖f‖ + ‖g‖) * ‖f - g‖ +
      K.encounter_bound * (‖f‖ + ‖g‖) * ‖f - g‖ := by
    have h1 := homogGain_sub_norm_le K hpfR hpgR
    rw [hR] at h1
    have hsum : ‖posPart f‖ + ‖posPart g‖ ≤ ‖f‖ + ‖g‖ :=
      add_le_add (posPart_norm_le f) (posPart_norm_le g)
    have hsub := posPart_sub_norm_le f g
    have hTlip := K.table_lip_nonneg
    have hR0 : 0 ≤ R := (norm_nonneg f).trans hf
    calc ‖homogGain K (posPart f) - homogGain K (posPart g)‖
        ≤ (K.encounter_lip + (L : ℝ) ^ 2 * (n : ℝ) * K.encounter_bound * K.table_lip) *
            R * (‖posPart f‖ + ‖posPart g‖) * ‖posPart f - posPart g‖ +
          K.encounter_bound * (‖posPart f‖ + ‖posPart g‖) * ‖posPart f - posPart g‖ := h1
      _ ≤ (K.encounter_lip + (L : ℝ) ^ 2 * (n : ℝ) * K.encounter_bound * K.table_lip) *
            R * (‖f‖ + ‖g‖) * ‖f - g‖ +
          K.encounter_bound * (‖f‖ + ‖g‖) * ‖f - g‖ := by gcongr
  let Lf : StateSpace L n := WithLp.toLp 1 fun p ↦ homogLossRate K (posPart f) p.1 * f p
  let Lg : StateSpace L n := WithLp.toLp 1 fun p ↦ homogLossRate K (posPart g) p.1 * g p
  have hloss : ‖Lf - Lg‖ ≤ (K.encounter_lip * R + K.encounter_bound) * (‖f‖ + ‖g‖) * ‖f - g‖ := by
    rw [stateSpace_norm_eq_sum]
    have hρf := clampedDensityProfile_mem_Icc (posPart f)
    have hρg := clampedDensityProfile_mem_Icc (posPart g)
    calc ∑ ℓ : Fin L, ∑ i : Fin n, |(Lf - Lg) (ℓ, i)|
        ≤ ∑ ℓ : Fin L, ∑ i : Fin n,
            (K.encounter_lip * ‖f - g‖ * (∑ h : Fin n, |f (ℓ, h)|) * |f (ℓ, i)| +
            K.encounter_bound * ‖f - g‖ * |f (ℓ, i)| +
            K.encounter_bound * ‖g‖ * |f (ℓ, i) - g (ℓ, i)|) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          change |homogLossRate K (posPart f) ℓ * f (ℓ, i) -
            homogLossRate K (posPart g) ℓ * g (ℓ, i)| ≤ _
          simp only [homogLossRate_def]
          set ηf := K.encounter ℓ (clampedDensityProfile (posPart f) ℓ)
          set ηg := K.encounter ℓ (clampedDensityProfile (posPart g) ℓ)
          have hηg_pos : 0 ≤ ηg := (K.encounter_pos ℓ _ (hρg ℓ).1 (hρg ℓ).2).le
          have hid : ηf * laneDensity (posPart f) ℓ * f (ℓ, i) -
              ηg * laneDensity (posPart g) ℓ * g (ℓ, i) =
              (ηf - ηg) * laneDensity (posPart f) ℓ * f (ℓ, i) +
              ηg * (laneDensity (posPart f) ℓ - laneDensity (posPart g) ℓ) * f (ℓ, i) +
              ηg * laneDensity (posPart g) ℓ * (f (ℓ, i) - g (ℓ, i)) := by ring
          rw [hid]
          have htri : |(ηf - ηg) * laneDensity (posPart f) ℓ * f (ℓ, i) +
              ηg * (laneDensity (posPart f) ℓ - laneDensity (posPart g) ℓ) * f (ℓ, i) +
              ηg * laneDensity (posPart g) ℓ * (f (ℓ, i) - g (ℓ, i))| ≤
              |ηf - ηg| * |laneDensity (posPart f) ℓ| * |f (ℓ, i)| +
              ηg * |laneDensity (posPart f) ℓ - laneDensity (posPart g) ℓ| * |f (ℓ, i)| +
              ηg * |laneDensity (posPart g) ℓ| * |f (ℓ, i) - g (ℓ, i)| := by
            calc _ ≤ |(ηf - ηg) * laneDensity (posPart f) ℓ * f (ℓ, i)| +
                  |ηg * (laneDensity (posPart f) ℓ - laneDensity (posPart g) ℓ) * f (ℓ, i)| +
                  |ηg * laneDensity (posPart g) ℓ * (f (ℓ, i) - g (ℓ, i))| :=
                  (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
              _ = _ := by simp only [abs_mul, abs_of_nonneg hηg_pos]
          refine htri.trans ?_
          have h1 : |ηf - ηg| ≤ K.encounter_lip * ‖f - g‖ :=
            (K.encounter_lipschitz ℓ _ _ (hρf ℓ).1 (hρf ℓ).2 (hρg ℓ).1 (hρg ℓ).2).trans
              (mul_le_mul_of_nonneg_left
                ((abs_clampedDensityProfile_sub_le (posPart f) (posPart g) ℓ).trans
                  (posPart_sub_norm_le f g)) hKlip)
          have h2 : |laneDensity (posPart f) ℓ| ≤ ∑ h : Fin n, |f (ℓ, h)| := by
            calc |laneDensity (posPart f) ℓ|
                ≤ ∑ h : Fin n, |posPart f (ℓ, h)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ h : Fin n, |f (ℓ, h)| := by
                  refine Finset.sum_le_sum fun h _ ↦ ?_
                  change |max 0 (f (ℓ, h))| ≤ |f (ℓ, h)|
                  rcases le_total 0 (f (ℓ, h)) with hh | hh
                  · rw [max_eq_right hh, abs_of_nonneg hh]
                  · rw [max_eq_left hh, abs_zero]; exact abs_nonneg _
          have h3 := K.encounter_le ℓ _ (hρg ℓ).1 (hρg ℓ).2
          have h4 : |laneDensity (posPart f) ℓ - laneDensity (posPart g) ℓ| ≤ ‖f - g‖ :=
            (abs_laneDensity_sub_le_norm (posPart f) (posPart g) ℓ).trans (posPart_sub_norm_le f g)
          have h5 : |laneDensity (posPart g) ℓ| ≤ ‖g‖ :=
            (abs_laneDensity_le_norm (posPart g) ℓ).trans (posPart_norm_le g)
          gcongr
      _ = K.encounter_lip * ‖f - g‖ *
            (∑ ℓ : Fin L, (∑ h : Fin n, |f (ℓ, h)|) * (∑ i : Fin n, |f (ℓ, i)|)) +
          K.encounter_bound * ‖f - g‖ * ‖f‖ +
          K.encounter_bound * ‖g‖ * ‖f - g‖ := by
          simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← PiLp.sub_apply]
          rw [← stateSpace_norm_eq_sum f, ← stateSpace_norm_eq_sum (f - g)]
      _ ≤ (K.encounter_lip * R + K.encounter_bound) * (‖f‖ + ‖g‖) * ‖f - g‖ := by
          have hle := sum_lane_abs_sq_le_norm_sq f
          have hsq : ‖f‖ ^ 2 ≤ R * (‖f‖ + ‖g‖) := by nlinarith [norm_nonneg f, norm_nonneg g]
          have h1 : K.encounter_lip * ‖f - g‖ *
              (∑ ℓ : Fin L, (∑ h : Fin n, |f (ℓ, h)|) * (∑ i : Fin n, |f (ℓ, i)|)) ≤
              K.encounter_lip * ‖f - g‖ * (R * (‖f‖ + ‖g‖)) :=
            mul_le_mul_of_nonneg_left (hle.trans hsq) (by positivity)
          linarith [show K.encounter_bound * ‖f - g‖ * ‖f‖ + K.encounter_bound * ‖g‖ * ‖f - g‖ =
              K.encounter_bound * (‖f‖ + ‖g‖) * ‖f - g‖ by ring]
  have hid : homogCollisionPos K f - homogCollisionPos K g =
      (homogGain K (posPart f) - homogGain K (posPart g)) - (Lf - Lg) := by
    simp only [homogCollisionPos, Lf, Lg]
    abel
  rw [hid]
  calc ‖(homogGain K (posPart f) - homogGain K (posPart g)) - (Lf - Lg)‖
      ≤ ‖homogGain K (posPart f) - homogGain K (posPart g)‖ + ‖Lf - Lg‖ := norm_sub_le _ _
    _ ≤ ((K.encounter_lip + (L : ℝ) ^ 2 * (n : ℝ) * K.encounter_bound * K.table_lip) *
          R * (‖f‖ + ‖g‖) * ‖f - g‖ +
        K.encounter_bound * (‖f‖ + ‖g‖) * ‖f - g‖) +
        (K.encounter_lip * R + K.encounter_bound) * (‖f‖ + ‖g‖) * ‖f - g‖ :=
        add_le_add hgain hloss
    _ = collisionConst L n K R * (‖f‖ + ‖g‖) * ‖f - g‖ := by
        rw [collisionConst_def, hR]
        ring

private lemma homogCollisionPos_continuous {L n : ℕ} (K : HomogeneousKernel L n) :
    Continuous (homogCollisionPos K) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  let R := ‖f‖ + 1
  let C := collisionConst L n K R * (2 * R)
  have hC : 0 < C := mul_pos (collisionConst_pos L n K R) (by linarith [norm_nonneg f])
  refine ⟨min 1 (ε / (2 * C)), lt_min zero_lt_one (by positivity), fun {g} hgf ↦ ?_⟩
  rw [dist_eq_norm] at hgf ⊢
  have hfR : ‖f‖ ≤ R := by simp [R]
  have hgR : ‖g‖ ≤ R := by
    have h1 : ‖g‖ ≤ ‖f‖ + ‖g - f‖ := norm_le_insert' g f
    linarith [hgf.le, min_le_left (1 : ℝ) (ε / (2 * C))]
  have hsum : ‖g‖ + ‖f‖ ≤ 2 * R := by linarith
  calc ‖homogCollisionPos K g - homogCollisionPos K f‖
      ≤ collisionConst L n K R * (‖g‖ + ‖f‖) * ‖g - f‖ :=
        homogCollisionPos_sub_norm_le K hgR hfR
    _ ≤ C * ‖g - f‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum (collisionConst_pos L n K R).le) (norm_nonneg _)
    _ ≤ C * (ε / (2 * C)) :=
        mul_le_mul_of_nonneg_left (hgf.le.trans (min_le_right _ _)) hC.le
    _ = ε / 2 := by field_simp [hC.ne']
    _ < ε := half_lt_self hε

private noncomputable def integralPos {L n : ℕ} (K : HomogeneousKernel L n) {T : ℝ} (hT : 0 ≤ T)
    (u : PathSpace L n T) : PathSpace L n T where
  toFun t := ∫ s in (0 : ℝ)..(t : ℝ), homogCollisionPos K (extendOnIcc hT u s)
  continuous_toFun := by
    have hcont : Continuous fun s : ℝ ↦ homogCollisionPos K (extendOnIcc hT u s) :=
      (homogCollisionPos_continuous K).comp (extendOnIcc_continuous hT u)
    have hprim : Continuous fun t : ℝ ↦
        ∫ s in (0 : ℝ)..t, homogCollisionPos K (extendOnIcc hT u s) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (intervalIntegral.integral_hasDerivAt_right
          (hcont.intervalIntegrable 0 t)
          (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
          hcont.continuousAt).continuousAt
    exact hprim.comp continuous_subtype_val

private noncomputable def mildPos {L n : ℕ} (K : HomogeneousKernel L n) {T : ℝ} (hT : 0 ≤ T)
    (f₀ : StateSpace L n) (u : PathSpace L n T) : PathSpace L n T :=
  ContinuousMap.const (Set.Icc (0 : ℝ) T) f₀ + integralPos K hT u

private lemma exists_nonneg_mildPos_solution {L n : ℕ} (K : HomogeneousKernel L n)
    {T : ℝ} (hT : 0 ≤ T) {f₀ : StateSpace L n} (hf₀ : IsNonneg f₀)
    (hstep : T * collisionConst L n K (2 * ‖f₀‖) * (4 * ‖f₀‖) < 1) :
    ∃ g : ℝ → StateSpace L n,
      IsLocalHomogSolution K T f₀ g ∧ ∀ t ∈ Set.Icc 0 T, IsNonneg (g t) := by
  let R := 2 * ‖f₀‖
  let C₁ := collisionConst L n K R
  have hC₁ := (collisionConst_pos L n K R).le
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, Set.left_mem_Icc.mpr hT⟩⟩
  have hmaps : ∀ u ∈ Metric.closedBall (0 : PathSpace L n T) R,
      mildPos K hT f₀ u ∈ Metric.closedBall (0 : PathSpace L n T) R := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    have hint : ‖integralPos K hT u‖ ≤ (T * C₁) * ‖u‖ ^ 2 := by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro t
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have htT : (t : ℝ) ≤ T := t.2.2
      calc ‖∫ s in (0 : ℝ)..(t : ℝ), homogCollisionPos K (extendOnIcc hT u s)‖
          ≤ (C₁ * ‖u‖ ^ 2) * |(t : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
              (homogCollisionPos_norm_le K R _).trans
                (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
                  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
                  exact extendOnIcc_norm_le hT u s)) hC₁)
        _ ≤ (T * C₁) * ‖u‖ ^ 2 := by
            rw [sub_zero, abs_of_nonneg ht0]
            have : (t : ℝ) * (C₁ * ‖u‖ ^ 2) ≤ T * (C₁ * ‖u‖ ^ 2) :=
              mul_le_mul_of_nonneg_right htT (by positivity)
            linarith [show (C₁ * ‖u‖ ^ 2) * (t : ℝ) = (t : ℝ) * (C₁ * ‖u‖ ^ 2) by ring]
    have hR0 : 0 ≤ R := by positivity
    calc ‖mildPos K hT f₀ u‖
        ≤ ‖ContinuousMap.const (Set.Icc (0 : ℝ) T) f₀‖ + ‖integralPos K hT u‖ := norm_add_le _ _
      _ ≤ ‖f₀‖ + (T * C₁) * ‖u‖ ^ 2 := add_le_add (const_path_norm_le hT f₀) hint
      _ ≤ ‖f₀‖ + (T * C₁ * R) * R := by
          have : (T * C₁) * ‖u‖ ^ 2 ≤ (T * C₁) * R ^ 2 := by gcongr
          linarith [show (T * C₁) * R ^ 2 = (T * C₁ * R) * R by ring]
      _ ≤ ‖f₀‖ + (1 / 2 : ℝ) * R := by
          have : T * C₁ * R ≤ 1 / 2 := by
            have : 0 ≤ T * C₁ * (2 * ‖f₀‖) := by positivity
            linarith [show T * C₁ * (4 * ‖f₀‖) = 2 * (T * C₁ * (2 * ‖f₀‖)) by ring]
          gcongr
      _ = R := by simp [R]; ring
  let k : ℝ≥0 := ⟨T * C₁ * (4 * ‖f₀‖), by positivity⟩
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := k.2
  have hcontr : ContractingWith k
      (fun u : Metric.closedBall (0 : PathSpace L n T) R ↦
        (⟨mildPos K hT f₀ u.1, hmaps u.1 u.2⟩ : Metric.closedBall (0 : PathSpace L n T) R)) := by
    refine ⟨Subtype.mk_lt_mk.mpr hstep, fun u v ↦ ?_⟩
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hk0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu : ‖u.1‖ ≤ R := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp u.2
    have hv : ‖v.1‖ ≤ R := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp v.2
    have hint : ‖integralPos K hT u.1 - integralPos K hT v.1‖ ≤
        (T * C₁) * (‖u.1‖ + ‖v.1‖) * ‖u.1 - v.1‖ := by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro t
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have htT : (t : ℝ) ≤ T := t.2.2
      have hcu : Continuous fun s : ℝ ↦ homogCollisionPos K (extendOnIcc hT u.1 s) :=
        (homogCollisionPos_continuous K).comp (extendOnIcc_continuous hT u.1)
      have hcv : Continuous fun s : ℝ ↦ homogCollisionPos K (extendOnIcc hT v.1 s) :=
        (homogCollisionPos_continuous K).comp (extendOnIcc_continuous hT v.1)
      change ‖integralPos K hT u.1 t - integralPos K hT v.1 t‖ ≤ _
      dsimp only [integralPos, ContinuousMap.coe_mk]
      rw [← intervalIntegral.integral_sub (hcu.intervalIntegrable 0 t)
        (hcv.intervalIntegrable 0 t)]
      calc ‖∫ s in (0 : ℝ)..(t : ℝ),
              (homogCollisionPos K (extendOnIcc hT u.1 s) -
                homogCollisionPos K (extendOnIcc hT v.1 s))‖
          ≤ (C₁ * (‖u.1‖ + ‖v.1‖) * ‖u.1 - v.1‖) * |(t : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
              have h1 := homogCollisionPos_sub_norm_le K
                ((extendOnIcc_norm_le hT u.1 s).trans hu)
                ((extendOnIcc_norm_le hT v.1 s).trans hv)
              have h2 : ‖extendOnIcc hT u.1 s‖ + ‖extendOnIcc hT v.1 s‖ ≤ ‖u.1‖ + ‖v.1‖ :=
                add_le_add (extendOnIcc_norm_le hT u.1 s) (extendOnIcc_norm_le hT v.1 s)
              have h3 : ‖extendOnIcc hT u.1 s - extendOnIcc hT v.1 s‖ ≤ ‖u.1 - v.1‖ :=
                extendOnIcc_norm_le hT (u.1 - v.1) s
              calc _ ≤ C₁ * (‖extendOnIcc hT u.1 s‖ + ‖extendOnIcc hT v.1 s‖) *
                      ‖extendOnIcc hT u.1 s - extendOnIcc hT v.1 s‖ := h1
                _ ≤ C₁ * (‖u.1‖ + ‖v.1‖) * ‖u.1 - v.1‖ := by gcongr
        _ ≤ (T * C₁) * (‖u.1‖ + ‖v.1‖) * ‖u.1 - v.1‖ := by
            rw [sub_zero, abs_of_nonneg ht0]
            have : (t : ℝ) * (C₁ * (‖u.1‖ + ‖v.1‖) * ‖u.1 - v.1‖) ≤
                T * (C₁ * (‖u.1‖ + ‖v.1‖) * ‖u.1 - v.1‖) :=
              mul_le_mul_of_nonneg_right htT (by positivity)
            linarith [show (C₁ * (‖u.1‖ + ‖v.1‖) * ‖u.1 - v.1‖) * (t : ℝ) =
                (t : ℝ) * (C₁ * (‖u.1‖ + ‖v.1‖) * ‖u.1 - v.1‖) by ring]
    calc dist (mildPos K hT f₀ u.1) (mildPos K hT f₀ v.1)
        = ‖integralPos K hT u.1 - integralPos K hT v.1‖ := by
          rw [dist_eq_norm]
          congr 1
          simp only [mildPos]
          abel
      _ ≤ (T * C₁) * (‖u.1‖ + ‖v.1‖) * ‖u.1 - v.1‖ := hint
      _ ≤ (T * C₁) * (4 * ‖f₀‖) * ‖u.1 - v.1‖ := by
          have : ‖u.1‖ + ‖v.1‖ ≤ 4 * ‖f₀‖ := by simp only [R] at hu hv; linarith
          gcongr
      _ = (k : ℝ) * dist u.1 v.1 := by
          rw [dist_eq_norm]
          change T * C₁ * (4 * ‖f₀‖) * ‖u.1 - v.1‖ = (T * C₁ * (4 * ‖f₀‖)) * ‖u.1 - v.1‖
          rfl
  have : Nonempty (Metric.closedBall (0 : PathSpace L n T) R) :=
    ⟨⟨0, by simp [Metric.mem_closedBall, R]⟩⟩
  have : CompleteSpace (Metric.closedBall (0 : PathSpace L n T) R) :=
    Metric.isClosed_closedBall.completeSpace_coe
  obtain ⟨uFix, huFix⟩ : ∃ uFix : Metric.closedBall (0 : PathSpace L n T) R,
      mildPos K hT f₀ uFix.1 = uFix.1 :=
    ⟨ContractingWith.fixedPoint _ hcontr,
      congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hcontr)⟩
  let g : ℝ → StateSpace L n := extendOnIcc hT uFix.1
  have hg_cont : Continuous g := extendOnIcc_continuous hT uFix.1
  have hg0 : g 0 = f₀ := by
    rw [show g 0 = extendOnIcc hT uFix.1 0 from rfl,
      extendOnIcc_of_mem hT uFix.1 (Set.left_mem_Icc.mpr hT), ← huFix]
    simp [mildPos, integralPos]
  have hg_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt g (homogCollisionPos K (g t)) (Set.Icc 0 T) t := by
    intro t ht
    have hcont : Continuous fun s : ℝ ↦ homogCollisionPos K (extendOnIcc hT uFix.1 s) :=
      (homogCollisionPos_continuous K).comp hg_cont
    have hd : HasDerivAt
        (fun x : ℝ ↦ f₀ + ∫ s in (0 : ℝ)..x, homogCollisionPos K (extendOnIcc hT uFix.1 s))
        (homogCollisionPos K (g t)) t := by
      simpa [g] using (intervalIntegral.integral_hasDerivAt_right
        (hcont.intervalIntegrable 0 t)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
        hcont.continuousAt).const_add f₀
    have hagree : ∀ x ∈ Set.Icc 0 T,
        g x = f₀ + ∫ s in (0 : ℝ)..x, homogCollisionPos K (extendOnIcc hT uFix.1 s) := by
      intro x hx
      calc g x = uFix.1 ⟨x, hx⟩ := extendOnIcc_of_mem hT uFix.1 hx
        _ = mildPos K hT f₀ uFix.1 ⟨x, hx⟩ :=
          congrArg (fun p : PathSpace L n T ↦ p ⟨x, hx⟩) huFix.symm
        _ = f₀ + ∫ s in (0 : ℝ)..x, homogCollisionPos K (extendOnIcc hT uFix.1 s) := rfl
    exact hd.hasDerivWithinAt.congr hagree (hagree t ht)
  have hg_nonneg : ∀ t ∈ Set.Icc 0 T, IsNonneg (g t) := by
    intro t ht ℓ i
    let rate : ℝ → ℝ := fun s ↦ homogLossRate K (posPart (g s)) ℓ
    have hrate_cont : Continuous rate := by
      have hpos_cont : Continuous fun s : ℝ ↦ posPart (g s) := by
        rw [Metric.continuous_iff]
        intro s ε hε
        obtain ⟨δ, hδ, hδs⟩ := Metric.continuous_iff.mp hg_cont s ε hε
        exact ⟨δ, hδ, fun {y} hy ↦
          (posPart_sub_norm_le (g y) (g s)).trans_lt (@hδs y hy)⟩
      have henc_cont : Continuous fun s : ℝ ↦
          K.encounter ℓ (clampedDensityProfile (posPart (g s)) ℓ) := by
        rw [Metric.continuous_iff]
        intro s ε hε
        let M := K.encounter_lip + 1
        have hM : 0 < M := by linarith [K.encounter_lip_nonneg]
        obtain ⟨δ, hδ, hδs⟩ := Metric.continuous_iff.mp hpos_cont s (ε / M) (by positivity)
        refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
        rw [Real.dist_eq]
        have hρ1 := clampedDensityProfile_mem_Icc (posPart (g y)) ℓ
        have hρ2 := clampedDensityProfile_mem_Icc (posPart (g s)) ℓ
        calc |K.encounter ℓ (clampedDensityProfile (posPart (g y)) ℓ) -
              K.encounter ℓ (clampedDensityProfile (posPart (g s)) ℓ)|
            ≤ K.encounter_lip * |clampedDensityProfile (posPart (g y)) ℓ -
                clampedDensityProfile (posPart (g s)) ℓ| :=
              K.encounter_lipschitz ℓ _ _ hρ1.1 hρ1.2 hρ2.1 hρ2.2
          _ ≤ M * ‖posPart (g y) - posPart (g s)‖ := by
              have h1 := abs_clampedDensityProfile_sub_le (posPart (g y)) (posPart (g s)) ℓ
              have h2 : K.encounter_lip ≤ M := by simp [M]
              gcongr
          _ < M * (ε / M) := mul_lt_mul_of_pos_left (@hδs y hy) hM
          _ = ε := by field_simp [hM.ne']
      have hden_cont : Continuous fun s : ℝ ↦ laneDensity (posPart (g s)) ℓ := by
        simp_rw [laneDensity_def]
        refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun j _ hj ih ↦ ?_
        simp_rw [Finset.sum_insert hj]
        exact ((PiLp.continuous_apply 1 _ (ℓ, j)).comp hpos_cont).add ih
      exact henc_cont.mul hden_cont
    let lam : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, rate s
    let w : ℝ → ℝ := fun x ↦ Real.exp (lam x) * g x (ℓ, i)
    have hw_cont : ContinuousOn w (Set.Icc 0 T) := by
      have hlam_cont : Continuous lam :=
        continuous_iff_continuousAt.mpr fun x ↦
          (intervalIntegral.integral_hasDerivAt_right
            (hrate_cont.intervalIntegrable 0 x)
            (hrate_cont.stronglyMeasurableAtFilter volume (𝓝 x))
            hrate_cont.continuousAt).continuousAt
      exact (Real.continuous_exp.comp hlam_cont).continuousOn.mul
        ((PiLp.continuous_apply 1 _ (ℓ, i)).comp_continuousOn hg_cont.continuousOn)
    have hw_deriv : ∀ x ∈ Set.Ioo 0 T,
        HasDerivAt w (Real.exp (lam x) * homogGain K (posPart (g x)) (ℓ, i)) x := by
      intro x hx
      have hnhds : Set.Icc 0 T ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
      have hlam_d : HasDerivAt lam (rate x) x :=
        intervalIntegral.integral_hasDerivAt_right
          (hrate_cont.intervalIntegrable 0 x)
          (hrate_cont.stronglyMeasurableAtFilter volume (𝓝 x))
          hrate_cont.continuousAt
      have hg_d : HasDerivAt (fun y ↦ g y (ℓ, i)) (homogCollisionPos K (g x) (ℓ, i)) x :=
        (coordCLM (ℓ, i)).hasFDerivAt.comp_hasDerivAt x
          ((hg_deriv x (Set.Ioo_subset_Icc_self hx)).hasDerivAt hnhds)
      have hprod := (hlam_d.exp).mul hg_d
      convert hprod using 1
      simp only [homogCollisionPos, PiLp.sub_apply, rate]
      ring
    have hw_mono : MonotoneOn w (Set.Icc 0 T) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hw_cont
        (fun x hx ↦ (hw_deriv x (by rwa [interior_Icc] at hx)).hasDerivWithinAt)
        (fun x _ ↦ mul_nonneg (Real.exp_pos _).le (homogGain_nonneg K (posPart_nonneg (g x)) ℓ i))
    have hw0 : w 0 ≤ w t := hw_mono (Set.left_mem_Icc.mpr hT) ht ht.1
    have h0_nonneg : 0 ≤ w 0 := by
      simp [w, lam, hg0, hf₀ ℓ i]
    have hwt : 0 ≤ Real.exp (lam t) * g t (ℓ, i) := h0_nonneg.trans hw0
    exact nonneg_of_mul_nonneg_right hwt (Real.exp_pos _)
  refine ⟨g, ⟨hg0, hg_cont.continuousOn, fun t ht ↦ ?_⟩, hg_nonneg⟩
  have hd := hg_deriv t ht
  rwa [homogCollisionPos_eq_of_nonneg K (hg_nonneg t ht)] at hd

/-- Entrywise non-negativity of local solutions when `f₀` is non-negative, proved via the
integrating-factor differential inequality `d/dt (exp(λ(t)) f_i^ℓ(t)) = exp(λ(t)) G_i^ℓ ≥ 0`
(`sn-article.tex`, Eqs. `\label{*}`–`\label{**}`). -/
theorem local_solution_nonneg {L n : ℕ} (K : HomogeneousKernel L n) {T : ℝ} (hT : 0 ≤ T)
    {f₀ : StateSpace L n} (hf₀ : IsNonneg f₀)
    (hstep : T * collisionConst L n K (2 * ‖f₀‖) * (4 * ‖f₀‖) < 1)
    {f : ℝ → StateSpace L n} (hf : IsLocalHomogSolution K T f₀ f) :
    ∀ t ∈ Set.Icc 0 T, IsNonneg (f t) := by
  obtain ⟨g, hg_sol, hg_nonneg⟩ := exists_nonneg_mildPos_solution K hT hf₀ hstep
  intro t ht
  rw [local_solution_unique K f₀ hf hg_sol t ht]
  exact hg_nonneg t ht

/-- Explicit uniform local existence horizon `T*(K, ρ_0) = 1 / (8 C₁(2 ρ_0) max(ρ_0, 1)) > 0`
depending only on `K` and `ρ_0` (`sn-article.tex`, lines 650, 664, 686). -/
noncomputable def localTimeHorizon {L n : ℕ} (K : HomogeneousKernel L n) (ρ₀ : ℝ) : ℝ :=
  1 / (8 * collisionConst L n K (2 * ρ₀) * max ρ₀ 1)

lemma localTimeHorizon_pos {L n : ℕ} (K : HomogeneousKernel L n) (ρ₀ : ℝ) :
    0 < localTimeHorizon K ρ₀ := by
  unfold localTimeHorizon
  have hC := collisionConst_pos L n K (2 * ρ₀)
  have hm : 0 < max ρ₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right ρ₀ 1)
  positivity

lemma localTimeHorizon_step_lt_one {L n : ℕ} (K : HomogeneousKernel L n)
    {f₀ : StateSpace L n} (hf₀ : IsNonneg f₀) :
    localTimeHorizon K (globalDensity f₀) *
      collisionConst L n K (2 * ‖f₀‖) * (4 * ‖f₀‖) < 1 := by
  rw [globalDensity_eq_norm_of_nonneg hf₀]
  unfold localTimeHorizon
  have hC := collisionConst_pos L n K (2 * ‖f₀‖)
  have hm : 0 < max ‖f₀‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have h4le : 4 * ‖f₀‖ ≤ 4 * max ‖f₀‖ 1 :=
    mul_le_mul_of_nonneg_left (le_max_left _ 1) (by norm_num)
  calc 1 / (8 * collisionConst L n K (2 * ‖f₀‖) * max ‖f₀‖ 1) *
        collisionConst L n K (2 * ‖f₀‖) * (4 * ‖f₀‖)
      ≤ 1 / (8 * collisionConst L n K (2 * ‖f₀‖) * max ‖f₀‖ 1) *
          collisionConst L n K (2 * ‖f₀‖) * (4 * max ‖f₀‖ 1) := by gcongr
    _ = 1 / 2 := by field_simp [hC.ne', hm.ne']; ring
    _ < 1 := by norm_num

/-- Theorem 1 (`sn-article.tex`, line 615): Under `(H1)` and `(H2)`, for any
non-negative initial distribution `f_0` with total density `ρ_0 ∈ [0, 1]`, there exists `T > 0`
(specifically `T = localTimeHorizon K ρ_0`) such that the spatially homogeneous Cauchy problem
`\label{SptialP}` admits a unique non-negative continuous solution `f` on `[0, T]`, and it
satisfies the mass conservation law `‖f(t)‖_1 = ρ_0`. -/
theorem existsUnique_local_solution {L n : ℕ} (K : HomogeneousKernel L n)
    {f₀ : StateSpace L n} (hf₀ : IsNonneg f₀)
    (hρ₀ : globalDensity f₀ ∈ Set.Icc (0 : ℝ) 1) :
    let T := localTimeHorizon K (globalDensity f₀)
    0 < T ∧
    ∃ f : ℝ → StateSpace L n,
      IsLocalHomogSolution K T f₀ f ∧
      (∀ t ∈ Set.Icc 0 T, IsNonneg (f t) ∧ ‖f t‖ = globalDensity f₀ ∧
        ∀ ℓ : Fin L, laneDensity (f t) ℓ ≤ 1) ∧
      (∀ g : ℝ → StateSpace L n, IsLocalHomogSolution K T f₀ g →
        ∀ t ∈ Set.Icc 0 T, g t = f t) := by
  let ρ₀ := globalDensity f₀
  let T := localTimeHorizon K ρ₀
  have hT_pos : 0 < T := localTimeHorizon_pos K ρ₀
  have hT : 0 ≤ T := hT_pos.le
  have hstep : T * collisionConst L n K (2 * ‖f₀‖) * (4 * ‖f₀‖) < 1 :=
    localTimeHorizon_step_lt_one K hf₀
  have hcontr := mildOp_contractingWith K hT f₀ hstep
  have : Nonempty (Metric.closedBall (0 : PathSpace L n T) (2 * ‖f₀‖)) :=
    ⟨⟨0, by simp [Metric.mem_closedBall]⟩⟩
  have : CompleteSpace (Metric.closedBall (0 : PathSpace L n T) (2 * ‖f₀‖)) :=
    Metric.isClosed_closedBall.completeSpace_coe
  obtain ⟨uFix, huFix⟩ : ∃ uFix : Metric.closedBall (0 : PathSpace L n T) (2 * ‖f₀‖),
      mildOp K hT f₀ uFix.1 = uFix.1 :=
    ⟨ContractingWith.fixedPoint _ hcontr,
      congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hcontr)⟩
  let f := extendOnIcc hT uFix.1
  have hsol : IsLocalHomogSolution K T f₀ f :=
    isLocalHomogSolution_of_mild_fixedPt K hT f₀ huFix
  have hnonneg : ∀ t ∈ Set.Icc 0 T, IsNonneg (f t) :=
    local_solution_nonneg K hT hf₀ hstep hsol
  have hmass : ∀ t ∈ Set.Icc 0 T, ‖f t‖ = ρ₀ := by
    intro t ht
    rw [← globalDensity_eq_norm_of_nonneg (hnonneg t ht)]
    exact local_solution_mass_conserved K f₀ hsol t ht
  have hlane : ∀ t ∈ Set.Icc 0 T, ∀ ℓ : Fin L, laneDensity (f t) ℓ ≤ 1 := by
    intro t ht ℓ
    calc laneDensity (f t) ℓ ≤ |laneDensity (f t) ℓ| := le_abs_self _
      _ ≤ ‖f t‖ := abs_laneDensity_le_norm (f t) ℓ
      _ = ρ₀ := hmass t ht
      _ ≤ 1 := hρ₀.2
  refine ⟨hT_pos, f, hsol, fun t ht ↦ ⟨hnonneg t ht, hmass t ht, hlane t ht⟩, fun g hg t ht ↦ ?_⟩
  exact local_solution_unique K f₀ hg hsol t ht

/-- Exact unclamped Theorem 1 (`sn-article.tex`, line 615): under `(H1)` and
`(H2)`, for any non-negative initial distribution `f_0` with total density `ρ_0 ∈ [0, 1]`, there
exists `T > 0` (`T = localTimeHorizon K ρ_0`) such that the exact unclamped spatially homogeneous
Cauchy problem `\label{SptialP}` admits a unique non-negative mass-conserving solution `f` on
`[0, T]` remaining inside `[0, 1]^L`. -/
theorem existsUnique_local_raw_solution {L n : ℕ} (K : HomogeneousKernel L n)
    {f₀ : StateSpace L n} (hf₀ : IsNonneg f₀)
    (hρ₀ : globalDensity f₀ ∈ Set.Icc (0 : ℝ) 1) :
    let T := localTimeHorizon K (globalDensity f₀)
    0 < T ∧
    ∃ f : ℝ → StateSpace L n,
      IsRawLocalHomogSolution K T f₀ f ∧
      (∀ t ∈ Set.Icc 0 T, IsNonneg (f t) ∧ ‖f t‖ = globalDensity f₀ ∧
        ∀ ℓ : Fin L, laneDensity (f t) ℓ ≤ 1) ∧
      (∀ g : ℝ → StateSpace L n, IsRawLocalHomogSolution K T f₀ g →
        (∀ t ∈ Set.Icc 0 T, IsNonneg (g t) ∧ ∀ ℓ : Fin L, laneDensity (g t) ℓ ≤ 1) →
        ∀ t ∈ Set.Icc 0 T, g t = f t) := by
  obtain ⟨hT, f, hsol, hbounds, huniq⟩ := existsUnique_local_solution K hf₀ hρ₀
  have hf_phys : ∀ t ∈ Set.Icc 0 (localTimeHorizon K (globalDensity f₀)),
      ∀ q : Fin L, 0 ≤ laneDensity (f t) q ∧ laneDensity (f t) q ≤ 1 :=
    fun t ht q ↦ ⟨laneDensity_nonneg (hbounds t ht).1 q, (hbounds t ht).2.2 q⟩
  refine ⟨hT, f, (isRawLocalHomogSolution_iff_isLocalHomogSolution K hf_phys).mpr hsol,
    hbounds, fun g hg_raw hg_phys ↦ ?_⟩
  have hg_phys' : ∀ t ∈ Set.Icc 0 (localTimeHorizon K (globalDensity f₀)),
      ∀ q : Fin L, 0 ≤ laneDensity (g t) q ∧ laneDensity (g t) q ≤ 1 :=
    fun t ht q ↦ ⟨laneDensity_nonneg (hg_phys t ht).1 q, (hg_phys t ht).2 q⟩
  exact huniq g ((isRawLocalHomogSolution_iff_isLocalHomogSolution K hg_phys').mp hg_raw)

end Papers.arxiv_2206_12289
