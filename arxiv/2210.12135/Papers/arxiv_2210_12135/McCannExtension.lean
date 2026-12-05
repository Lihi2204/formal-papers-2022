module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marshall Mueller, Shuchin Aeron, James M.
   Murphy, Abiy Tasissa, "Geometric Sparse Coding in Wasserstein Space", arXiv:2210.12135 (v1),
   https://arxiv.org/abs/2210.12135. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.BarycentricCoding.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.DisplacementInterpolation

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# McCann Geodesic Extensions and Dictionary Identifiability

This module formalizes the quadratic Wasserstein geodesic extension theory and dictionary
identifiability analysis from Mueller, Aeron, Murphy, and Tasissa, *"Geometric Sparse Coding in
Wasserstein Space"* (`arXiv:2210.12135v1`, Section 2, Section 3, Figure 1, and Appendix B):

1. **Optimal transport plans and McCann displacement interpolation**
   (`Papers.«arxiv-2210.12135».IsOptPlan`, `Papers.«arxiv-2210.12135».exists_isOptPlan`,
   `Papers.«arxiv-2210.12135».mccannInterp`): existence of $W_2$-optimal couplings between
   finite-second-moment probability laws on $\mathbb{R}^d$, endpoint and symmetry properties of
   $(P_t)_\# \pi$ where $P_t(x, y) = (1 - t)x + t y$, constant-speed Wasserstein geodesic
   identities (`w2_mccannInterp_eq`, `w2_left_mccannInterp`, `w2_mccannInterp_right`), and
   equivalence with two-atom quadratic Wasserstein barycenters
   (`isWassersteinBarycenter_mccannInterp`).
2. **McCann geodesic containment** (`Papers.«arxiv-2210.12135».ContainsMcCannInterpPlan`,
   `Papers.«arxiv-2210.12135».ContainsMcCannInterp`,
   `Papers.«arxiv-2210.12135».ContainsMcCannInterpOriented`): the geodesic containment relation
   $(\tilde{\mu}, \tilde{\nu}) \in M(\mu, \nu)$ and its orientation-preserving refinement,
   together with reflexivity and orientation-reversal symmetry (`containsMcCannInterp_self`,
   `containsMcCannInterp_swap`, `containsMcCannInterpOriented_self`).
3. **One-sided geodesic extension penalty** (`Papers.«arxiv-2210.12135».pairRegObj`,
   `Papers.«arxiv-2210.12135».pairRegObj_extension_sub_eq`,
   `Papers.«arxiv-2210.12135».theorem_1_geodesic_extension`): the exact algebraic gap formula
   $(1 - s) W_2^2(\mu, \mu_t) + s W_2^2(\tilde{\nu}, \mu_t) -
   \bigl((1 - t) W_2^2(\mu, \mu_t) + t W_2^2(\nu, \mu_t)\bigr)
   = t \, W_2(\mu, \nu) \, W_2(\nu, \tilde{\nu})$ and the resulting inequality.
4. **Repaired dictionary identifiability and source counterexamples**: global optimality of
   $(\mu, \nu)$ over all pairs in $M(\mu, \nu)$ (`corollary_1_global_min`), uniqueness up to
   orientation swap at strictly interior interpolants $0 < t < 1$ when $\mu \neq \nu$
   (`corollary_1_interior_unique_up_to_swap`), strict uniqueness under orientation-preserving
   containment (`corollary_1_interior_unique_oriented`) or finite-dataset summed-regularizer
   minimization (`corollary_1_multipoint_unique_up_to_swap`, `corollary_1_multipoint_unique`), and
   explicit Dirac and Gaussian counterexamples showing that both the interior condition
   $t \in (0, 1)$ and the up-to-orientation qualification are necessary for the un-repaired
   statement (`counterexample_cor_orientation_reversal`, `counterexample_cor_endpoint_extension`).

## Source correspondence

- `arxiv.tex`: Section 2 (lines 130–142), Section 3
  (`def:geodesic-containment` at lines 203–205, `thm:geodesic-extension` at lines 216–222, and
  `cor` at lines 227–238), Figure 1 (`locality_visualization_curve.pdf`), and Appendix B
  (lines 448–474). See `README.md` (`## Formalization Notes`) for details on the orientation
  and endpoint repairs in Corollary 1.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_12135

/-! ### 1. Optimal Transport Plans and McCann Displacement Interpolation -/

section McCannInterpolation

private theorem w2_ne_top {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν) :
    wassersteinEDist 2 μ ν ≠ ∞ :=
  (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hμ2).1 hν2

private theorem w2_toReal_comm {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    (wassersteinEDist 2 μ ν).toReal = (wassersteinEDist 2 ν μ).toReal := by
  rw [wassersteinEDist_comm measurable_edist]

private theorem w2_toReal_triangle {d : ℕ}
    (μ ν ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν) (hρ2 : HasFiniteMoment 2 ρ) :
    (wassersteinEDist 2 μ ρ).toReal ≤
      (wassersteinEDist 2 μ ν).toReal + (wassersteinEDist 2 ν ρ).toReal := by
  have h1 : wassersteinEDist 2 μ ν ≠ ∞ := w2_ne_top hμ2 hν2
  have h2 : wassersteinEDist 2 ν ρ ≠ ∞ := w2_ne_top hν2 hρ2
  calc (wassersteinEDist 2 μ ρ).toReal
      ≤ (wassersteinEDist 2 μ ν + wassersteinEDist 2 ν ρ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
          (wassersteinEDist_triangle measurable_edist one_le_two μ ν ρ)
    _ = (wassersteinEDist 2 μ ν).toReal + (wassersteinEDist 2 ν ρ).toReal :=
        ENNReal.toReal_add h1 h2

private theorem w2_toReal_eq_zero_iff {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν) :
    (wassersteinEDist 2 μ ν).toReal = 0 ↔ μ = ν := by
  rw [ENNReal.toReal_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (h ▸ wassersteinEDist_self 2 μ)⟩
  rcases h with h0 | htop
  · exact eq_of_wassersteinEDist_eq_zero two_ne_zero μ ν h0
  · exact absurd htop (w2_ne_top hμ2 hν2)

/-- A coupling `π` of two probability measures `μ` and `ν` on Euclidean space is a
*quadratic Wasserstein optimal transport plan* if it couples `μ` and `ν` and its `L^2`
displacement norm equals `W₂(μ, ν)`. -/
def IsOptPlan {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  TauCeti.IsCoupling π μ ν ∧
    MeasureTheory.eLpNorm (fun z ↦ edist z.1 z.2) 2 π = TauCeti.wassersteinEDist 2 μ ν

/-- Definitional unfolding of `IsOptPlan`. -/
theorem isOptPlan_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsOptPlan μ ν π =
      (TauCeti.IsCoupling π μ ν ∧
        MeasureTheory.eLpNorm (fun z ↦ edist z.1 z.2) 2 π = TauCeti.wassersteinEDist 2 μ ν) :=
  rfl

/-- Characterization of `IsOptPlan`. -/
@[simp, grind =]
theorem isOptPlan_iff {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    IsOptPlan μ ν π ↔
      TauCeti.IsCoupling π μ ν ∧
        MeasureTheory.eLpNorm (fun z ↦ edist z.1 z.2) 2 π = TauCeti.wassersteinEDist 2 μ ν :=
  Iff.rfl

/-- Every quadratic Wasserstein optimal transport plan is a coupling of its marginals. -/
theorem IsOptPlan.isCoupling {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) : TauCeti.IsCoupling π μ ν :=
  hπ.1

/-- Every quadratic Wasserstein optimal transport plan realizes the `W₂` distance. -/
theorem IsOptPlan.eLpNorm_eq {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) :
    MeasureTheory.eLpNorm (fun z ↦ edist z.1 z.2) 2 π = TauCeti.wassersteinEDist 2 μ ν :=
  hπ.2

/-- **Existence of quadratic optimal transport plans.** Any two probability measures with finite
second moments on `EuclideanSpace ℝ (Fin d)` admit a quadratic optimal transport plan. -/
theorem exists_isOptPlan {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν) :
    ∃ π, IsOptPlan μ ν π := by
  obtain ⟨π₀, hπ₀⟩ := exists_isCoupling_of_wassersteinEDist_ne_top (w2_ne_top hμ2 hν2)
  exact exists_isCoupling_eLpNorm_eq_wassersteinEDist
    two_ne_zero ENNReal.ofNat_ne_top μ ν ⟨π₀, hπ₀⟩

/-- The *McCann displacement interpolant* at parameter `t : ℝ` induced by a transport plan `π` on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`, defined as the pushforward `(P_t)_# π`
along `P_t(x, y) = (1 - t) • x + t • y`. -/
def mccannInterp {d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  π.map (fun z ↦ (1 - t) • z.1 + t • z.2)

/-- Definitional unfolding of `mccannInterp`. -/
theorem mccannInterp_def {d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    mccannInterp π t = π.map (fun z ↦ (1 - t) • z.1 + t • z.2) :=
  rfl

/-- Every McCann displacement interpolant along an optimal plan between finite-second-moment
probability measures is itself a probability measure with finite second moment. -/
theorem isProbabilityMeasure_mccannInterp {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) (t : ℝ) :
    IsProbabilityMeasure (mccannInterp π t) ∧ HasFiniteMoment 2 (mccannInterp π t) := by
  have hprob_π : IsProbabilityMeasure π := hπ.1.isProbabilityMeasure
  have hf : Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 - t) • z.1 + t • z.2) := by fun_prop
  have hprob_t : IsProbabilityMeasure (mccannInterp π t) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 hprob_π
  refine ⟨hprob_t, hasFiniteMoment_def.2 ⟨0, ?_⟩⟩
  rw [mccannInterp,
    memLp_map_measure_iff measurable_edist_right.aestronglyMeasurable hf.aemeasurable]
  have hfst_mom : HasFiniteMoment 2 (π.map Prod.fst) := by
    change HasFiniteMoment 2 π.fst
    rwa [hπ.1.fst_eq]
  have hsnd_mom : HasFiniteMoment 2 (π.map Prod.snd) := by
    change HasFiniteMoment 2 π.snd
    rwa [hπ.1.snd_eq]
  have hfst : MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.1) 2 π :=
    memLp_of_hasFiniteMoment_map measurable_fst.aemeasurable hfst_mom
  have hsnd : MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.2) 2 π :=
    memLp_of_hasFiniteMoment_map measurable_snd.aemeasurable hsnd_mom
  refine ((hfst.const_smul (1 - t)).add (hsnd.const_smul t)).congr_eNorm
    (measurable_edist_right.comp hf).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  simp only [Function.comp_apply, edist_zero_left]
  rfl

/-- At `t = 0`, McCann displacement interpolation recovers the source marginal `μ`. -/
theorem mccannInterp_zero {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) :
    mccannInterp π 0 = μ := by
  simpa [mccannInterp, Measure.fst] using hπ.1.fst_eq

/-- At `t = 1`, McCann displacement interpolation recovers the target marginal `ν`. -/
theorem mccannInterp_one {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) :
    mccannInterp π 1 = ν := by
  simpa [mccannInterp, Measure.snd] using hπ.1.snd_eq

/-- Coordinate reversal turns an optimal plan `π` from `μ` to `ν` into an optimal plan
`π.map Prod.swap` from `ν` to `μ`, and reverses the interpolation parameter `t ↦ 1 - t`. -/
theorem mccannInterp_symm {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) (t : ℝ) :
    IsOptPlan ν μ (π.map Prod.swap) ∧
      mccannInterp (π.map Prod.swap) (1 - t) = mccannInterp π t := by
  refine ⟨⟨isCoupling_map_swap_iff.2 hπ.1, ?_⟩, ?_⟩
  · rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable measurable_swap.aemeasurable,
      wassersteinEDist_comm measurable_edist, ← hπ.2]
    exact eLpNorm_congr_ae (.of_forall fun z ↦ edist_comm z.2 z.1)
  · rw [mccannInterp, mccannInterp, Measure.map_map (by fun_prop) measurable_swap]
    refine Measure.map_congr (.of_forall fun z ↦ ?_)
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, sub_sub_cancel]
    exact add_comm _ _

/-- **Constant-speed geodesic property of McCann interpolation.** Along an optimal plan `π`
between probability measures `μ` and `ν` with finite second moments, the `W₂` distance between
interpolants at times `s, t ∈ [0, 1]` equals `|s - t| * W₂(μ, ν)`. -/
theorem w2_mccannInterp_eq {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (TauCeti.wassersteinEDist 2 (mccannInterp π s) (mccannInterp π t)).toReal =
      |s - t| * (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  let γ : unitInterval → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    fun u ↦ ⟨mccannInterp π u, (isProbabilityMeasure_mccannInterp hμ2 hν2 hπ u).1⟩
  have hγ0 : (γ 0 : Measure (EuclideanSpace ℝ (Fin d))) = μ := mccannInterp_zero hπ
  have hγ1 : (γ 1 : Measure (EuclideanSpace ℝ (Fin d))) = ν := mccannInterp_one hπ
  have hdisp : IsDisplacementInterpolation 2 γ :=
    isDisplacementInterpolation_of_map_smul_add_smul
      (by simpa only [hγ0, hγ1] using hπ.2) (fun _ ↦ rfl)
  have hfin : wassersteinEDist 2 (γ 0 : Measure (EuclideanSpace ℝ (Fin d)))
      (γ 1 : Measure (EuclideanSpace ℝ (Fin d))) ≠ ∞ := by
    rw [hγ0, hγ1]
    exact w2_ne_top hμ2 hν2
  have hed := hdisp.wassersteinEDist_eq one_le_two hfin ⟨s, hs⟩ ⟨t, ht⟩
  have heq : wassersteinEDist 2 (mccannInterp π s) (mccannInterp π t) =
      ENNReal.ofReal |s - t| * wassersteinEDist 2 μ ν := by
    simpa only [γ, ProbabilityMeasure.coe_mk, hγ0, hγ1, edist_dist, Subtype.dist_eq,
      Real.dist_eq] using hed
  rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Distance from the left endpoint along a McCann geodesic: for `t ∈ [0, 1]`,
`W₂(μ, (P_t)_# π) = t * W₂(μ, ν)`. -/
theorem w2_left_mccannInterp {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (TauCeti.wassersteinEDist 2 μ (mccannInterp π t)).toReal =
      t * (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  have h := w2_mccannInterp_eq hμ2 hν2 hπ (Set.left_mem_Icc.2 zero_le_one) ht
  rw [mccannInterp_zero hπ, zero_sub, abs_neg, abs_of_nonneg ht.1] at h
  exact h

/-- Distance to the right endpoint along a McCann geodesic: for `t ∈ [0, 1]`,
`W₂((P_t)_# π, ν) = (1 - t) * W₂(μ, ν)`. -/
theorem w2_mccannInterp_right {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (TauCeti.wassersteinEDist 2 (mccannInterp π t) ν).toReal =
      (1 - t) * (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  have h := w2_mccannInterp_eq hμ2 hν2 hπ ht (Set.right_mem_Icc.2 zero_le_one)
  rw [mccannInterp_one hπ, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at h
  exact h

/-- **McCann interpolants are quadratic Wasserstein barycenters.** For any `t ∈ [0, 1]`, the
McCann interpolant `(P_t)_# π` is a `2`-Wasserstein barycenter of `![μ, ν]` with weights
`![1 - t, t]`. -/
theorem isWassersteinBarycenter_mccannInterp {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.IsWassersteinBarycenter ![μ, ν] ![1 - t, t] (mccannInterp π t) := by
  obtain ⟨hprob_t, hmom_t⟩ := isProbabilityMeasure_mccannInterp hμ2 hν2 hπ t
  have hw : IsSimplexWeight ![1 - t, t] := by
    refine ⟨Fin.forall_fin_two.2 ⟨sub_nonneg.2 ht.2, ht.1⟩, ?_⟩
    simp [Fin.sum_univ_two]
  have hD : ∀ j : Fin 2, IsProbabilityMeasure (![μ, ν] j) ∧ HasFiniteMoment 2 (![μ, ν] j) :=
    Fin.forall_fin_two.2 ⟨⟨‹_›, hμ2⟩, ⟨‹_›, hν2⟩⟩
  rw [isWassersteinBarycenter_iff_real]
  refine ⟨hw, hprob_t, hmom_t, hD, fun σ ⟨hσ_prob, hσ2⟩ ↦ ?_⟩
  change ∑ j : Fin 2, ![1 - t, t] j *
      (wassersteinEDist 2 (mccannInterp π t) (![μ, ν] j)).toReal ^ 2 ≤
    ∑ j : Fin 2, ![1 - t, t] j * (wassersteinEDist 2 σ (![μ, ν] j)).toReal ^ 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  set μt := mccannInterp π t
  set D := (wassersteinEDist 2 μ ν).toReal
  set a := (wassersteinEDist 2 σ μ).toReal
  set b := (wassersteinEDist 2 σ ν).toReal
  have hleft : (wassersteinEDist 2 μt μ).toReal = t * D := by
    rw [w2_toReal_comm, w2_left_mccannInterp hμ2 hν2 hπ ht]
  have hright : (wassersteinEDist 2 μt ν).toReal = (1 - t) * D :=
    w2_mccannInterp_right hμ2 hν2 hπ ht
  have htri : D ≤ a + b := by
    have h := w2_toReal_triangle μ σ ν hμ2 hσ2 hν2
    rwa [w2_toReal_comm μ σ] at h
  have h1 : 0 ≤ (1 - t) * (a - t * D) ^ 2 :=
    mul_nonneg (sub_nonneg.2 ht.2) (sq_nonneg _)
  have h2 : 0 ≤ t * (b - (1 - t) * D) ^ 2 :=
    mul_nonneg ht.1 (sq_nonneg _)
  have h3 : 0 ≤ 2 * t * (1 - t) * D * (a + b - D) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ht.1) (sub_nonneg.2 ht.2))
      ENNReal.toReal_nonneg) (sub_nonneg.2 htri)
  rw [hleft, hright]
  linarith

end McCannInterpolation

/-! ### 2. Geodesic Containment `M(μ, ν)` -/

section GeodesicContainment

/-- Plan-level McCann geodesic containment: the McCann interpolation of `πtilde` over some
subinterval `[a, b] ⊆ [0, 1]` covers the entire McCann interpolation of `π` over `[0, 1]`. -/
def ContainsMcCannInterpPlan {d : ℕ}
    (πtilde π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc a b, mccannInterp πtilde s = mccannInterp π t

/-- Definitional unfolding of `ContainsMcCannInterpPlan`. -/
theorem containsMcCannInterpPlan_def {d : ℕ}
    (πtilde π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    ContainsMcCannInterpPlan πtilde π =
      (∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc a b, mccannInterp πtilde s = mccannInterp π t) :=
  rfl

/-- Characterization of `ContainsMcCannInterpPlan`. -/
@[simp, grind =]
theorem containsMcCannInterpPlan_iff {d : ℕ}
    {πtilde π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    ContainsMcCannInterpPlan πtilde π ↔
      ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc a b, mccannInterp πtilde s = mccannInterp π t :=
  Iff.rfl

/-- Pairwise McCann geodesic containment `(μtilde, νtilde) ∈ M(μ, ν)`: there exist optimal
transport plans `π` for `(μ, ν)` and `πtilde` for `(μtilde, νtilde)` such that `πtilde` contains
the McCann interpolation of `π`. -/
def ContainsMcCannInterp {d : ℕ}
    (μtilde νtilde μ ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ π πtilde, IsOptPlan μ ν π ∧ IsOptPlan μtilde νtilde πtilde ∧ ContainsMcCannInterpPlan πtilde π

/-- Definitional unfolding of `ContainsMcCannInterp`. -/
theorem containsMcCannInterp_def {d : ℕ}
    (μtilde νtilde μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    ContainsMcCannInterp μtilde νtilde μ ν =
      (∃ π πtilde,
        IsOptPlan μ ν π ∧ IsOptPlan μtilde νtilde πtilde ∧ ContainsMcCannInterpPlan πtilde π) :=
  rfl

/-- Characterization of `ContainsMcCannInterp`. -/
@[simp, grind =]
theorem containsMcCannInterp_iff {d : ℕ}
    {μtilde νtilde μ ν : Measure (EuclideanSpace ℝ (Fin d))} :
    ContainsMcCannInterp μtilde νtilde μ ν ↔
      ∃ π πtilde,
        IsOptPlan μ ν π ∧ IsOptPlan μtilde νtilde πtilde ∧ ContainsMcCannInterpPlan πtilde π :=
  Iff.rfl

/-- Orientation-preserving McCann geodesic containment: `πtilde` traverses `μ` at `a` and `ν` at
`b` with `0 ≤ a ≤ b ≤ 1` and covers every McCann interpolant of `(μ, ν)` on `[a, b]`. -/
def ContainsMcCannInterpOriented {d : ℕ}
    (μtilde νtilde μ ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ π πtilde, IsOptPlan μ ν π ∧ IsOptPlan μtilde νtilde πtilde ∧
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      mccannInterp πtilde a = μ ∧ mccannInterp πtilde b = ν ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc a b, mccannInterp πtilde s = mccannInterp π t

/-- Definitional unfolding of `ContainsMcCannInterpOriented`. -/
theorem containsMcCannInterpOriented_def {d : ℕ}
    (μtilde νtilde μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    ContainsMcCannInterpOriented μtilde νtilde μ ν =
      (∃ π πtilde, IsOptPlan μ ν π ∧ IsOptPlan μtilde νtilde πtilde ∧
        ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
          mccannInterp πtilde a = μ ∧ mccannInterp πtilde b = ν ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            ∃ s ∈ Set.Icc a b, mccannInterp πtilde s = mccannInterp π t) :=
  rfl

/-- Characterization of `ContainsMcCannInterpOriented`. -/
@[simp, grind =]
theorem containsMcCannInterpOriented_iff {d : ℕ}
    {μtilde νtilde μ ν : Measure (EuclideanSpace ℝ (Fin d))} :
    ContainsMcCannInterpOriented μtilde νtilde μ ν ↔
      ∃ π πtilde, IsOptPlan μ ν π ∧ IsOptPlan μtilde νtilde πtilde ∧
        ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
          mccannInterp πtilde a = μ ∧ mccannInterp πtilde b = ν ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            ∃ s ∈ Set.Icc a b, mccannInterp πtilde s = mccannInterp π t :=
  Iff.rfl

/-- Reflexivity of McCann geodesic containment: `(μ, ν) ∈ M(μ, ν)`. -/
theorem containsMcCannInterp_self {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν) :
    ContainsMcCannInterp μ ν μ ν := by
  obtain ⟨π, hπ⟩ := exists_isOptPlan μ ν hμ2 hν2
  exact ⟨π, π, hπ, hπ, 0, 1, le_rfl, zero_le_one, le_rfl, fun t ht ↦ ⟨t, ht, rfl⟩⟩

/-- Orientation-reversal symmetry of McCann geodesic containment: `(ν, μ) ∈ M(μ, ν)` via the
swapped optimal plan and parameter reversal `s = 1 - t`. -/
theorem containsMcCannInterp_swap {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν) :
    ContainsMcCannInterp ν μ μ ν := by
  obtain ⟨π, hπ⟩ := exists_isOptPlan μ ν hμ2 hν2
  refine ⟨π, π.map Prod.swap, hπ, (mccannInterp_symm hπ 0).1,
    0, 1, le_rfl, zero_le_one, le_rfl, fun t ht ↦ ?_⟩
  exact ⟨1 - t, ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩, (mccannInterp_symm hπ t).2⟩

/-- Reflexivity of orientation-preserving McCann geodesic containment. -/
theorem containsMcCannInterpOriented_self {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν) :
    ContainsMcCannInterpOriented μ ν μ ν := by
  obtain ⟨π, hπ⟩ := exists_isOptPlan μ ν hμ2 hν2
  exact ⟨π, π, hπ, hπ, 0, 1, le_rfl, zero_le_one, le_rfl,
    mccannInterp_zero hπ, mccannInterp_one hπ, fun t ht ↦ ⟨t, ht, rfl⟩⟩

end GeodesicContainment

/-! ### 3. One-Sided Geodesic Extension Penalty -/

section GeodesicExtension

/-- Two-atom quadratic Wasserstein geometric sparse regularizer objective:
`pairRegObj μ₁ μ₂ s target = (1 - s) * W₂(μ₁, target)^2 + s * W₂(μ₂, target)^2`. -/
def pairRegObj {d : ℕ}
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (target : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (1 - s) * (TauCeti.wassersteinEDist 2 μ₁ target).toReal ^ 2 +
    s * (TauCeti.wassersteinEDist 2 μ₂ target).toReal ^ 2

/-- Definitional unfolding of `pairRegObj`. -/
theorem pairRegObj_def {d : ℕ}
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (target : Measure (EuclideanSpace ℝ (Fin d))) :
    pairRegObj μ₁ μ₂ s target =
      (1 - s) * (TauCeti.wassersteinEDist 2 μ₁ target).toReal ^ 2 +
        s * (TauCeti.wassersteinEDist 2 μ₂ target).toReal ^ 2 :=
  rfl

/-- Evaluation of `pairRegObj` along a McCann displacement interpolant:
`pairRegObj μ ν t ((P_t)_# π) = t * (1 - t) * W₂(μ, ν)^2` for `t ∈ [0, 1]`. -/
theorem pairRegObj_mccannInterp {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pairRegObj μ ν t (mccannInterp π t) =
      t * (1 - t) * (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := by
  rw [pairRegObj, w2_left_mccannInterp hμ2 hν2 hπ ht, w2_toReal_comm ν,
    w2_mccannInterp_right hμ2 hν2 hπ ht]
  ring

/-- **Exact gap identity for one-sided McCann geodesic extensions.** If `(μ, νtilde)` contains
the McCann interpolation between `μ` and `ν` and `(P_s)_# πtilde = (P_t)_# π =: μ_t` with
`s, t ∈ [0, 1]`, then
`pairRegObj μ νtilde s μ_t - pairRegObj μ ν t μ_t = t * W₂(μ, ν) * W₂(ν, νtilde)`. -/
theorem pairRegObj_extension_sub_eq {d : ℕ}
    {μ ν νtilde : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure νtilde]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    (hνtilde2 : HasFiniteMoment 2 νtilde)
    {π πtilde : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) (hπtilde : IsOptPlan μ νtilde πtilde)
    (hcont : ContainsMcCannInterpPlan πtilde π)
    {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hmatch : mccannInterp πtilde s = mccannInterp π t) :
    pairRegObj μ νtilde s (mccannInterp π t) - pairRegObj μ ν t (mccannInterp π t) =
      t * (TauCeti.wassersteinEDist 2 μ ν).toReal *
        (TauCeti.wassersteinEDist 2 ν νtilde).toReal := by
  obtain ⟨a, b, ha, -, hb, hcov⟩ := hcont
  obtain ⟨b₁, hb₁, hν_eq⟩ := hcov 1 (Set.right_mem_Icc.2 zero_le_one)
  rw [mccannInterp_one hπ] at hν_eq
  have hb₁_icc : b₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hb₁.1, hb₁.2.trans hb⟩
  set D := (wassersteinEDist 2 μ ν).toReal
  set Dtilde := (wassersteinEDist 2 μ νtilde).toReal
  set W := (wassersteinEDist 2 ν νtilde).toReal
  have hsD : s * Dtilde = t * D := by
    have h1 := w2_left_mccannInterp hμ2 hνtilde2 hπtilde hs
    have h2 := w2_left_mccannInterp hμ2 hν2 hπ ht
    rw [hmatch] at h1
    exact h1.symm.trans h2
  have hD_eq : D = b₁ * Dtilde := by
    have h := w2_left_mccannInterp hμ2 hνtilde2 hπtilde hb₁_icc
    rwa [hν_eq] at h
  have hW_eq : W = (1 - b₁) * Dtilde := by
    have h := w2_mccannInterp_right hμ2 hνtilde2 hπtilde hb₁_icc
    rwa [hν_eq] at h
  have hDtilde_eq : Dtilde = D + W := by
    rw [hD_eq, hW_eq]
    ring
  nth_rewrite 1 [← hmatch]
  rw [pairRegObj_mccannInterp hμ2 hνtilde2 hπtilde hs,
    pairRegObj_mccannInterp hμ2 hν2 hπ ht]
  have hgoal : s * (1 - s) * Dtilde ^ 2 - t * (1 - t) * D ^ 2 =
      (s * Dtilde) * (Dtilde - s * Dtilde) - t * (1 - t) * D ^ 2 := by
    ring
  rw [hgoal, hsD, hDtilde_eq]
  ring

/-- **One-sided McCann geodesic extension inequality.** Extending a McCann geodesic segment
`(μ, ν)` to `(μ, νtilde) ∈ M(μ, ν)` never decreases the geometric sparse regularizer objective at
any interpolant `μ_t = (P_t)_# π` (`t ∈ [0, 1]`). -/
theorem theorem_1_geodesic_extension {d : ℕ}
    {μ ν νtilde : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure νtilde]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    (hνtilde2 : HasFiniteMoment 2 νtilde)
    {π πtilde : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) (hπtilde : IsOptPlan μ νtilde πtilde)
    (hcont : ContainsMcCannInterpPlan πtilde π)
    {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hmatch : mccannInterp πtilde s = mccannInterp π t) :
    pairRegObj μ ν t (mccannInterp π t) ≤ pairRegObj μ νtilde s (mccannInterp π t) := by
  have hgap := pairRegObj_extension_sub_eq hμ2 hν2 hνtilde2 hπ hπtilde hcont ht hs hmatch
  have hnonneg : 0 ≤ t * (wassersteinEDist 2 μ ν).toReal *
      (wassersteinEDist 2 ν νtilde).toReal :=
    mul_nonneg (mul_nonneg ht.1 ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  linarith

/-- **One-sided McCann geodesic extension inequality (measure-pair form).** If `(μ, νtilde)` lies
in `M(μ, ν)` (`ContainsMcCannInterp μ νtilde μ ν`), then for any optimal plans `π` of `(μ, ν)` and
`πtilde` of `(μ, νtilde)` and any `t, s ∈ [0, 1]` with `(P_s)_# πtilde = (P_t)_# π =: μ_t`,
`pairRegObj μ ν t μ_t ≤ pairRegObj μ νtilde s μ_t`. -/
theorem theorem_1_geodesic_extension_of_containsMcCannInterp {d : ℕ}
    {μ ν νtilde : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure νtilde]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    (hνtilde2 : HasFiniteMoment 2 νtilde)
    {π πtilde : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) (hπtilde : IsOptPlan μ νtilde πtilde)
    (hcont : ContainsMcCannInterp μ νtilde μ ν)
    {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hmatch : mccannInterp πtilde s = mccannInterp π t) :
    pairRegObj μ ν t (mccannInterp π t) ≤ pairRegObj μ νtilde s (mccannInterp π t) := by
  obtain ⟨π₀, πtilde₀, hπ₀, hπtilde₀, a, b, ha, -, hb, hcov⟩ := hcont
  obtain ⟨b₁, hb₁, hν_eq⟩ := hcov 1 (Set.right_mem_Icc.2 zero_le_one)
  rw [mccannInterp_one hπ₀] at hν_eq
  have hb₁_icc : b₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hb₁.1, hb₁.2.trans hb⟩
  set D := (wassersteinEDist 2 μ ν).toReal
  set Dtilde := (wassersteinEDist 2 μ νtilde).toReal
  set W := (wassersteinEDist 2 ν νtilde).toReal
  have hsD : s * Dtilde = t * D := by
    have h1 := w2_left_mccannInterp hμ2 hνtilde2 hπtilde hs
    have h2 := w2_left_mccannInterp hμ2 hν2 hπ ht
    rw [hmatch] at h1
    exact h1.symm.trans h2
  have hD_eq : D = b₁ * Dtilde := by
    have h := w2_left_mccannInterp hμ2 hνtilde2 hπtilde₀ hb₁_icc
    rwa [hν_eq] at h
  have hW_eq : W = (1 - b₁) * Dtilde := by
    have h := w2_mccannInterp_right hμ2 hνtilde2 hπtilde₀ hb₁_icc
    rwa [hν_eq] at h
  have hDtilde_eq : Dtilde = D + W := by
    rw [hD_eq, hW_eq]
    ring
  nth_rewrite 2 [← hmatch]
  rw [pairRegObj_mccannInterp hμ2 hν2 hπ ht,
    pairRegObj_mccannInterp hμ2 hνtilde2 hπtilde hs]
  have hdiff : s * (1 - s) * Dtilde ^ 2 - t * (1 - t) * D ^ 2 = t * D * W := by
    calc s * (1 - s) * Dtilde ^ 2 - t * (1 - t) * D ^ 2
        = (s * Dtilde) * (Dtilde - s * Dtilde) - t * (1 - t) * D ^ 2 := by ring
      _ = (t * D) * ((D + W) - t * D) - t * (1 - t) * D ^ 2 := by rw [hsD, hDtilde_eq]
      _ = t * D * W := by ring
  have hnonneg : 0 ≤ t * D * W :=
    mul_nonneg (mul_nonneg ht.1 ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  linarith

end GeodesicExtension

/-! ### 4. Repaired Dictionary Identifiability -/

section RepairedIdentifiability

private theorem abs_sub_add_abs_sub_eq_of_geodesic_containment {d : ℕ}
    {μ ν μtilde νtilde : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μtilde] [IsProbabilityMeasure νtilde]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    (hμtilde2 : HasFiniteMoment 2 μtilde) (hνtilde2 : HasFiniteMoment 2 νtilde)
    {π πtilde πtilde₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) (hπtilde : IsOptPlan μtilde νtilde πtilde)
    (hπtilde₀ : IsOptPlan μtilde νtilde πtilde₀)
    {a₀ s b₁ t : ℝ}
    (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hμ_eq : mccannInterp πtilde₀ a₀ = μ)
    (hν_eq : mccannInterp πtilde₀ b₁ = ν)
    (hmatch : mccannInterp πtilde s = mccannInterp π t) :
    |a₀ - s| * (wassersteinEDist 2 μtilde νtilde).toReal =
        t * (wassersteinEDist 2 μ ν).toReal ∧
      |s - b₁| * (wassersteinEDist 2 μtilde νtilde).toReal =
        (1 - t) * (wassersteinEDist 2 μ ν).toReal ∧
      |a₀ - b₁| * (wassersteinEDist 2 μtilde νtilde).toReal =
        (wassersteinEDist 2 μ ν).toReal := by
  set D := (wassersteinEDist 2 μ ν).toReal
  set Dtilde := (wassersteinEDist 2 μtilde νtilde).toReal
  set μt := mccannInterp π t
  have hmom_t : HasFiniteMoment 2 μt := (isProbabilityMeasure_mccannInterp hμ2 hν2 hπ t).2
  have hprob_t : IsProbabilityMeasure μt := (isProbabilityMeasure_mccannInterp hμ2 hν2 hπ t).1
  have hD_ab : D = |a₀ - b₁| * Dtilde := by
    have h := w2_mccannInterp_eq hμtilde2 hνtilde2 hπtilde₀ ha₀ hb₁
    rwa [hμ_eq, hν_eq] at h
  have hμ_dist : (wassersteinEDist 2 μtilde μ).toReal = a₀ * Dtilde := by
    have h := w2_left_mccannInterp hμtilde2 hνtilde2 hπtilde₀ ha₀
    rwa [hμ_eq] at h
  have hν_dist : (wassersteinEDist 2 μtilde ν).toReal = b₁ * Dtilde := by
    have h := w2_left_mccannInterp hμtilde2 hνtilde2 hπtilde₀ hb₁
    rwa [hν_eq] at h
  have hμt_dist : (wassersteinEDist 2 μtilde μt).toReal = s * Dtilde := by
    have h := w2_left_mccannInterp hμtilde2 hνtilde2 hπtilde hs
    rwa [hmatch] at h
  have hleft : (wassersteinEDist 2 μ μt).toReal = t * D :=
    w2_left_mccannInterp hμ2 hν2 hπ ht
  have hright : (wassersteinEDist 2 μt ν).toReal = (1 - t) * D :=
    w2_mccannInterp_right hμ2 hν2 hπ ht
  have hle1 : |a₀ - s| * Dtilde ≤ t * D := by
    have h1 := w2_toReal_triangle μtilde μ μt hμtilde2 hμ2 hmom_t
    have h2 := w2_toReal_triangle μtilde μt μ hμtilde2 hmom_t hμ2
    rw [w2_toReal_comm μt μ] at h2
    rw [hμ_dist, hμt_dist, hleft] at h1 h2
    have habs : |a₀ * Dtilde - s * Dtilde| ≤ t * D := abs_le.2 ⟨by linarith, by linarith⟩
    rwa [← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] at habs
  have hle2 : |s - b₁| * Dtilde ≤ (1 - t) * D := by
    have h1 := w2_toReal_triangle μtilde μt ν hμtilde2 hmom_t hν2
    have h2 := w2_toReal_triangle μtilde ν μt hμtilde2 hν2 hmom_t
    rw [w2_toReal_comm ν μt] at h2
    rw [hν_dist, hμt_dist, hright] at h1 h2
    have habs : |s * Dtilde - b₁ * Dtilde| ≤ (1 - t) * D :=
      abs_le.2 ⟨by linarith, by linarith⟩
    rwa [← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] at habs
  have htri_abs : |a₀ - b₁| * Dtilde ≤ |a₀ - s| * Dtilde + |s - b₁| * Dtilde := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub_le a₀ s b₁) ENNReal.toReal_nonneg
  have hsum : |a₀ - s| * Dtilde + |s - b₁| * Dtilde = D := by linarith
  refine ⟨by linarith, by linarith, hD_ab.symm⟩

private theorem between_of_abs_sub_add_abs_sub_eq {a₀ s b₁ : ℝ}
    (h : |a₀ - s| + |s - b₁| = |a₀ - b₁|) :
    (a₀ ≤ s ∧ s ≤ b₁) ∨ (b₁ ≤ s ∧ s ≤ a₀) := by
  rcases le_total a₀ s with has | hsa <;>
    rcases le_total s b₁ with hsb | hbs <;>
    rcases le_total a₀ b₁ with hab | hba <;>
    simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, *] at h
  · exact Or.inl ⟨has, hsb⟩
  · exact Or.inl ⟨has, hsb⟩
  · exact Or.inl ⟨has, by linarith⟩
  · exact Or.inr ⟨hbs, by linarith⟩
  · exact Or.inl ⟨by linarith, hsb⟩
  · exact Or.inr ⟨by linarith, hsa⟩
  · exact Or.inr ⟨hbs, hsa⟩
  · exact Or.inr ⟨hbs, hsa⟩

private theorem pairRegObj_le_of_three_points {d : ℕ}
    {μ ν μtilde νtilde : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μtilde] [IsProbabilityMeasure νtilde]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    (hμtilde2 : HasFiniteMoment 2 μtilde) (hνtilde2 : HasFiniteMoment 2 νtilde)
    {π πtilde πtilde₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) (hπtilde : IsOptPlan μtilde νtilde πtilde)
    (hπtilde₀ : IsOptPlan μtilde νtilde πtilde₀)
    {a₀ s b₁ t : ℝ}
    (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hμ_eq : mccannInterp πtilde₀ a₀ = μ)
    (hν_eq : mccannInterp πtilde₀ b₁ = ν)
    (hmatch : mccannInterp πtilde s = mccannInterp π t) :
    pairRegObj μ ν t (mccannInterp π t) ≤ pairRegObj μtilde νtilde s (mccannInterp π t) := by
  obtain ⟨h1, h2, h3⟩ := abs_sub_add_abs_sub_eq_of_geodesic_containment
    hμ2 hν2 hμtilde2 hνtilde2 hπ hπtilde hπtilde₀ ha₀ hs hb₁ ht hμ_eq hν_eq hmatch
  set D := (wassersteinEDist 2 μ ν).toReal
  set Dtilde := (wassersteinEDist 2 μtilde νtilde).toReal
  nth_rewrite 2 [← hmatch]
  rw [pairRegObj_mccannInterp hμ2 hν2 hπ ht,
    pairRegObj_mccannInterp hμtilde2 hνtilde2 hπtilde hs]
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ Dtilde) with hD0 | hDpos
  · have hD0' : Dtilde = 0 := hD0.symm
    have hD_zero : (wassersteinEDist 2 μ ν).toReal = 0 := by
      change D = 0
      rw [← h3, hD0', mul_zero]
    rw [← hD0, hD_zero]
    simp
  · have habs_sum : |a₀ - s| + |s - b₁| = |a₀ - b₁| := by
      apply mul_right_cancel₀ hDpos.ne'
      linarith
    have hprod_le : |a₀ - s| * |s - b₁| ≤ s * (1 - s) := by
      rcases between_of_abs_sub_add_abs_sub_eq habs_sum with ⟨has, hsb⟩ | ⟨hbs, hsa⟩
      · rw [abs_sub_comm a₀ s, abs_of_nonneg (sub_nonneg.2 has),
          abs_sub_comm s b₁, abs_of_nonneg (sub_nonneg.2 hsb)]
        have hdiff : s * (1 - s) - (s - a₀) * (b₁ - s) =
            a₀ * (b₁ - s) + (1 - b₁) * s := by ring
        nlinarith [ha₀.1, sub_nonneg.2 hsb, sub_nonneg.2 hb₁.2, hs.1]
      · rw [abs_of_nonneg (sub_nonneg.2 hsa), abs_of_nonneg (sub_nonneg.2 hbs)]
        have hdiff : s * (1 - s) - (a₀ - s) * (s - b₁) =
            b₁ * (a₀ - s) + (1 - a₀) * s := by ring
        nlinarith [hb₁.1, sub_nonneg.2 hsa, sub_nonneg.2 ha₀.2, hs.1]
    have hmul_eq : t * (1 - t) * D ^ 2 = (|a₀ - s| * |s - b₁|) * Dtilde ^ 2 := by
      calc t * (1 - t) * D ^ 2
          = (t * D) * ((1 - t) * D) := by ring
        _ = (|a₀ - s| * Dtilde) * (|s - b₁| * Dtilde) := by rw [h1, h2]
        _ = (|a₀ - s| * |s - b₁|) * Dtilde ^ 2 := by ring
    rw [hmul_eq]
    exact mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)

private theorem w2_toReal_pos_of_ne_and_mul_eq {d : ℕ}
    {μ ν μtilde νtilde : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν) (hμν : μ ≠ ν)
    {c : ℝ}
    (hc : c * (wassersteinEDist 2 μtilde νtilde).toReal = (wassersteinEDist 2 μ ν).toReal) :
    0 < (wassersteinEDist 2 μ ν).toReal ∧ 0 < (wassersteinEDist 2 μtilde νtilde).toReal := by
  have hD_pos : 0 < (wassersteinEDist 2 μ ν).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ hμν ((w2_toReal_eq_zero_iff hμ2 hν2).1 h0.symm)
  have hDtilde_pos : 0 < (wassersteinEDist 2 μtilde νtilde).toReal := by
    by_contra hle
    push Not at hle
    have hD0 : (wassersteinEDist 2 μtilde νtilde).toReal = 0 :=
      le_antisymm hle ENNReal.toReal_nonneg
    rw [hD0, mul_zero] at hc
    linarith
  exact ⟨hD_pos, hDtilde_pos⟩

private theorem eq_of_mccannInterp_three_points_ordered {d : ℕ}
    {μ ν μtilde νtilde : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μtilde] [IsProbabilityMeasure νtilde]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    (hμtilde2 : HasFiniteMoment 2 μtilde) (hνtilde2 : HasFiniteMoment 2 νtilde)
    (hμν : μ ≠ ν)
    {π πtilde πtilde₀ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) (hπtilde : IsOptPlan μtilde νtilde πtilde)
    (hπtilde₀ : IsOptPlan μtilde νtilde πtilde₀)
    {a₀ s b₁ t : ℝ}
    (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (has : a₀ ≤ s) (hsb : s ≤ b₁)
    (hμ_eq : mccannInterp πtilde₀ a₀ = μ)
    (hν_eq : mccannInterp πtilde₀ b₁ = ν)
    (hmatch : mccannInterp πtilde s = mccannInterp π t)
    (hmin : pairRegObj μtilde νtilde s (mccannInterp π t) ≤
      pairRegObj μ ν t (mccannInterp π t)) :
    μtilde = μ ∧ νtilde = ν := by
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
  obtain ⟨h1, h2, h3⟩ := abs_sub_add_abs_sub_eq_of_geodesic_containment
    hμ2 hν2 hμtilde2 hνtilde2 hπ hπtilde hπtilde₀ ha₀ hs hb₁ ht_icc hμ_eq hν_eq hmatch
  rw [abs_sub_comm a₀ s, abs_of_nonneg (sub_nonneg.2 has)] at h1
  rw [abs_sub_comm s b₁, abs_of_nonneg (sub_nonneg.2 hsb)] at h2
  rw [abs_sub_comm a₀ b₁, abs_of_nonneg (sub_nonneg.2 (has.trans hsb))] at h3
  set D := (wassersteinEDist 2 μ ν).toReal
  set Dtilde := (wassersteinEDist 2 μtilde νtilde).toReal
  obtain ⟨hD_pos, hDtilde_pos⟩ := w2_toReal_pos_of_ne_and_mul_eq hμ2 hν2 hμν h3
  have hsa_pos : 0 < s - a₀ := by
    have hmul : 0 < (s - a₀) * Dtilde := by rw [h1]; exact mul_pos ht.1 hD_pos
    exact pos_of_mul_pos_left hmul ENNReal.toReal_nonneg
  have hbs_pos : 0 < b₁ - s := by
    have hmul : 0 < (b₁ - s) * Dtilde := by
      rw [h2]; exact mul_pos (sub_pos.2 ht.2) hD_pos
    exact pos_of_mul_pos_left hmul ENNReal.toReal_nonneg
  have hs_pos : 0 < s := by linarith [ha₀.1]
  nth_rewrite 1 [← hmatch] at hmin
  rw [pairRegObj_mccannInterp hμ2 hν2 hπ ht_icc,
    pairRegObj_mccannInterp hμtilde2 hνtilde2 hπtilde hs] at hmin
  have hmul_eq : t * (1 - t) * D ^ 2 = ((s - a₀) * (b₁ - s)) * Dtilde ^ 2 := by
    calc t * (1 - t) * D ^ 2
        = (t * D) * ((1 - t) * D) := by ring
      _ = ((s - a₀) * Dtilde) * ((b₁ - s) * Dtilde) := by rw [h1, h2]
      _ = ((s - a₀) * (b₁ - s)) * Dtilde ^ 2 := by ring
  rw [hmul_eq] at hmin
  have hprod_le : s * (1 - s) ≤ (s - a₀) * (b₁ - s) := by
    by_contra hgt
    push Not at hgt
    have hlt := mul_lt_mul_of_pos_right hgt (sq_pos_of_pos hDtilde_pos)
    linarith
  have hsum_le : a₀ * (b₁ - s) + (1 - b₁) * s ≤ 0 := by linarith
  have ha₀_zero : a₀ = 0 := by
    have hterm1 : a₀ * (b₁ - s) ≤ 0 :=
      by linarith [mul_nonneg (sub_nonneg.2 hb₁.2) hs_pos.le]
    have hterm2 : 0 ≤ a₀ * (b₁ - s) := mul_nonneg ha₀.1 hbs_pos.le
    rcases mul_eq_zero.1 (le_antisymm hterm1 hterm2) with h | h
    · exact h
    · linarith
  have hb₁_one : b₁ = 1 := by
    have hterm1 : (1 - b₁) * s ≤ 0 :=
      by linarith [mul_nonneg ha₀.1 hbs_pos.le]
    have hterm2 : 0 ≤ (1 - b₁) * s := mul_nonneg (sub_nonneg.2 hb₁.2) hs_pos.le
    rcases mul_eq_zero.1 (le_antisymm hterm1 hterm2) with h | h
    · linarith
    · linarith
  rw [ha₀_zero, mccannInterp_zero hπtilde₀] at hμ_eq
  rw [hb₁_one, mccannInterp_one hπtilde₀] at hν_eq
  exact ⟨hμ_eq, hν_eq⟩

/-- **Global optimality of the generating pair.** For any `t ∈ [0, 1]` and `μ_t = (P_t)_# π`,
`(μ, ν)` minimizes `pairRegObj μtilde νtilde s μ_t` over all `(μtilde, νtilde) ∈ M(μ, ν)` and all
`s ∈ [0, 1]` satisfying `(P_s)_# πtilde = μ_t`. -/
theorem corollary_1_global_min {d : ℕ}
    {μ ν μtilde νtilde : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μtilde] [IsProbabilityMeasure νtilde]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    (hμtilde2 : HasFiniteMoment 2 μtilde) (hνtilde2 : HasFiniteMoment 2 νtilde)
    {π πtilde : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) (hπtilde : IsOptPlan μtilde νtilde πtilde)
    (hcont : ContainsMcCannInterp μtilde νtilde μ ν)
    {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hmatch : mccannInterp πtilde s = mccannInterp π t) :
    pairRegObj μ ν t (mccannInterp π t) ≤ pairRegObj μtilde νtilde s (mccannInterp π t) := by
  obtain ⟨π₀, πtilde₀, hπ₀, hπtilde₀, a, b, ha, -, hb, hcov⟩ := hcont
  obtain ⟨a₀, ha₀, hμ_eq⟩ := hcov 0 (Set.left_mem_Icc.2 zero_le_one)
  obtain ⟨b₁, hb₁, hν_eq⟩ := hcov 1 (Set.right_mem_Icc.2 zero_le_one)
  rw [mccannInterp_zero hπ₀] at hμ_eq
  rw [mccannInterp_one hπ₀] at hν_eq
  have ha₀_icc : a₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans ha₀.1, ha₀.2.trans hb⟩
  have hb₁_icc : b₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hb₁.1, hb₁.2.trans hb⟩
  exact pairRegObj_le_of_three_points hμ2 hν2 hμtilde2 hνtilde2 hπ hπtilde hπtilde₀
    ha₀_icc hs hb₁_icc ht hμ_eq hν_eq hmatch

/-- **Interior identifiability up to orientation swap (measure-pair containment form).** When
`μ ≠ ν` and `t ∈ (0, 1)`, any pair `(μtilde, νtilde) ∈ M(μ, ν)` that reconstructs
`μ_t = (P_t)_# π` at some `s ∈ [0, 1]` with regularizer value at most `pairRegObj μ ν t μ_t`
must equal either `(μ, ν)` or `(ν, μ)`. -/
theorem corollary_1_interior_unique_up_to_swap_of_containsMcCannInterp {d : ℕ}
    {μ ν μtilde νtilde : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μtilde] [IsProbabilityMeasure νtilde]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    (hμtilde2 : HasFiniteMoment 2 μtilde) (hνtilde2 : HasFiniteMoment 2 νtilde)
    (hμν : μ ≠ ν)
    {π πtilde : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) (hπtilde : IsOptPlan μtilde νtilde πtilde)
    (hcont : ContainsMcCannInterp μtilde νtilde μ ν)
    {t s : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hmatch : mccannInterp πtilde s = mccannInterp π t)
    (hmin : pairRegObj μtilde νtilde s (mccannInterp π t) ≤
      pairRegObj μ ν t (mccannInterp π t)) :
    (μtilde = μ ∧ νtilde = ν) ∨ (μtilde = ν ∧ νtilde = μ) := by
  obtain ⟨π₀, πtilde₀, hπ₀, hπtilde₀, a, b, ha, -, hb, hcov⟩ := hcont
  obtain ⟨a₀, ha₀, hμ_eq⟩ := hcov 0 (Set.left_mem_Icc.2 zero_le_one)
  obtain ⟨b₁, hb₁, hν_eq⟩ := hcov 1 (Set.right_mem_Icc.2 zero_le_one)
  rw [mccannInterp_zero hπ₀] at hμ_eq
  rw [mccannInterp_one hπ₀] at hν_eq
  have ha₀_icc : a₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans ha₀.1, ha₀.2.trans hb⟩
  have hb₁_icc : b₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hb₁.1, hb₁.2.trans hb⟩
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
  obtain ⟨h1, h2, h3⟩ := abs_sub_add_abs_sub_eq_of_geodesic_containment
    hμ2 hν2 hμtilde2 hνtilde2 hπ hπtilde hπtilde₀ ha₀_icc hs hb₁_icc ht_icc hμ_eq hν_eq hmatch
  obtain ⟨-, hDtilde_pos⟩ := w2_toReal_pos_of_ne_and_mul_eq hμ2 hν2 hμν h3
  have habs_sum : |a₀ - s| + |s - b₁| = |a₀ - b₁| := by
    apply mul_right_cancel₀ hDtilde_pos.ne'
    linarith
  rcases between_of_abs_sub_add_abs_sub_eq habs_sum with ⟨has, hsb⟩ | ⟨hbs, hsa⟩
  · exact Or.inl (eq_of_mccannInterp_three_points_ordered hμ2 hν2 hμtilde2 hνtilde2
      hμν hπ hπtilde hπtilde₀ ha₀_icc hs hb₁_icc ht has hsb hμ_eq hν_eq hmatch hmin)
  · obtain ⟨hπ_swap, hinterp_swap⟩ := mccannInterp_symm hπ t
    have ht_swap : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.2 ht.2, sub_lt_self 1 ht.1⟩
    have hmatch_swap : mccannInterp πtilde s = mccannInterp (π.map Prod.swap) (1 - t) :=
      hmatch.trans hinterp_swap.symm
    have hmin_swap : pairRegObj μtilde νtilde s (mccannInterp (π.map Prod.swap) (1 - t)) ≤
        pairRegObj ν μ (1 - t) (mccannInterp (π.map Prod.swap) (1 - t)) := by
      rw [← hmatch_swap, hmatch]
      calc pairRegObj μtilde νtilde s (mccannInterp π t)
          ≤ pairRegObj μ ν t (mccannInterp π t) := hmin
        _ = pairRegObj ν μ (1 - t) (mccannInterp π t) := by
          rw [pairRegObj, pairRegObj, sub_sub_cancel]
          ring
    exact Or.inr (eq_of_mccannInterp_three_points_ordered hν2 hμ2 hμtilde2 hνtilde2
      hμν.symm hπ_swap hπtilde hπtilde₀ hb₁_icc hs ha₀_icc ht_swap hbs hsa hν_eq hμ_eq
      hmatch_swap hmin_swap)

/-- **Interior identifiability up to orientation swap.** When `μ ≠ ν` and `t ∈ (0, 1)` is a
strictly interior parameter, any pair `(μtilde, νtilde)` containing the McCann interpolation of
`(μ, ν)` that reconstructs `μ_t = (P_t)_# π` at some `s ∈ [0, 1]` with regularizer value at most
`pairRegObj μ ν t μ_t` must equal either `(μ, ν)` or `(ν, μ)`. -/
theorem corollary_1_interior_unique_up_to_swap {d : ℕ}
    {μ ν μtilde νtilde : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μtilde] [IsProbabilityMeasure νtilde]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    (hμtilde2 : HasFiniteMoment 2 μtilde) (hνtilde2 : HasFiniteMoment 2 νtilde)
    (hμν : μ ≠ ν)
    {π πtilde : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) (hπtilde : IsOptPlan μtilde νtilde πtilde)
    (hcont : ContainsMcCannInterpPlan πtilde π)
    {t s : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hmatch : mccannInterp πtilde s = mccannInterp π t)
    (hmin : pairRegObj μtilde νtilde s (mccannInterp π t) ≤
      pairRegObj μ ν t (mccannInterp π t)) :
    (μtilde = μ ∧ νtilde = ν) ∨ (μtilde = ν ∧ νtilde = μ) :=
  corollary_1_interior_unique_up_to_swap_of_containsMcCannInterp
    hμ2 hν2 hμtilde2 hνtilde2 hμν hπ hπtilde ⟨π, πtilde, hπ, hπtilde, hcont⟩ ht hs hmatch hmin

/-- **Strict uniqueness under orientation-preserving containment.** When `μ ≠ ν` and `t ∈ (0, 1)`,
any pair `(μtilde, νtilde)` satisfying `ContainsMcCannInterpOriented μtilde νtilde μ ν` that
reconstructs `μ_t = (P_t)_# π` at some `s ∈ [0, 1]` and minimizes `pairRegObj` must equal
`(μ, ν)`. -/
theorem corollary_1_interior_unique_oriented {d : ℕ}
    {μ ν μtilde νtilde : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μtilde] [IsProbabilityMeasure νtilde]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    (hμtilde2 : HasFiniteMoment 2 μtilde) (hνtilde2 : HasFiniteMoment 2 νtilde)
    (hμν : μ ≠ ν)
    {π πtilde : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) (hπtilde : IsOptPlan μtilde νtilde πtilde)
    (hcont : ContainsMcCannInterpOriented μtilde νtilde μ ν)
    {t s : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hmatch : mccannInterp πtilde s = mccannInterp π t)
    (hmin : pairRegObj μtilde νtilde s (mccannInterp π t) ≤
      pairRegObj μ ν t (mccannInterp π t)) :
    μtilde = μ ∧ νtilde = ν := by
  obtain ⟨π₀, πtilde₀, -, hπtilde₀, a, b, ha, hab, hb, hμa, hνb, -⟩ := hcont
  have ha_icc : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hb_icc : b ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
  obtain ⟨h1, h2, h3⟩ := abs_sub_add_abs_sub_eq_of_geodesic_containment
    hμ2 hν2 hμtilde2 hνtilde2 hπ hπtilde hπtilde₀ ha_icc hs hb_icc ht_icc hμa hνb hmatch
  obtain ⟨-, hDtilde_pos⟩ := w2_toReal_pos_of_ne_and_mul_eq hμ2 hν2 hμν h3
  have habs_sum : |a - s| + |s - b| = |a - b| := by
    apply mul_right_cancel₀ hDtilde_pos.ne'
    linarith
  have hs_between : a ≤ s ∧ s ≤ b := by
    rcases between_of_abs_sub_add_abs_sub_eq habs_sum with h | ⟨hbs, hsa⟩
    · exact h
    · have hab_eq : a = b := le_antisymm hab (hbs.trans hsa)
      exact absurd (hμa.symm.trans (hab_eq ▸ hνb)) hμν
  exact eq_of_mccannInterp_three_points_ordered hμ2 hν2 hμtilde2 hνtilde2
    hμν hπ hπtilde hπtilde₀ ha_icc hs hb_icc ht hs_between.1 hs_between.2 hμa hνb hmatch hmin

/-- **Finite-dataset summed-regularizer identifiability up to swap.** For a finite dataset of
barycenters `μ_{t_i} = (P_{t_i})_# π` (`i : Fin n`, `t_i ∈ [0, 1]`) containing at least one
strictly interior observation `t_{i₀} ∈ (0, 1)`, any pair `(μtilde, νtilde) ∈ M(μ, ν)` that
reconstructs all observations at parameters `s_i ∈ [0, 1]` while minimizing the summed geometric
sparse regularizer must equal `(μ, ν)` or `(ν, μ)`. -/
theorem corollary_1_multipoint_unique_up_to_swap {d n : ℕ}
    {μ ν μtilde νtilde : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μtilde] [IsProbabilityMeasure νtilde]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    (hμtilde2 : HasFiniteMoment 2 μtilde) (hνtilde2 : HasFiniteMoment 2 νtilde)
    (hμν : μ ≠ ν)
    {π πtilde : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) (hπtilde : IsOptPlan μtilde νtilde πtilde)
    (hcont : ContainsMcCannInterp μtilde νtilde μ ν)
    {t s : Fin n → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1)
    (hmatch : ∀ i, mccannInterp πtilde (s i) = mccannInterp π (t i))
    (hint : ∃ i₀, t i₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hmin : ∑ i, pairRegObj μtilde νtilde (s i) (mccannInterp π (t i)) ≤
      ∑ i, pairRegObj μ ν (t i) (mccannInterp π (t i))) :
    (μtilde = μ ∧ νtilde = ν) ∨ (μtilde = ν ∧ νtilde = μ) := by
  have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      pairRegObj μ ν (t i) (mccannInterp π (t i)) ≤
        pairRegObj μtilde νtilde (s i) (mccannInterp π (t i)) :=
    fun i _ ↦ corollary_1_global_min hμ2 hν2 hμtilde2 hνtilde2 hπ hπtilde hcont
      (ht i) (hs i) (hmatch i)
  have hsum_le : ∑ i, pairRegObj μ ν (t i) (mccannInterp π (t i)) ≤
      ∑ i, pairRegObj μtilde νtilde (s i) (mccannInterp π (t i)) :=
    Finset.sum_le_sum hterm_le
  have hterm_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).1 (le_antisymm hsum_le hmin)
  obtain ⟨i₀, hi₀⟩ := hint
  have hmin₀ : pairRegObj μtilde νtilde (s i₀) (mccannInterp π (t i₀)) ≤
      pairRegObj μ ν (t i₀) (mccannInterp π (t i₀)) :=
    (hterm_eq i₀ (Finset.mem_univ i₀)).symm.le
  exact corollary_1_interior_unique_up_to_swap_of_containsMcCannInterp
    hμ2 hν2 hμtilde2 hνtilde2 hμν hπ hπtilde hcont hi₀ (hs i₀) (hmatch i₀) hmin₀

/-- **Finite-dataset summed-regularizer identifiability under oriented containment.** For a finite
dataset of barycenters `μ_{t_i} = (P_{t_i})_# π` (`i : Fin n`, `t_i ∈ [0, 1]`) containing at least
one strictly interior observation `t_{i₀} ∈ (0, 1)`, any pair `(μtilde, νtilde)` satisfying
`ContainsMcCannInterpOriented μtilde νtilde μ ν` that reconstructs all observations at parameters
`s_i ∈ [0, 1]` while minimizing the summed geometric sparse regularizer must equal `(μ, ν)`. -/
theorem corollary_1_multipoint_unique {d n : ℕ}
    {μ ν μtilde νtilde : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μtilde] [IsProbabilityMeasure νtilde]
    (hμ2 : HasFiniteMoment 2 μ) (hν2 : HasFiniteMoment 2 ν)
    (hμtilde2 : HasFiniteMoment 2 μtilde) (hνtilde2 : HasFiniteMoment 2 νtilde)
    (hμν : μ ≠ ν)
    {π πtilde : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsOptPlan μ ν π) (hπtilde : IsOptPlan μtilde νtilde πtilde)
    (hcont : ContainsMcCannInterpOriented μtilde νtilde μ ν)
    {t s : Fin n → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1)
    (hmatch : ∀ i, mccannInterp πtilde (s i) = mccannInterp π (t i))
    (hint : ∃ i₀, t i₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hmin : ∑ i, pairRegObj μtilde νtilde (s i) (mccannInterp π (t i)) ≤
      ∑ i, pairRegObj μ ν (t i) (mccannInterp π (t i))) :
    μtilde = μ ∧ νtilde = ν := by
  have hcont_un : ContainsMcCannInterp μtilde νtilde μ ν := by
    obtain ⟨π₀, πtilde₀, hπ₀, hπtilde₀, a, b, ha, hab, hb, -, -, hcov⟩ := hcont
    exact ⟨π₀, πtilde₀, hπ₀, hπtilde₀, a, b, ha, hab, hb, hcov⟩
  have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      pairRegObj μ ν (t i) (mccannInterp π (t i)) ≤
        pairRegObj μtilde νtilde (s i) (mccannInterp π (t i)) :=
    fun i _ ↦ corollary_1_global_min hμ2 hν2 hμtilde2 hνtilde2 hπ hπtilde hcont_un
      (ht i) (hs i) (hmatch i)
  have hsum_le : ∑ i, pairRegObj μ ν (t i) (mccannInterp π (t i)) ≤
      ∑ i, pairRegObj μtilde νtilde (s i) (mccannInterp π (t i)) :=
    Finset.sum_le_sum hterm_le
  have hterm_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).1 (le_antisymm hsum_le hmin)
  obtain ⟨i₀, hi₀⟩ := hint
  have hmin₀ : pairRegObj μtilde νtilde (s i₀) (mccannInterp π (t i₀)) ≤
      pairRegObj μ ν (t i₀) (mccannInterp π (t i₀)) :=
    (hterm_eq i₀ (Finset.mem_univ i₀)).symm.le
  exact corollary_1_interior_unique_oriented
    hμ2 hν2 hμtilde2 hνtilde2 hμν hπ hπtilde hcont hi₀ (hs i₀) (hmatch i₀) hmin₀

end RepairedIdentifiability

/-! ### 5. Explicit Counterexamples to Un-repaired Corollary 1 -/

section Counterexamples

private theorem dirac_ne_dirac_of_ne {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {x y : α} (h : x ≠ y) : Measure.dirac x ≠ Measure.dirac y := by
  intro heq
  have h1 := congrArg (fun m : Measure α ↦ m {x}) heq
  rw [Measure.dirac_apply' x (measurableSet_singleton x),
    Measure.dirac_apply' y (measurableSet_singleton x),
    Set.indicator_of_mem (Set.mem_singleton x),
    Set.indicator_of_notMem (Set.notMem_singleton_iff.2 h.symm)] at h1
  exact one_ne_zero h1

private theorem isOptPlan_dirac_dirac {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    IsOptPlan (Measure.dirac x) (Measure.dirac y) (Measure.dirac (x, y)) := by
  refine ⟨isCoupling_dirac_dirac x y, ?_⟩
  rw [eLpNorm_dirac _ (x, y) two_ne_zero, wassersteinEDist_dirac_dirac two_ne_zero x y]
  rfl

private theorem mccannInterp_dirac_dirac {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    mccannInterp (Measure.dirac (x, y)) t = Measure.dirac ((1 - t) • x + t • y) := by
  rw [mccannInterp, Measure.map_dirac' (by fun_prop)]

/-- **Counterexample 1 (orientation reversal, Dirac witness).** On `EuclideanSpace ℝ (Fin 1)`,
the distinct Dirac measures `μ = δ_0` and `ν = δ_{e_0}` satisfy `(ν, μ) ≠ (μ, ν)`,
`ContainsMcCannInterp ν μ μ ν`, and at the midpoint `t = 1 / 2` the swapped pair `(ν, μ)`
reconstructs `μ_{1/2}` at `s = 1 / 2` with the exact same regularizer value as `(μ, ν)`. -/
theorem counterexample_cor_orientation_reversal :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 1)))
      (π πtilde : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      HasFiniteMoment 2 μ ∧ HasFiniteMoment 2 ν ∧
      μ ≠ ν ∧ (ν, μ) ≠ (μ, ν) ∧
      IsOptPlan μ ν π ∧ IsOptPlan ν μ πtilde ∧
      ContainsMcCannInterp ν μ μ ν ∧
      mccannInterp πtilde (1 / 2) = mccannInterp π (1 / 2) ∧
      pairRegObj ν μ (1 / 2) (mccannInterp π (1 / 2)) =
        pairRegObj μ ν (1 / 2) (mccannInterp π (1 / 2)) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac x₀
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac x₁
  let π := Measure.dirac (x₀, x₁)
  let πtilde := Measure.dirac (x₁, x₀)
  have hx₀₁ : x₀ ≠ x₁ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [x₀, x₁] at h0
  have hμν : μ ≠ ν := dirac_ne_dirac_of_ne hx₀₁
  have hpair : (ν, μ) ≠ (μ, ν) := fun h ↦ hμν (Prod.ext_iff.1 h).1.symm
  have hπ : IsOptPlan μ ν π := isOptPlan_dirac_dirac x₀ x₁
  have hπtilde : IsOptPlan ν μ πtilde := isOptPlan_dirac_dirac x₁ x₀
  have hcont : ContainsMcCannInterp ν μ μ ν :=
    containsMcCannInterp_swap μ ν (hasFiniteMoment_dirac 2 x₀) (hasFiniteMoment_dirac 2 x₁)
  have hmid : mccannInterp πtilde (1 / 2) = mccannInterp π (1 / 2) := by
    rw [mccannInterp_dirac_dirac, mccannInterp_dirac_dirac]
    congr 1
    ext i
    fin_cases i
    simp [x₀, x₁]
    ring
  have hobj : pairRegObj ν μ (1 / 2) (mccannInterp π (1 / 2)) =
      pairRegObj μ ν (1 / 2) (mccannInterp π (1 / 2)) := by
    rw [pairRegObj, pairRegObj]
    ring
  exact ⟨μ, ν, π, πtilde, inferInstance, inferInstance,
    hasFiniteMoment_dirac 2 x₀, hasFiniteMoment_dirac 2 x₁,
    hμν, hpair, hπ, hπtilde, hcont, hmid, hobj⟩

/-- **Counterexample 2 (endpoint extension, Dirac witness).** On `EuclideanSpace ℝ (Fin 1)`,
the Dirac measures `μ = δ_0`, `ν = δ_{e_0}`, and `νtilde = δ_{2 e_0}` satisfy `μ ≠ ν`,
`ContainsMcCannInterp μ νtilde μ ν`, `(μ, νtilde) ≠ (μ, ν)`, `(μ, νtilde) ≠ (ν, μ)`, and at the
left endpoint `t = 0` (`μ_0 = μ`), `s = 0` yields `mccannInterp πtilde 0 = μ_0` and zero
regularizer objective `pairRegObj μ νtilde 0 μ_0 = 0 = pairRegObj μ ν 0 μ_0`. -/
theorem counterexample_cor_endpoint_extension :
    ∃ (μ ν νtilde : Measure (EuclideanSpace ℝ (Fin 1)))
      (π πtilde : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsProbabilityMeasure νtilde ∧
      HasFiniteMoment 2 μ ∧ HasFiniteMoment 2 ν ∧ HasFiniteMoment 2 νtilde ∧
      μ ≠ ν ∧ (μ, νtilde) ≠ (μ, ν) ∧ (μ, νtilde) ≠ (ν, μ) ∧
      IsOptPlan μ ν π ∧ IsOptPlan μ νtilde πtilde ∧
      ContainsMcCannInterp μ νtilde μ ν ∧
      mccannInterp πtilde 0 = mccannInterp π 0 ∧
      pairRegObj μ νtilde 0 (mccannInterp π 0) = 0 ∧
      pairRegObj μ νtilde 0 (mccannInterp π 0) =
        pairRegObj μ ν 0 (mccannInterp π 0) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let x₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac x₀
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac x₁
  let νtilde : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac x₂
  let π := Measure.dirac (x₀, x₁)
  let πtilde := Measure.dirac (x₀, x₂)
  have hx₀₁ : x₀ ≠ x₁ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [x₀, x₁] at h0
  have hx₁₂ : x₁ ≠ x₂ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [x₁, x₂] at h0
  have hμν : μ ≠ ν := dirac_ne_dirac_of_ne hx₀₁
  have hννtilde : ν ≠ νtilde := dirac_ne_dirac_of_ne hx₁₂
  have hpair1 : (μ, νtilde) ≠ (μ, ν) := fun h ↦ hννtilde (Prod.ext_iff.1 h).2.symm
  have hpair2 : (μ, νtilde) ≠ (ν, μ) := fun h ↦ hμν (Prod.ext_iff.1 h).1
  have hπ : IsOptPlan μ ν π := isOptPlan_dirac_dirac x₀ x₁
  have hπtilde : IsOptPlan μ νtilde πtilde := isOptPlan_dirac_dirac x₀ x₂
  have hcont : ContainsMcCannInterp μ νtilde μ ν := by
    refine ⟨π, πtilde, hπ, hπtilde, 0, 1 / 2, le_rfl, by norm_num, by norm_num, fun t ht ↦ ?_⟩
    refine ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [mccannInterp_dirac_dirac, mccannInterp_dirac_dirac]
    congr 1
    ext i
    fin_cases i
    simp [x₀, x₁, x₂]
  have h0_match : mccannInterp πtilde 0 = mccannInterp π 0 := by
    rw [mccannInterp_zero hπtilde, mccannInterp_zero hπ]
  have hobj_zero : pairRegObj μ νtilde 0 (mccannInterp π 0) = 0 := by
    rw [mccannInterp_zero hπ, pairRegObj, wassersteinEDist_self]
    simp
  have hobj_eq : pairRegObj μ νtilde 0 (mccannInterp π 0) =
      pairRegObj μ ν 0 (mccannInterp π 0) := by
    rw [hobj_zero, mccannInterp_zero hπ, pairRegObj, wassersteinEDist_self]
    simp
  exact ⟨μ, ν, νtilde, π, πtilde, inferInstance, inferInstance, inferInstance,
    hasFiniteMoment_dirac 2 x₀, hasFiniteMoment_dirac 2 x₁, hasFiniteMoment_dirac 2 x₂,
    hμν, hpair1, hpair2, hπ, hπtilde, hcont, h0_match, hobj_zero, hobj_eq⟩

private def coordEquiv1D : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private def gaussian1D (m : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (gaussianReal m 1).map coordEquiv1D

private theorem isProbabilityMeasure_gaussian1D (m : ℝ) :
    IsProbabilityMeasure (gaussian1D m) :=
  (Measure.isProbabilityMeasure_map_iff coordEquiv1D.measurable.aemeasurable).2 inferInstance

private theorem absolutelyContinuous_gaussian1D (m : ℝ) :
    gaussian1D m ≪ volume := by
  have he_mp : MeasurePreserving coordEquiv1D volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp
      ((volume_preserving_funUnique (Fin 1) ℝ).symm _)
  rw [gaussian1D, ← he_mp.map_eq]
  exact (gaussianReal_absolutelyContinuous m one_ne_zero).map coordEquiv1D.measurable

private theorem hasFiniteMoment_gaussian1D (m : ℝ) :
    HasFiniteMoment 2 (gaussian1D m) := by
  have hprob : IsProbabilityMeasure (gaussian1D m) := isProbabilityMeasure_gaussian1D m
  refine hasFiniteMoment_def.2 ⟨0, ?_⟩
  rw [gaussian1D, memLp_map_measure_iff measurable_edist_right.aestronglyMeasurable
    coordEquiv1D.measurable.aemeasurable]
  refine (memLp_id_gaussianReal 2 : MemLp id 2 (gaussianReal m 1)).congr_eNorm
    (measurable_edist_right.comp coordEquiv1D.measurable).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  have hnorm : ‖coordEquiv1D t‖ = |t| := by
    rw [EuclideanSpace.norm_eq]
    simp [coordEquiv1D, Real.sqrt_sq_eq_abs]
  rw [Function.comp_apply, edist_zero_left]
  change ‖t‖ₑ = (‖coordEquiv1D t‖₊ : ℝ≥0∞)
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hnorm, Real.eNorm_eq_ofReal_abs]

private theorem integral_coord_gaussian1D (m : ℝ) :
    ∫ x, x 0 ∂(gaussian1D m) = m := by
  rw [gaussian1D, integral_map coordEquiv1D.measurable.aemeasurable (by fun_prop)]
  simp [coordEquiv1D]

private theorem gaussian1D_ne_of_ne {m₀ m₁ : ℝ} (h : m₀ ≠ m₁) :
    gaussian1D m₀ ≠ gaussian1D m₁ := by
  intro heq
  apply h
  have hint := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ ∫ x, x 0 ∂μ) heq
  simpa only [integral_coord_gaussian1D] using hint

private def shiftPlan1D (m₀ m₁ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  graphPlan (fun x : EuclideanSpace ℝ (Fin 1) ↦ x + coordEquiv1D (m₁ - m₀)) (gaussian1D m₀)

private theorem mccannInterp_shiftPlan1D (m₀ m₁ t : ℝ) :
    mccannInterp (shiftPlan1D m₀ m₁) t = gaussian1D ((1 - t) * m₀ + t * m₁) := by
  rw [mccannInterp, shiftPlan1D, graphPlan_def,
    Measure.map_map (by fun_prop) (by fun_prop), gaussian1D,
    Measure.map_map (by fun_prop) coordEquiv1D.measurable, gaussian1D]
  have hcomp :
      ((fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (1 - t) • z.1 + t • z.2) ∘
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x, x + coordEquiv1D (m₁ - m₀)))) ∘
        coordEquiv1D =
      coordEquiv1D ∘ (fun x : ℝ ↦ x + t * (m₁ - m₀)) := by
    ext x i
    fin_cases i
    simp [coordEquiv1D]
    ring
  rw [hcomp, ← Measure.map_map coordEquiv1D.measurable (by fun_prop), gaussianReal_map_add_const]
  congr 2
  ring

private theorem isOptPlan_shiftPlan1D (m₀ m₁ : ℝ) :
    IsOptPlan (gaussian1D m₀) (gaussian1D m₁) (shiftPlan1D m₀ m₁) := by
  have hprob₀ : IsProbabilityMeasure (gaussian1D m₀) := isProbabilityMeasure_gaussian1D m₀
  have hprob₁ : IsProbabilityMeasure (gaussian1D m₁) := isProbabilityMeasure_gaussian1D m₁
  have hT : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x + coordEquiv1D (m₁ - m₀)) := by
    fun_prop
  have hcoup : IsCoupling (shiftPlan1D m₀ m₁) (gaussian1D m₀) (gaussian1D m₁) := by
    refine ⟨?_, ?_⟩
    · rw [shiftPlan1D, graphPlan_def]
      exact (Measure.fst_map_prodMk measurable_id hT).trans Measure.map_id
    · have h1 := mccannInterp_shiftPlan1D m₀ m₁ 1
      have h1' : (1 - (1 : ℝ)) * m₀ + 1 * m₁ = m₁ := by ring
      rw [h1'] at h1
      rw [← h1, mccannInterp, shiftPlan1D, graphPlan_def, Measure.snd]
      refine Measure.map_congr (.of_forall fun z ↦ ?_)
      simp
  refine ⟨hcoup, le_antisymm ?_ (wassersteinEDist_le hcoup 2)⟩
  have hnorm_eq : eLpNorm (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      edist z.1 z.2) 2 (shiftPlan1D m₀ m₁) = ENNReal.ofReal |m₁ - m₀| := by
    rw [shiftPlan1D, graphPlan_def,
      eLpNorm_map_measure measurable_edist.aestronglyMeasurable (by fun_prop)]
    have hconst : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        edist x (x + coordEquiv1D (m₁ - m₀))) =
        fun _ ↦ ENNReal.ofReal |m₁ - m₀| := by
      ext x
      rw [edist_dist, dist_eq_norm, sub_add_cancel_left, norm_neg, EuclideanSpace.norm_eq]
      simp [coordEquiv1D, Real.sqrt_sq_eq_abs]
    rw [Function.comp_def, hconst, eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _)]
    simp
  rw [hnorm_eq]
  refine le_wassersteinEDist fun σ hσ ↦ ?_
  have hprob_σ : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  by_cases htop : eLpNorm (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      edist z.1 z.2) 2 σ = ∞
  · rw [htop]
    exact le_top
  have hed_eq : ∀ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      ‖z.2 0 - z.1 0‖ₑ = edist z.1 z.2 := by
    intro z
    rw [edist_dist, dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs, Finset.sum_singleton, Real.sqrt_sq_eq_abs]
    rw [abs_sub_comm]
    exact Real.eNorm_eq_ofReal_abs (z.2 0 - z.1 0)
  have hmem_ed : MemLp (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      edist z.1 z.2) 2 σ :=
    memLp_iff.2 (lt_top_iff_ne_top.2 htop)
  have hmem2 : MemLp (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      z.2 0 - z.1 0) 2 σ :=
    hmem_ed.of_le_eNorm (by fun_prop) (.of_forall fun z ↦ (hed_eq z).le)
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      z.2 0 - z.1 0) σ :=
    memLp_one_iff_integrable.1 (hmem2.mono_exponent one_le_two)
  have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      z.1 0) σ := by
    have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (gaussian1D m₀) := by
      rw [gaussian1D, integrable_map_measure (by fun_prop) coordEquiv1D.measurable.aemeasurable]
      exact memLp_one_iff_integrable.1
        ((memLp_id_gaussianReal 2 : MemLp id 2 (gaussianReal m₀ 1)).mono_exponent one_le_two)
    exact hσ.integrable_comp_fst h1
  have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      z.2 0) σ := by
    have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (gaussian1D m₁) := by
      rw [gaussian1D, integrable_map_measure (by fun_prop) coordEquiv1D.measurable.aemeasurable]
      exact memLp_one_iff_integrable.1
        ((memLp_id_gaussianReal 2 : MemLp id 2 (gaussianReal m₁ 1)).mono_exponent one_le_two)
    exact hσ.integrable_comp_snd h2
  have hint_eq : ∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      (z.2 0 - z.1 0) ∂σ = m₁ - m₀ := by
    rw [integral_sub hint2 hint1,
      hσ.integral_comp_snd (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (by fun_prop),
      hσ.integral_comp_fst (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (by fun_prop),
      integral_coord_gaussian1D, integral_coord_gaussian1D]
  calc ENNReal.ofReal |m₁ - m₀|
      = ‖∫ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
          (z.2 0 - z.1 0) ∂σ‖ₑ := by
        rw [hint_eq, ← Real.eNorm_eq_ofReal_abs]
    _ ≤ ∫⁻ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
          ‖z.2 0 - z.1 0‖ₑ ∂σ := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          z.2 0 - z.1 0) 1 σ := (eLpNorm_one_eq_lintegral_eNorm (by fun_prop)).symm
    _ ≤ eLpNorm (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          z.2 0 - z.1 0) 2 σ := eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    _ ≤ eLpNorm (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          edist z.1 z.2) 2 σ :=
        eLpNorm_mono_eNorm (by fun_prop) fun z ↦ (hed_eq z).le

/-- **Counterexample 1 (absolutely continuous Gaussian witness).** Smooth unit-variance Gaussian
laws `μ = N(0, 1)` and `ν = N(1, 1)` on `EuclideanSpace ℝ (Fin 1)` (both absolutely continuous
with respect to Lebesgue measure) satisfy `(ν, μ) ≠ (μ, ν)`, `ContainsMcCannInterp ν μ μ ν`,
and equal regularizer values at `t = 1 / 2`. -/
theorem counterexample_cor_orientation_reversal_gaussian :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 1)))
      (π πtilde : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      HasFiniteMoment 2 μ ∧ HasFiniteMoment 2 ν ∧
      μ ≪ volume ∧ ν ≪ volume ∧
      μ ≠ ν ∧ (ν, μ) ≠ (μ, ν) ∧
      IsOptPlan μ ν π ∧ IsOptPlan ν μ πtilde ∧
      ContainsMcCannInterp ν μ μ ν ∧
      mccannInterp πtilde (1 / 2) = mccannInterp π (1 / 2) ∧
      pairRegObj ν μ (1 / 2) (mccannInterp π (1 / 2)) =
        pairRegObj μ ν (1 / 2) (mccannInterp π (1 / 2)) := by
  let μ := gaussian1D 0
  let ν := gaussian1D 1
  have hprob₀ := isProbabilityMeasure_gaussian1D 0
  have hprob₁ := isProbabilityMeasure_gaussian1D 1
  have hmom₀ := hasFiniteMoment_gaussian1D 0
  have hmom₁ := hasFiniteMoment_gaussian1D 1
  have hμν : μ ≠ ν := gaussian1D_ne_of_ne zero_ne_one
  have hpair : (ν, μ) ≠ (μ, ν) := fun h ↦ hμν (Prod.ext_iff.1 h).1.symm
  have hπ := isOptPlan_shiftPlan1D 0 1
  have hπtilde := isOptPlan_shiftPlan1D 1 0
  have hmid : mccannInterp (shiftPlan1D 1 0) (1 / 2) = mccannInterp (shiftPlan1D 0 1) (1 / 2) := by
    rw [mccannInterp_shiftPlan1D, mccannInterp_shiftPlan1D]
    congr 1
    ring
  have hobj : pairRegObj ν μ (1 / 2) (mccannInterp (shiftPlan1D 0 1) (1 / 2)) =
      pairRegObj μ ν (1 / 2) (mccannInterp (shiftPlan1D 0 1) (1 / 2)) := by
    rw [pairRegObj, pairRegObj]
    ring
  exact ⟨μ, ν, shiftPlan1D 0 1, shiftPlan1D 1 0, hprob₀, hprob₁, hmom₀, hmom₁,
    absolutelyContinuous_gaussian1D 0, absolutelyContinuous_gaussian1D 1,
    hμν, hpair, hπ, hπtilde, containsMcCannInterp_swap μ ν hmom₀ hmom₁, hmid, hobj⟩

/-- **Counterexample 2 (absolutely continuous Gaussian witness).** Smooth unit-variance Gaussian
laws `μ = N(0, 1)`, `ν = N(1, 1)`, and `νtilde = N(2, 1)` on `EuclideanSpace ℝ (Fin 1)` (all
absolutely continuous with respect to Lebesgue measure) satisfy `ContainsMcCannInterp μ νtilde μ ν`,
`(μ, νtilde) ≠ (μ, ν)`, `(μ, νtilde) ≠ (ν, μ)`, and equal zero regularizer objective at `t = 0`,
`s = 0`. -/
theorem counterexample_cor_endpoint_extension_gaussian :
    ∃ (μ ν νtilde : Measure (EuclideanSpace ℝ (Fin 1)))
      (π πtilde : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsProbabilityMeasure νtilde ∧
      HasFiniteMoment 2 μ ∧ HasFiniteMoment 2 ν ∧ HasFiniteMoment 2 νtilde ∧
      μ ≪ volume ∧ ν ≪ volume ∧ νtilde ≪ volume ∧
      μ ≠ ν ∧ (μ, νtilde) ≠ (μ, ν) ∧ (μ, νtilde) ≠ (ν, μ) ∧
      IsOptPlan μ ν π ∧ IsOptPlan μ νtilde πtilde ∧
      ContainsMcCannInterp μ νtilde μ ν ∧
      mccannInterp πtilde 0 = mccannInterp π 0 ∧
      pairRegObj μ νtilde 0 (mccannInterp π 0) = 0 ∧
      pairRegObj μ νtilde 0 (mccannInterp π 0) =
        pairRegObj μ ν 0 (mccannInterp π 0) := by
  let μ := gaussian1D 0
  let ν := gaussian1D 1
  let νtilde := gaussian1D 2
  have hprob₀ := isProbabilityMeasure_gaussian1D 0
  have hprob₁ := isProbabilityMeasure_gaussian1D 1
  have hprob₂ := isProbabilityMeasure_gaussian1D 2
  have hmom₀ := hasFiniteMoment_gaussian1D 0
  have hmom₁ := hasFiniteMoment_gaussian1D 1
  have hmom₂ := hasFiniteMoment_gaussian1D 2
  have hμν : μ ≠ ν := gaussian1D_ne_of_ne zero_ne_one
  have hννtilde : ν ≠ νtilde := gaussian1D_ne_of_ne (by norm_num)
  have hpair1 : (μ, νtilde) ≠ (μ, ν) := fun h ↦ hννtilde (Prod.ext_iff.1 h).2.symm
  have hpair2 : (μ, νtilde) ≠ (ν, μ) := fun h ↦ hμν (Prod.ext_iff.1 h).1
  have hπ := isOptPlan_shiftPlan1D 0 1
  have hπtilde := isOptPlan_shiftPlan1D 0 2
  have hcont : ContainsMcCannInterp μ νtilde μ ν := by
    refine ⟨shiftPlan1D 0 1, shiftPlan1D 0 2, hπ, hπtilde,
      0, 1 / 2, le_rfl, by norm_num, by norm_num, fun t ht ↦ ?_⟩
    refine ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [mccannInterp_shiftPlan1D, mccannInterp_shiftPlan1D]
    congr 1
    ring
  have h0_match : mccannInterp (shiftPlan1D 0 2) 0 = mccannInterp (shiftPlan1D 0 1) 0 := by
    rw [mccannInterp_zero hπtilde, mccannInterp_zero hπ]
  have hobj_zero : pairRegObj μ νtilde 0 (mccannInterp (shiftPlan1D 0 1) 0) = 0 := by
    rw [mccannInterp_zero hπ, pairRegObj, wassersteinEDist_self]
    simp
  have hobj_eq : pairRegObj μ νtilde 0 (mccannInterp (shiftPlan1D 0 1) 0) =
      pairRegObj μ ν 0 (mccannInterp (shiftPlan1D 0 1) 0) := by
    rw [hobj_zero, mccannInterp_zero hπ, pairRegObj, wassersteinEDist_self]
    simp
  exact ⟨μ, ν, νtilde, shiftPlan1D 0 1, shiftPlan1D 0 2,
    hprob₀, hprob₁, hprob₂, hmom₀, hmom₁, hmom₂,
    absolutelyContinuous_gaussian1D 0, absolutelyContinuous_gaussian1D 1,
    absolutelyContinuous_gaussian1D 2,
    hμν, hpair1, hpair2, hπ, hπtilde, hcont, h0_match, hobj_zero, hobj_eq⟩

end Counterexamples

end Papers.arxiv_2210_12135
