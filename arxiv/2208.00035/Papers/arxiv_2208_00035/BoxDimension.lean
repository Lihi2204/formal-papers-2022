module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Taylor Jones, "Box-counting
   dimension and differentiability of box-like statistically self-affine functions",
   arXiv:2208.00035v1, https://arxiv.org/abs/2208.00035v1, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126909. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00035.BoxCovering
public import Papers.arxiv_2208_00035.Continuity
public import Papers.arxiv_2208_00035.MartingaleLimit

/-!
# Box-Counting Dimension of Statistically Self-Affine Function Graphs

This module proves the sharp repaired stopping-set box-counting inequalities for graphs of
statistically self-affine functions and deduces the almost-sure box-counting dimension formula
(`arXiv:2208.00035`):
* planar graph carrier `statAffineGraph P Y θ = {(x, F_θ(x)) : x ∈ [0, 1]}` and its equality with
  the random attractor $\Gamma(\theta)$ on good realizations;
* sharp repaired two-sided stopping-set bounds
  $(\delta^{-1} + 2)^{-1} \delta^{-ns} X_n(\theta) \le N_{\delta^n}(G_\theta) \le
  \delta^{1 - s} \delta^{-ns} X_n(\theta) + \delta^{-(n+1)}$ (and the refined upper bound
  $\delta^{-ns} X_n(\theta) + \delta^{-(n+1)}$ on uniform partitions);
* almost-sure box-counting dimension $\dim_{\mathrm{B}} \mathrm{Graph}(F_\theta) = s$ where $s \in
  [1, 2)$ is the unique root of $1 = \mathbb{E}\bigl[\sum_{i=0}^{m-1} a_i l_i^{s-1}\bigr]$, proved
  simultaneously for planar square covers (`HasPlanarBoxCountingDim`), 2D axis-cube covers
  (`HasBoxCountingDim 2`), the random attractor $\Gamma(\theta)$, and canonical metric upper/lower
  box dimensions (`Metric.upperBoxDim`, `Metric.lowerBoxDim`) on $\mathbb{R} \times \mathbb{R}$ and
  `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.«arxiv-2208.00035».statAffineGraph`: planar graph $\{(x, F_\theta(x)) : x \in [0, 1]\}$.
* `Papers.«arxiv-2208.00035».le_squareCoveringNumber_statAffineGraph_of_goodRealization`,
  `Papers.«arxiv-2208.00035».squareCoveringNumber_statAffineGraph_le_of_goodRealization`,
  `Papers.«arxiv-2208.00035».squareCoveringNumber_statAffineGraph_sandwich_of_goodRealization`,
  `Papers.«arxiv-2208.00035».ae_squareCoveringNumber_statAffineGraph_sandwich`,
  `Papers.«arxiv-2208.00035».squareCoveringNumber_statAffineGraph_uniformPartition_le`:
  sharp repaired stopping-set box-counting inequalities.
* `Papers.«arxiv-2208.00035».ae_tendsto_log_squareCoveringNumber_statAffineGraph`,
  `Papers.«arxiv-2208.00035».ae_hasPlanarBoxCountingDim_statAffineGraph_process`,
  `Papers.«arxiv-2208.00035».ae_hasPlanarBoxCountingDim_statAffineGraph`,
  `Papers.«arxiv-2208.00035».ae_hasBoxCountingDim_statAffineGraph`,
  `Papers.«arxiv-2208.00035».ae_hasPlanarBoxCountingDim_attractorSet`,
  `Papers.«arxiv-2208.00035».ae_boxCountingDim_bridges_statAffineGraph`,
  `Papers.«arxiv-2208.00035».ae_hasPlanarBoxCountingDim_of_dimPressure_eq_one`:
  almost-sure box-counting dimension theorem and canonical metric bridges.

## Source correspondence

* `random-self-affine-functions.tex` (`arXiv:2208.00035`):
  - `\label{counting of boxes}` (lines 1018--1036):
    `le_squareCoveringNumber_statAffineGraph_of_goodRealization`,
    `squareCoveringNumber_statAffineGraph_le_of_goodRealization`,
    `squareCoveringNumber_statAffineGraph_sandwich_of_goodRealization`,
    `ae_squareCoveringNumber_statAffineGraph_sandwich`,
    `squareCoveringNumber_statAffineGraph_uniformPartition_le`.
  - `\label{box thm}` and `\label{eq:box-dimension-equation}` (lines 351--357, 1045--1065):
    `ae_tendsto_log_squareCoveringNumber_statAffineGraph`,
    `ae_hasPlanarBoxCountingDim_statAffineGraph_process`,
    `ae_hasPlanarBoxCountingDim_statAffineGraph`,
    `ae_hasBoxCountingDim_statAffineGraph`,
    `ae_hasPlanarBoxCountingDim_attractorSet`,
    `ae_boxCountingDim_bridges_statAffineGraph`,
    `ae_hasPlanarBoxCountingDim_of_dimPressure_eq_one`.

## Formalization notes

* On line 1020 (`\label{counting of boxes}`), the lower bound states $(\delta^{-ns} / \delta) X_n
  \le N_{\delta^n}(G)$ and the upper bound states $N_{\delta^n}(G) \le \delta^{-ns} X_n +
  2 \delta^{-(n+1)}$. Dividing by the overlap bound $\delta^{-1} + 2$ (rather than $\delta$) gives
  the sharp prefactor $(\delta^{-1} + 2)^{-1}$ on the left, while $\delta^{n+1} < l_\omega$ with
  $s \ge 1$ introduces the prefactor $\delta^{1 - s}$ on the right (with additive term tightened to
  $\delta^{-(n+1)}$). Compiling counterexamples to both un-repaired bounds on genuine
  `IsStatSelfAffine` processes are proved in `Papers.«arxiv-2208.00035».BoxCountingErrata`, and the
  logarithmic limit in `\label{box thm}` holds unchanged.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped MeasureTheory ProbabilityTheory Topology ENNReal

namespace Papers.arxiv_2208_00035

open ProbabilityTheory

/-! ### Planar graph carrier and basic geometric properties -/

section GraphCarrier

variable {m : ℕ} {Θ : Type*}

/-- Planar graph $\mathrm{Graph}(F_\theta) = \{(x, F_\theta(x)) : x \in [0, 1]\}$ of the
realization `statSelfAffineFun P Y θ` over $[0, 1]$. -/
noncomputable def statAffineGraph (P : UnitPartition m) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (θ : Θ) : Set (ℝ × ℝ) :=
  (fun x : ℝ ↦ (x, statSelfAffineFun P Y θ x)) '' Icc 0 1

theorem statAffineGraph_def (P : UnitPartition m) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (θ : Θ) :
    statAffineGraph P Y θ = (fun x : ℝ ↦ (x, statSelfAffineFun P Y θ x)) '' Icc 0 1 := rfl

@[simp, grind =]
theorem mem_statAffineGraph_iff {P : UnitPartition m} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    {θ : Θ} {p : ℝ × ℝ} :
    p ∈ statAffineGraph P Y θ ↔ p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = statSelfAffineFun P Y θ p.1 := by
  rw [statAffineGraph_def]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, hy⟩
    exact ⟨p.1, hx, Prod.ext rfl hy.symm⟩

/-- `statAffineGraph P Y θ` is nonempty (containing $(0, 0)$). -/
theorem statAffineGraph_nonempty (P : UnitPartition m) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (θ : Θ) : (statAffineGraph P Y θ).Nonempty :=
  ⟨(0, statSelfAffineFun P Y θ 0), mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩⟩

/-- When all vertex heights lie in $[0, 1]$, `statAffineGraph P Y θ` is contained in $[0, 1]^2$ and
hence bounded. -/
theorem isBounded_statAffineGraph (P : UnitPartition m) (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ)
    (θ : Θ) (hY : ∀ w j, Y w θ j ∈ Icc (0 : ℝ) 1) :
    Bornology.IsBounded (statAffineGraph P Y θ) := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).isBounded.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hx, statSelfAffineFun_mem_Icc P Y θ hY x⟩

/-- On a good realization, `attractorSet P Y θ` coincides with `statAffineGraph P Y θ`. -/
theorem attractorSet_eq_statAffineGraph_of_goodRealization (P : UnitPartition m)
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ} (hθ : GoodRealization m Y θ) :
    attractorSet P Y θ = statAffineGraph P Y θ :=
  attractorSet_eq_graph_of_goodRealization P hθ

private lemma statSelfAffineFun_mem_endpoint_Icc_of_goodRealization (P : UnitPartition m)
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} {θ : Θ} (hθ : GoodRealization m Y θ)
    (w : List (Fin m)) {x : ℝ} (hx : x ∈ Icc (P.wordLeftPt w) (P.wordRightPt w)) :
    statSelfAffineFun P Y θ x ∈
      Icc (min (statSelfAffineFun P Y θ (P.wordLeftPt w))
            (statSelfAffineFun P Y θ (P.wordRightPt w)))
        (max (statSelfAffineFun P Y θ (P.wordLeftPt w))
            (statSelfAffineFun P Y θ (P.wordRightPt w))) := by
  rw [statSelfAffineFun_wordLeftPt P hθ w, statSelfAffineFun_wordRightPt P hθ w,
    ← rectBot_def, ← rectTop_def]
  exact statSelfAffineFun_mem_Icc_rect_of_mem_wordIcc P hθ hx

end GraphCarrier

/-! ### Repaired stopping-set box-counting bounds -/

section StoppingSetBounds

variable {m : ℕ} {Θ : Type*} [MeasurableSpace Θ]

/-- Deterministic repaired lower bound on $N_{\delta^n}(\mathrm{Graph}(F_\theta))$ along any good
realization $\theta$:
$(\delta^{-1} + 2)^{-1} \delta^{-ns} X_n(\theta) \le N_{\delta^n}(\mathrm{Graph}(F_\theta))$. -/
theorem le_squareCoveringNumber_statAffineGraph_of_goodRealization (P : UnitPartition m)
    {μ : Measure Θ} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y]
    {θ : Θ} (hθ : GoodRealization m Y θ) (n : ℕ) :
    (P.minLen⁻¹ + 2)⁻¹ * P.minLen ^ (-(n : ℝ) * boxDimExp P μ Y) * scaleSum P μ Y n θ ≤
      (squareCoveringNumber (P.minLen ^ n) (statAffineGraph P Y θ) : ℝ) := by
  rw [statAffineGraph_def, scaleSum_def]
  simp_rw [wordWeight_def]
  exact P.le_squareCoveringNumber_scaleStoppingSet
    (continuousOn_statSelfAffineFun_of_goodRealization P hθ) n (one_le_boxDimExp P)
    fun w _ ↦ abs_statSelfAffineFun_wordRightPt_sub_wordLeftPt P hθ w

/-- Deterministic repaired upper bound on $N_{\delta^n}(\mathrm{Graph}(F_\theta))$ along any good
realization $\theta$:
$N_{\delta^n}(\mathrm{Graph}(F_\theta)) \le \delta^{1 - s} \delta^{-ns} X_n(\theta) +
\delta^{-(n+1)}$. -/
theorem squareCoveringNumber_statAffineGraph_le_of_goodRealization (P : UnitPartition m)
    {μ : Measure Θ} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y]
    {θ : Θ} (hθ : GoodRealization m Y θ) (n : ℕ) :
    (squareCoveringNumber (P.minLen ^ n) (statAffineGraph P Y θ) : ℝ) ≤
      P.minLen ^ (1 - boxDimExp P μ Y) * P.minLen ^ (-(n : ℝ) * boxDimExp P μ Y) *
        scaleSum P μ Y n θ + (P.minLen ^ (n + 1))⁻¹ := by
  rw [statAffineGraph_def, scaleSum_def]
  simp_rw [wordWeight_def]
  exact P.squareCoveringNumber_scaleStoppingSet_le n (one_le_boxDimExp P)
    (fun w _ ↦ abs_statSelfAffineFun_wordRightPt_sub_wordLeftPt P hθ w)
    (fun w _ _ hx ↦ statSelfAffineFun_mem_endpoint_Icc_of_goodRealization P hθ w hx)

/-- Deterministic two-sided stopping-set sandwich for $N_{\delta^n}(\mathrm{Graph}(F_\theta))$
along any good realization $\theta$. -/
theorem squareCoveringNumber_statAffineGraph_sandwich_of_goodRealization (P : UnitPartition m)
    {μ : Measure Θ} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y]
    {θ : Θ} (hθ : GoodRealization m Y θ) (n : ℕ) :
    (P.minLen⁻¹ + 2)⁻¹ * P.minLen ^ (-(n : ℝ) * boxDimExp P μ Y) * scaleSum P μ Y n θ ≤
        (squareCoveringNumber (P.minLen ^ n) (statAffineGraph P Y θ) : ℝ) ∧
      (squareCoveringNumber (P.minLen ^ n) (statAffineGraph P Y θ) : ℝ) ≤
        P.minLen ^ (1 - boxDimExp P μ Y) * P.minLen ^ (-(n : ℝ) * boxDimExp P μ Y) *
          scaleSum P μ Y n θ + (P.minLen ^ (n + 1))⁻¹ :=
  ⟨le_squareCoveringNumber_statAffineGraph_of_goodRealization P hθ n,
    squareCoveringNumber_statAffineGraph_le_of_goodRealization P hθ n⟩

/-- Almost-sure repaired stopping-set box-counting inequalities (`\label{counting of boxes}`):
almost surely, for every $n \in \mathbb{N}$,
$(\delta^{-1} + 2)^{-1} \delta^{-ns} X_n(\theta) \le N_{\delta^n}(\mathrm{Graph}(F_\theta)) \le
\delta^{1 - s} \delta^{-ns} X_n(\theta) + \delta^{-(n+1)}$. -/
theorem ae_squareCoveringNumber_statAffineGraph_sandwich (P : UnitPartition m)
    {μ : Measure Θ} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y] :
    ∀ᵐ θ ∂μ, ∀ n : ℕ,
      (P.minLen⁻¹ + 2)⁻¹ * P.minLen ^ (-(n : ℝ) * boxDimExp P μ Y) * scaleSum P μ Y n θ ≤
          (squareCoveringNumber (P.minLen ^ n) (statAffineGraph P Y θ) : ℝ) ∧
        (squareCoveringNumber (P.minLen ^ n) (statAffineGraph P Y θ) : ℝ) ≤
          P.minLen ^ (1 - boxDimExp P μ Y) * P.minLen ^ (-(n : ℝ) * boxDimExp P μ Y) *
            scaleSum P μ Y n θ + (P.minLen ^ (n + 1))⁻¹ := by
  filter_upwards [ae_goodRealization (μ := μ) (Y := Y) P] with θ hθ n
  exact squareCoveringNumber_statAffineGraph_sandwich_of_goodRealization P hθ n

/-- Refined deterministic upper bound on uniform partitions $b_i = i / m$, where every $w \in Q_n$
has exact length $l_w = \delta^n = m^{-n}$ so the $\delta^{1 - s}$ prefactor equals $1$. -/
theorem squareCoveringNumber_statAffineGraph_uniformPartition_le {m : ℕ} (hm : 2 ≤ m)
    {μ : Measure Θ} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    {θ : Θ} (hθ : GoodRealization m Y θ) (n : ℕ) :
    (squareCoveringNumber ((uniformPartition m hm).minLen ^ n)
        (statAffineGraph (uniformPartition m hm) Y θ) : ℝ) ≤
      (uniformPartition m hm).minLen ^
          (-(n : ℝ) * boxDimExp (uniformPartition m hm) μ Y) *
        scaleSum (uniformPartition m hm) μ Y n θ +
      ((uniformPartition m hm).minLen ^ (n + 1))⁻¹ := by
  let P := uniformPartition m hm
  rw [statAffineGraph_def, scaleSum_def]
  simp_rw [wordWeight_def]
  refine P.squareCoveringNumber_scaleStoppingSet_le_of_wordLen_eq n (boxDimExp P μ Y)
    (fun w _ ↦ abs_statSelfAffineFun_wordRightPt_sub_wordLeftPt P hθ w)
    (fun w _ _ hx ↦ statSelfAffineFun_mem_endpoint_Icc_of_goodRealization P hθ w hx)
    fun w hw ↦ ?_
  have hw_len : w.length = n := by
    dsimp [P] at hw
    rw [uniformPartition_scaleStoppingSet hm n, mem_wordsOfLength] at hw
    exact hw
  have hword : ∀ v : List (Fin m), P.wordLen v = P.minLen ^ v.length := fun v ↦ by
    induction v with
    | nil => simp
    | cons i u ih =>
      rw [List.length_cons, pow_succ', P.wordLen_cons, uniformPartition_len hm i,
        ← uniformPartition_minLen hm, ih]
  rw [hword w, hw_len]

end StoppingSetBounds

/-! ### Almost-sure box-counting dimension theorem -/

section BoxDimensionTheorem

variable {m : ℕ} {Θ : Type*} [MeasurableSpace Θ]

/-- Almost surely, $\frac{\log N_{\delta^n}(\mathrm{Graph}(F_\theta))}{-n \log \delta} \to s$ as
$n \to \infty$, where $\delta = \min_i l_i$ and $s = \mathrm{boxDimExp}\, P\, \mu\, Y$. -/
theorem ae_tendsto_log_squareCoveringNumber_statAffineGraph (P : UnitPartition m)
    {μ : Measure Θ} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y] :
    ∀ᵐ θ ∂μ, Tendsto (fun n : ℕ ↦
      Real.log (squareCoveringNumber (P.minLen ^ n) (statAffineGraph P Y θ) : ℝ) /
        (-(n : ℝ) * Real.log P.minLen)) atTop (𝓝 (boxDimExp P μ Y)) := by
  filter_upwards [ae_goodRealization (μ := μ) (Y := Y) P,
    ae_exists_pos_sandwich_scaleSum (μ := μ) (Y := Y) P] with θ hθ ⟨M, N, hM0, hMN, hX⟩
  exact tendsto_log_squareCoveringNumber_of_sandwich (statAffineGraph P Y θ)
    P.minLen_pos P.minLen_lt_one (one_le_boxDimExp P) (fun n ↦ scaleSum P μ Y n θ)
    hM0 hMN hX (Eventually.of_forall fun n ↦
      squareCoveringNumber_statAffineGraph_sandwich_of_goodRealization P hθ n)

/-- Almost-sure box-counting dimension of $\mathrm{Graph}(F_\theta)$ and canonical metric bridges
under `IsStatSelfAffineProcess` (requiring no non-diagonal slope assumption). -/
theorem ae_boxCountingDim_bridges_statAffineGraph (P : UnitPartition m)
    {μ : Measure Θ} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y] :
    ∀ᵐ θ ∂μ,
      HasPlanarBoxCountingDim (statAffineGraph P Y θ) (boxDimExp P μ Y) ∧
      HasBoxCountingDim 2 (planarToFin2 '' statAffineGraph P Y θ) (boxDimExp P μ Y) ∧
      HasPlanarBoxCountingDim (attractorSet P Y θ) (boxDimExp P μ Y) ∧
      Metric.upperBoxDim (statAffineGraph P Y θ) = ENNReal.ofReal (boxDimExp P μ Y) ∧
      Metric.lowerBoxDim (statAffineGraph P Y θ) = ENNReal.ofReal (boxDimExp P μ Y) ∧
      Metric.upperBoxDim (toEuclidean2 '' statAffineGraph P Y θ) =
        ENNReal.ofReal (boxDimExp P μ Y) ∧
      Metric.lowerBoxDim (toEuclidean2 '' statAffineGraph P Y θ) =
        ENNReal.ofReal (boxDimExp P μ Y) := by
  filter_upwards [ae_goodRealization (μ := μ) (Y := Y) P,
    ae_tendsto_log_squareCoveringNumber_statAffineGraph (μ := μ) (Y := Y) P] with θ hθ htend
  obtain ⟨hplanar, hup, hlo, hupE, hloE⟩ := planarBoxCountingDim_bridge_of_tendsto_pow
    (isBounded_statAffineGraph P Y θ hθ.1) (statAffineGraph_nonempty P Y θ)
    P.minLen_pos P.minLen_lt_one htend
  refine ⟨hplanar, hasBoxCountingDim_two_image_planarToFin2_iff.mpr hplanar, ?_,
    hup, hlo, hupE, hloE⟩
  rwa [attractorSet_eq_statAffineGraph_of_goodRealization P hθ]

/-- Almost surely, `statAffineGraph P Y θ` has planar box-counting dimension `boxDimExp P μ Y`
under `IsStatSelfAffineProcess`. -/
theorem ae_hasPlanarBoxCountingDim_statAffineGraph_process (P : UnitPartition m)
    {μ : Measure Θ} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsProbabilityMeasure μ] [IsStatSelfAffineProcess μ Y] :
    ∀ᵐ θ ∂μ, HasPlanarBoxCountingDim (statAffineGraph P Y θ) (boxDimExp P μ Y) := by
  filter_upwards [ae_boxCountingDim_bridges_statAffineGraph (μ := μ) (Y := Y) P] with _ h
  exact h.1

/-- Almost surely, `statAffineGraph P Y θ` has planar box-counting dimension `boxDimExp P μ Y`
for any statistically self-affine function (`\label{box thm}`). -/
theorem ae_hasPlanarBoxCountingDim_statAffineGraph (P : UnitPartition m)
    {μ : Measure Θ} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsProbabilityMeasure μ] [IsStatSelfAffine P μ Y] :
    ∀ᵐ θ ∂μ, HasPlanarBoxCountingDim (statAffineGraph P Y θ) (boxDimExp P μ Y) :=
  ae_hasPlanarBoxCountingDim_statAffineGraph_process P

/-- Almost surely, the 2D cube-covering graph `planarToFin2 '' statAffineGraph P Y θ` has
box-counting dimension `boxDimExp P μ Y` (`\label{box thm}`). -/
theorem ae_hasBoxCountingDim_statAffineGraph (P : UnitPartition m)
    {μ : Measure Θ} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsProbabilityMeasure μ] [IsStatSelfAffine P μ Y] :
    ∀ᵐ θ ∂μ, HasBoxCountingDim 2 (planarToFin2 '' statAffineGraph P Y θ) (boxDimExp P μ Y) := by
  filter_upwards [ae_boxCountingDim_bridges_statAffineGraph (μ := μ) (Y := Y) P] with _ h
  exact h.2.1

/-- Almost surely, the random attractor $\Gamma(\theta)$ (`attractorSet P Y θ`) has planar
box-counting dimension `boxDimExp P μ Y` (`\label{box thm}`). -/
theorem ae_hasPlanarBoxCountingDim_attractorSet (P : UnitPartition m)
    {μ : Measure Θ} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsProbabilityMeasure μ] [IsStatSelfAffine P μ Y] :
    ∀ᵐ θ ∂μ, HasPlanarBoxCountingDim (attractorSet P Y θ) (boxDimExp P μ Y) := by
  filter_upwards [ae_boxCountingDim_bridges_statAffineGraph (μ := μ) (Y := Y) P] with _ h
  exact h.2.2.1

/-- Exact root-form statement of `\label{box thm}`: if $s \in \mathbb{R}$ solves
$1 = \mathbb{E}\bigl[\sum_{i=0}^{m-1} a_i l_i^{s - 1}\bigr]$ (`dimPressure P μ Y s = 1`), then
almost surely $s$ is the box-counting dimension of $\mathrm{Graph}(F_\theta)$. -/
theorem ae_hasPlanarBoxCountingDim_of_dimPressure_eq_one (P : UnitPartition m)
    {μ : Measure Θ} {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsProbabilityMeasure μ] [IsStatSelfAffine P μ Y]
    {s : ℝ} (hs : dimPressure P μ Y s = 1) :
    ∀ᵐ θ ∂μ, HasPlanarBoxCountingDim (statAffineGraph P Y θ) s := by
  rw [eq_boxDimExp_of_dimPressure_eq_one P hs]
  exact ae_hasPlanarBoxCountingDim_statAffineGraph P

end BoxDimensionTheorem

end Papers.arxiv_2208_00035
