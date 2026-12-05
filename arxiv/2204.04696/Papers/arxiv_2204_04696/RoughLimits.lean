module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Mondal, Sukila Khatun, "Rough
   convergence of sequences in a S-metric space", arXiv:2204.04696v2,
   https://arxiv.org/abs/2204.04696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.SMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.SMetricSpace.Topology
public import Papers.arxiv_2204_04696.Defs

/-!
# Rough Limit Sets, Diameter Bounds, and Closedness

This module formalizes the basic structural properties of rough convergence and rough limit sets
in Sedghi–Shobe–Aliouche $S$-metric spaces $(X, S)$ from Rahul Mondal and Sukila Khatun,
*Rough convergence of sequences in a $S$-metric space* (`arXiv:2204.04696v2`,
`main.tex`, lines 115–177), including the zero-roughness
specialization, the Hausdorff separation and limit-uniqueness remark, closedness criteria via
limit points and convergent sequences, the sharp $3r$ diameter bound (with a hub-space sharpness
witness showing that $2r$ fails in general while holding on metric-sum spaces), the closed-ball
characterization under classical convergence (with witnesses showing the necessity of classical
convergence over $r$-convergence alone), and topological closedness of rough limit sets.

## Main declarations

- **Zero-roughness equivalence and Hausdorff separation**:
  `Papers.«arxiv-2204.04696».roughConvergesTo_zero_iff`,
  `Papers.«arxiv-2204.04696».roughLimitSet_zero`,
  `Papers.«arxiv-2204.04696».disjoint_sBall_third_of_ne`,
  `Papers.«arxiv-2204.04696».t2Space_inducedTopology`,
  `Papers.«arxiv-2204.04696».convergesTo_unique`.
- **Closedness and limit-point criteria**:
  `Papers.«arxiv-2204.04696».isClosed_contains_limitPoints`,
  `Papers.«arxiv-2204.04696».isClosed_iff_exists_limit`,
  `Papers.«arxiv-2204.04696».isClosed_iff_forall_limit`.
- **Diameter bounds and hub sharpness witness**:
  `Papers.«arxiv-2204.04696».roughLimitSet_pair_le_three_mul`,
  `Papers.«arxiv-2204.04696».roughLimitSet_triple_le_three_mul`,
  `Papers.«arxiv-2204.04696».roughLimitSet_sEDiam_le`,
  `Papers.«arxiv-2204.04696».roughLimitSet_sEDiam_ne_top`,
  `Papers.«arxiv-2204.04696».roughLimitSet_sDiam_le`,
  `Papers.«arxiv-2204.04696».roughLimitSet_pair_le_two_mul_fromMetricSum`,
  `Papers.«arxiv-2204.04696».roughLimitSet_sDiam_fromMetricSum_le`,
  `Papers.«arxiv-2204.04696».hubSMetric_diam_gt_two`,
  `Papers.«arxiv-2204.04696».not_forall_roughLimitSet_sDiam_le_two_mul`.
- **Closed-ball characterization**:
  `Papers.«arxiv-2204.04696».roughLimitSet_eq_sClosedBall_of_convergesTo`,
  `Papers.«arxiv-2204.04696».roughLimitSet_ne_sClosedBall_of_roughConvergesTo`,
  `Papers.«arxiv-2204.04696».not_forall_roughLimitSet_eq_sClosedBall_of_roughConvergesTo`.
- **Closedness of rough limit sets and non-vacuity witnesses**:
  `Papers.«arxiv-2204.04696».isClosed_roughLimitSet`,
  `Papers.«arxiv-2204.04696».isClosed_roughLimitSet_negOnePow`,
  `Papers.«arxiv-2204.04696».invSucc_realS_witness`.

## Source correspondence

- `main.tex`, Section 3 (lines 115–177):
  - Line 115 ($r = 0$ classical convergence): `roughConvergesTo_zero_iff`,
    `roughLimitSet_zero`.
  - Lines 131–136 (Theorem 3.1): `roughLimitSet_pair_le_three_mul`,
    `roughLimitSet_triple_le_three_mul`, `roughLimitSet_sEDiam_le`,
    `roughLimitSet_sEDiam_ne_top`, `roughLimitSet_sDiam_le`,
    `roughLimitSet_pair_le_two_mul_fromMetricSum`, `roughLimitSet_sDiam_fromMetricSum_le`,
    `hubSMetric_diam_gt_two`, `not_forall_roughLimitSet_sDiam_le_two_mul`.
  - Lines 142–148 (Theorem 3.2): `roughLimitSet_eq_sClosedBall_of_convergesTo`,
    `roughLimitSet_ne_sClosedBall_of_roughConvergesTo`,
    `not_forall_roughLimitSet_eq_sClosedBall_of_roughConvergesTo`.
  - Line 151 (Remark): `disjoint_sBall_third_of_ne`, `t2Space_inducedTopology`,
    `convergesTo_unique`.
  - Lines 154–156 (Lemma 3.1): `isClosed_contains_limitPoints`.
  - Lines 160–167 (Lemma 3.2): `isClosed_iff_exists_limit`, `isClosed_iff_forall_limit`.
  - Lines 171–177 (Theorem 3.3): `isClosed_roughLimitSet`,
    `isClosed_roughLimitSet_negOnePow`, `invSucc_realS_witness`.

## Source notes

- **Theorem 3.1 (`main.tex`, lines 131–136)**: In `arXiv:2204.04696v2`, Theorem 3.1 states that
  the diameter of $LIM^r x_n$ in an $S$-metric space $X$ is at most $3r$, proved via the
  $S$-metric triangle inequality in `roughLimitSet_pair_le_three_mul`,
  `roughLimitSet_triple_le_three_mul`, `roughLimitSet_sEDiam_le`, and `roughLimitSet_sDiam_le`
  (with the first three holding even without assuming `IsRoughConvergent S r xseq`). Moreover,
  `hubSMetric_diam_gt_two` witnesses diameter $3 > 2r$ on `(ℝ, SMetric.hubSMetric)` at $r = 1$
  and `not_forall_roughLimitSet_sDiam_le_two_mul` shows that the $2r$ bound fails in general
  $S$-metric spaces, establishing sharpness of the $3r$ bound, whereas on metric-sum $S$-metric
  spaces `SMetric.fromMetricSum dist` the $2r$ bound holds
  (`roughLimitSet_pair_le_two_mul_fromMetricSum`, `roughLimitSet_sDiam_fromMetricSum_le`).
- **Theorem 3.2 (`main.tex`, lines 142–148)**: In `arXiv:2204.04696v2`, Theorem 3.2 adds the
  hypothesis `when {x_n} converges to x` (`SMetric.ConvergesTo S xseq x`), under which
  $B_S[x, r] = LIM^r x_n$ holds (`roughLimitSet_eq_sClosedBall_of_convergesTo`). Moreover,
  `roughLimitSet_ne_sClosedBall_of_roughConvergesTo` (on `(ℝ, realS)` with constant sequence
  `1`, center `0`, and $r = 2$) and `not_forall_roughLimitSet_eq_sClosedBall_of_roughConvergesTo`
  establish the necessity of classical convergence over $r$-convergence alone.
- **Remark (`main.tex`, line 151)**: Establishes that distinct points $x \neq y$ have disjoint
  open $S$-balls $B_S(x, d/3)$ and $B_S(y, d/3)$ where $d = S(x, x, y)$
  (`disjoint_sBall_third_of_ne`), whence `(X, SMetric.inducedTopology S)` is Hausdorff
  (`t2Space_inducedTopology`) and convergent sequences have unique limits (`convergesTo_unique`).
- **Theorem 3.3 (`main.tex`, lines 171–177)**: States that $LIM^r x_n$ is closed for $r \ge 0$
  (which also holds vacuously for $r < 0$ since $LIM^r x_n = \emptyset$). In `main.tex`, line
  175 selects a cutoff `k` before picking a fixed `p > k` and asserting
  $S(x_n, x_n, y_p) < r + \varepsilon / 3$ for all $n \ge k$; `isClosed_roughLimitSet` orders
  these cutoffs cleanly by first choosing `k₁` and fixing `yseq k₁` from `yseq` converging to
  `y`, and then choosing the tail cutoff `k₂` for `yseq k₁ ∈ roughLimitSet S r xseq`.
-/

public section

namespace Papers.arxiv_2204_04696

open PaperLib

/-! ### Zero-Roughness Equivalence, Hausdorff Separation, and Closedness Lemmas -/

section ZeroAndClosedness

variable {X : Type*}

/-- At degree of roughness `0`, $r$-convergence coincides with classical $S$-metric convergence. -/
theorem roughConvergesTo_zero_iff {S : X → X → X → ℝ} {xseq : ℕ → X} {p : X} :
    RoughConvergesTo S 0 xseq p ↔ SMetric.ConvergesTo S xseq p := by
  rw [roughConvergesTo_iff, SMetric.convergesTo_iff]
  simp only [zero_add]

/-- At degree of roughness `0`, the $r$-limit set coincides with the set of classical $S$-metric
limits of `xseq`. -/
theorem roughLimitSet_zero (S : X → X → X → ℝ) (xseq : ℕ → X) :
    roughLimitSet S 0 xseq = {p | SMetric.ConvergesTo S xseq p} := by
  ext p
  rw [mem_roughLimitSet_iff, roughConvergesTo_zero_iff, Set.mem_ofPred_eq]

/-- Every closed subset of an $S$-metric space contains all of its $S$-limit points. -/
theorem isClosed_contains_limitPoints {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S) {A : Set X}
    (hA : @IsClosed X (SMetric.inducedTopology S) A) {x : X}
    (hx : SMetric.IsLimitPoint S A x) : x ∈ A :=
  hS.isClosed_iff_contains_limitPoints.mp hA x hx

/-- A subset of an $S$-metric space is closed in the induced topology if and only if every
convergent sequence in the subset has a limit in the subset. -/
theorem isClosed_iff_exists_limit {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S) {A : Set X} :
    @IsClosed X (SMetric.inducedTopology S) A ↔
      ∀ xseq : ℕ → X, (∀ n, xseq n ∈ A) → (∃ l : X, SMetric.ConvergesTo S xseq l) →
        ∃ l ∈ A, SMetric.ConvergesTo S xseq l :=
  hS.isClosed_iff_exists_limit

/-- A subset of an $S$-metric space is closed in the induced topology if and only if every
convergent sequence in the subset has its limit in the subset. -/
theorem isClosed_iff_forall_limit {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S) {A : Set X} :
    @IsClosed X (SMetric.inducedTopology S) A ↔
      ∀ (xseq : ℕ → X) (l : X), (∀ n, xseq n ∈ A) → SMetric.ConvergesTo S xseq l → l ∈ A :=
  hS.isClosed_iff_seq

/-- For distinct points `x ≠ y` in an $S$-metric space, the open $S$-balls of radius `S x x y / 3`
centered at `x` and `y` are disjoint. -/
theorem disjoint_sBall_third_of_ne {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S) {x y : X}
    (hxy : x ≠ y) :
    Disjoint (SMetric.sBall S x (S x x y / 3)) (SMetric.sBall S y (S x x y / 3)) := by
  refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
  rw [SMetric.mem_sBall_iff] at hzx hzy
  have hpos : 0 < S x x y := hS.pos_of_pair_ne hxy
  have htri : S x x y ≤ S x x z + S x x z + S y y z := hS.triangle x x y z
  have hlt : S x x y / S x x y < 1 := (div_lt_iff₀ hpos).mpr (by linarith)
  rw [div_self hpos.ne'] at hlt
  exact lt_irrefl 1 hlt

/-- Every $S$-metric space is Hausdorff (`T2Space`) in its induced topology. -/
theorem t2Space_inducedTopology {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S) :
    @T2Space X (SMetric.inducedTopology S) :=
  hS.t2Space_inducedTopology

/-- Every convergent sequence in an $S$-metric space has a unique limit. -/
theorem convergesTo_unique {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S) {xseq : ℕ → X}
    {l₁ l₂ : X} (hl₁ : SMetric.ConvergesTo S xseq l₁) (hl₂ : SMetric.ConvergesTo S xseq l₂) :
    l₁ = l₂ :=
  hS.convergesTo_unique hl₁ hl₂

end ZeroAndClosedness

/-! ### Diameter Bounds for Rough Limit Sets -/

section DiameterBounds

variable {X : Type*}

/-- In any $S$-metric space, any two elements `y, z` of `roughLimitSet S r xseq` satisfy
`S y y z ≤ 3 * r`. -/
theorem roughLimitSet_pair_le_three_mul {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S)
    {r : ℝ} {xseq : ℕ → X} {y z : X} (hy : y ∈ roughLimitSet S r xseq)
    (hz : z ∈ roughLimitSet S r xseq) : S y y z ≤ 3 * r := by
  rw [mem_roughLimitSet_iff, roughConvergesTo_iff] at hy hz
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨k₁, hk₁⟩ := hy (ε / 3) (by positivity)
  obtain ⟨k₂, hk₂⟩ := hz (ε / 3) (by positivity)
  let n : ℕ := max k₁ k₂
  have hny : S (xseq n) (xseq n) y < r + ε / 3 := hk₁ n (le_max_left k₁ k₂)
  have hnz : S (xseq n) (xseq n) z < r + ε / 3 := hk₂ n (le_max_right k₁ k₂)
  have htri : S y y z ≤ 2 * S y y (xseq n) + S (xseq n) (xseq n) z :=
    hS.pair_triangle_le y (xseq n) z
  rw [hS.symm_self y (xseq n)] at htri
  linarith

/-- In any $S$-metric space, any three elements `x, y, z` of `roughLimitSet S r xseq` satisfy
`S x y z ≤ 3 * r`. -/
theorem roughLimitSet_triple_le_three_mul {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S)
    {r : ℝ} {xseq : ℕ → X} {x y z : X} (hx : x ∈ roughLimitSet S r xseq)
    (hy : y ∈ roughLimitSet S r xseq) (hz : z ∈ roughLimitSet S r xseq) : S x y z ≤ 3 * r := by
  rw [mem_roughLimitSet_iff, roughConvergesTo_iff] at hx hy hz
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨k₁, hk₁⟩ := hx (ε / 3) (by positivity)
  obtain ⟨k₂, hk₂⟩ := hy (ε / 3) (by positivity)
  obtain ⟨k₃, hk₃⟩ := hz (ε / 3) (by positivity)
  let n : ℕ := max (max k₁ k₂) k₃
  have hnx : S (xseq n) (xseq n) x < r + ε / 3 :=
    hk₁ n (le_trans (le_max_left k₁ k₂) (le_max_left _ k₃))
  have hny : S (xseq n) (xseq n) y < r + ε / 3 :=
    hk₂ n (le_trans (le_max_right k₁ k₂) (le_max_left _ k₃))
  have hnz : S (xseq n) (xseq n) z < r + ε / 3 := hk₃ n (le_max_right _ k₃)
  have htri : S x y z ≤ S x x (xseq n) + S y y (xseq n) + S z z (xseq n) :=
    hS.triangle x y z (xseq n)
  rw [hS.symm_self x (xseq n), hS.symm_self y (xseq n), hS.symm_self z (xseq n)] at htri
  linarith

/-- In any $S$-metric space, the extended $S$-diameter of `roughLimitSet S r xseq` is at most
`ENNReal.ofReal (3 * r)`. -/
theorem roughLimitSet_sEDiam_le {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S)
    {r : ℝ} {xseq : ℕ → X} :
    SMetric.sEDiam S (roughLimitSet S r xseq) ≤ ENNReal.ofReal (3 * r) :=
  SMetric.sEDiam_le_of_forall_le fun _ hy _ hz ↦ roughLimitSet_pair_le_three_mul hS hy hz

/-- In any $S$-metric space, `roughLimitSet S r xseq` always has finite extended $S$-diameter. -/
theorem roughLimitSet_sEDiam_ne_top {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S)
    (r : ℝ) (xseq : ℕ → X) :
    SMetric.sEDiam S (roughLimitSet S r xseq) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (roughLimitSet_sEDiam_le hS)

/-- In any $S$-metric space, the $S$-diameter of the $r$-limit set of an $r$-convergent sequence is
at most `3 * r`. -/
theorem roughLimitSet_sDiam_le {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S)
    {r : ℝ} {xseq : ℕ → X} (hrc : IsRoughConvergent S r xseq) :
    SMetric.sDiam S (roughLimitSet S r xseq) ≤ 3 * r := by
  have hr : 0 ≤ r := hrc.nonneg hS
  exact SMetric.sDiam_le (by linarith) fun _ hy _ hz ↦ roughLimitSet_pair_le_three_mul hS hy hz

end DiameterBounds

section MetricSumDiameterBounds

/-- In a metric-sum $S$-metric space `(X, SMetric.fromMetricSum dist)`, any two elements `y, z` of
`roughLimitSet (SMetric.fromMetricSum dist) r xseq` satisfy
`SMetric.fromMetricSum dist y y z ≤ 2 * r`. -/
theorem roughLimitSet_pair_le_two_mul_fromMetricSum {X : Type*} [MetricSpace X]
    {r : ℝ} {xseq : ℕ → X} {y z : X}
    (hy : y ∈ roughLimitSet (SMetric.fromMetricSum (dist : X → X → ℝ)) r xseq)
    (hz : z ∈ roughLimitSet (SMetric.fromMetricSum (dist : X → X → ℝ)) r xseq) :
    SMetric.fromMetricSum (dist : X → X → ℝ) y y z ≤ 2 * r := by
  rw [mem_roughLimitSet_iff, roughConvergesTo_iff] at hy hz
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨k₁, hk₁⟩ := hy (ε / 2) (half_pos hε)
  obtain ⟨k₂, hk₂⟩ := hz (ε / 2) (half_pos hε)
  let n : ℕ := max k₁ k₂
  have hny := hk₁ n (le_max_left k₁ k₂)
  have hnz := hk₂ n (le_max_right k₁ k₂)
  rw [SMetric.fromMetricSum_self_eq] at hny hnz ⊢
  have htri : dist y z ≤ dist (xseq n) y + dist (xseq n) z := by
    rw [dist_comm (xseq n) y]
    exact dist_triangle y (xseq n) z
  linarith

/-- In a metric-sum $S$-metric space `(X, SMetric.fromMetricSum dist)`, the $S$-diameter of the
$r$-limit set of an $r$-convergent sequence is at most `2 * r`. -/
theorem roughLimitSet_sDiam_fromMetricSum_le {X : Type*} [MetricSpace X]
    {r : ℝ} {xseq : ℕ → X}
    (hrc : IsRoughConvergent (SMetric.fromMetricSum (dist : X → X → ℝ)) r xseq) :
    SMetric.sDiam (SMetric.fromMetricSum (dist : X → X → ℝ))
      (roughLimitSet (SMetric.fromMetricSum (dist : X → X → ℝ)) r xseq) ≤ 2 * r := by
  have hr : 0 ≤ r := hrc.nonneg SMetric.isSMetric_fromMetricSum
  exact SMetric.sDiam_le (by linarith)
    fun _ hy _ hz ↦ roughLimitSet_pair_le_two_mul_fromMetricSum hy hz

/-- Sharpness witness showing that the `2 * r` diameter bound fails in general $S$-metric
spaces: on `(ℝ, SMetric.hubSMetric)`, the constant sequence `0` is `1`-convergent with `1` and
`2` in its `1`-limit set, yet `SMetric.hubSMetric 1 1 2 = 3 > 2 * 1` and the $S$-diameter
exceeds `2 * 1`. -/
theorem hubSMetric_diam_gt_two :
    SMetric.IsSMetric SMetric.hubSMetric ∧
      IsRoughConvergent SMetric.hubSMetric 1 (fun _ ↦ (0 : ℝ)) ∧
      (1 : ℝ) ∈ roughLimitSet SMetric.hubSMetric 1 (fun _ ↦ (0 : ℝ)) ∧
      (2 : ℝ) ∈ roughLimitSet SMetric.hubSMetric 1 (fun _ ↦ (0 : ℝ)) ∧
      2 * (1 : ℝ) < SMetric.hubSMetric 1 1 2 ∧
      2 * (1 : ℝ) < SMetric.sDiam SMetric.hubSMetric
        (roughLimitSet SMetric.hubSMetric 1 (fun _ ↦ (0 : ℝ))) := by
  have h1 : (1 : ℝ) ∈ roughLimitSet SMetric.hubSMetric 1 (fun _ ↦ (0 : ℝ)) := by
    rw [mem_roughLimitSet_iff, roughConvergesTo_iff]
    intro ε hε
    refine ⟨0, fun _ _ ↦ ?_⟩
    rw [SMetric.hubSMetric_zero_left one_ne_zero]
    linarith
  have h2 : (2 : ℝ) ∈ roughLimitSet SMetric.hubSMetric 1 (fun _ ↦ (0 : ℝ)) := by
    rw [mem_roughLimitSet_iff, roughConvergesTo_iff]
    intro ε hε
    refine ⟨0, fun _ _ ↦ ?_⟩
    rw [SMetric.hubSMetric_zero_left two_ne_zero]
    linarith
  have hrc : IsRoughConvergent SMetric.hubSMetric 1 (fun _ ↦ (0 : ℝ)) :=
    isRoughConvergent_iff.mpr ⟨1, mem_roughLimitSet_iff.mp h1⟩
  have hdist : 2 * (1 : ℝ) < SMetric.hubSMetric 1 1 2 := by
    rw [SMetric.hubSMetric_pair_ne_zero one_ne_zero two_ne_zero (by norm_num)]
    norm_num
  have hdiam : 2 * (1 : ℝ) < SMetric.sDiam SMetric.hubSMetric
      (roughLimitSet SMetric.hubSMetric 1 (fun _ ↦ (0 : ℝ))) :=
    lt_of_lt_of_le hdist
      (SMetric.le_sDiam (roughLimitSet_sEDiam_ne_top SMetric.isSMetric_hubSMetric 1 _) h1 h2)
  exact ⟨SMetric.isSMetric_hubSMetric, hrc, h1, h2, hdist, hdiam⟩

/-- Sharpness of the `3 * r` diameter bound: the universal `2 * r` diameter bound fails across
arbitrary $S$-metric spaces, deduced from `hubSMetric_diam_gt_two`. -/
theorem not_forall_roughLimitSet_sDiam_le_two_mul :
    ¬ (∀ {X : Type} [Nonempty X] {S : X → X → X → ℝ}, SMetric.IsSMetric S →
      ∀ {r : ℝ}, 0 ≤ r → ∀ {xseq : ℕ → X}, IsRoughConvergent S r xseq →
        SMetric.sDiam S (roughLimitSet S r xseq) ≤ 2 * r) := by
  intro hall
  obtain ⟨hS, hrc, _, _, _, hgt⟩ := hubSMetric_diam_gt_two
  exact not_lt_of_ge (hall hS zero_le_one hrc) hgt

end MetricSumDiameterBounds

/-! ### Closed-Ball Characterization and Closedness of Rough Limit Sets -/

section ClosedBallAndClosedness

variable {X : Type*}

/-- If a sequence `xseq` converges classically to `x` in an $S$-metric space, then for every
`r : ℝ` the closed $S$-ball `SMetric.sClosedBall S x r` equals `roughLimitSet S r xseq`. -/
theorem roughLimitSet_eq_sClosedBall_of_convergesTo {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S)
    (r : ℝ) {xseq : ℕ → X} {x : X} (hx : SMetric.ConvergesTo S xseq x) :
    SMetric.sClosedBall S x r = roughLimitSet S r xseq := by
  ext y
  rw [SMetric.mem_sClosedBall_iff, mem_roughLimitSet_iff, roughConvergesTo_iff]
  rw [SMetric.convergesTo_iff] at hx
  constructor
  · intro hxy ε hε
    obtain ⟨k, hk⟩ := hx (ε / 2) (half_pos hε)
    refine ⟨k, fun n hn ↦ ?_⟩
    have htri := hS.pair_triangle_le (xseq n) x y
    have hnx := hk n hn
    linarith
  · intro hy
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨p₁, hp₁⟩ := hy (ε / 3) (by positivity)
    obtain ⟨p₂, hp₂⟩ := hx (ε / 3) (by positivity)
    let p : ℕ := max p₁ p₂
    have h1 := hp₁ p (le_max_left p₁ p₂)
    have h2 := hp₂ p (le_max_right p₁ p₂)
    have htri := hS.pair_triangle_le x (xseq p) y
    rw [hS.symm_self x (xseq p)] at htri
    linarith

end ClosedBallAndClosedness

section ConcreteClosedBallAndClosedness

/-- Necessity witness showing that `RoughConvergesTo S r xseq x` alone does not imply
`SMetric.sClosedBall S x r = roughLimitSet S r xseq`: on `(ℝ, realS)` with constant sequence `1`,
center `0`, and roughness `2`, `-1` lies in the closed ball but not the `2`-limit set, while `2`
lies in the `2`-limit set but not the closed ball. -/
theorem roughLimitSet_ne_sClosedBall_of_roughConvergesTo :
    SMetric.IsSMetric realS ∧
      RoughConvergesTo realS 2 (fun _ ↦ (1 : ℝ)) 0 ∧
      (-1 : ℝ) ∈ SMetric.sClosedBall realS 0 2 ∧
      (-1 : ℝ) ∉ roughLimitSet realS 2 (fun _ ↦ (1 : ℝ)) ∧
      (2 : ℝ) ∈ roughLimitSet realS 2 (fun _ ↦ (1 : ℝ)) ∧
      (2 : ℝ) ∉ SMetric.sClosedBall realS 0 2 ∧
      SMetric.sClosedBall realS 0 2 ≠ roughLimitSet realS 2 (fun _ ↦ (1 : ℝ)) := by
  have hrc : RoughConvergesTo realS 2 (fun _ ↦ (1 : ℝ)) 0 := by
    rw [roughConvergesTo_iff]
    intro ε hε
    refine ⟨0, fun _ _ ↦ ?_⟩
    rw [realS_self_eq]
    norm_num
    exact hε
  have hmem_ball : (-1 : ℝ) ∈ SMetric.sClosedBall realS 0 2 := by
    rw [SMetric.mem_sClosedBall_iff, realS_self_eq]
    norm_num
  have hnot_lim : (-1 : ℝ) ∉ roughLimitSet realS 2 (fun _ ↦ (1 : ℝ)) := by
    intro hmem
    rw [mem_roughLimitSet_iff, roughConvergesTo_iff] at hmem
    obtain ⟨k, hk⟩ := hmem 1 zero_lt_one
    have hk' := hk k le_rfl
    rw [realS_self_eq] at hk'
    norm_num at hk'
  have hmem_lim : (2 : ℝ) ∈ roughLimitSet realS 2 (fun _ ↦ (1 : ℝ)) := by
    rw [mem_roughLimitSet_iff, roughConvergesTo_iff]
    intro ε hε
    refine ⟨0, fun _ _ ↦ ?_⟩
    rw [realS_self_eq]
    norm_num
    exact hε
  have hnot_ball : (2 : ℝ) ∉ SMetric.sClosedBall realS 0 2 := by
    intro hmem
    rw [SMetric.mem_sClosedBall_iff, realS_self_eq] at hmem
    norm_num at hmem
  have hne : SMetric.sClosedBall realS 0 2 ≠ roughLimitSet realS 2 (fun _ ↦ (1 : ℝ)) := by
    intro heq
    exact hnot_lim (heq ▸ hmem_ball)
  exact ⟨isSMetric_realS, hrc, hmem_ball, hnot_lim, hmem_lim, hnot_ball, hne⟩

/-- Necessity of classical convergence over $r$-convergence alone: the universal closed-ball
equality fails under $r$-convergence alone, deduced from
`roughLimitSet_ne_sClosedBall_of_roughConvergesTo`. -/
theorem not_forall_roughLimitSet_eq_sClosedBall_of_roughConvergesTo :
    ¬ (∀ {X : Type} [Nonempty X] {S : X → X → X → ℝ}, SMetric.IsSMetric S →
      ∀ {r : ℝ}, 0 ≤ r → ∀ {xseq : ℕ → X} {x : X}, RoughConvergesTo S r xseq x →
        SMetric.sClosedBall S x r = roughLimitSet S r xseq) := by
  intro hall
  obtain ⟨hS, hrc, _, _, _, _, hne⟩ := roughLimitSet_ne_sClosedBall_of_roughConvergesTo
  exact hne (hall hS (by norm_num) hrc)

end ConcreteClosedBallAndClosedness

section ClosednessOfRoughLimitSet

variable {X : Type*}

/-- For any sequence `xseq` in an $S$-metric space `(X, S)` and any roughness `r : ℝ`, the
$r$-limit set `roughLimitSet S r xseq` is closed in `SMetric.inducedTopology S`. -/
theorem isClosed_roughLimitSet {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S)
    (r : ℝ) (xseq : ℕ → X) :
    @IsClosed X (SMetric.inducedTopology S) (roughLimitSet S r xseq) := by
  rw [hS.isClosed_iff_seq]
  intro yseq y hyseq hyconv
  rw [mem_roughLimitSet_iff, roughConvergesTo_iff]
  intro ε hε
  rw [SMetric.convergesTo_iff] at hyconv
  obtain ⟨k₁, hk₁⟩ := hyconv (ε / 3) (by positivity)
  have hyp : S (yseq k₁) (yseq k₁) y < ε / 3 := hk₁ k₁ le_rfl
  have hmem : yseq k₁ ∈ roughLimitSet S r xseq := hyseq k₁
  rw [mem_roughLimitSet_iff, roughConvergesTo_iff] at hmem
  obtain ⟨k₂, hk₂⟩ := hmem (ε / 3) (by positivity)
  refine ⟨k₂, fun n hn ↦ ?_⟩
  have hnx : S (xseq n) (xseq n) (yseq k₁) < r + ε / 3 := hk₂ n hn
  have htri : S y y (xseq n) ≤ 2 * S y y (yseq k₁) + S (yseq k₁) (yseq k₁) (xseq n) :=
    hS.pair_triangle_le y (yseq k₁) (xseq n)
  rw [hS.symm_self (xseq n) y]
  rw [hS.symm_self y (yseq k₁), hS.symm_self (yseq k₁) (xseq n)] at htri
  linarith

end ClosednessOfRoughLimitSet

section NonVacuityWitnesses

/-- Non-vacuity witness on `(ℝ, realS)` for the non-convergent oscillating sequence
`n ↦ (-1 : ℝ) ^ n`: it admits no classical `SMetric.ConvergesTo` limit, yet at roughness `r = 3`
its limit set is closed and contains distinct points `0` and `1 / 2`. -/
theorem isClosed_roughLimitSet_negOnePow :
    ¬ (∃ x : ℝ, SMetric.ConvergesTo realS (fun n : ℕ ↦ (-1 : ℝ) ^ n) x) ∧
      (0 : ℝ) ∈ roughLimitSet realS 3 (fun n : ℕ ↦ (-1 : ℝ) ^ n) ∧
      (1 / 2 : ℝ) ∈ roughLimitSet realS 3 (fun n : ℕ ↦ (-1 : ℝ) ^ n) ∧
      @IsClosed ℝ (SMetric.inducedTopology realS)
        (roughLimitSet realS 3 (fun n : ℕ ↦ (-1 : ℝ) ^ n)) := by
  refine ⟨?_, ?_, ?_, isClosed_roughLimitSet isSMetric_realS 3 _⟩
  · rintro ⟨x, hx⟩
    rw [SMetric.convergesTo_iff] at hx
    obtain ⟨k, hk⟩ := hx 1 zero_lt_one
    have heven := hk (2 * k) (by omega)
    have hodd := hk (2 * k + 1) (by omega)
    have hpow_e : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
    have hpow_o : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
    rw [hpow_e, realS_self_eq] at heven
    rw [hpow_o, realS_self_eq] at hodd
    have hx1 : |1 - x| < 1 / 2 := by linarith
    have hx2 : |-1 - x| < 1 / 2 := by linarith
    linarith [(abs_lt.mp hx1).2, (abs_lt.mp hx2).1]
  · rw [mem_roughLimitSet_iff, roughConvergesTo_iff]
    intro ε hε
    refine ⟨0, fun n _ ↦ ?_⟩
    rw [realS_self_eq]
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num <;> linarith
  · rw [mem_roughLimitSet_iff, roughConvergesTo_iff]
    intro ε hε
    refine ⟨0, fun n _ ↦ ?_⟩
    rw [realS_self_eq]
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num <;> linarith

/-- Non-degenerate witness on `(ℝ, realS)` for the non-constant sequence `n ↦ 1 / (n + 1)`:
it converges classically to `0`, its `2`-limit set equals the closed $S$-ball around `0` of
radius `2`, and this `2`-limit set is closed. -/
theorem invSucc_realS_witness :
    SMetric.ConvergesTo realS (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) 0 ∧
      roughLimitSet realS 2 (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) = SMetric.sClosedBall realS 0 2 ∧
      @IsClosed ℝ (SMetric.inducedTopology realS)
        (roughLimitSet realS 2 (fun n : ℕ ↦ 1 / ((n : ℝ) + 1))) := by
  have hconv : SMetric.ConvergesTo realS (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) 0 := by
    rw [SMetric.convergesTo_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
    have hk' : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    refine ⟨k, fun n hn ↦ ?_⟩
    have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    rw [realS_self_eq, sub_zero, abs_of_pos (by positivity)]
    have hdiv : 2 * (1 / ((n : ℝ) + 1)) = 2 / ((n : ℝ) + 1) := by ring
    rw [hdiv, div_lt_iff₀ (by positivity)]
    nlinarith
  exact ⟨hconv, (roughLimitSet_eq_sClosedBall_of_convergesTo isSMetric_realS 2 hconv).symm,
    isClosed_roughLimitSet isSMetric_realS 2 _⟩

end NonVacuityWitnesses

end Papers.arxiv_2204_04696
