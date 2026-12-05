module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, Michel Théra, Jen-Chih Yao,
   "Primal Characterizations of Error Bounds for Composite-convex Inequalities",
   arXiv:2210.00307, https://arxiv.org/abs/2210.00307. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.MetricRegularity.LinearOpenness
public import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus

import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Preliminaries, Metric Regularity, and Shapiro First-Order Contact

This module formalizes Section 2 (Preliminaries) and the core definitions and foundational APIs of
Section 3 (Metric regularity and the Shapiro first-order contact property) from Wei, Théra, and Yao,
*Primal Characterizations of Error Bounds for Composite-convex Inequalities* (`arXiv:2210.00307v1`),
under standard Lean axioms.

## Main declarations

- **Bouligand tangent cone decreasing-step characterization and distance scaling**:
  `mem_posTangentConeAt_iff_exists_strictAnti_seq`, `posTangentConeAt_of_mem_interior`,
  `infDist_smul_posTangentConeAt`.
- **Hausdorff-Pompeiu excess and closed-unit-ball characterization**:
  `excess`, `excess_def`, `excess_of_nonempty`, `excess_empty_of_nonempty`, `excess_empty_empty`,
  `excess_nonempty_empty`, `excess_eq_biSup_of_right_nonempty`, `excess_le_iff`,
  `excess_empty_empty_ne_sInf_closedBall`, `excess_eq_sInf_closedBall`,
  `excess_eq_sInf_closedBall_of_right_nonempty`.
- **Extended-real domain, epigraph, solution set, and lower Hadamard directional derivative**:
  `effDom`, `realEpigraph`, `solSet`, `hadamardLowerDeriv`, `hadamardLowerDeriv_zero_le_zero`,
  `hadamardLowerDeriv_smul_pos`, `exists_seq_lt_of_hadamardLowerDeriv_lt`,
  `le_hadamardLowerDeriv_of_seq`, `posTangentConeAt_realEpigraph_eq_epigraph_hadamardLowerDeriv`,
  `mem_posTangentConeAt_solSet_of_hadamardLowerDeriv_lt_zero`,
  `hadamardLowerDeriv_nonpos_of_mem_posTangentConeAt_solSet`.
- **Shen–Yao–Zheng variational boundary projection lemma**:
  `exists_frontier_lt_infDist_and_posTangentConeAt`, `exists_mem_lt_infDist_and_posTangentConeAt`,
  `exists_proj_lt_infDist_and_posTangentConeAt`.
- **Metric regularity and Shapiro contact predicates**:
  `IsMetricallyRegularMultifunctionAt`, `IsMetricallyRegularSingleAt`,
  `isMetricallyRegularSingleAt_iff_isMetricallyRegularAt`, `HasShapiroContactOrderAt`,
  `HasFirstOrderShapiroContactAt`, `hasFirstOrderShapiroContactAt_of_convex`,
  `HasFirstOrderShapiroContactAround`, `HasEpiShapiroContactAt`, `hasEpiShapiroContactAt_iff_l1`,
  `exists_strict_l1_of_hasEpiShapiroContactAt`, `epigraphBall`.

## Source correspondence

- Bouligand tangent cone decreasing-step characterization (Section 2, lines 355–362):
  `mem_posTangentConeAt_iff_exists_strictAnti_seq`, `posTangentConeAt_of_mem_interior`,
  `infDist_smul_posTangentConeAt`.
- Equations `\label{2.2}`, and Proposition 2.1:
  `excess`, `excess_empty_empty_ne_sInf_closedBall`, `excess_eq_sInf_closedBall`,
  `excess_eq_sInf_closedBall_of_right_nonempty`.
- Domain, epigraph, solution set, and Equation `\label{2.1}` (lower Hadamard directional
  derivative): `effDom`, `realEpigraph`, `solSet`, `hadamardLowerDeriv`,
  `posTangentConeAt_realEpigraph_eq_epigraph_hadamardLowerDeriv`,
  `mem_posTangentConeAt_solSet_of_hadamardLowerDeriv_lt_zero`,
  `hadamardLowerDeriv_nonpos_of_mem_posTangentConeAt_solSet`.
- Lemma 2.1 (`\label{lemma:lema}`, Shen–Yao–Zheng Theorem 4.1):
  `exists_frontier_lt_infDist_and_posTangentConeAt`, `exists_mem_lt_infDist_and_posTangentConeAt`,
  `exists_proj_lt_infDist_and_posTangentConeAt`.
- Definition 3.1, Definition 3.2, Definition 3.3, and epigraphical
  neighborhood:
  `IsMetricallyRegularMultifunctionAt`, `IsMetricallyRegularSingleAt`,
  `isMetricallyRegularSingleAt_iff_isMetricallyRegularAt`, `HasShapiroContactOrderAt`,
  `HasFirstOrderShapiroContactAt`, `HasFirstOrderShapiroContactAround`, `HasEpiShapiroContactAt`,
  `hasEpiShapiroContactAt_iff_l1`, `exists_strict_l1_of_hasEpiShapiroContactAt`, `epigraphBall`.

## Formalization Notes

- **Proposition 2.1 at $C = D = \emptyset$**: Equation `\label{2.3}`
  defines $\mathbf{e}(\emptyset, \emptyset) = \infty$, whereas for $C = D = \emptyset$ every
  $\tau \ge 0$ satisfies $\emptyset \subseteq \emptyset + \tau \mathbf{B}_{\mathbb{X}} = \emptyset$,
  so $\inf\{\tau \ge 0 : \emptyset \subseteq \emptyset + \tau \mathbf{B}_{\mathbb{X}}\} = 0$. This
  boundary discrepancy is witnessed on any real seminormed space by
  `excess_empty_empty_ne_sInf_closedBall`, and the sharp characterization under
  `C.Nonempty ∨ D.Nonempty` is proved in `excess_eq_sInf_closedBall`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped Topology Pointwise ENNReal NNReal

namespace Papers.arxiv_2210_00307

/-! ### Section 2.1: Bouligand tangent cone decreasing-step characterization and distance scaling -/

section BouligandTangentCone

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Decreasing-step sequential characterization of the Bouligand (positive) tangent cone
`posTangentConeAt A xBar`: `v ∈ posTangentConeAt A xBar` if and only if there exist a strictly
positive, strictly decreasing step sequence `t : ℕ → ℝ` converging to `0` and directions
`vSeq : ℕ → X` converging to `v` such that `xBar + t n • vSeq n ∈ A` for every `n : ℕ`. -/
theorem mem_posTangentConeAt_iff_exists_strictAnti_seq {A : Set X} {xBar v : X} :
    v ∈ posTangentConeAt A xBar ↔
      ∃ (t : ℕ → ℝ) (vSeq : ℕ → X), (∀ n, 0 < t n) ∧ StrictAnti t ∧
        Tendsto t atTop (𝓝 0) ∧ Tendsto vSeq atTop (𝓝 v) ∧
        ∀ n, xBar + t n • vSeq n ∈ A := by
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
  constructor
  · rintro ⟨h, w, hh_pos, hh_lim, hw_lim, hmem⟩
    have hstep : ∀ N : ℕ, ∃ m > N, h m < h N := fun N ↦ by
      have hev : ∀ᶠ m in atTop, h m < h N := hh_lim.eventually (Iio_mem_nhds (hh_pos N))
      rcases eventually_atTop.mp hev with ⟨M, hM⟩
      exact ⟨max N M + 1, by omega, hM (max N M + 1) (by omega)⟩
    choose next hnext_gt hnext_lt using hstep
    let φ : ℕ → ℕ := fun n ↦ Nat.rec 0 (fun _ k ↦ next k) n
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ hnext_gt (φ n)
    have ht_anti : StrictAnti (h ∘ φ) := strictAnti_nat_of_succ_lt fun n ↦ hnext_lt (φ n)
    exact ⟨h ∘ φ, w ∘ φ, fun n ↦ hh_pos (φ n), ht_anti,
      hh_lim.comp hφ_mono.tendsto_atTop, hw_lim.comp hφ_mono.tendsto_atTop,
      fun n ↦ hmem (φ n)⟩
  · rintro ⟨t, vSeq, ht_pos, -, ht_lim, hv_lim, hmem⟩
    exact ⟨t, vSeq, ht_pos, ht_lim, hv_lim, hmem⟩

/-- At any interior point `x ∈ interior A`, the Bouligand tangent cone is the whole space. -/
theorem posTangentConeAt_of_mem_interior {A : Set X} {x : X} (hx : x ∈ interior A) :
    posTangentConeAt A x = Set.univ := by
  refine eq_univ_iff_forall.mpr fun v ↦ ?_
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨r, hr, hball⟩
  refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
    (ξ := fun t : ℝ ↦ x + t • v) ?_ ?_
  · have hlim : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.add (ht0.smul (tendsto_const_nhds (x := v)))
    exact hlim.eventually (Filter.mem_of_superset (Metric.ball_mem_nhds x hr) hball)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- Positive homogeneity of the point-to-set distance `Metric.infDist` to a Bouligand tangent cone:
for `0 < c` and `x ∈ closure A`, scaling `v` by `c` scales `Metric.infDist` by `c`. -/
theorem infDist_smul_posTangentConeAt {A : Set X} {x v : X} {c : ℝ}
    (hc : 0 < c) (hx : x ∈ closure A) :
    Metric.infDist (c • v) (posTangentConeAt A x) =
      c * Metric.infDist v (posTangentConeAt A x) := by
  have hne : (posTangentConeAt A x).Nonempty := ⟨0, zero_mem_tangentConeAt hx⟩
  apply le_antisymm
  · rw [← div_le_iff₀' hc]
    refine (Metric.le_infDist hne).mpr fun w hw ↦ ?_
    rw [div_le_iff₀' hc]
    have hcw : c • w ∈ posTangentConeAt A x :=
      VariationalAnalysis.smul_mem_posTangentConeAt hw hc.le
    calc
      Metric.infDist (c • v) (posTangentConeAt A x) ≤ dist (c • v) (c • w) :=
        Metric.infDist_le_dist_of_mem hcw
      _ = c * dist v w := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
  · refine (Metric.le_infDist hne).mpr fun u hu ↦ ?_
    have hcu : c⁻¹ • u ∈ posTangentConeAt A x :=
      VariationalAnalysis.smul_mem_posTangentConeAt hu (inv_nonneg.mpr hc.le)
    calc
      c * Metric.infDist v (posTangentConeAt A x) ≤ c * dist v (c⁻¹ • u) :=
        mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hcu) hc.le
      _ = dist (c • v) u := by
        have hsub : c • (v - c⁻¹ • u) = c • v - u := by
          rw [smul_sub, smul_inv_smul₀ hc.ne']
        rw [dist_eq_norm, dist_eq_norm, ← hsub, norm_smul, Real.norm_of_nonneg hc.le]

end BouligandTangentCone

/-! ### Section 2.2: Hausdorff-Pompeiu excess and Proposition 2.1 -/

section Excess

/-- The *Hausdorff-Pompeiu excess* $\mathbf{e}(C, D) \in [0, \infty]$ of a subset $C$ beyond $D$,
equal to $\sup_{x \in C} \mathrm{infEDist}(x, D)$ when $C$ is nonempty, $0$ when $C = \emptyset$
and $D$ is nonempty, and $\infty$ when $C = D = \emptyset$. -/
noncomputable def excess {X : Type*} [PseudoEMetricSpace X] (C D : Set X) : ℝ≥0∞ := by
  classical
  exact if C.Nonempty then ⨆ x ∈ C, Metric.infEDist x D else if D.Nonempty then 0 else ⊤

/-- Definitional unfolding of `excess`. -/
theorem excess_def {X : Type*} [PseudoEMetricSpace X] (C D : Set X) :
    excess C D = (by
      classical
      exact if C.Nonempty then ⨆ x ∈ C, Metric.infEDist x D
        else if D.Nonempty then 0 else ⊤) := rfl

/-- When `C` is nonempty, `excess C D` is the supremum of `Metric.infEDist x D` over `x ∈ C`. -/
theorem excess_of_nonempty {X : Type*} [PseudoEMetricSpace X] {C D : Set X} (hC : C.Nonempty) :
    excess C D = ⨆ x ∈ C, Metric.infEDist x D := by
  rw [excess_def]
  classical
  exact ite_eq_left hC

/-- When `D` is nonempty, the excess of `∅` beyond `D` is `0`. -/
@[simp]
theorem excess_empty_of_nonempty {X : Type*} [PseudoEMetricSpace X] {D : Set X}
    (hD : D.Nonempty) : excess (∅ : Set X) D = 0 := by
  rw [excess_def]
  classical
  simp [hD]

/-- The excess of `∅` beyond `∅` is `⊤`. -/
@[simp]
theorem excess_empty_empty {X : Type*} [PseudoEMetricSpace X] :
    excess (∅ : Set X) (∅ : Set X) = ⊤ := by
  rw [excess_def]
  classical
  simp

/-- When `C` is nonempty, the excess of `C` beyond `∅` is `⊤`. -/
@[simp]
theorem excess_nonempty_empty {X : Type*} [PseudoEMetricSpace X] {C : Set X} (hC : C.Nonempty) :
    excess C (∅ : Set X) = ⊤ := by
  rw [excess_of_nonempty hC]
  rcases hC with ⟨x, hx⟩
  exact top_unique <| le_trans (by simp) (le_biSup (fun z ↦ Metric.infEDist z ∅) hx)

/-- Whenever `D` is nonempty, `excess C D` agrees unconditionally with
`⨆ x ∈ C, Metric.infEDist x D` (since the empty supremum in `ℝ≥0∞` is `0`). -/
theorem excess_eq_biSup_of_right_nonempty {X : Type*} [PseudoEMetricSpace X] {C D : Set X}
    (hD : D.Nonempty) : excess C D = ⨆ x ∈ C, Metric.infEDist x D := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [excess_empty_of_nonempty hD]
  · exact excess_of_nonempty hC

/-- Upper-bound characterization of `excess C D` when `C.Nonempty ∨ D.Nonempty`. -/
theorem excess_le_iff {X : Type*} [PseudoEMetricSpace X] {C D : Set X} {r : ℝ≥0∞}
    (hCD : C.Nonempty ∨ D.Nonempty) :
    excess C D ≤ r ↔ ∀ x ∈ C, Metric.infEDist x D ≤ r := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · rcases hCD with h | hD
    · exact (Set.not_nonempty_empty h).elim
    · simp [excess_empty_of_nonempty hD]
  · rw [excess_of_nonempty hC, iSup₂_le_iff]

/-- Counterexample at `C = D = ∅` on any real seminormed space: `excess ∅ ∅ = ⊤`, whereas the
closed-ball inclusion infimum `inf {τ ≥ 0 : ∅ ⊆ ∅ + τ B_X}` equals `0`. -/
theorem excess_empty_empty_ne_sInf_closedBall (X : Type*)
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    excess (∅ : Set X) (∅ : Set X) = ⊤ ∧
      sInf {q : ℝ≥0∞ | ∃ τ : ℝ, 0 ≤ τ ∧
        (∅ : Set X) ⊆ (∅ : Set X) + τ • Metric.closedBall (0 : X) 1 ∧
        q = ENNReal.ofReal τ} = 0 ∧
      excess (∅ : Set X) (∅ : Set X) ≠
        sInf {q : ℝ≥0∞ | ∃ τ : ℝ, 0 ≤ τ ∧
          (∅ : Set X) ⊆ (∅ : Set X) + τ • Metric.closedBall (0 : X) 1 ∧
          q = ENNReal.ofReal τ} := by
  have hinf :
      sInf {q : ℝ≥0∞ | ∃ τ : ℝ, 0 ≤ τ ∧
        (∅ : Set X) ⊆ (∅ : Set X) + τ • Metric.closedBall (0 : X) 1 ∧
        q = ENNReal.ofReal τ} = 0 := by
    apply le_antisymm _ zero_le
    refine sInf_le ⟨0, le_rfl, empty_subset _, ?_⟩
    simp
  refine ⟨excess_empty_empty, hinf, ?_⟩
  rw [excess_empty_empty, hinf]
  exact ENNReal.top_ne_zero

/-- Sharp closed-unit-ball characterization of the Hausdorff-Pompeiu excess: whenever `C` or `D` is
nonempty, `excess C D` equals the infimum of `ENNReal.ofReal τ` over `τ ≥ 0` such that
`C ⊆ D + τ • closedBall 0 1`. -/
theorem excess_eq_sInf_closedBall {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {C D : Set X} (hCD : C.Nonempty ∨ D.Nonempty) :
    excess C D =
      sInf {q : ℝ≥0∞ | ∃ τ : ℝ, 0 ≤ τ ∧ C ⊆ D + τ • Metric.closedBall (0 : X) 1 ∧
        q = ENNReal.ofReal τ} := by
  set S : Set ℝ≥0∞ :=
    {q : ℝ≥0∞ | ∃ τ : ℝ, 0 ≤ τ ∧ C ⊆ D + τ • Metric.closedBall (0 : X) 1 ∧
      q = ENNReal.ofReal τ}
  rcases D.eq_empty_or_nonempty with rfl | hD
  · have hC : C.Nonempty := hCD.resolve_right Set.not_nonempty_empty
    rw [excess_nonempty_empty hC]
    have hS : S = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro q ⟨τ, -, hsub, -⟩
      rcases hC with ⟨x, hx⟩
      have hx_mem := hsub hx
      simp at hx_mem
    rw [hS, sInf_empty]
  · rw [excess_eq_biSup_of_right_nonempty hD]
    apply le_antisymm
    · refine le_sInf fun q ⟨τ, hτ, hsub, hq⟩ ↦ ?_
      rw [hq]
      refine iSup₂_le fun x hx ↦ ?_
      rcases Set.mem_add.mp (hsub hx) with ⟨y, hyD, z, hzB, rfl⟩
      rcases Set.mem_smul_set.mp hzB with ⟨b, hb, rfl⟩
      have hb_norm : ‖b‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hb
      calc
        Metric.infEDist (y + τ • b) D ≤ edist (y + τ • b) y := Metric.infEDist_le_edist_of_mem hyD
        _ = ENNReal.ofReal ‖τ • b‖ := by rw [edist_dist, dist_eq_norm, add_sub_cancel_left]
        _ ≤ ENNReal.ofReal τ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_smul, Real.norm_of_nonneg hτ]
          exact mul_le_of_le_one_right hτ hb_norm
    · by_cases htop : (⨆ x ∈ C, Metric.infEDist x D) = ⊤
      · rw [htop]; exact le_top
      · set r : ℝ := (⨆ x ∈ C, Metric.infEDist x D).toReal
        have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
        have hr_eq : ENNReal.ofReal r = ⨆ x ∈ C, Metric.infEDist x D :=
          ENNReal.ofReal_toReal htop
        rw [← hr_eq]
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hε_real : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
        have hmem : ENNReal.ofReal (r + ε) ∈ S := by
          refine ⟨r + ε, by positivity, fun x hx ↦ ?_, rfl⟩
          have hx_le : Metric.infEDist x D ≤ ENNReal.ofReal r := by
            rw [hr_eq]
            exact le_biSup (fun z ↦ Metric.infEDist z D) hx
          have hlt : Metric.infEDist x D < ENNReal.ofReal (r + ε) :=
            hx_le.trans_lt <| (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
          rcases (Metric.infEDist_lt_iff).mp hlt with ⟨y, hyD, hxy⟩
          rw [edist_dist, dist_eq_norm] at hxy
          have hxy_le : ‖x - y‖ ≤ r + ε :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hxy |>.le
          have hrε_pos : 0 < r + ε := by positivity
          refine Set.mem_add.mpr ⟨y, hyD, x - y, ?_, add_sub_cancel y x⟩
          refine Set.mem_smul_set.mpr ⟨(r + ε)⁻¹ • (x - y), ?_, smul_inv_smul₀ hrε_pos.ne' _⟩
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hrε_pos.le), inv_mul_le_iff₀ hrε_pos, mul_one]
          exact hxy_le
        calc
          sInf S ≤ ENNReal.ofReal (r + ε) := sInf_le hmem
          _ ≤ ENNReal.ofReal r + ENNReal.ofReal ε := ENNReal.ofReal_add_le
          _ ≤ ENNReal.ofReal r + ↑ε := by
            gcongr
            simp [ENNReal.ofReal, Real.toNNReal_of_nonneg (NNReal.coe_nonneg ε)]

/-- Closed-unit-ball characterization of `excess C D` whenever `D` is nonempty. -/
theorem excess_eq_sInf_closedBall_of_right_nonempty {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {C D : Set X} (hD : D.Nonempty) :
    excess C D =
      sInf {q : ℝ≥0∞ | ∃ τ : ℝ, 0 ≤ τ ∧ C ⊆ D + τ • Metric.closedBall (0 : X) 1 ∧
        q = ENNReal.ofReal τ} :=
  excess_eq_sInf_closedBall (Or.inr hD)

end Excess

/-! ### Section 2.3: Domain, epigraph, solution set, and lower Hadamard directional derivative -/

section HadamardDeriv

/-- Effective domain $\mathrm{dom}(\varphi) = \{u \in X \mid \varphi(u) < +\infty\}$ of an
extended-real-valued function $\varphi : X \to \overline{\mathbb{R}}$. -/
def effDom {X : Type*} (φ : X → EReal) : Set X := {u : X | φ u < ⊤}

/-- Definitional unfolding of `effDom`. -/
theorem effDom_def {X : Type*} (φ : X → EReal) : effDom φ = {u : X | φ u < ⊤} := rfl

/-- Membership characterization for `effDom`. -/
@[simp, grind =]
theorem mem_effDom_iff {X : Type*} {φ : X → EReal} {u : X} : u ∈ effDom φ ↔ φ u < ⊤ := Iff.rfl

/-- Real epigraph $\mathrm{epi}(\varphi) = \{(x, \alpha) \in X \times \mathbb{R} \mid
\varphi(x) \le \alpha\}$ of $\varphi : X \to \overline{\mathbb{R}}$. -/
def realEpigraph {X : Type*} (φ : X → EReal) : Set (X × ℝ) :=
  {p : X × ℝ | φ p.1 ≤ (p.2 : EReal)}

/-- Definitional unfolding of `realEpigraph`. -/
theorem realEpigraph_def {X : Type*} (φ : X → EReal) :
    realEpigraph φ = {p : X × ℝ | φ p.1 ≤ (p.2 : EReal)} := rfl

/-- Membership characterization for `realEpigraph`. -/
@[simp, grind =]
theorem mem_realEpigraph_iff {X : Type*} {φ : X → EReal} {p : X × ℝ} :
    p ∈ realEpigraph φ ↔ φ p.1 ≤ (p.2 : EReal) := Iff.rfl

/-- If `φ : X → EReal` is lower semicontinuous, then `realEpigraph φ` is closed in `X × ℝ`. -/
theorem isClosed_realEpigraph_of_lowerSemicontinuous {X : Type*} [TopologicalSpace X]
    {φ : X → EReal} (hφ : LowerSemicontinuous φ) : IsClosed (realEpigraph φ) :=
  hφ.isClosed_epigraph.preimage
    (continuous_fst.prodMk ((EReal.continuous_coe_iff.mpr continuous_id).comp continuous_snd))

/-- Solution sublevel set $\mathbf{S}_\varphi = \{x \in X \mid \varphi(x) \le 0\}$ of the
inequality $\varphi(x) \le 0$. -/
def solSet {X : Type*} (φ : X → EReal) : Set X := {x : X | φ x ≤ 0}

/-- Definitional unfolding of `solSet`. -/
theorem solSet_def {X : Type*} (φ : X → EReal) : solSet φ = {x : X | φ x ≤ 0} := rfl

/-- Membership characterization for `solSet`. -/
@[simp, grind =]
theorem mem_solSet_iff {X : Type*} {φ : X → EReal} {x : X} : x ∈ solSet φ ↔ φ x ≤ 0 := Iff.rfl

/-- If `φ : X → EReal` is lower semicontinuous, then `solSet φ` is closed. -/
theorem isClosed_solSet_of_lowerSemicontinuous {X : Type*} [TopologicalSpace X]
    {φ : X → EReal} (hφ : LowerSemicontinuous φ) : IsClosed (solSet φ) :=
  hφ.isClosed_preimage 0

/-- Every point of `solSet φ` lies in `effDom φ`. -/
theorem solSet_subset_effDom {X : Type*} (φ : X → EReal) : solSet φ ⊆ effDom φ :=
  fun _ hx ↦ hx.trans_lt (EReal.zero_lt_top)

/-- The *lower Hadamard directional derivative*
$\varphi'_H(x; h) = \liminf_{t \to 0^+, h' \to h} t^{-1}(\varphi(x + t h') - \varphi(x))$
of $\varphi : X \to \overline{\mathbb{R}}$ at $x$ along direction $h$. -/
noncomputable def hadamardLowerDeriv {X : Type*} [TopologicalSpace X] [Add X] [SMul ℝ X]
    (φ : X → EReal) (x h : X) : EReal :=
  Filter.liminf (fun p : ℝ × X ↦ ((p.1⁻¹ : ℝ) : EReal) * (φ (x + p.1 • p.2) - φ x))
    (𝓝[>] (0 : ℝ) ×ˢ 𝓝 h)

/-- Definitional unfolding of `hadamardLowerDeriv`. -/
theorem hadamardLowerDeriv_def {X : Type*} [TopologicalSpace X] [Add X] [SMul ℝ X]
    (φ : X → EReal) (x h : X) :
    hadamardLowerDeriv φ x h =
      Filter.liminf (fun p : ℝ × X ↦ ((p.1⁻¹ : ℝ) : EReal) * (φ (x + p.1 • p.2) - φ x))
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 h) := rfl

section NormedHadamard

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Sequential upper-bound witness for `hadamardLowerDeriv`: if `(t_n, h_n) → (0^+, h)`, then
`hadamardLowerDeriv φ x h` is at most the `liminf` of the secant quotients along `(t_n, h_n)`. -/
theorem le_hadamardLowerDeriv_of_seq {φ : X → EReal} {x h : X} {t : ℕ → ℝ} {hSeq : ℕ → X}
    (ht_pos : ∀ n, 0 < t n) (ht_lim : Tendsto t atTop (𝓝 0))
    (hh_lim : Tendsto hSeq atTop (𝓝 h)) :
    hadamardLowerDeriv φ x h ≤
      Filter.liminf
        (fun n ↦ (((t n)⁻¹ : ℝ) : EReal) * (φ (x + t n • hSeq n) - φ x)) atTop := by
  have ht_ioi : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_lim, Eventually.of_forall ht_pos⟩
  have hp : Tendsto (fun n ↦ (t n, hSeq n)) atTop (𝓝[>] (0 : ℝ) ×ˢ 𝓝 h) :=
    ht_ioi.prodMk hh_lim
  exact hp.liminf_le_liminf_comp

/-- Sequential witness for strict upper bounds on `hadamardLowerDeriv`: if
`hadamardLowerDeriv φ x h < b`, there exist `t_n > 0` with `t_n → 0` and `h_n → h` such that every
secant quotient is strictly less than `b`. -/
theorem exists_seq_lt_of_hadamardLowerDeriv_lt {φ : X → EReal} {x h : X} {b : EReal}
    (hlt : hadamardLowerDeriv φ x h < b) :
    ∃ (t : ℕ → ℝ) (hSeq : ℕ → X), (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto hSeq atTop (𝓝 h) ∧
      ∀ n, (((t n)⁻¹ : ℝ) : EReal) * (φ (x + t n • hSeq n) - φ x) < b := by
  have hfreq :
      ∃ᶠ p : ℝ × X in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 h,
        ((p.1⁻¹ : ℝ) : EReal) * (φ (x + p.1 • p.2) - φ x) < b :=
    frequently_lt_of_liminf_lt (h := hlt)
  have hfreq' :
      ∃ᶠ p : ℝ × X in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 h,
        0 < p.1 ∧ ((p.1⁻¹ : ℝ) : EReal) * (φ (x + p.1 • p.2) - φ x) < b := by
    have hev : ∀ᶠ p : ℝ × X in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 h, 0 < p.1 :=
      tendsto_fst (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))
    exact hfreq.mp (hev.mono fun p hp1 hp2 ↦ ⟨hp1, hp2⟩)
  obtain ⟨ns, hns_lim, hns_prop⟩ := exists_seq_forall_of_frequently hfreq'
  rw [tendsto_prod_iff'] at hns_lim
  exact ⟨fun n ↦ (ns n).1, fun n ↦ (ns n).2, fun n ↦ (hns_prop n).1,
    hns_lim.1.mono_right nhdsWithin_le_nhds, hns_lim.2, fun n ↦ (hns_prop n).2⟩

/-- At `h = 0`, `hadamardLowerDeriv φ x 0 ≤ 0` whenever `φ x ≠ ⊥` and `x ∈ effDom φ`. -/
theorem hadamardLowerDeriv_zero_le_zero {φ : X → EReal} {x : X}
    (hbot : ∀ z, φ z ≠ ⊥) (hx : x ∈ effDom φ) :
    hadamardLowerDeriv φ x 0 ≤ 0 := by
  have ht_pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  have hle := le_hadamardLowerDeriv_of_seq (φ := φ) (x := x) (h := 0)
    ht_pos tendsto_one_div_add_atTop_nhds_zero_nat (tendsto_const_nhds (x := (0 : X)))
  refine hle.trans ?_
  have hzero :
      (fun n : ℕ ↦
        (((1 / ((n : ℝ) + 1))⁻¹ : ℝ) : EReal) *
          (φ (x + (1 / ((n : ℝ) + 1)) • (0 : X)) - φ x)) = fun _ ↦ (0 : EReal) := by
    ext n
    rw [smul_zero, add_zero, EReal.sub_self hx.ne (hbot x), mul_zero]
  rw [hzero, liminf_const]

/-- Positive homogeneity of `hadamardLowerDeriv` in the direction argument: for `0 < c`,
`hadamardLowerDeriv φ x (c • h) = c * hadamardLowerDeriv φ x h`. -/
theorem hadamardLowerDeriv_smul_pos {φ : X → EReal} {x h : X} {c : ℝ} (hc : 0 < c) :
    hadamardLowerDeriv φ x (c • h) = (c : EReal) * hadamardLowerDeriv φ x h := by
  have hscale : ∀ {y : X} {k : ℝ}, 0 < k →
      hadamardLowerDeriv φ x (k • y) ≤ (k : EReal) * hadamardLowerDeriv φ x y := by
    intro y k hk
    let Φ : ℝ × X → ℝ × X := fun p ↦ (k⁻¹ * p.1, k • p.2)
    have hp_pos : ∀ᶠ p : ℝ × X in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 y, 0 < p.1 :=
      tendsto_fst (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))
    have hΦ_t : Tendsto (fun p : ℝ × X ↦ k⁻¹ * p.1)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h1 : Tendsto (fun p : ℝ × X ↦ p.1) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) (𝓝 0) :=
          tendsto_fst.mono_right nhdsWithin_le_nhds
        simpa using (tendsto_const_nhds (x := k⁻¹)).mul h1
      · filter_upwards [hp_pos] with p hp
        exact mul_pos (inv_pos.mpr hk) hp
    have hΦ_h : Tendsto (fun p : ℝ × X ↦ k • p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) (𝓝 (k • y)) :=
      ((continuous_const_smul k).tendsto y).comp tendsto_snd
    have hΦ : Tendsto Φ (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (k • y)) :=
      hΦ_t.prodMk hΦ_h
    let Q : ℝ × X → EReal :=
      fun p ↦ ((p.1⁻¹ : ℝ) : EReal) * (φ (x + p.1 • p.2) - φ x)
    have hcomp : hadamardLowerDeriv φ x (k • y) ≤ Filter.liminf (Q ∘ Φ) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y) :=
      hΦ.liminf_le_liminf_comp
    have hcongr :
        (Q ∘ Φ) =ᶠ[𝓝[>] (0 : ℝ) ×ˢ 𝓝 y] fun p ↦ (k : EReal) * Q p := by
      filter_upwards [hp_pos] with p _
      dsimp only [Function.comp_def, Q, Φ]
      have hsmul : (k⁻¹ * p.1) • (k • p.2) = p.1 • p.2 := by
        rw [smul_smul, mul_right_comm, inv_mul_cancel₀ hk.ne', one_mul]
      have hinv : ((k⁻¹ * p.1)⁻¹ : ℝ) = k * p.1⁻¹ := by
        rw [mul_inv_rev, inv_inv, mul_comm]
      rw [hsmul, hinv, EReal.coe_mul, mul_assoc]
    have hne : (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y).NeBot := by infer_instance
    rw [Filter.liminf_congr hcongr,
      EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hk.le) (EReal.coe_ne_top k)]
      at hcomp
    exact hcomp
  apply le_antisymm (hscale hc)
  have h2 := hscale (y := c • h) (k := c⁻¹) (inv_pos.mpr hc)
  rw [inv_smul_smul₀ hc.ne'] at h2
  calc
    (c : EReal) * hadamardLowerDeriv φ x h
      ≤ (c : EReal) * (((c⁻¹ : ℝ) : EReal) * hadamardLowerDeriv φ x (c • h)) :=
        mul_le_mul_of_nonneg_left h2 (EReal.coe_nonneg.mpr hc.le)
    _ = hadamardLowerDeriv φ x (c • h) := by
        rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul]

/-- Epigraphical tangent cone identity: at `(a, (φ a).toReal)` for `a ∈ effDom φ` with
`∀ z, φ z ≠ ⊥`, the Bouligand tangent cone of `realEpigraph φ` coincides with the real epigraph of
`hadamardLowerDeriv φ a`. -/
theorem posTangentConeAt_realEpigraph_eq_epigraph_hadamardLowerDeriv
    {φ : X → EReal} {a : X} (hbot : ∀ z, φ z ≠ ⊥) (ha : a ∈ effDom φ) :
    posTangentConeAt (realEpigraph φ) (a, (φ a).toReal) =
      {p : X × ℝ | hadamardLowerDeriv φ a p.1 ≤ (p.2 : EReal)} := by
  have ha_coe : ((φ a).toReal : EReal) = φ a := EReal.coe_toReal ha.ne (hbot a)
  ext ⟨h, α⟩
  simp only [mem_ofPred_eq]
  constructor
  · intro hp
    rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hp with
      ⟨t, w, ht_pos, ht_lim, hw_lim, hmem⟩
    rw [Prod.tendsto_iff] at hw_lim
    have hle := le_hadamardLowerDeriv_of_seq (φ := φ) (x := a) (h := h)
      ht_pos ht_lim hw_lim.1
    refine hle.trans ?_
    have hbound : ∀ n : ℕ,
        (((t n)⁻¹ : ℝ) : EReal) * (φ (a + t n • (w n).1) - φ a) ≤ ((w n).2 : EReal) := by
      intro n
      have hn : φ (a + t n • (w n).1) ≤ (((φ a).toReal + t n * (w n).2 : ℝ) : EReal) :=
        hmem n
      have hsub : φ (a + t n • (w n).1) - φ a ≤ ((t n * (w n).2 : ℝ) : EReal) := by
        rw [EReal.coe_add, ha_coe, add_comm (φ a)] at hn
        exact EReal.sub_le_of_le_add hn
      have htn_nn : (0 : EReal) ≤ ((t n)⁻¹ : ℝ) :=
        EReal.coe_nonneg.mpr (inv_nonneg.mpr (ht_pos n).le)
      calc
        (((t n)⁻¹ : ℝ) : EReal) * (φ (a + t n • (w n).1) - φ a)
          ≤ (((t n)⁻¹ : ℝ) : EReal) * ((t n * (w n).2 : ℝ) : EReal) :=
            mul_le_mul_of_nonneg_left hsub htn_nn
        _ = ((w n).2 : EReal) := by
            rw [← EReal.coe_mul, inv_mul_cancel_left₀ (ht_pos n).ne']
    have hlim_w2 : Tendsto (fun n ↦ ((w n).2 : EReal)) atTop (𝓝 (α : EReal)) :=
      (EReal.continuous_coe_iff.mpr continuous_id).tendsto α |>.comp hw_lim.2
    calc
      Filter.liminf
          (fun n ↦ (((t n)⁻¹ : ℝ) : EReal) * (φ (a + t n • (w n).1) - φ a)) atTop
        ≤ Filter.liminf (fun n ↦ ((w n).2 : EReal)) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hbound)
      _ = (α : EReal) := hlim_w2.liminf_eq
  · intro hle
    suffices hstrict : ∀ k : ℕ, (h, α + 1 / ((k : ℝ) + 1)) ∈
        posTangentConeAt (realEpigraph φ) (a, (φ a).toReal) by
      have hlim2 : Tendsto (fun k : ℕ ↦ α + 1 / ((k : ℝ) + 1)) atTop (𝓝 α) := by
        simpa using (tendsto_const_nhds (x := α)).add tendsto_one_div_add_atTop_nhds_zero_nat
      have hlim : Tendsto (fun k : ℕ ↦ (h, α + 1 / ((k : ℝ) + 1))) atTop (𝓝 (h, α)) :=
        tendsto_const_nhds.prodMk_nhds hlim2
      exact (VariationalAnalysis.isClosed_posTangentConeAt _ _).mem_of_tendsto hlim
        (Eventually.of_forall hstrict)
    intro k
    set β : ℝ := α + 1 / ((k : ℝ) + 1)
    have hlt : hadamardLowerDeriv φ a h < (β : EReal) :=
      hle.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right α (by positivity)))
    obtain ⟨t, hSeq, ht_pos, ht_lim, hh_lim, hsec⟩ := exists_seq_lt_of_hadamardLowerDeriv_lt hlt
    refine VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mpr
      ⟨t, fun n ↦ (hSeq n, β), ht_pos, ht_lim, hh_lim.prodMk_nhds tendsto_const_nhds,
        fun n ↦ ?_⟩
    simp only [mem_realEpigraph_iff, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
    have hn := hsec n
    have hmul := mul_le_mul_of_nonneg_left hn.le (EReal.coe_nonneg.mpr (ht_pos n).le)
    have htop : φ (a + t n • hSeq n) ≠ ⊤ := by
      intro htop_eq
      rw [htop_eq, ← ha_coe, EReal.top_sub_coe,
        EReal.coe_mul_top_of_pos (inv_pos.mpr (ht_pos n))] at hn
      exact not_top_lt hn
    lift φ (a + t n • hSeq n) to ℝ using ⟨htop, hbot _⟩ with val hval
    rw [← ha_coe, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
      EReal.coe_le_coe_iff] at hmul
    have hcancel : t n * ((t n)⁻¹ * (val - (φ a).toReal)) = val - (φ a).toReal :=
      mul_inv_cancel_left₀ (ht_pos n).ne' _
    rw [hcancel] at hmul
    rw [EReal.coe_le_coe_iff]
    linarith

/-- Strict descent implies sublevel tangent membership: if `x ∈ solSet φ` and
`hadamardLowerDeriv φ x h < 0` (with `∀ z, φ z ≠ ⊥`), then `h ∈ posTangentConeAt (solSet φ) x`. -/
theorem mem_posTangentConeAt_solSet_of_hadamardLowerDeriv_lt_zero
    {φ : X → EReal} {x h : X} (hbot : ∀ z, φ z ≠ ⊥) (hx : x ∈ solSet φ)
    (hlt : hadamardLowerDeriv φ x h < 0) :
    h ∈ posTangentConeAt (solSet φ) x := by
  have hx_dom : x ∈ effDom φ := solSet_subset_effDom φ hx
  have hx_coe : ((φ x).toReal : EReal) = φ x := EReal.coe_toReal hx_dom.ne (hbot x)
  obtain ⟨t, hSeq, ht_pos, ht_lim, hh_lim, hsec⟩ := exists_seq_lt_of_hadamardLowerDeriv_lt hlt
  refine VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mpr
    ⟨t, hSeq, ht_pos, ht_lim, hh_lim, fun n ↦ ?_⟩
  rw [mem_solSet_iff]
  have hn := hsec n
  have htop : φ (x + t n • hSeq n) ≠ ⊤ := by
    intro htop_eq
    rw [htop_eq, ← hx_coe, EReal.top_sub_coe,
      EReal.coe_mul_top_of_pos (inv_pos.mpr (ht_pos n))] at hn
    exact not_top_lt hn
  lift φ (x + t n • hSeq n) to ℝ using ⟨htop, hbot _⟩ with val hval
  rw [← hx_coe, ← EReal.coe_sub, ← EReal.coe_mul] at hn
  have hneg : (t n)⁻¹ * (val - (φ x).toReal) < 0 := by exact_mod_cast hn
  have hsub_neg : val - (φ x).toReal < 0 := by
    nlinarith [inv_pos.mpr (ht_pos n)]
  have hx_real : (φ x).toReal ≤ 0 := by
    have : ((φ x).toReal : EReal) ≤ (0 : ℝ) := by simpa [hx_coe] using hx
    exact EReal.coe_le_coe_iff.mp this
  exact EReal.coe_nonpos.mpr (by linarith)

/-- Boundary tangent directions have nonpositive lower Hadamard derivative: if `φ x = 0` and
`h ∈ posTangentConeAt (solSet φ) x`, then `hadamardLowerDeriv φ x h ≤ 0`. -/
theorem hadamardLowerDeriv_nonpos_of_mem_posTangentConeAt_solSet
    {φ : X → EReal} {x h : X} (hx0 : φ x = 0) (hh : h ∈ posTangentConeAt (solSet φ) x) :
    hadamardLowerDeriv φ x h ≤ 0 := by
  rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hh with
    ⟨t, hSeq, ht_pos, ht_lim, hh_lim, hmem⟩
  have hle := le_hadamardLowerDeriv_of_seq (φ := φ) (x := x) (h := h) ht_pos ht_lim hh_lim
  refine hle.trans ?_
  have hnonpos : ∀ n : ℕ,
      (((t n)⁻¹ : ℝ) : EReal) * (φ (x + t n • hSeq n) - φ x) ≤ 0 := by
    intro n
    have hn : φ (x + t n • hSeq n) ≤ 0 := hmem n
    rw [hx0, sub_zero]
    exact EReal.mul_nonpos_iff.mpr <|
      Or.inl ⟨EReal.coe_nonneg.mpr (inv_nonneg.mpr (ht_pos n).le), hn⟩
  calc
    Filter.liminf
        (fun n ↦ (((t n)⁻¹ : ℝ) : EReal) * (φ (x + t n • hSeq n) - φ x)) atTop
      ≤ Filter.liminf (fun _ : ℕ ↦ (0 : EReal)) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hnonpos)
    _ = 0 := liminf_const 0

end NormedHadamard

end HadamardDeriv

/-! ### Section 2.4: Shen–Yao–Zheng variational boundary projection lemma (Lemma 2.1) -/

section VariationalProjectionLemma

/-- Core secant-inequality step for the variational boundary projection lemma: if `z ∈ Ω` satisfies
the Ekeland slope bound `∀ u ∈ Ω, ‖x - z‖ ≤ ‖x - u‖ + α * ‖u - z‖` with `0 ≤ α < 1`, then
`((1 - α) / (1 + α)) * ‖x - z‖ ≤ Metric.infDist (x - z) (posTangentConeAt Ω z)`. -/
private theorem div_mul_norm_le_infDist_posTangentConeAt
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} {x z : X} {α : ℝ} (hz : z ∈ Ω) (hα0 : 0 ≤ α)
    (hmin : ∀ u ∈ Ω, ‖x - z‖ ≤ ‖x - u‖ + α * ‖u - z‖) :
    ((1 - α) / (1 + α)) * ‖x - z‖ ≤ Metric.infDist (x - z) (posTangentConeAt Ω z) := by
  have hne : (posTangentConeAt Ω z).Nonempty :=
    ⟨0, VariationalAnalysis.zero_mem_posTangentConeAt_of_mem hz⟩
  have h1α : 0 < 1 + α := by linarith
  refine (Metric.le_infDist hne).mpr fun v hv ↦ ?_
  rw [dist_eq_norm, div_mul_eq_mul_div, div_le_iff₀ h1α]
  rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hv with
    ⟨t, w, ht_pos, ht_lim, hw_lim, hmem⟩
  have hbound : ∀ᶠ n in atTop,
      (1 - α) * ‖x - z‖ ≤ ‖x - z - w n‖ + α * ‖x - z - w n‖ := by
    filter_upwards [ht_lim.eventually (Iio_mem_nhds zero_lt_one)] with n (ht1 : t n < 1)
    have htn : 0 < t n := ht_pos n
    have h1t : 0 ≤ 1 - t n := by linarith
    have hu := hmin (z + t n • w n) (hmem n)
    have hdecomp : x - (z + t n • w n) = (1 - t n) • (x - z) + t n • (x - z - w n) := by
      simp only [sub_smul, one_smul, smul_sub]
      abel
    have hnorm1 :
        ‖x - (z + t n • w n)‖ ≤ (1 - t n) * ‖x - z‖ + t n * ‖x - z - w n‖ := by
      rw [hdecomp]
      calc
        ‖(1 - t n) • (x - z) + t n • (x - z - w n)‖
          ≤ ‖(1 - t n) • (x - z)‖ + ‖t n • (x - z - w n)‖ := norm_add_le _ _
        _ = (1 - t n) * ‖x - z‖ + t n * ‖x - z - w n‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg htn.le]
    have hnorm2 : ‖z + t n • w n - z‖ = t n * ‖w n‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htn.le]
    rw [hnorm2] at hu
    have hw_tri : ‖w n‖ ≤ ‖x - z‖ + ‖x - z - w n‖ := by
      calc
        ‖w n‖ = ‖(x - z) - (x - z - w n)‖ := by congr 1; abel
        _ ≤ ‖x - z‖ + ‖x - z - w n‖ := norm_sub_le _ _
    have hstep1 :
        t n * ‖x - z‖ ≤ t n * ‖x - z - w n‖ + t n * (α * (‖x - z‖ + ‖x - z - w n‖)) := by
      have hαw : α * (t n * ‖w n‖) ≤ t n * (α * (‖x - z‖ + ‖x - z - w n‖)) := by
        calc
          α * (t n * ‖w n‖) = t n * (α * ‖w n‖) := by ring
          _ ≤ t n * (α * (‖x - z‖ + ‖x - z - w n‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_tri hα0) htn.le
      nlinarith
    have hdiv : ‖x - z‖ ≤ ‖x - z - w n‖ + α * (‖x - z‖ + ‖x - z - w n‖) := by
      nlinarith
    linarith
  have hlim :
      Tendsto (fun n ↦ ‖x - z - w n‖ + α * ‖x - z - w n‖) atTop
        (𝓝 (‖x - z - v‖ + α * ‖x - z - v‖)) := by
    have hsub : Tendsto (fun n ↦ ‖x - z - w n‖) atTop (𝓝 ‖x - z - v‖) :=
      ((tendsto_const_nhds (x := x - z)).sub hw_lim).norm
    exact hsub.add ((tendsto_const_nhds (x := α)).mul hsub)
  have hineq := ge_of_tendsto hlim hbound
  linarith

/-- **Shen–Yao–Zheng Variational Boundary Projection Lemma**: in a real Banach space `X`, for any
nonempty closed subset `Ω`, `γ ∈ (0, 1)`, and `x ∉ Ω`, there exists a boundary point
`z ∈ frontier Ω` such that
`γ * ‖x - z‖ < min (Metric.infDist x Ω) (Metric.infDist (x - z) (posTangentConeAt Ω z))`. -/
theorem exists_frontier_lt_infDist_and_posTangentConeAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Ω : Set X} (hΩ_ne : Ω.Nonempty) (hΩ_cl : IsClosed Ω)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {x : X} (hx : x ∉ Ω) :
    ∃ z ∈ frontier Ω,
      γ * ‖x - z‖ <
        min (Metric.infDist x Ω) (Metric.infDist (x - z) (posTangentConeAt Ω z)) := by
  have hd_pos : 0 < Metric.infDist x Ω := (hΩ_cl.notMem_iff_infDist_pos hΩ_ne).mp hx
  set β : ℝ := (γ + 1) / 2
  have hγβ : γ < β := by dsimp [β]; linarith
  have hβ1 : β < 1 := by dsimp [β]; linarith
  have hβ0 : 0 < β := hγ0.trans hγβ
  set α : ℝ := (1 - β) / (1 + β)
  have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
  have hβα : (1 - α) / (1 + α) = β := by
    dsimp [α]
    have h1β : (1 + β) ≠ 0 := by linarith
    field_simp [h1β]
    ring
  have hdβ : Metric.infDist x Ω < Metric.infDist x Ω / β := by
    rw [lt_div_iff₀ hβ0]
    nlinarith
  obtain ⟨u₀, hu₀Ω, hu₀_dist⟩ := (Metric.infDist_lt_iff hΩ_ne).mp hdβ
  rw [dist_eq_norm] at hu₀_dist
  have : CompleteSpace Ω := hΩ_cl.completeSpace_coe
  let φSub : Ω → ℝ := fun u ↦ ‖x - (u : X)‖
  have hφ_cont : Continuous φSub :=
    (continuous_const.sub continuous_subtype_val).norm
  have hφ_bdd : BddBelow (Set.range φSub) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact norm_nonneg _
  obtain ⟨⟨z, hzΩ⟩, hz_le, hz_strict⟩ :=
    hφ_cont.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist
      hφ_bdd hα_pos ⟨u₀, hu₀Ω⟩
  have hmin : ∀ u ∈ Ω, ‖x - z‖ ≤ ‖x - u‖ + α * ‖u - z‖ := by
    intro u hu
    by_cases huz : u = z
    · subst huz; simp
    · have hne_sub : (⟨u, hu⟩ : Ω) ≠ ⟨z, hzΩ⟩ := fun h ↦ huz (congrArg Subtype.val h)
      have hlt := hz_strict ⟨u, hu⟩ hne_sub
      simpa [φSub, Subtype.dist_eq, dist_eq_norm] using hlt.le
  have hxz_pos : 0 < ‖x - z‖ := by
    have hle := Metric.infDist_le_dist_of_mem hzΩ (x := x)
    rw [dist_eq_norm] at hle
    exact hd_pos.trans_le hle
  have hxz_lt : ‖x - z‖ < Metric.infDist x Ω / β := by
    have h1 : ‖x - z‖ + α * dist (⟨z, hzΩ⟩ : Ω) ⟨u₀, hu₀Ω⟩ ≤ ‖x - u₀‖ := hz_le
    have h2 : 0 ≤ α * dist (⟨z, hzΩ⟩ : Ω) ⟨u₀, hu₀Ω⟩ := mul_nonneg hα_pos.le dist_nonneg
    linarith
  have hlt_d : γ * ‖x - z‖ < Metric.infDist x Ω := by
    calc
      γ * ‖x - z‖ < β * ‖x - z‖ := mul_lt_mul_of_pos_right hγβ hxz_pos
      _ < β * (Metric.infDist x Ω / β) := mul_lt_mul_of_pos_left hxz_lt hβ0
      _ = Metric.infDist x Ω := mul_div_cancel₀ _ hβ0.ne'
  have hcone_le : β * ‖x - z‖ ≤ Metric.infDist (x - z) (posTangentConeAt Ω z) := by
    rw [← hβα]
    exact div_mul_norm_le_infDist_posTangentConeAt hzΩ hα_pos.le hmin
  have hlt_cone : γ * ‖x - z‖ < Metric.infDist (x - z) (posTangentConeAt Ω z) :=
    (mul_lt_mul_of_pos_right hγβ hxz_pos).trans_le hcone_le
  have hz_not_int : z ∉ interior Ω := by
    intro hz_int
    rw [posTangentConeAt_of_mem_interior hz_int,
      Metric.infDist_zero_of_mem (mem_univ (x - z))] at hlt_cone
    linarith [mul_pos hγ0 hxz_pos]
  have hz_fr : z ∈ frontier Ω := by
    rw [frontier, hΩ_cl.closure_eq]
    exact ⟨hzΩ, hz_not_int⟩
  exact ⟨z, hz_fr, lt_min hlt_d hlt_cone⟩

/-- Membership-in-`Ω` form of the variational boundary projection lemma, immediate from
`frontier Ω ⊆ Ω` for closed `Ω`. -/
theorem exists_mem_lt_infDist_and_posTangentConeAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Ω : Set X} (hΩ_ne : Ω.Nonempty) (hΩ_cl : IsClosed Ω)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {x : X} (hx : x ∉ Ω) :
    ∃ z ∈ Ω,
      γ * ‖x - z‖ <
        min (Metric.infDist x Ω) (Metric.infDist (x - z) (posTangentConeAt Ω z)) := by
  obtain ⟨z, hz_fr, hz_lt⟩ :=
    exists_frontier_lt_infDist_and_posTangentConeAt hΩ_ne hΩ_cl hγ0 hγ1 hx
  rw [frontier, hΩ_cl.closure_eq] at hz_fr
  exact ⟨z, hz_fr.1, hz_lt⟩

/-- Finite-dimensional projection form of the variational boundary projection lemma: when `X` is
finite-dimensional, a metric projection `z ∈ frontier Ω` of `x` onto `Ω` satisfies
`‖x - z‖ = Metric.infDist x Ω` and
`γ * ‖x - z‖ < min (Metric.infDist x Ω) (Metric.infDist (x - z) (posTangentConeAt Ω z))`. -/
theorem exists_proj_lt_infDist_and_posTangentConeAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Ω : Set X} (hΩ_ne : Ω.Nonempty) (hΩ_cl : IsClosed Ω)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {x : X} (hx : x ∉ Ω) :
    ∃ z ∈ frontier Ω, ‖x - z‖ = Metric.infDist x Ω ∧
      γ * ‖x - z‖ <
        min (Metric.infDist x Ω) (Metric.infDist (x - z) (posTangentConeAt Ω z)) := by
  have hd_pos : 0 < Metric.infDist x Ω := (hΩ_cl.notMem_iff_infDist_pos hΩ_ne).mp hx
  obtain ⟨z, hzΩ, hz_eq⟩ := hΩ_cl.exists_infDist_eq_dist hΩ_ne x
  rw [dist_eq_norm] at hz_eq
  have hxz_pos : 0 < ‖x - z‖ := hz_eq ▸ hd_pos
  have hmin : ∀ u ∈ Ω, ‖x - z‖ ≤ ‖x - u‖ + 0 * ‖u - z‖ := by
    intro u hu
    rw [zero_mul, add_zero, ← hz_eq, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hu
  have hcone : ‖x - z‖ ≤ Metric.infDist (x - z) (posTangentConeAt Ω z) := by
    simpa using div_mul_norm_le_infDist_posTangentConeAt hzΩ le_rfl hmin
  have hlt_d : γ * ‖x - z‖ < Metric.infDist x Ω := by
    rw [← hz_eq]
    nlinarith
  have hlt_cone : γ * ‖x - z‖ < Metric.infDist (x - z) (posTangentConeAt Ω z) := by
    nlinarith
  have hz_not_int : z ∉ interior Ω := by
    intro hz_int
    rw [posTangentConeAt_of_mem_interior hz_int,
      Metric.infDist_zero_of_mem (mem_univ (x - z))] at hlt_cone
    linarith [mul_pos hγ0 hxz_pos]
  have hz_fr : z ∈ frontier Ω := by
    rw [frontier, hΩ_cl.closure_eq]
    exact ⟨hzΩ, hz_not_int⟩
  exact ⟨z, hz_fr, hz_eq.symm, lt_min hlt_d hlt_cone⟩

end VariationalProjectionLemma

/-! ### Section 3 Core Predicates: Metric regularity and Shapiro contact properties -/

section MetricRegularityAndShapiro

/-- Pointwise *metric regularity* of a multifunction $F : X \rightrightarrows Y$ at $\bar{x}$ for
$\bar{y} \in F(\bar{x})$: there exist $\kappa > 0$ and neighborhoods $U \in \mathcal{N}(\bar{x})$,
$V \in \mathcal{N}(\bar{y})$ such that
$\mathrm{infEDist}(x, F^{-1}(y)) \le \kappa \, \mathrm{infEDist}(y, F(x))$ for all
$(x, y) \in U \times V$. -/
def IsMetricallyRegularMultifunctionAt {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (F : X → Set Y) (xBar : X) (yBar : Y) : Prop :=
  yBar ∈ F xBar ∧ ∃ κ > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar,
    ∀ x ∈ U, ∀ y ∈ V,
      Metric.infEDist x (SetValuedMap.inv F y) ≤ ENNReal.ofReal κ * Metric.infEDist y (F x)

/-- Definitional unfolding of `IsMetricallyRegularMultifunctionAt`. -/
theorem isMetricallyRegularMultifunctionAt_def {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (F : X → Set Y) (xBar : X) (yBar : Y) :
    IsMetricallyRegularMultifunctionAt F xBar yBar =
      (yBar ∈ F xBar ∧ ∃ κ > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar,
        ∀ x ∈ U, ∀ y ∈ V,
          Metric.infEDist x (SetValuedMap.inv F y) ≤
            ENNReal.ofReal κ * Metric.infEDist y (F x)) := rfl

/-- Logical equivalence unfolding `IsMetricallyRegularMultifunctionAt`. -/
@[simp, grind =]
theorem isMetricallyRegularMultifunctionAt_iff {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {F : X → Set Y} {xBar : X} {yBar : Y} :
    IsMetricallyRegularMultifunctionAt F xBar yBar ↔
      yBar ∈ F xBar ∧ ∃ κ > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar,
        ∀ x ∈ U, ∀ y ∈ V,
          Metric.infEDist x (SetValuedMap.inv F y) ≤
            ENNReal.ofReal κ * Metric.infEDist y (F x) := Iff.rfl

/-- Pointwise *metric regularity* of a single-valued mapping $\Psi : X \to Y$ at $\bar{x}$,
defined as multifunction metric regularity of $x \mapsto \{\Psi(x)\}$ at $\bar{x}$ for
$\Psi(\bar{x})$. -/
def IsMetricallyRegularSingleAt {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (Ψ : X → Y) (xBar : X) : Prop :=
  IsMetricallyRegularMultifunctionAt (fun x ↦ {Ψ x}) xBar (Ψ xBar)

/-- Definitional unfolding of `IsMetricallyRegularSingleAt`. -/
theorem isMetricallyRegularSingleAt_def {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (Ψ : X → Y) (xBar : X) :
    IsMetricallyRegularSingleAt Ψ xBar =
      IsMetricallyRegularMultifunctionAt (fun x ↦ {Ψ x}) xBar (Ψ xBar) := rfl

/-- Logical equivalence characterizing `IsMetricallyRegularSingleAt`. -/
@[simp, grind =]
theorem isMetricallyRegularSingleAt_iff {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {Ψ : X → Y} {xBar : X} :
    IsMetricallyRegularSingleAt Ψ xBar ↔
      ∃ κ > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (Ψ xBar),
        ∀ x ∈ U, ∀ y ∈ V,
          Metric.infEDist x (Ψ ⁻¹' {y}) ≤ ENNReal.ofReal κ * edist y (Ψ x) := by
  rw [isMetricallyRegularSingleAt_def, isMetricallyRegularMultifunctionAt_iff]
  have hinv : ∀ y : Y, SetValuedMap.inv (fun x ↦ ({Ψ x} : Set Y)) y = Ψ ⁻¹' {y} := fun y ↦ by
    ext x; simp [SetValuedMap.inv_def, eq_comm]
  simp [hinv]

/-- Ball-neighborhood characterization of `IsMetricallyRegularSingleAt` on pseudometric spaces. -/
theorem isMetricallyRegularSingleAt_iff_ball {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {Ψ : X → Y} {xBar : X} :
    IsMetricallyRegularSingleAt Ψ xBar ↔
      ∃ κ > (0 : ℝ), ∃ r₁ > (0 : ℝ), ∃ r₂ > (0 : ℝ),
        ∀ x ∈ Metric.ball xBar r₁, ∀ y ∈ Metric.ball (Ψ xBar) r₂,
          Metric.infEDist x (Ψ ⁻¹' {y}) ≤ ENNReal.ofReal κ * edist y (Ψ x) := by
  rw [isMetricallyRegularSingleAt_iff]
  constructor
  · rintro ⟨κ, hκ, U, hU, V, hV, H⟩
    obtain ⟨r₁, hr₁, hU'⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨r₂, hr₂, hV'⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨κ, hκ, r₁, hr₁, r₂, hr₂, fun x hx y hy ↦ H x (hU' hx) y (hV' hy)⟩
  · rintro ⟨κ, hκ, r₁, hr₁, r₂, hr₂, H⟩
    exact ⟨κ, hκ, Metric.ball xBar r₁, Metric.ball_mem_nhds xBar hr₁,
      Metric.ball (Ψ xBar) r₂, Metric.ball_mem_nhds (Ψ xBar) hr₂, H⟩

/-- Equivalence between `IsMetricallyRegularSingleAt` (defined via `infEDist` to preimages) and
`VariationalAnalysis.IsMetricallyRegularAt` (defined via solvable linear-rate preimage witnesses)
when `X` is a seminormed group and `Y` is a normed group. -/
theorem isMetricallyRegularSingleAt_iff_isMetricallyRegularAt {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedAddCommGroup Y] {Ψ : X → Y} {xBar : X} :
    IsMetricallyRegularSingleAt Ψ xBar ↔ VariationalAnalysis.IsMetricallyRegularAt Ψ xBar := by
  rw [isMetricallyRegularSingleAt_iff, VariationalAnalysis.isMetricallyRegularAt_iff]
  constructor
  · rintro ⟨κ, hκ, U, hU, V, hV, H⟩
    refine ⟨2 * κ, by positivity, U, hU, V, hV, fun x hx y hy ↦ ?_⟩
    by_cases hyx : y = Ψ x
    · exact ⟨x, hyx.symm, by simp [hyx]⟩
    · have hnorm_pos : 0 < ‖y - Ψ x‖ := norm_sub_pos_iff.mpr hyx
      have hbound := H x hx y hy
      rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul hκ.le] at hbound
      have hlt : Metric.infEDist x (Ψ ⁻¹' {y}) < ENNReal.ofReal (2 * κ * ‖y - Ψ x‖) :=
        hbound.trans_lt <| (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)
      obtain ⟨z, hzy, hxz⟩ := Metric.infEDist_lt_iff.mp hlt
      rw [edist_dist, dist_comm, dist_eq_norm,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hxz
      exact ⟨z, hzy, hxz.le⟩
  · rintro ⟨κ, hκ, U, hU, V, hV, H⟩
    refine ⟨κ, hκ, U, hU, V, hV, fun x hx y hy ↦ ?_⟩
    obtain ⟨z, hzy, hz_norm⟩ := H x hx y hy
    calc
      Metric.infEDist x (Ψ ⁻¹' {y}) ≤ edist x z := Metric.infEDist_le_edist_of_mem hzy
      _ = ENNReal.ofReal ‖z - x‖ := by rw [edist_dist, dist_comm, dist_eq_norm]
      _ ≤ ENNReal.ofReal (κ * ‖y - Ψ x‖) := ENNReal.ofReal_le_ofReal hz_norm
      _ = ENNReal.ofReal κ * edist y (Ψ x) := by
        rw [ENNReal.ofReal_mul hκ.le, edist_dist, dist_eq_norm]

/-- The *$p$-order Shapiro contact property* of a closed subset $A \subseteq X$ at $a \in A$:
for every $\varepsilon > 0$ there exists $\delta > 0$ such that
$\mathrm{infDist}(x - u, T^B(A, u)) \le \varepsilon \|x - u\|^p$ for all
$x, u \in A \cap B(a, \delta)$. -/
def HasShapiroContactOrderAt {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Set X) (p : ℕ) (a : X) : Prop :=
  IsClosed A ∧ a ∈ A ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ x ∈ A ∩ Metric.ball a δ, ∀ u ∈ A ∩ Metric.ball a δ,
      Metric.infDist (x - u) (posTangentConeAt A u) ≤ ε * ‖x - u‖ ^ p

/-- Definitional unfolding of `HasShapiroContactOrderAt`. -/
theorem hasShapiroContactOrderAt_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Set X) (p : ℕ) (a : X) :
    HasShapiroContactOrderAt A p a =
      (IsClosed A ∧ a ∈ A ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ A ∩ Metric.ball a δ, ∀ u ∈ A ∩ Metric.ball a δ,
          Metric.infDist (x - u) (posTangentConeAt A u) ≤ ε * ‖x - u‖ ^ p) := rfl

/-- Logical equivalence unfolding `HasShapiroContactOrderAt`. -/
@[simp, grind =]
theorem hasShapiroContactOrderAt_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} {p : ℕ} {a : X} :
    HasShapiroContactOrderAt A p a ↔
      IsClosed A ∧ a ∈ A ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ A ∩ Metric.ball a δ, ∀ u ∈ A ∩ Metric.ball a δ,
          Metric.infDist (x - u) (posTangentConeAt A u) ≤ ε * ‖x - u‖ ^ p := Iff.rfl

/-- The *Shapiro first-order contact property* (`1`-order Shapiro contact property) of $A$ at
$a \in A$. -/
def HasFirstOrderShapiroContactAt {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Set X) (a : X) : Prop :=
  HasShapiroContactOrderAt A 1 a

/-- Definitional unfolding of `HasFirstOrderShapiroContactAt`. -/
theorem hasFirstOrderShapiroContactAt_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Set X) (a : X) :
    HasFirstOrderShapiroContactAt A a = HasShapiroContactOrderAt A 1 a := rfl

/-- Logical equivalence characterizing `HasFirstOrderShapiroContactAt` with `‖x - u‖` in place of
`‖x - u‖ ^ 1`. -/
@[simp, grind =]
theorem hasFirstOrderShapiroContactAt_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} {a : X} :
    HasFirstOrderShapiroContactAt A a ↔
      IsClosed A ∧ a ∈ A ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x ∈ A ∩ Metric.ball a δ, ∀ u ∈ A ∩ Metric.ball a δ,
          Metric.infDist (x - u) (posTangentConeAt A u) ≤ ε * ‖x - u‖ := by
  simp [hasFirstOrderShapiroContactAt_def]

/-- Every closed convex subset has the Shapiro first-order contact property at each of its points,
since `x - u ∈ posTangentConeAt A u` for all `x, u ∈ A`. -/
theorem hasFirstOrderShapiroContactAt_of_convex {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} (hA_cl : IsClosed A) (hA_conv : Convex ℝ A) {a : X} (ha : a ∈ A) :
    HasFirstOrderShapiroContactAt A a := by
  rw [hasFirstOrderShapiroContactAt_iff]
  refine ⟨hA_cl, ha, fun ε hε ↦ ⟨1, zero_lt_one, fun x hx u hu ↦ ?_⟩⟩
  have hmem : x - u ∈ posTangentConeAt A u :=
    VariationalAnalysis.sub_mem_posTangentConeAt_of_convex hA_conv hu.1 hx.1
  rw [Metric.infDist_zero_of_mem hmem]
  exact mul_nonneg hε.le (norm_nonneg _)

/-- The *Shapiro first-order contact property around* $\bar{x}$: $A$ is closed and there exists
$r > 0$ such that $A$ has the Shapiro first-order contact property at every
$x \in A \cap B(\bar{x}, r)$. -/
def HasFirstOrderShapiroContactAround {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Set X) (xBar : X) : Prop :=
  IsClosed A ∧ ∃ r > (0 : ℝ), ∀ x ∈ A ∩ Metric.ball xBar r, HasFirstOrderShapiroContactAt A x

/-- Definitional unfolding of `HasFirstOrderShapiroContactAround`. -/
theorem hasFirstOrderShapiroContactAround_def {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (A : Set X) (xBar : X) :
    HasFirstOrderShapiroContactAround A xBar =
      (IsClosed A ∧ ∃ r > (0 : ℝ),
        ∀ x ∈ A ∩ Metric.ball xBar r, HasFirstOrderShapiroContactAt A x) := rfl

/-- Logical equivalence unfolding `HasFirstOrderShapiroContactAround`. -/
@[simp, grind =]
theorem hasFirstOrderShapiroContactAround_iff {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {A : Set X} {xBar : X} :
    HasFirstOrderShapiroContactAround A xBar ↔
      IsClosed A ∧ ∃ r > (0 : ℝ),
        ∀ x ∈ A ∩ Metric.ball xBar r, HasFirstOrderShapiroContactAt A x := Iff.rfl

/-- The *epigraphical Shapiro first-order contact property* of
$\varphi : X \to \overline{\mathbb{R}}$ at $\bar{x} \in \mathrm{dom}(\varphi)$: $\varphi$ is
proper, $\bar{x} \in \mathrm{dom}(\varphi)$, and $\mathrm{epi}(\varphi)$ has the Shapiro
first-order contact property at $(\bar{x}, \varphi(\bar{x}))$. -/
def HasEpiShapiroContactAt {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : X → EReal) (xBar : X) : Prop :=
  VariationalAnalysis.IsProperPotential φ ∧ xBar ∈ effDom φ ∧
    HasFirstOrderShapiroContactAt (realEpigraph φ) (xBar, (φ xBar).toReal)

/-- Definitional unfolding of `HasEpiShapiroContactAt`. -/
theorem hasEpiShapiroContactAt_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : X → EReal) (xBar : X) :
    HasEpiShapiroContactAt φ xBar =
      (VariationalAnalysis.IsProperPotential φ ∧ xBar ∈ effDom φ ∧
        HasFirstOrderShapiroContactAt (realEpigraph φ) (xBar, (φ xBar).toReal)) := rfl

/-- Logical equivalence unfolding `HasEpiShapiroContactAt`. -/
@[simp, grind =]
theorem hasEpiShapiroContactAt_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} {xBar : X} :
    HasEpiShapiroContactAt φ xBar ↔
      VariationalAnalysis.IsProperPotential φ ∧ xBar ∈ effDom φ ∧
        HasFirstOrderShapiroContactAt (realEpigraph φ) (xBar, (φ xBar).toReal) := Iff.rfl

/-- $\ell^1$-product-norm characterization of `HasEpiShapiroContactAt` for a proper lower
semicontinuous function $\varphi$ at $\bar{x} \in \mathrm{dom}(\varphi)$: equivalence between
first-order Shapiro contact in the $\ell^\infty$ product norm on $X \times \mathbb{R}$ and the
$\ell^1$ tangent-approximation estimate
$\|x - u - p_1\| + |\alpha - \beta - p_2| \le \varepsilon (\|x - u\| + |\alpha - \beta|)$. -/
theorem hasEpiShapiroContactAt_iff_l1 {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} {xBar : X} (hlsc : LowerSemicontinuous φ)
    (hprop : VariationalAnalysis.IsProperPotential φ) (hxBar : xBar ∈ effDom φ) :
    HasEpiShapiroContactAt φ xBar ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ x α u β, (x, α) ∈ realEpigraph φ → (u, β) ∈ realEpigraph φ →
          x ∈ Metric.ball xBar δ → |α - (φ xBar).toReal| < δ →
          u ∈ Metric.ball xBar δ → |β - (φ xBar).toReal| < δ →
          ∃ p ∈ posTangentConeAt (realEpigraph φ) (u, β),
            ‖x - u - p.1‖ + |α - β - p.2| ≤ ε * (‖x - u‖ + |α - β|) := by
  have hepi_cl : IsClosed (realEpigraph φ) := isClosed_realEpigraph_of_lowerSemicontinuous hlsc
  have hxBar_epi : (xBar, (φ xBar).toReal) ∈ realEpigraph φ := by
    rw [mem_realEpigraph_iff, EReal.coe_toReal hxBar.ne (hprop.ne_bot xBar)]
  rw [hasEpiShapiroContactAt_iff, hasFirstOrderShapiroContactAt_iff]
  simp only [hprop, hxBar, hepi_cl, hxBar_epi, true_and]
  constructor
  · intro H ε hε
    obtain ⟨δ, hδ, hball⟩ := H (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun x α u β hx_epi hu_epi hx_b hα_b hu_b hβ_b ↦ ?_⟩
    have hx_prod : (x, α) ∈ realEpigraph φ ∩ Metric.ball (xBar, (φ xBar).toReal) δ := by
      refine ⟨hx_epi, ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.mp hx_b, by simpa [Real.dist_eq] using hα_b⟩
    have hu_prod : (u, β) ∈ realEpigraph φ ∩ Metric.ball (xBar, (φ xBar).toReal) δ := by
      refine ⟨hu_epi, ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.mp hu_b, by simpa [Real.dist_eq] using hβ_b⟩
    by_cases hzero : ‖x - u‖ + |α - β| = 0
    · have hxu0 : ‖x - u‖ = 0 := by linarith [norm_nonneg (x - u), abs_nonneg (α - β)]
      have hαβ0 : |α - β| = 0 := by linarith [norm_nonneg (x - u), abs_nonneg (α - β)]
      refine ⟨0, VariationalAnalysis.zero_mem_posTangentConeAt_of_mem hu_epi, ?_⟩
      simp [hxu0, hαβ0]
    · have hmax_pos : 0 < max ‖x - u‖ |α - β| := by
        by_contra hle
        have h10 : ‖x - u‖ ≤ 0 := (le_max_left ‖x - u‖ |α - β|).trans (not_lt.mp hle)
        have h20 : |α - β| ≤ 0 := (le_max_right ‖x - u‖ |α - β|).trans (not_lt.mp hle)
        exact hzero (by linarith [norm_nonneg (x - u), abs_nonneg (α - β)])
      have hne : (posTangentConeAt (realEpigraph φ) (u, β)).Nonempty :=
        ⟨0, VariationalAnalysis.zero_mem_posTangentConeAt_of_mem hu_epi⟩
      have hd_le := hball (x, α) hx_prod (u, β) hu_prod
      have hnorm_prod : ‖(x, α) - (u, β)‖ = max ‖x - u‖ |α - β| := by
        simp [Prod.norm_def, Real.norm_eq_abs]
      rw [hnorm_prod] at hd_le
      have hd_lt :
          Metric.infDist ((x, α) - (u, β)) (posTangentConeAt (realEpigraph φ) (u, β)) <
            (ε / 2) * max ‖x - u‖ |α - β| :=
        hd_le.trans_lt <| mul_lt_mul_of_pos_right (by linarith) hmax_pos
      obtain ⟨p, hp_mem, hp_dist⟩ := (Metric.infDist_lt_iff hne).mp hd_lt
      have hp_eq : dist ((x, α) - (u, β)) p = max ‖x - u - p.1‖ |α - β - p.2| := by
        rw [dist_eq_norm, Prod.norm_def]
        simp [Real.norm_eq_abs]
      have hp1 : ‖x - u - p.1‖ ≤ dist ((x, α) - (u, β)) p := by
        rw [hp_eq]
        exact le_max_left _ _
      have hp2 : |α - β - p.2| ≤ dist ((x, α) - (u, β)) p := by
        rw [hp_eq]
        exact le_max_right _ _
      have hmax_le_sum : max ‖x - u‖ |α - β| ≤ ‖x - u‖ + |α - β| :=
        max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      refine ⟨p, hp_mem, ?_⟩
      linarith [mul_le_mul_of_nonneg_left hmax_le_sum (show 0 ≤ ε / 2 by positivity)]
  · intro H ε hε
    obtain ⟨δ, hδ, hball⟩ := H (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun ⟨x, α⟩ hx_prod ⟨u, β⟩ hu_prod ↦ ?_⟩
    have hx_b : x ∈ Metric.ball xBar δ :=
      Metric.mem_ball.mpr ((le_max_left _ _).trans_lt (Metric.mem_ball.mp hx_prod.2))
    have hα_b : |α - (φ xBar).toReal| < δ := by
      have := (le_max_right _ _).trans_lt (Metric.mem_ball.mp hx_prod.2)
      simpa [Real.dist_eq] using this
    have hu_b : u ∈ Metric.ball xBar δ :=
      Metric.mem_ball.mpr ((le_max_left _ _).trans_lt (Metric.mem_ball.mp hu_prod.2))
    have hβ_b : |β - (φ xBar).toReal| < δ := by
      have := (le_max_right _ _).trans_lt (Metric.mem_ball.mp hu_prod.2)
      simpa [Real.dist_eq] using this
    obtain ⟨p, hp_mem, hp_l1⟩ := hball x α u β hx_prod.1 hu_prod.1 hx_b hα_b hu_b hβ_b
    have hp_eq : dist ((x, α) - (u, β)) p = max ‖x - u - p.1‖ |α - β - p.2| := by
      rw [dist_eq_norm, Prod.norm_def]
      simp [Real.norm_eq_abs]
    have hdist_le : dist ((x, α) - (u, β)) p ≤ ‖x - u - p.1‖ + |α - β - p.2| := by
      rw [hp_eq]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have hsum_le : ‖x - u‖ + |α - β| ≤ 2 * ‖(x, α) - (u, β)‖ := by
      have h1 : ‖x - u‖ ≤ ‖(x, α) - (u, β)‖ := by
        simp [Prod.norm_def, Real.norm_eq_abs]
      have h2 : |α - β| ≤ ‖(x, α) - (u, β)‖ := by
        simp [Prod.norm_def, Real.norm_eq_abs]
      linarith
    calc
      Metric.infDist ((x, α) - (u, β)) (posTangentConeAt (realEpigraph φ) (u, β))
        ≤ dist ((x, α) - (u, β)) p := Metric.infDist_le_dist_of_mem hp_mem
      _ ≤ ‖x - u - p.1‖ + |α - β - p.2| := hdist_le
      _ ≤ (ε / 2) * (‖x - u‖ + |α - β|) := hp_l1
      _ ≤ (ε / 2) * (2 * ‖(x, α) - (u, β)‖) :=
          mul_le_mul_of_nonneg_left hsum_le (half_pos hε).le
      _ = ε * ‖(x, α) - (u, β)‖ := by ring

/-- Strict $\ell^1$-tangent selection for distinct points under `HasEpiShapiroContactAt`: when
`‖x - u‖ + |α - β| > 0`, a tangent vector `p ∈ posTangentConeAt (realEpigraph φ) (u, β)` can be
chosen with strict inequality `‖x - u - p.1‖ + |α - β - p.2| < ε * (‖x - u‖ + |α - β|)`. -/
theorem exists_strict_l1_of_hasEpiShapiroContactAt {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EReal} {xBar : X} (hlsc : LowerSemicontinuous φ)
    (hepi : HasEpiShapiroContactAt φ xBar) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ),
      ∀ x α u β, (x, α) ∈ realEpigraph φ → (u, β) ∈ realEpigraph φ →
        x ∈ Metric.ball xBar δ → |α - (φ xBar).toReal| < δ →
        u ∈ Metric.ball xBar δ → |β - (φ xBar).toReal| < δ →
        0 < ‖x - u‖ + |α - β| →
        ∃ p ∈ posTangentConeAt (realEpigraph φ) (u, β),
          ‖x - u - p.1‖ + |α - β - p.2| < ε * (‖x - u‖ + |α - β|) := by
  have hprop := hepi.1
  have hxBar := hepi.2.1
  obtain ⟨δ, hδ, H⟩ :=
    (hasEpiShapiroContactAt_iff_l1 hlsc hprop hxBar).mp hepi (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x α u β hx_epi hu_epi hx_b hα_b hu_b hβ_b hpos ↦ ?_⟩
  obtain ⟨p, hp_mem, hp_le⟩ := H x α u β hx_epi hu_epi hx_b hα_b hu_b hβ_b
  refine ⟨p, hp_mem, hp_le.trans_lt ?_⟩
  exact mul_lt_mul_of_pos_right (by linarith) hpos

/-- Epigraphical ball $\mathbf{B}_\varphi(\bar{x}, \delta) = \{x \in B(\bar{x}, \delta) \mid
x \in \mathrm{dom}(\varphi) \text{ and } |\varphi(x) - \varphi(\bar{x})| < \delta\}$. -/
def epigraphBall {X : Type*} [PseudoMetricSpace X]
    (φ : X → EReal) (xBar : X) (δ : ℝ) : Set X :=
  {x ∈ Metric.ball xBar δ | x ∈ effDom φ ∧ |(φ x).toReal - (φ xBar).toReal| < δ}

/-- Definitional unfolding of `epigraphBall`. -/
theorem epigraphBall_def {X : Type*} [PseudoMetricSpace X]
    (φ : X → EReal) (xBar : X) (δ : ℝ) :
    epigraphBall φ xBar δ =
      {x ∈ Metric.ball xBar δ | x ∈ effDom φ ∧ |(φ x).toReal - (φ xBar).toReal| < δ} := rfl

/-- Membership characterization for `epigraphBall`. -/
@[simp, grind =]
theorem mem_epigraphBall_iff {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {xBar x : X} {δ : ℝ} :
    x ∈ epigraphBall φ xBar δ ↔
      x ∈ Metric.ball xBar δ ∧ x ∈ effDom φ ∧ |(φ x).toReal - (φ xBar).toReal| < δ := Iff.rfl

end MetricRegularityAndShapiro

end Papers.arxiv_2210_00307
