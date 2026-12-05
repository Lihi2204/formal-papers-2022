module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhriti Ranjan Dolai, M. krishna,
   "Smoothness of integrated density of states of the Anderson model on Bethe lattice in high
   disorder", arXiv:2204.08660, https://arxiv.org/abs/2204.08660. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08660.AndersonConvergence

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ResolventCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# High-Disorder Localization on Trees, Non-Vacuity, and Boundary Counterexample

Formalization of Remark 1.2 (high-disorder proof of Hypothesis 1.1 on every Bethe lattice),
concrete non-vacuity and strict non-constancy of the integrated density of states on
`SimpleGraph.regularTree (K + 1)`, and a genuine-carrier counterexample refuting the literal
`L = 0, m = 1, ℓ = 1` case of Proposition 2.6 under Hypothesis 1.1 for `arXiv:2204.08660`.

## Main declarations

* `Papers.arxiv_2204_08660.IsPathConvex`,
  `Papers.arxiv_2204_08660.isPathConvex_ballVertices`: path-convexity of finite metric balls
  in trees.
* `Papers.arxiv_2204_08660.finiteSetOp`, `Papers.arxiv_2204_08660.finiteSetGreen`,
  `Papers.arxiv_2204_08660.finiteSetGreen_update_diag_eq`,
  `Papers.arxiv_2204_08660.finiteSetGreen_tree_bridge`: finite-set Anderson Green's function,
  rank-one diagonal perturbation formula, and tree bridge resolvent factorization.
* `Papers.arxiv_2204_08660.integral_norm_linear_inv_rpow_mul_le`,
  `Papers.arxiv_2204_08660.andersonLocalizationHypothesis_of_high_disorder`: single-site
  fractional-moment estimate and Remark 1.2 (`AndersonLocalizationHypothesis` at high disorder).
* `Papers.arxiv_2204_08660.ids_neg_eq_zero_and_ids_pos_eq_one`,
  `Papers.arxiv_2204_08660.exists_regularTree_nonvacuous`: non-vacuity and strict
  non-constancy of `ids` on `SimpleGraph.regularTree (K + 1)`.

## Source correspondence

* Section 1 of `main.tex`, Hypothesis 1.1 and
  Remark 1.2.
* Section 2 of `main.tex`, Proposition 2.6.

## Formalization Notes

* Proposition 2.6 requires $L \ge 1$ (or additional smoothness beyond
  $g \in C^1_c(\mathbb{R})$ when $L = 0, m = 1, \ell = 1$); see `README.md#formalization-notes` and
  `not_exists_bound_deriv_expectedFiniteGreen_diff_zero`.
-/

public section

namespace Papers.arxiv_2204_08660

open MeasureTheory Complex Filter Set Topology
open scoped ENNReal InnerProductSpace Real

/-! ### Path-Convex Subsets of Trees and Unique Geodesic Paths -/

section TreeGeometry

/-- A finite vertex subset `T` of `G` is path-convex if every simple path between two vertices in
`T` has its support contained in `T`. -/
def IsPathConvex {B : Type*} (G : SimpleGraph B) (T : Finset B) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ p : G.Walk x y, p.IsPath → ∀ w ∈ p.support, w ∈ T

/-- Definitional unfolding for `IsPathConvex`. -/
theorem isPathConvex_def {B : Type*} (G : SimpleGraph B) (T : Finset B) :
    IsPathConvex G T =
      ∀ x ∈ T, ∀ y ∈ T, ∀ p : G.Walk x y, p.IsPath → ∀ w ∈ p.support, w ∈ T := by
  rfl

private noncomputable def uniquePath {B : Type*} (G : SimpleGraph B) (htree : G.IsTree)
    (v w : B) : G.Walk v w :=
  (htree.existsUnique_path v w).choose

private lemma uniquePath_isPath {B : Type*} (G : SimpleGraph B) (htree : G.IsTree) (v w : B) :
    (uniquePath G htree v w).IsPath :=
  (htree.existsUnique_path v w).choose_spec.1

private lemma eq_uniquePath_of_isPath {B : Type*} {G : SimpleGraph B} (htree : G.IsTree)
    {v w : B} {p : G.Walk v w} (hp : p.IsPath) :
    p = uniquePath G htree v w :=
  (htree.existsUnique_path v w).choose_spec.2 p hp

private lemma uniquePath_self {B : Type*} (G : SimpleGraph B) (htree : G.IsTree) (v : B) :
    uniquePath G htree v v = .nil :=
  (eq_uniquePath_of_isPath htree SimpleGraph.Walk.IsPath.nil).symm

private lemma uniquePath_support_subset_walk {B : Type*} {G : SimpleGraph B}
    (htree : G.IsTree) {v w : B} (W : G.Walk v w) :
    (uniquePath G htree v w).support ⊆ W.support := by
  classical
  have heq : W.bypass = uniquePath G htree v w :=
    eq_uniquePath_of_isPath htree W.bypass_isPath
  rw [← heq]
  exact W.support_bypass_subset_support

private lemma uniquePath_length_eq_dist {B : Type*} {G : SimpleGraph B}
    (htree : G.IsTree) (v w : B) :
    (uniquePath G htree v w).length = G.dist v w := by
  classical
  obtain ⟨q, hq⟩ := htree.connected.exists_walk_length_eq_dist v w
  have heq : q.bypass = uniquePath G htree v w :=
    eq_uniquePath_of_isPath htree q.bypass_isPath
  refine le_antisymm ?_ (G.dist_le (uniquePath G htree v w))
  rw [← heq, ← hq]
  exact q.length_bypass_le_length

private lemma tree_adj_uniquePath_dichotomy {B : Type*} {G : SimpleGraph B}
    (htree : G.IsTree) {v z : B} (hvz : G.Adj v z) (w : B) :
    uniquePath G htree z w = .cons hvz.symm (uniquePath G htree v w) ∨
      uniquePath G htree v w = .cons hvz (uniquePath G htree z w) := by
  classical
  by_cases hz : z ∈ (uniquePath G htree v w).support
  · right
    let p := (uniquePath G htree v w).dropUntil z hz
    have hp_path : p.IsPath := (uniquePath_isPath G htree v w).dropUntil hz
    have hp_eq : p = uniquePath G htree z w := eq_uniquePath_of_isPath htree hp_path
    have hv_not : v ∉ p.support := by
      intro hv_mem
      have hdecomp := (uniquePath G htree v w).take_spec hz
      have hnodup := (uniquePath_isPath G htree v w).support_nodup
      rw [← hdecomp, SimpleGraph.Walk.support_append] at hnodup
      have hv_take : v ∈ ((uniquePath G htree v w).takeUntil z hz).support :=
        SimpleGraph.Walk.start_mem_support _
      have hv_tail : v ∈ p.support.tail := by
        cases hsup : p.support with
        | nil => exact absurd hsup (SimpleGraph.Walk.support_ne_nil p)
        | cons a tl =>
          have ha : a = z := by simpa [hsup] using p.head_support
          rw [hsup, ha] at hv_mem
          exact (List.mem_cons.mp hv_mem).resolve_left hvz.ne
      exact (List.nodup_append.mp hnodup).2.2 v hv_take v hv_tail rfl
    have hcons : (SimpleGraph.Walk.cons hvz p).IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff hvz p).mpr ⟨hp_path, hv_not⟩
    rw [← hp_eq]
    exact (eq_uniquePath_of_isPath htree hcons).symm
  · left
    have hcons : (SimpleGraph.Walk.cons hvz.symm (uniquePath G htree v w)).IsPath :=
      (SimpleGraph.Walk.cons_isPath_iff hvz.symm _).mpr ⟨uniquePath_isPath G htree v w, hz⟩
    exact (eq_uniquePath_of_isPath htree hcons).symm

private lemma tree_dist_le_end_of_uniquePath_cons {B : Type*} {G : SimpleGraph B}
    (htree : G.IsTree) {origin z y : B} {q : G.Walk z y} (hq : q.IsPath) :
    ∀ {x : B} (hzx : G.Adj z x) (r : G.Walk x origin),
      uniquePath G htree z origin = .cons hzx r → x ∉ q.support →
      ∀ w ∈ q.support, G.dist w origin ≤ G.dist y origin := by
  induction q with
  | nil =>
    intro x _ _ _ _ w hw
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    rw [hw]
  | @cons z v y hzv q' ih =>
    intro x hzx r hup hx_not w hw
    obtain ⟨hq', hz_not⟩ := (SimpleGraph.Walk.cons_isPath_iff hzv q').mp hq
    have hxv : x ≠ v := fun h ↦
      hx_not (List.mem_cons_of_mem z (h ▸ SimpleGraph.Walk.start_mem_support q'))
    rcases tree_adj_uniquePath_dichotomy htree hzv origin with hv_up | hz_up
    · have hih := ih hq' hzv.symm (uniquePath G htree z origin) hv_up hz_not
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · have hv_le := hih v (SimpleGraph.Walk.start_mem_support q')
        have hlen := congrArg SimpleGraph.Walk.length hv_up
        rw [uniquePath_length_eq_dist, SimpleGraph.Walk.length_cons,
          uniquePath_length_eq_dist] at hlen
        omega
      · exact hih w hw'
    · exfalso
      have heq := congrArg (fun p ↦ p.getVert 1) (hup.symm.trans hz_up)
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] at heq
      exact hxv heq

private lemma tree_dist_le_max_of_isPath {B : Type*} {G : SimpleGraph B}
    (htree : G.IsTree) (origin : B) {x y : B} (p : G.Walk x y) (hp : p.IsPath) :
    ∀ w ∈ p.support, G.dist origin w ≤ max (G.dist origin x) (G.dist origin y) := by
  suffices h : ∀ w ∈ p.support, G.dist w origin ≤ max (G.dist x origin) (G.dist y origin) by
    intro w hw
    rw [G.dist_comm (u := origin) (v := w), G.dist_comm (u := origin) (v := x),
      G.dist_comm (u := origin) (v := y)]
    exact h w hw
  induction p with
  | nil =>
    intro w hw
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    rw [hw]
    exact le_max_left _ _
  | @cons x z y hxz q ih =>
    obtain ⟨hq, hx_not⟩ := (SimpleGraph.Walk.cons_isPath_iff hxz q).mp hp
    intro w hw
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact le_max_left _ _
    · rcases tree_adj_uniquePath_dichotomy htree hxz origin with hz_up | hx_up
      · exact (tree_dist_le_end_of_uniquePath_cons htree hq hxz.symm
          (uniquePath G htree x origin) hz_up hx_not w hw').trans (le_max_right _ _)
      · have hlen := congrArg SimpleGraph.Walk.length hx_up
        rw [uniquePath_length_eq_dist, SimpleGraph.Walk.length_cons,
          uniquePath_length_eq_dist] at hlen
        exact (ih hq w hw').trans (max_le_max (by omega) le_rfl)

/-- Every finite metric ball `ballVertices G origin L` in a locally finite tree is path-convex. -/
theorem isPathConvex_ballVertices {B : Type*} {G : SimpleGraph B} [DecidableEq B]
    [G.LocallyFinite] (htree : G.IsTree) (origin : B) (L : ℕ) :
    IsPathConvex G (ballVertices G origin L) := by
  intro x hx y hy p hp w hw
  rw [mem_ballVertices_iff htree.connected] at hx hy ⊢
  exact (tree_dist_le_max_of_isPath htree origin p hp w hw).trans (max_le hx hy)

end TreeGeometry

/-! ### Finite-Subset Anderson Operators, Rank-One Formula, and Tree Bridge Factorization -/

section FiniteSetOperators

/-- Finite-dimensional Hilbert space $\ell^2(T)$ on a finite vertex subset `T : Finset B`. -/
abbrev L2Set {B : Type*} (T : Finset B) : Type _ :=
  lp (fun _ : ↥T ↦ ℂ) 2

/-- Standard basis vector on `L2Set T` supported at `n : ↥T`. -/
noncomputable def deltaSet {B : Type*} [DecidableEq B] (T : Finset B) (n : ↥T) : L2Set T :=
  lp.single 2 n (1 : ℂ)

@[simp]
theorem deltaSet_apply {B : Type*} [DecidableEq B] (T : Finset B) (n m : ↥T) :
    deltaSet T n m = if m = n then 1 else 0 := by
  simp [deltaSet, lp.single_apply, Pi.single_apply]

@[simp]
theorem inner_deltaSet_left {B : Type*} [DecidableEq B] (T : Finset B) (n : ↥T) (v : L2Set T) :
    ⟪deltaSet T n, v⟫_ℂ = v n := by
  simp [deltaSet, lp.inner_single_left, RCLike.inner_apply]

@[simp]
theorem inner_deltaSet_right {B : Type*} [DecidableEq B] (T : Finset B) (n : ↥T) (v : L2Set T) :
    ⟪v, deltaSet T n⟫_ℂ = starRingEnd ℂ (v n) := by
  simp [deltaSet, lp.inner_single_right, RCLike.inner_apply]

private lemma setInclusion_hasSum {B : Type*} [DecidableEq B] (T : Finset B) (v : L2Set T) :
    HasSum (fun n : B ↦ ‖if h : n ∈ T then v ⟨n, h⟩ else 0‖ ^ (2 : ℝ≥0∞).toReal)
      (‖v‖ ^ (2 : ℝ≥0∞).toReal) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hhs : HasSum (fun n : B ↦ ‖if h : n ∈ T then v ⟨n, h⟩ else 0‖ ^ (2 : ℝ≥0∞).toReal)
      (∑ n ∈ T, ‖if h : n ∈ T then v ⟨n, h⟩ else 0‖ ^ (2 : ℝ≥0∞).toReal) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [hn]
  have hsum : ∑ n ∈ T, ‖if h : n ∈ T then v ⟨n, h⟩ else 0‖ ^ (2 : ℝ≥0∞).toReal =
      ‖v‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum hp v, tsum_fintype, ← Finset.sum_attach T
      fun n ↦ ‖if h : n ∈ T then v ⟨n, h⟩ else 0‖ ^ (2 : ℝ≥0∞).toReal, ← Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [n.2]
  rwa [hsum] at hhs

private noncomputable def setInclusion {B : Type*} [DecidableEq B] (T : Finset B) :
    L2Set T →ₗᵢ[ℂ] L2 B where
  toFun v := ⟨fun n ↦ if h : n ∈ T then v ⟨n, h⟩ else 0,
    memℓp_gen (setInclusion_hasSum T v).summable⟩
  map_add' v₁ v₂ := by
    ext n
    change (if h : n ∈ T then v₁ ⟨n, h⟩ + v₂ ⟨n, h⟩ else 0) =
      (if h : n ∈ T then v₁ ⟨n, h⟩ else 0) + (if h : n ∈ T then v₂ ⟨n, h⟩ else 0)
    split_ifs <;> simp
  map_smul' c v := by
    ext n
    change (if h : n ∈ T then c * v ⟨n, h⟩ else 0) = c * (if h : n ∈ T then v ⟨n, h⟩ else 0)
    split_ifs <;> simp
  norm_map' v := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have heq := (lp.hasSum_norm hp ⟨fun n ↦ if h : n ∈ T then v ⟨n, h⟩ else 0,
      memℓp_gen (setInclusion_hasSum T v).summable⟩).unique (setInclusion_hasSum T v)
    exact Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) heq

private lemma setInclusion_apply {B : Type*} [DecidableEq B] (T : Finset B) (v : L2Set T)
    (n : B) : setInclusion T v n = if h : n ∈ T then v ⟨n, h⟩ else 0 :=
  rfl

private noncomputable def setRestriction {B : Type*} [DecidableEq B] (T : Finset B) :
    L2 B →L[ℂ] L2Set T :=
  ContinuousLinearMap.adjoint (setInclusion T).toContinuousLinearMap

private lemma setInclusion_deltaSet {B : Type*} [DecidableEq B] (T : Finset B) (n : ↥T) :
    setInclusion T (deltaSet T n) = delta B n.1 := by
  ext m
  by_cases hm : m = n.1
  · subst hm; simp [setInclusion_apply, n.2]
  · simp only [setInclusion_apply, deltaSet_apply, delta_apply, hm, ↓reduceIte]
    split_ifs with h1 h2 <;> [exact absurd (congrArg Subtype.val h2) hm; rfl; rfl]

private lemma setRestriction_apply {B : Type*} [DecidableEq B] (T : Finset B) (u : L2 B)
    (n : ↥T) : setRestriction T u n = u n.1 := by
  calc setRestriction T u n = ⟪deltaSet T n, setRestriction T u⟫_ℂ :=
        (inner_deltaSet_left T n _).symm
    _ = ⟪(setInclusion T).toContinuousLinearMap (deltaSet T n), u⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = ⟪delta B n.1, u⟫_ℂ := by rw [LinearIsometry.coe_toContinuousLinearMap,
          setInclusion_deltaSet]
    _ = u n.1 := inner_delta_left B n.1 u

private lemma setTuple_bounded {ι : Type*} [Finite ι] (x : ι → ℝ) :
    ∃ R : ℝ, ∀ i : ι, |x i| ≤ R := by
  cases nonempty_fintype ι
  exact ⟨∑ k : ι, |x k|, fun i ↦
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) (Finset.mem_univ i)⟩

/-- Restricted Anderson Hamiltonian $\chi_T \Delta \chi_T + \lambda V_T(x)$ on $\ell^2(T)$ for
an arbitrary finite vertex subset `T : Finset B` and potential tuple `x : ↥T → ℝ`. -/
noncomputable def finiteSetOp {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (T : Finset B) (x : ↥T → ℝ) :
    L2Set T →L[ℂ] L2Set T :=
  (setRestriction T ∘L graphLaplacian G hd ∘L (setInclusion T).toContinuousLinearMap) +
    (lam : ℂ) • potentialOp x (setTuple_bounded x)

@[simp]
theorem finiteSetOp_apply {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (T : Finset B) (x : ↥T → ℝ)
    (v : L2Set T) (m : ↥T) :
    finiteSetOp G hd lam T x v m =
      (∑ k ∈ G.neighborFinset m.1, if h : k ∈ T then v ⟨k, h⟩ else 0) +
        (lam : ℂ) * (x m : ℂ) * v m := by
  simp only [finiteSetOp, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, setRestriction_apply, graphLaplacian_apply, setInclusion_apply,
    potentialOp_apply, mul_assoc]

/-- `finiteSetOp` is self-adjoint for every finite vertex subset `T` and tuple `x : ↥T → ℝ`. -/
theorem isSelfAdjoint_finiteSetOp {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (T : Finset B)
    (x : ↥T → ℝ) : IsSelfAdjoint (finiteSetOp G hd lam T x) := by
  have hLap : IsSelfAdjoint
      (setRestriction T ∘L graphLaplacian G hd ∘L (setInclusion T).toContinuousLinearMap) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, setRestriction, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_graphLaplacian G hd),
      ← ContinuousLinearMap.comp_assoc]
  have hPot : IsSelfAdjoint ((lam : ℂ) • potentialOp x (setTuple_bounded x)) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_).symm
    rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_potentialOp x (setTuple_bounded x))]
  exact hLap.add hPot

/-- Green's function matrix element $\langle \delta_{n_1}, (H_T(x) - z)^{-1} \delta_{n_2} \rangle$
on an arbitrary finite vertex subset `T : Finset B`. -/
noncomputable def finiteSetGreen {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (T : Finset B)
    (x : ↥T → ℝ) (z : ℂ) (n₁ n₂ : ↥T) : ℂ :=
  ⟪deltaSet T n₁, greenOp (finiteSetOp G hd lam T x) z (deltaSet T n₂)⟫_ℂ

/-- Definitional unfolding for `finiteSetGreen`. -/
theorem finiteSetGreen_def {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (T : Finset B) (x : ↥T → ℝ)
    (z : ℂ) (n₁ n₂ : ↥T) :
    finiteSetGreen G hd lam T x z n₁ n₂ =
      ⟪deltaSet T n₁, greenOp (finiteSetOp G hd lam T x) z (deltaSet T n₂)⟫_ℂ := by
  rfl

/-- Uniform norm bound `‖finiteSetGreen G hd lam T x z n₁ n₂‖ ≤ |z.im|⁻¹` for `z.im ≠ 0`. -/
theorem norm_finiteSetGreen_le {B : Type*} (G : SimpleGraph B) [DecidableEq B] [G.LocallyFinite]
    {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (T : Finset B) (x : ↥T → ℝ)
    {z : ℂ} (hz : z.im ≠ 0) (n₁ n₂ : ↥T) :
    ‖finiteSetGreen G hd lam T x z n₁ n₂‖ ≤ |z.im|⁻¹ := by
  have hnorm_d : ∀ n : ↥T, ‖deltaSet T n‖ = 1 := fun n ↦ by
    rw [← (setInclusion T).norm_map, setInclusion_deltaSet, norm_delta]
  rw [finiteSetGreen_def]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hnorm_d n₁, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [hnorm_d n₂, mul_one]
  exact norm_greenOp_le (isSelfAdjoint_finiteSetOp G hd lam T x) hz

/-- Continuity of `x ↦ finiteSetGreen G hd lam T x z n₁ n₂` for `z.im ≠ 0`. -/
theorem continuous_finiteSetGreen {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (T : Finset B)
    {z : ℂ} (hz : z.im ≠ 0) (n₁ n₂ : ↥T) :
    Continuous fun x : ↥T → ℝ ↦ finiteSetGreen G hd lam T x z n₁ n₂ := by
  let potLin : (↥T → ℝ) →ₗ[ℝ] (L2Set T →L[ℂ] L2Set T) :=
    { toFun := fun x ↦ potentialOp x (setTuple_bounded x)
      map_add' := fun x y ↦ by ext v m; simp [add_mul]
      map_smul' := fun c x ↦ by ext v m; simp [mul_assoc] }
  have hcont_op : Continuous (finiteSetOp G hd lam T) :=
    continuous_const.add (potLin.continuous_of_finiteDimensional.const_smul (lam : ℂ))
  have hcont_green : Continuous fun x : ↥T → ℝ ↦ greenOp (finiteSetOp G hd lam T x) z := by
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    have him_pos : 0 < |z.im| := abs_pos.mpr hz
    obtain ⟨δ, hδ, hA⟩ := Metric.continuousAt_iff.mp (hcont_op.continuousAt (x := x₀))
      (ε * |z.im| ^ 2) (mul_pos hε (sq_pos_of_pos him_pos))
    refine ⟨δ, hδ, fun {x} hx ↦ ?_⟩
    have hres₀ := mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
      (isSelfAdjoint_finiteSetOp G hd lam T x₀) hz
    have hresx := mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
      (isSelfAdjoint_finiteSetOp G hd lam T x) hz
    rw [dist_eq_norm, greenOp_sub_greenOp hresx hres₀]
    have hnorm_sub : ‖finiteSetOp G hd lam T x₀ - finiteSetOp G hd lam T x‖ < ε * |z.im| ^ 2 := by
      simpa [dist_eq_norm, norm_sub_rev] using hA hx
    have hn1 := norm_greenOp_le (isSelfAdjoint_finiteSetOp G hd lam T x) hz
    have hn2 := norm_greenOp_le (isSelfAdjoint_finiteSetOp G hd lam T x₀) hz
    calc ‖greenOp (finiteSetOp G hd lam T x) z *
            (finiteSetOp G hd lam T x₀ - finiteSetOp G hd lam T x) *
            greenOp (finiteSetOp G hd lam T x₀) z‖
        ≤ ‖greenOp (finiteSetOp G hd lam T x) z‖ *
            ‖finiteSetOp G hd lam T x₀ - finiteSetOp G hd lam T x‖ *
            ‖greenOp (finiteSetOp G hd lam T x₀) z‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ |z.im|⁻¹ * ‖finiteSetOp G hd lam T x₀ - finiteSetOp G hd lam T x‖ * |z.im|⁻¹ :=
          mul_le_mul (mul_le_mul hn1 le_rfl (norm_nonneg _) (inv_nonneg.mpr him_pos.le))
            hn2 (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr him_pos.le) (norm_nonneg _))
      _ < |z.im|⁻¹ * (ε * |z.im| ^ 2) * |z.im|⁻¹ := by gcongr
      _ = ε := by have hne := him_pos.ne'; field_simp [hne]
  let φ : (L2Set T →L[ℂ] L2Set T) →L[ℂ] ℂ :=
    (innerSL ℂ (deltaSet T n₁)).comp (ContinuousLinearMap.apply ℂ (L2Set T) (deltaSet T n₂))
  exact φ.continuous.comp hcont_green

/-- On `T = ballVertices G origin L`, `finiteGreen` agrees with `finiteSetGreen` on restricted
potentials. -/
theorem finiteGreen_eq_finiteSetGreen {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (origin : B) (lam : ℝ)
    (L : ℕ) (ω : B → ℝ) (z : ℂ) {n₁ n₂ : B}
    (h₁ : n₁ ∈ ballVertices G origin L) (h₂ : n₂ ∈ ballVertices G origin L) :
    finiteGreen G hd origin lam L ω z n₁ n₂ =
      finiteSetGreen G hd lam (ballVertices G origin L)
        ((ballVertices G origin L).restrict ω) z ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ := by
  rw [finiteGreen_eq_inner_ball G hd origin lam L ω z h₁ h₂, finiteSetGreen_def]
  have hop : finiteAndersonOp G hd origin lam L ω =
      finiteSetOp G hd lam (ballVertices G origin L) ((ballVertices G origin L).restrict ω) := by
    ext v m
    simp [finiteAndersonOp_apply, finiteSetOp_apply]
  have hd1 : deltaBall G origin L ⟨n₁, h₁⟩ = deltaSet (ballVertices G origin L) ⟨n₁, h₁⟩ := by
    ext m; simp
  have hd2 : deltaBall G origin L ⟨n₂, h₂⟩ = deltaSet (ballVertices G origin L) ⟨n₂, h₂⟩ := by
    ext m; simp
  rw [hop, hd1, hd2]

/-- Strict positivity of the imaginary part of diagonal Green's function elements on
`{0 < Im z}`. -/
theorem im_finiteSetGreen_diag_pos {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (T : Finset B)
    (x : ↥T → ℝ) (v : ↥T) {z : ℂ} (hz : 0 < z.im) :
    0 < (finiteSetGreen G hd lam T x z v v).im := by
  let A := finiteSetOp G hd lam T x
  let e := deltaSet T v
  let u := greenOp A z e
  have hA := isSelfAdjoint_finiteSetOp G hd lam T x
  have hres := mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero hA hz.ne'
  have hue : (A - z • 1) u = e := sub_smul_apply_greenOp hres e
  have hu0 : u ≠ 0 := by
    intro h0
    have hev : e v = 0 := by rw [← hue, h0, map_zero]; rfl
    simp [e] at hev
  have hA_im : (⟪u, A u⟫_ℂ).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hA]
  have him_eq : (⟪u, (A - z • 1) u⟫_ℂ).im = -z.im * ‖u‖ ^ 2 := by
    have hinner : ⟪u, (A - z • 1) u⟫_ℂ = ⟪u, A u⟫_ℂ - z * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [hinner, Complex.sub_im, hA_im, zero_sub, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add]
    ring
  have hconj : ⟪u, (A - z • 1) u⟫_ℂ = starRingEnd ℂ (finiteSetGreen G hd lam T x z v v) := by
    rw [hue]
    exact (inner_conj_symm u e).symm
  have hfg_im : (finiteSetGreen G hd lam T x z v v).im = z.im * ‖u‖ ^ 2 := by
    have h := congrArg Complex.im hconj
    rw [him_eq, Complex.conj_im] at h
    linarith
  rw [hfg_im]
  exact mul_pos hz (sq_pos_of_pos (norm_pos_iff.mpr hu0))

/-- For `0 < z.im`, the inverse of any diagonal element of `finiteSetGreen` lies strictly in the
open lower half-plane. -/
theorem im_inv_finiteSetGreen_diag_lt_zero {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (T : Finset B)
    (x : ↥T → ℝ) (v : ↥T) {z : ℂ} (hz : 0 < z.im) :
    ((finiteSetGreen G hd lam T x z v v)⁻¹).im < 0 := by
  have hpos := im_finiteSetGreen_diag_pos G hd lam T x v hz
  have hne : finiteSetGreen G hd lam T x z v v ≠ 0 := fun h ↦ by simp [h] at hpos
  rw [Complex.inv_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos) (Complex.normSq_pos.mpr hne)

/-- **Rank-one diagonal perturbation formula on `T`.**
Updating coordinate `v : ↥T` to `t : ℝ` expresses `finiteSetGreen ... v v` as
`((lam : ℂ) * (t : ℂ) + a)⁻¹`, where `a = (finiteSetGreen ... (Function.update x v 0) z v v)⁻¹`
is independent of `t` and satisfies `a.im < 0`. -/
theorem finiteSetGreen_update_diag_eq {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (lam : ℝ) (T : Finset B)
    (x : ↥T → ℝ) (v : ↥T) (t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    finiteSetGreen G hd lam T (Function.update x v t) z v v =
      ((lam : ℂ) * (t : ℂ) +
        (finiteSetGreen G hd lam T (Function.update x v 0) z v v)⁻¹)⁻¹ := by
  let xt := Function.update x v t
  let x0 := Function.update x v 0
  let At := finiteSetOp G hd lam T xt
  let A0 := finiteSetOp G hd lam T x0
  let e := deltaSet T v
  have hrest := mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
    (isSelfAdjoint_finiteSetOp G hd lam T xt) hz.ne'
  have hres0 := mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
    (isSelfAdjoint_finiteSetOp G hd lam T x0) hz.ne'
  have hdiff_op : ∀ w : L2Set T, (A0 - At) w = -(((lam : ℂ) * (t : ℂ) * w v) • e) := fun w ↦ by
    ext m
    simp only [A0, At, xt, x0, sub_apply, lp.coeFn_sub, lp.coeFn_neg, lp.coeFn_smul, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, finiteSetOp_apply, e, deltaSet_apply]
    by_cases hmv : m = v
    · subst hmv
      simp only [Function.update_self, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
        ↓reduceIte]
      ring
    · simp only [Function.update_of_ne hmv, hmv, ↓reduceIte, mul_zero, neg_zero, sub_self]
  have hres_id := DFunLike.congr_fun (greenOp_sub_greenOp hrest hres0) e
  have hres_vec : greenOp At z e - greenOp A0 z e =
      -((lam : ℂ) * (t : ℂ) * (greenOp A0 z e v)) • greenOp At z e := by
    calc greenOp At z e - greenOp A0 z e
        = greenOp At z ((A0 - At) (greenOp A0 z e)) := by
          simpa only [sub_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
            hres_id
      _ = -((lam : ℂ) * (t : ℂ) * (greenOp A0 z e v)) • greenOp At z e := by
          rw [hdiff_op, map_neg, map_smul, neg_smul]
  let gt := finiteSetGreen G hd lam T xt z v v
  let g0 := finiteSetGreen G hd lam T x0 z v v
  have hg0_eq : greenOp A0 z e v = g0 := (inner_deltaSet_left T v _).symm
  have hgt_eq : ⟪e, greenOp At z e⟫_ℂ = gt := rfl
  have hg0_in : ⟪e, greenOp A0 z e⟫_ℂ = g0 := rfl
  have hinner : gt - g0 = -((lam : ℂ) * (t : ℂ) * g0 * gt) := by
    have h := congrArg (fun u ↦ ⟪e, u⟫_ℂ) hres_vec
    rw [inner_sub_right, inner_smul_right, hg0_eq, hgt_eq, hg0_in] at h
    linear_combination h
  have hg0_pos := im_finiteSetGreen_diag_pos G hd lam T x0 v hz
  have hg0_ne : g0 ≠ 0 := fun h ↦ by
    have h0 : finiteSetGreen G hd lam T x0 z v v = 0 := h
    rw [h0, Complex.zero_im] at hg0_pos
    exact lt_irrefl 0 hg0_pos
  refine eq_inv_of_mul_eq_one_right ?_
  have hgt_rel : gt = g0 - (lam : ℂ) * (t : ℂ) * g0 * gt := by linear_combination hinner
  calc ((lam : ℂ) * (t : ℂ) + g0⁻¹) * gt
      = (lam : ℂ) * (t : ℂ) * gt + g0⁻¹ * gt := add_mul _ _ _
    _ = (lam : ℂ) * (t : ℂ) * gt + g0⁻¹ * (g0 - (lam : ℂ) * (t : ℂ) * g0 * gt) := by
        nth_rw 2 [hgt_rel]
    _ = g0⁻¹ * g0 * (1 - (lam : ℂ) * (t : ℂ) * gt) + (lam : ℂ) * (t : ℂ) * gt := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hg0_ne]; ring

private lemma walk_eq_cons_of_ne {B : Type*} {G : SimpleGraph B} {a b : B} (hab : a ≠ b)
    (p : G.Walk a b) : ∃ u : B, ∃ h : G.Adj a u, ∃ q : G.Walk u b, p = .cons h q := by
  cases p with
  | nil => exact absurd rfl hab
  | cons h q => exact ⟨_, h, q, rfl⟩

/-- **Tree bridge resolvent factorization.**
On a locally finite tree `G` and any path-convex finite subset `T : Finset B`, for any distinct
vertices `n₁, n₂ : ↥T` (`n₁ ≠ n₂`) and `z.im ≠ 0`, there exist a path-convex subset `T' ⊆ T` with
`n₁.1 ∉ T'` and a neighbor `u ∈ T'` of `n₁.1` with `G.dist n₂.1 u + 1 = G.dist n₂.1 n₁.1` (and
`n₂.1 ∈ T'`) such that `G_T(z; n₂, n₁) = -G_T(z; n₁, n₁) * G_{T'}(z; n₂, u)`. -/
theorem finiteSetGreen_tree_bridge {B : Type*} {G : SimpleGraph B} [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (htree : G.IsTree)
    (lam : ℝ) {T : Finset B} (hconv : IsPathConvex G T) {n₁ n₂ : ↥T} (hne : n₁ ≠ n₂)
    {z : ℂ} (hz : z.im ≠ 0) :
    ∃ (T' : Finset B) (hsub : T' ⊆ T) (_ : n₁.1 ∉ T') (hn₂' : n₂.1 ∈ T')
      (u : B) (hu : u ∈ T'),
      IsPathConvex G T' ∧
      G.Adj n₁.1 u ∧
      G.dist n₂.1 u + 1 = G.dist n₂.1 n₁.1 ∧
      ∀ x : ↥T → ℝ,
        finiteSetGreen G hd lam T x z n₂ n₁ =
          -finiteSetGreen G hd lam T x z n₁ n₁ *
            finiteSetGreen G hd lam T' (fun w : ↥T' ↦ x ⟨w.1, hsub w.2⟩) z
              ⟨n₂.1, hn₂'⟩ ⟨u, hu⟩ := by
  have hne_val : n₁.1 ≠ n₂.1 := Subtype.coe_ne_coe.mpr hne
  let p := uniquePath G htree n₁.1 n₂.1
  have hp_eq : p = uniquePath G htree n₁.1 n₂.1 := rfl
  have hp_path : p.IsPath := uniquePath_isPath G htree n₁.1 n₂.1
  obtain ⟨u, hau, q, hp_cases⟩ := walk_eq_cons_of_ne hne_val p
  have hp_path_cons : (SimpleGraph.Walk.cons hau q).IsPath := by rwa [← hp_cases]
  have hp_eq_cons : SimpleGraph.Walk.cons hau q = uniquePath G htree n₁.1 n₂.1 := by
    rw [← hp_cases, hp_eq]
  obtain ⟨hq_path, hn₁_not_q⟩ := (SimpleGraph.Walk.cons_isPath_iff hau q).mp hp_path_cons
  have hq_eq : q = uniquePath G htree u n₂.1 := eq_uniquePath_of_isPath htree hq_path
  have hu_mem_T : u ∈ T := hconv n₁.1 n₁.2 n₂.1 n₂.2 (SimpleGraph.Walk.cons hau q)
    hp_path_cons u (List.mem_cons_of_mem _ q.start_mem_support)
  let T' : Finset B := T.filter fun w ↦ n₁.1 ∉ (uniquePath G htree w n₂.1).support
  have hsub : T' ⊆ T := Finset.filter_subset _ T
  have hn₁_not : n₁.1 ∉ T' := by
    simp only [T', Finset.mem_filter, not_and, not_not]
    intro _
    exact SimpleGraph.Walk.start_mem_support _
  have hn₂' : n₂.1 ∈ T' := by
    simp only [T', Finset.mem_filter, uniquePath_self, SimpleGraph.Walk.support_nil,
      List.mem_singleton]
    exact ⟨n₂.2, hne_val⟩
  have hu_mem : u ∈ T' := by
    simp only [T', Finset.mem_filter, ← hq_eq]
    exact ⟨hu_mem_T, hn₁_not_q⟩
  have hconv' : IsPathConvex G T' := by
    intro a ha b hb r hr w hw
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hw_T : w ∈ T := hconv a ha'.1 b hb'.1 r hr w hw
    refine Finset.mem_filter.mpr ⟨hw_T, ?_⟩
    have hr_eq : r = uniquePath G htree a b := eq_uniquePath_of_isPath htree hr
    have hn₁_not_r : n₁.1 ∉ r.support := by
      intro hn₁_r
      rw [hr_eq] at hn₁_r
      have hsub_ab := uniquePath_support_subset_walk htree
        ((uniquePath G htree a n₂.1).append (uniquePath G htree b n₂.1).reverse)
      have hmem := hsub_ab hn₁_r
      have happ := SimpleGraph.Walk.support_append (uniquePath G htree a n₂.1)
        (uniquePath G htree b n₂.1).reverse
      rw [happ, List.mem_append] at hmem
      rcases hmem with h1 | h2
      · exact ha'.2 h1
      · apply hb'.2
        have h2' := List.mem_of_mem_tail h2
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2'
    intro hn₁_w
    have hsub_wn := uniquePath_support_subset_walk htree
      ((r.dropUntil w hw).append (uniquePath G htree b n₂.1)) hn₁_w
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hsub_wn
    rcases hsub_wn with h1 | h2
    · exact hn₁_not_r (r.support_dropUntil_subset_support hw h1)
    · exact hb'.2 (List.mem_of_mem_tail h2)
  have hdist : G.dist n₂.1 u + 1 = G.dist n₂.1 n₁.1 := by
    have hlen := congrArg SimpleGraph.Walk.length hp_eq_cons
    rw [uniquePath_length_eq_dist, SimpleGraph.Walk.length_cons, hq_eq,
      uniquePath_length_eq_dist, G.dist_comm (u := n₁.1) (v := n₂.1),
      G.dist_comm (u := u) (v := n₂.1)] at hlen
    omega
  have hboundary : ∀ w ∈ T', ∀ k : B, G.Adj w k →
      (k = n₁.1 → w = u) ∧ (k ∈ T → k ≠ n₁.1 → k ∈ T') := by
    intro w hw k hwk
    have hw' := Finset.mem_filter.mp hw
    refine ⟨fun hk ↦ ?_, fun hkT hkne ↦ Finset.mem_filter.mpr ⟨hkT, ?_⟩⟩
    · subst hk
      have hcons_path :
          (SimpleGraph.Walk.cons hwk.symm (uniquePath G htree w n₂.1)).IsPath :=
        (SimpleGraph.Walk.cons_isPath_iff hwk.symm _).mpr
          ⟨uniquePath_isPath G htree w n₂.1, hw'.2⟩
      have heq_p := (eq_uniquePath_of_isPath htree hcons_path).trans hp_eq_cons.symm
      have h1 := congrArg (fun s ↦ s.getVert 1) heq_p
      simpa only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] using h1
    · intro hn₁_k
      have hmem := uniquePath_support_subset_walk htree
        (SimpleGraph.Walk.cons hwk.symm (uniquePath G htree w n₂.1)) hn₁_k
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
      exact hmem.elim (fun h ↦ hkne h.symm) hw'.2
  refine ⟨T', hsub, hn₁_not, hn₂', u, hu_mem, hconv', hau, hdist, fun x ↦ ?_⟩
  let x' : ↥T' → ℝ := fun w ↦ x ⟨w.1, hsub w.2⟩
  let φ : L2Set T := greenOp (finiteSetOp G hd lam T x) z (deltaSet T n₁)
  let ψ : L2Set T' := setRestriction T' (setInclusion T φ)
  have hψ_apply : ∀ w : ↥T', ψ w = φ ⟨w.1, hsub w.2⟩ := fun w ↦ by
    simp only [ψ, setRestriction_apply, setInclusion_apply, hsub w.2, ↓reduceDIte]
  have hresT := mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
    (isSelfAdjoint_finiteSetOp G hd lam T x) hz
  have hresT' := mem_resolventSet_of_isSelfAdjoint_of_im_ne_zero
    (isSelfAdjoint_finiteSetOp G hd lam T' x') hz
  have hφ_eq : (finiteSetOp G hd lam T x - z • 1) φ = deltaSet T n₁ :=
    sub_smul_apply_greenOp hresT _
  have hψ_op : (finiteSetOp G hd lam T' x' - z • 1) ψ = -(φ n₁) • deltaSet T' ⟨u, hu_mem⟩ := by
    ext w
    have hw_ne_n₁ : w.1 ≠ n₁.1 := fun h ↦ hn₁_not (h ▸ w.2)
    have hφ_w := congrArg (fun f : L2Set T ↦ f ⟨w.1, hsub w.2⟩) hφ_eq
    have hw_ne_sub : (⟨w.1, hsub w.2⟩ : ↥T) ≠ n₁ := fun h ↦
      hw_ne_n₁ (congrArg Subtype.val h)
    simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, finiteSetOp_apply, deltaSet_apply] at hφ_w
    rw [ite_eq_right hw_ne_sub] at hφ_w
    simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, finiteSetOp_apply, deltaSet_apply, hψ_apply]
    have hx'_eq : x' w = x ⟨w.1, hsub w.2⟩ := rfl
    rw [hx'_eq]
    have hdiff_sum :
        (∑ k ∈ G.neighborFinset w.1, if h : k ∈ T' then φ ⟨k, hsub h⟩ else 0) +
            (lam : ℂ) * (x ⟨w.1, hsub w.2⟩ : ℂ) * φ ⟨w.1, hsub w.2⟩ - z * φ ⟨w.1, hsub w.2⟩ =
          ∑ k ∈ G.neighborFinset w.1,
            ((if h : k ∈ T' then φ ⟨k, hsub h⟩ else 0) -
              (if h : k ∈ T then φ ⟨k, h⟩ else 0)) := by
      rw [Finset.sum_sub_distrib]
      linear_combination hφ_w
    rw [hdiff_sum]
    have hterm : ∀ k ∈ G.neighborFinset w.1,
        ((if h : k ∈ T' then φ ⟨k, hsub h⟩ else 0) - (if h : k ∈ T then φ ⟨k, h⟩ else 0)) =
          if k = n₁.1 then -φ n₁ else 0 := by
      intro k hk
      have hwk : G.Adj w.1 k := (G.mem_neighborFinset w.1 k).mp hk
      by_cases hk1 : k = n₁.1
      · subst hk1
        simp only [hn₁_not, ↓reduceDIte, n₁.2, zero_sub, ↓reduceIte]
      · simp only [hk1, ↓reduceIte]
        by_cases hkT : k ∈ T
        · have hkT' : k ∈ T' := (hboundary w.1 w.2 k hwk).2 hkT hk1
          simp only [hkT', hkT, ↓reduceDIte, sub_self]
        · have hkT' : k ∉ T' := fun h ↦ hkT (hsub h)
          simp only [hkT', hkT, ↓reduceDIte, sub_self]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hwu : w = ⟨u, hu_mem⟩
    · subst hwu
      have hn₁_nb : n₁.1 ∈ G.neighborFinset u := (G.mem_neighborFinset u n₁.1).mpr hau.symm
      simp only [hn₁_nb, ↓reduceIte, mul_one]
    · have hwu_val : w.1 ≠ u := fun h ↦ hwu (Subtype.ext h)
      have hn₁_not_nb : n₁.1 ∉ G.neighborFinset w.1 := fun h ↦
        hwu_val ((hboundary w.1 w.2 n₁.1 ((G.mem_neighborFinset w.1 n₁.1).mp h)).1 rfl)
      simp only [hn₁_not_nb, hwu, ↓reduceIte, mul_zero]
  have hψ_sol : ψ = -(φ n₁) • greenOp (finiteSetOp G hd lam T' x') z (deltaSet T' ⟨u, hu_mem⟩) := by
    calc ψ = greenOp (finiteSetOp G hd lam T' x') z
            ((finiteSetOp G hd lam T' x' - z • 1) ψ) := (greenOp_apply_sub_smul hresT' ψ).symm
      _ = -(φ n₁) • greenOp (finiteSetOp G hd lam T' x') z (deltaSet T' ⟨u, hu_mem⟩) := by
          rw [hψ_op, map_smul]
  have heval := congrArg (fun f : L2Set T' ↦ f ⟨n₂.1, hn₂'⟩) hψ_sol
  simp only [hψ_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, neg_mul] at heval
  have hφ1 : φ n₁ = finiteSetGreen G hd lam T x z n₁ n₁ := (inner_deltaSet_left T n₁ φ).symm
  have hφ2 : φ n₂ = finiteSetGreen G hd lam T x z n₂ n₁ := (inner_deltaSet_left T n₂ φ).symm
  have hψ2 : greenOp (finiteSetOp G hd lam T' x') z (deltaSet T' ⟨u, hu_mem⟩) ⟨n₂.1, hn₂'⟩ =
      finiteSetGreen G hd lam T' x' z ⟨n₂.1, hn₂'⟩ ⟨u, hu_mem⟩ :=
    (inner_deltaSet_left T' ⟨n₂.1, hn₂'⟩ _).symm
  rw [Subtype.eta, hφ2, hφ1, hψ2, ← neg_mul] at heval
  exact heval

end FiniteSetOperators

/-! ### Single-Site Fractional Moment Bound and High-Disorder Localization (Remark 1.2) -/

section HighDisorderLocalization

/-- **Elementary single-site fractional-moment bound.**
For any integrable nonnegative density `ρ : ℝ → ℝ` bounded above by `M_ρ` with `∫ t, ρ t = 1`,
`0 < lam`, `0 < s < 1`, and `a : ℂ` with `a.im ≠ 0`,
`∫ t, ‖((lam : ℂ) * t + a)⁻¹‖ ^ s * ρ t ≤ lam ^ (-s) * (2 * M_ρ / (1 - s) + 1)`. -/
theorem integral_norm_linear_inv_rpow_mul_le {ρ : ℝ → ℝ} {M_ρ lam s : ℝ} {a : ℂ}
    (hρ_int : Integrable ρ volume) (hρ_nonneg : ∀ t : ℝ, 0 ≤ ρ t)
    (hρ_le : ∀ t : ℝ, ρ t ≤ M_ρ) (hρ_one : ∫ t : ℝ, ρ t = 1)
    (hlam : 0 < lam) (hs0 : 0 < s) (hs1 : s < 1) (ha : a.im ≠ 0) :
    ∫ t : ℝ, ‖((lam : ℂ) * (t : ℂ) + a)⁻¹‖ ^ s * ρ t ≤
      lam ^ (-s) * (2 * M_ρ / (1 - s) + 1) := by
  have hM : 0 ≤ M_ρ := (hρ_nonneg 0).trans (hρ_le 0)
  have him_pos : 0 < |a.im| := abs_pos.mpr ha
  have hne : ∀ t : ℝ, (lam : ℂ) * (t : ℂ) + a ≠ 0 := fun t h ↦ by
    have him := congrArg Complex.im h
    rw [Complex.add_im, ← Complex.ofReal_mul, Complex.ofReal_im, zero_add, Complex.zero_im] at him
    exact ha him
  let f : ℝ → ℝ := fun t ↦ ‖((lam : ℂ) * (t : ℂ) + a)⁻¹‖ ^ s * ρ t
  have hcont_fac : Continuous fun t : ℝ ↦ ‖((lam : ℂ) * (t : ℂ) + a)⁻¹‖ ^ s :=
    ((Continuous.inv₀ ((continuous_const.mul Complex.continuous_ofReal).add continuous_const)
      hne).norm).rpow_const fun _ ↦ Or.inr hs0.le
  have hfac_bdd : ∀ t : ℝ, ‖‖((lam : ℂ) * (t : ℂ) + a)⁻¹‖ ^ s‖ ≤ |a.im|⁻¹ ^ s := fun t ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_inv]
    refine Real.rpow_le_rpow (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ him_pos ?_) hs0.le
    calc |a.im| = |((lam : ℂ) * (t : ℂ) + a).im| := by
          rw [Complex.add_im, ← Complex.ofReal_mul, Complex.ofReal_im, zero_add]
      _ ≤ ‖(lam : ℂ) * (t : ℂ) + a‖ := Complex.abs_im_le_norm _
  have hf_int : Integrable f volume :=
    hρ_int.bdd_mul hcont_fac.aestronglyMeasurable (ae_of_all _ hfac_bdd)
  let c : ℝ := -a.re / lam
  have hre_eq : ∀ t : ℝ, ((lam : ℂ) * (t : ℂ) + a).re = lam * (t - c) := fun t ↦ by
    have h1 : ((lam : ℂ) * (t : ℂ) + a).re = lam * t + a.re := by
      rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h1]
    dsimp [c]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp [hlam_ne]
    ring
  have hnorm_ge : ∀ t : ℝ, lam * |t - c| ≤ ‖(lam : ℂ) * (t : ℂ) + a‖ := fun t ↦ by
    calc lam * |t - c| = |lam * (t - c)| := by rw [abs_mul, abs_of_pos hlam]
      _ = |((lam : ℂ) * (t : ℂ) + a).re| := by rw [hre_eq]
      _ ≤ ‖(lam : ℂ) * (t : ℂ) + a‖ := Complex.abs_re_le_norm _
  let S : Set ℝ := Set.Icc (c - 1) (c + 1)
  have hsplit : ∫ t : ℝ, f t = (∫ t in S, f t) + ∫ t in Sᶜ, f t :=
    (integral_add_compl measurableSet_Icc hf_int).symm
  have hcompl_le : ∫ t in Sᶜ, f t ≤ lam ^ (-s) := by
    have hpt : ∀ t ∈ Sᶜ, f t ≤ lam ^ (-s) * ρ t := fun t ht ↦ by
      have habs : 1 ≤ |t - c| := by
        rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h1 | h2
        · exact (by linarith : 1 ≤ -(t - c)).trans (neg_le_abs _)
        · exact (by linarith : 1 ≤ t - c).trans (le_abs_self _)
      have hge : lam ≤ ‖(lam : ℂ) * (t : ℂ) + a‖ :=
        (by nlinarith : lam ≤ lam * |t - c|).trans (hnorm_ge t)
      have hrp : ‖((lam : ℂ) * (t : ℂ) + a)⁻¹‖ ^ s ≤ lam ^ (-s) := by
        rw [norm_inv, Real.rpow_neg hlam.le, ← Real.inv_rpow hlam.le]
        exact Real.rpow_le_rpow (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hlam hge) hs0.le
      exact mul_le_mul_of_nonneg_right hrp (hρ_nonneg t)
    calc ∫ t in Sᶜ, f t
        ≤ ∫ t in Sᶜ, lam ^ (-s) * ρ t :=
          setIntegral_mono_on hf_int.integrableOn (hρ_int.const_mul _).integrableOn
            measurableSet_Icc.compl hpt
      _ ≤ ∫ t : ℝ, lam ^ (-s) * ρ t :=
          setIntegral_le_integral (hρ_int.const_mul _)
            (ae_of_all _ fun t ↦ mul_nonneg (Real.rpow_nonneg hlam.le _) (hρ_nonneg t))
      _ = lam ^ (-s) := by rw [integral_const_mul, hρ_one, mul_one]
  have hIcc_le : ∫ t in S, f t ≤ lam ^ (-s) * (2 * M_ρ / (1 - s)) := by
    have hrpow_01 : ∫ u in (0 : ℝ)..1, u ^ (-s) = 1 / (1 - s) := by
      rw [integral_rpow (Or.inl (by linarith : -1 < -s)),
        Real.zero_rpow (by linarith : -s + 1 ≠ 0), Real.one_rpow, sub_zero]
      congr 1; ring
    have hint_abs : IntervalIntegrable (fun t : ℝ ↦ |t - c| ^ (-s)) volume (c - 1) (c + 1) := by
      have h1 : IntervalIntegrable (fun t : ℝ ↦ |t - c| ^ (-s)) volume (c - 1) c := by
        have heq : (fun t : ℝ ↦ (c - t) ^ (-s)) =ᵐ[volume.restrict (Set.uIoc (c - 1) c)]
            (fun t : ℝ ↦ |t - c| ^ (-s)) :=
          (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t ht ↦ by
            rw [Set.uIoc_of_le (by linarith)] at ht
            dsimp only
            rw [abs_of_nonpos (by linarith [ht.2]), neg_sub])
        have hbase : IntervalIntegrable (fun t : ℝ ↦ (c - t) ^ (-s)) volume (c - 1) c := by
          have hcomp := (intervalIntegral.intervalIntegrable_rpow'
            (a := (0 : ℝ)) (b := 1) (by linarith : -1 < -s)).comp_sub_left c
          rw [sub_zero] at hcomp
          exact hcomp.symm
        exact hbase.congr_ae heq
      have h2 : IntervalIntegrable (fun t : ℝ ↦ |t - c| ^ (-s)) volume c (c + 1) := by
        have heq : (fun t : ℝ ↦ (t - c) ^ (-s)) =ᵐ[volume.restrict (Set.uIoc c (c + 1))]
            (fun t : ℝ ↦ |t - c| ^ (-s)) :=
          (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun t ht ↦ by
            rw [Set.uIoc_of_le (by linarith)] at ht
            dsimp only
            rw [abs_of_nonneg (by linarith [ht.1])])
        have hbase : IntervalIntegrable (fun t : ℝ ↦ (t - c) ^ (-s)) volume c (c + 1) := by
          have hcomp := (intervalIntegral.intervalIntegrable_rpow'
            (a := (0 : ℝ)) (b := 1) (by linarith : -1 < -s)).comp_sub_right c
          simpa [zero_add, add_comm 1 c] using hcomp
        exact hbase.congr_ae heq
      exact h1.trans h2
    have hval_abs : ∫ t in (c - 1)..(c + 1), |t - c| ^ (-s) = 2 / (1 - s) := by
      have h1 : IntervalIntegrable (fun t : ℝ ↦ |t - c| ^ (-s)) volume (c - 1) c :=
        hint_abs.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (by linarith)]; exact
          ⟨by linarith, by linarith⟩))
      have h2 : IntervalIntegrable (fun t : ℝ ↦ |t - c| ^ (-s)) volume c (c + 1) :=
        hint_abs.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le (by linarith)]; exact
          ⟨by linarith, by linarith⟩))
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hleft : ∫ t in (c - 1)..c, |t - c| ^ (-s) = 1 / (1 - s) := by
        have heq : ∫ t in (c - 1)..c, |t - c| ^ (-s) = ∫ t in (c - 1)..c, (c - t) ^ (-s) :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [Set.uIcc_of_le (by linarith)] at ht
            rw [abs_of_nonpos (by linarith [ht.2]), neg_sub]
        rw [heq, intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-s)) c, sub_self,
          show c - (c - 1) = 1 by ring, hrpow_01]
      have hright : ∫ t in c..(c + 1), |t - c| ^ (-s) = 1 / (1 - s) := by
        have heq : ∫ t in c..(c + 1), |t - c| ^ (-s) = ∫ t in c..(c + 1), (t - c) ^ (-s) :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [Set.uIcc_of_le (by linarith)] at ht
            rw [abs_of_nonneg (by linarith [ht.1])]
        rw [heq, intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (-s)) c, sub_self,
          show c + 1 - c = 1 by ring, hrpow_01]
      rw [hleft, hright]; ring
    have hae_ne : ∀ᵐ t ∂(volume.restrict (Set.Ioc (c - 1) (c + 1))), t ≠ c :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton c))
    have hae_le : f ≤ᵐ[volume.restrict (Set.Ioc (c - 1) (c + 1))]
        fun t ↦ lam ^ (-s) * M_ρ * |t - c| ^ (-s) := by
      filter_upwards [hae_ne] with t htc
      have habs_pos : 0 < |t - c| := abs_pos.mpr (sub_ne_zero.mpr htc)
      have hrp : ‖((lam : ℂ) * (t : ℂ) + a)⁻¹‖ ^ s ≤ lam ^ (-s) * |t - c| ^ (-s) := by
        rw [norm_inv]
        calc ‖(lam : ℂ) * (t : ℂ) + a‖⁻¹ ^ s
            ≤ (lam * |t - c|)⁻¹ ^ s :=
              Real.rpow_le_rpow (inv_nonneg.mpr (norm_nonneg _))
                (inv_anti₀ (mul_pos hlam habs_pos) (hnorm_ge t)) hs0.le
          _ = lam ^ (-s) * |t - c| ^ (-s) := by
              rw [mul_inv, Real.mul_rpow (inv_nonneg.mpr hlam.le) (inv_nonneg.mpr habs_pos.le),
                Real.inv_rpow hlam.le, Real.inv_rpow habs_pos.le,
                ← Real.rpow_neg hlam.le, ← Real.rpow_neg habs_pos.le]
      calc f t ≤ (lam ^ (-s) * |t - c| ^ (-s)) * M_ρ :=
            mul_le_mul hrp (hρ_le t) (hρ_nonneg t) (by positivity)
        _ = lam ^ (-s) * M_ρ * |t - c| ^ (-s) := by ring
    have hrhs_int : IntegrableOn (fun t ↦ lam ^ (-s) * M_ρ * |t - c| ^ (-s))
        (Set.Ioc (c - 1) (c + 1)) volume := by
      have h := hint_abs.const_mul (lam ^ (-s) * M_ρ)
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at h
    calc ∫ t in S, f t = ∫ t in Set.Ioc (c - 1) (c + 1), f t := integral_Icc_eq_integral_Ioc
      _ ≤ ∫ t in Set.Ioc (c - 1) (c + 1), lam ^ (-s) * M_ρ * |t - c| ^ (-s) :=
          integral_mono_ae hf_int.integrableOn hrhs_int hae_le
      _ = (lam ^ (-s) * M_ρ) * ∫ t in (c - 1)..(c + 1), |t - c| ^ (-s) := by
          rw [← intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_const_mul]
      _ = lam ^ (-s) * (2 * M_ρ / (1 - s)) := by rw [hval_abs]; ring
  calc ∫ t : ℝ, f t = (∫ t in S, f t) + ∫ t in Sᶜ, f t := hsplit
    _ ≤ lam ^ (-s) * (2 * M_ρ / (1 - s)) + lam ^ (-s) := add_le_add hIcc_le hcompl_le
    _ = lam ^ (-s) * (2 * M_ρ / (1 - s) + 1) := by ring

private lemma integrable_and_integral_pi_update {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (v : ι) {F : (ι → ℝ) → E}
    (hF : Integrable F (Measure.pi ν)) :
    Integrable (fun x ↦ ∫ t, F (Function.update x v t) ∂(ν v)) (Measure.pi ν) ∧
      ∫ x, F x ∂(Measure.pi ν) =
        ∫ x, (∫ t, F (Function.update x v t) ∂(ν v)) ∂(Measure.pi ν) := by
  have mp := TauCeti.measurePreserving_update_prod_pi ν v
  have hf_prod : Integrable (fun q : (ι → ℝ) × ℝ ↦ F (Function.update q.1 v q.2))
      ((Measure.pi ν).prod (ν v)) :=
    mp.integrable_comp_of_integrable hF
  refine ⟨hf_prod.integral_prod_left, ?_⟩
  have hmap : ∫ x, F x ∂(Measure.pi ν) =
      ∫ q : (ι → ℝ) × ℝ, F (Function.update q.1 v q.2) ∂((Measure.pi ν).prod (ν v)) := by
    nth_rw 1 [← mp.map_eq]
    exact integral_map mp.measurable.aemeasurable (mp.map_eq.symm ▸ hF.aestronglyMeasurable)
  rw [hmap, integral_prod _ hf_prod]

private lemma tsupport_iteratedDeriv_subset {g : ℝ → ℝ} :
    ∀ k : ℕ, tsupport (iteratedDeriv k g) ⊆ tsupport g
  | 0 => by simp [iteratedDeriv_zero]
  | k + 1 => by
    rw [iteratedDeriv_succ]
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)).trans
      (tsupport_iteratedDeriv_subset k)
    by_contra hnot
    exact hx ((notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq.trans (by simp))

private lemma exists_uniform_admissible_density_bound {g : ℝ → ℝ} {m : ℕ}
    (hg_smooth : ContDiff ℝ m g) (hg_supp : HasCompactSupport g)
    (hg_nonneg : ∀ x : ℝ, 0 ≤ g x) (hg_int : ∫ x : ℝ, g x = 1) :
    ∃ M_max ≥ 1, ∀ {B : Type*} (origin : B) {R₀ : ℝ}, 1 ≤ R₀ →
      ∀ (μs : B → Measure ℝ) [∀ v, IsProbabilityMeasure (μs v)],
        IsAdmissibleReplacementMeasure (densityMeasure g) g m origin R₀ μs →
        ∀ v : B, ∃ ρ : ℝ → ℝ,
          μs v = densityMeasure ρ ∧ Measurable ρ ∧ Integrable ρ volume ∧
          (∀ t : ℝ, 0 ≤ ρ t) ∧ (∀ t : ℝ, ρ t ≤ M_max) ∧ ∫ t : ℝ, ρ t = 1 := by
  have hg_integrable : Integrable g volume :=
    hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp
  obtain ⟨M₀, hM₀⟩ := hg_supp.exists_bound_of_continuous hg_smooth.continuous
  have hex_k : ∀ k : ℕ, ∃ Bk : ℝ, 0 ≤ Bk ∧
      (k ≤ m → ∀ t : ℝ, normalizedDensity (fun x ↦ |iteratedDeriv k g x|) t ≤ Bk) := fun k ↦ by
    by_cases hkm : k ≤ m
    · have hcont : Continuous (fun x ↦ |iteratedDeriv k g x|) :=
        (hg_smooth.continuous_iteratedDeriv k (by exact_mod_cast hkm)).abs
      have hsupp : HasCompactSupport (fun x ↦ |iteratedDeriv k g x|) := by
        refine HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun x hx ↦ ?_
        exact tsupport_iteratedDeriv_subset k (subset_tsupport _ (by simpa using hx))
      have hnd_cont : Continuous (normalizedDensity (fun x ↦ |iteratedDeriv k g x|)) := by
        have hfn : normalizedDensity (fun x ↦ |iteratedDeriv k g x|) =
            fun x ↦ |iteratedDeriv k g x| * (∫ u : ℝ, |iteratedDeriv k g u|)⁻¹ :=
          funext fun x ↦ by rw [normalizedDensity_def, div_eq_mul_inv]
        rw [hfn]
        exact hcont.mul continuous_const
      have hnd_supp : HasCompactSupport (normalizedDensity (fun x ↦ |iteratedDeriv k g x|)) := by
        refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ ?_
        refine subset_tsupport _ ?_
        intro hzero
        exact hx (by simp [normalizedDensity_def, hzero])
      obtain ⟨B₀, hB₀⟩ := hnd_supp.exists_bound_of_continuous hnd_cont
      exact ⟨max B₀ 0, le_max_right _ _, fun _ t ↦
        (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hB₀ t).trans (le_max_left _ _))⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hkm⟩
  choose Bk hBk_nn hBk_le using hex_k
  let M_max : ℝ := max (max M₀ 1) (∑ k ∈ Finset.Icc 1 m, Bk k)
  have hM1 : 1 ≤ M_max := (le_max_right M₀ 1).trans (le_max_left _ _)
  refine ⟨M_max, hM1, fun {B} origin {R₀} hR₀ μs _ hadm v ↦ ?_⟩
  rw [isAdmissibleReplacementMeasure_def] at hadm
  rcases hadm.2 v with hmu | ⟨_, hbump⟩ | ⟨k, hk, hderiv⟩
  · refine ⟨g, hmu, hg_smooth.continuous.measurable, hg_integrable, hg_nonneg, fun t ↦ ?_, hg_int⟩
    exact (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸ hM₀ t).trans ((le_max_left M₀ 1).trans (le_max_left _ _)))
  · let ρ := normalizedDensity (smoothBump R₀)
    have hb_int : Integrable (smoothBump R₀) volume :=
      (contDiff_smoothBump R₀).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_smoothBump R₀)
    have hb_ge_two : 2 ≤ ∫ t : ℝ, smoothBump R₀ t := by
      have hset : ∫ t in Set.Icc (-1 : ℝ) 1, smoothBump R₀ t ≤ ∫ t : ℝ, smoothBump R₀ t :=
        setIntegral_le_integral hb_int (ae_of_all _ (smoothBump_nonneg R₀))
      have hval : ∫ t in Set.Icc (-1 : ℝ) 1, smoothBump R₀ t = 2 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
        have heq : ∫ t in (-1 : ℝ)..1, smoothBump R₀ t = ∫ _t in (-1 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [Set.uIcc_of_le (by norm_num)] at ht
            exact smoothBump_eq_one_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [heq, intervalIntegral.integral_const, smul_eq_mul]
        norm_num
      linarith
    have hb_pos : 0 < ∫ t : ℝ, smoothBump R₀ t := by linarith
    have hρ_fn : ρ = fun t ↦ smoothBump R₀ t * (∫ u : ℝ, smoothBump R₀ u)⁻¹ :=
      funext fun t ↦ by dsimp only [ρ]; rw [normalizedDensity_def, div_eq_mul_inv]
    refine ⟨ρ, hbump, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hρ_fn]; exact ((contDiff_smoothBump R₀).continuous.mul continuous_const).measurable
    · rw [hρ_fn]; exact hb_int.mul_const _
    · intro t; dsimp only [ρ]; rw [normalizedDensity_def]
      exact div_nonneg (smoothBump_nonneg R₀ t) hb_pos.le
    · intro t
      dsimp only [ρ]
      rw [normalizedDensity_def]
      calc smoothBump R₀ t / ∫ u : ℝ, smoothBump R₀ u
          ≤ 1 / 2 := div_le_div₀ zero_le_one (smoothBump_le_one R₀ t) zero_lt_two hb_ge_two
        _ ≤ 1 := by norm_num
        _ ≤ M_max := hM1
    · rw [hρ_fn, integral_mul_const, mul_inv_cancel₀ hb_pos.ne']
  · have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    let fk : ℝ → ℝ := fun x ↦ |iteratedDeriv k g x|
    have hfk_cont : Continuous fk :=
      (hg_smooth.continuous_iteratedDeriv k (by exact_mod_cast hkm)).abs
    have hfk_supp : HasCompactSupport fk := by
      refine HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun x hx ↦ ?_
      exact tsupport_iteratedDeriv_subset k (subset_tsupport _ (by simpa [fk] using hx))
    have hfk_int : Integrable fk volume := hfk_cont.integrable_of_hasCompactSupport hfk_supp
    have hfk_pos : 0 < ∫ x : ℝ, fk x := by
      have hnn : 0 ≤ ∫ x : ℝ, fk x := integral_nonneg fun x ↦ abs_nonneg _
      refine lt_of_le_of_ne hnn fun hzero ↦ ?_
      have hprob : μs v Set.univ = 1 := measure_univ
      rw [hderiv, densityMeasure_def, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at hprob
      have hfn0 : ∀ x, ENNReal.ofReal (normalizedDensity fk x) = 0 := fun x ↦ by
        rw [normalizedDensity_def, ← hzero, div_zero, ENNReal.ofReal_zero]
      have hlint : (∫⁻ x, ENNReal.ofReal (normalizedDensity fk x)) = 0 := by
        simp [hfn0]
      rw [hlint] at hprob
      exact zero_ne_one hprob
    let ρ := normalizedDensity fk
    have hρ_fn : ρ = fun t ↦ fk t * (∫ u : ℝ, fk u)⁻¹ :=
      funext fun t ↦ by dsimp only [ρ]; rw [normalizedDensity_def, div_eq_mul_inv]
    refine ⟨ρ, hderiv, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hρ_fn]; exact (hfk_cont.mul continuous_const).measurable
    · rw [hρ_fn]; exact hfk_int.mul_const _
    · intro t
      dsimp only [ρ]
      rw [normalizedDensity_def]
      exact div_nonneg (abs_nonneg _) hfk_pos.le
    · intro t
      exact (hBk_le k hkm t).trans ((Finset.single_le_sum (fun j _ ↦ hBk_nn j) hk).trans
        (le_max_right _ _))
    · rw [hρ_fn, integral_mul_const, mul_inv_cancel₀ hfk_pos.ne']

private lemma exists_high_disorder_threshold {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} {origin : B} (hB : IsBetheLattice G K origin)
    {g : ℝ → ℝ} {m p : ℕ} (hg_smooth : ContDiff ℝ m g) (hg_supp : HasCompactSupport g)
    (hg_nonneg : ∀ x : ℝ, 0 ≤ g x) (hg_int : ∫ x : ℝ, g x = 1)
    (hp1 : 1 ≤ p) (hpm : p ≤ m) {s ξ_s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hξ : 2 * Real.log ((K : ℝ) + 1) * (3 + (p : ℝ)) < ξ_s) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∀ {a b : ℝ}, a < b →
      let _ : IsProbabilityMeasure (densityMeasure g) :=
        isProbabilityMeasure_densityMeasure
          (hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp) hg_nonneg hg_int
      AndersonLocalizationHypothesis G hB.isRegular origin lam (densityMeasure g) g m p
        a b s 1 ξ_s := by
  obtain ⟨M_max, _, hadm_bound⟩ :=
    exists_uniform_admissible_density_bound hg_smooth hg_supp hg_nonneg hg_int
  let K₀ : ℝ := 2 * M_max / (1 - s) + 1
  have hK₀_pos : 0 < K₀ := by
    dsimp [K₀]
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    positivity
  have hK1 : 1 ≤ K := one_le_of_isBetheLattice hB
  let lam₀ : ℝ := (K₀ * Real.exp ξ_s) ^ s⁻¹
  have hlam₀_pos : 0 < lam₀ := Real.rpow_pos_of_pos (mul_pos hK₀_pos (Real.exp_pos _)) _
  refine ⟨lam₀, hlam₀_pos, fun lam hlam {a b} hab ↦ ?_⟩
  have hlam_pos : 0 < lam := hlam₀_pos.trans_le hlam
  have _ : IsProbabilityMeasure (densityMeasure g) :=
    isProbabilityMeasure_densityMeasure
      (hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp) hg_nonneg hg_int
  have hξ_pos : 0 < ξ_s := by
    have hlog_pos : 0 < Real.log ((K : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast Nat.succ_lt_succ hK1)
    have hp_pos : (0 : ℝ) < 3 + (p : ℝ) := by positivity
    exact (mul_pos (mul_pos zero_lt_two hlog_pos) hp_pos).trans hξ
  have hC₀_le_exp : K₀ * lam ^ (-s) ≤ Real.exp (-ξ_s) := by
    have hpow_le : K₀ * Real.exp ξ_s ≤ lam ^ s := by
      calc K₀ * Real.exp ξ_s
          = ((K₀ * Real.exp ξ_s) ^ s⁻¹) ^ s := by
            rw [← Real.rpow_mul (mul_pos hK₀_pos (Real.exp_pos _)).le,
              inv_mul_cancel₀ hs0.ne', Real.rpow_one]
        _ ≤ lam ^ s := Real.rpow_le_rpow hlam₀_pos.le hlam hs0.le
    calc K₀ * lam ^ (-s)
        = (K₀ * Real.exp ξ_s) * (lam ^ (-s) * Real.exp (-ξ_s)) := by
          rw [mul_assoc, ← mul_assoc (Real.exp ξ_s), mul_comm (Real.exp ξ_s) (lam ^ (-s)),
            mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ lam ^ s * (lam ^ (-s) * Real.exp (-ξ_s)) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = Real.exp (-ξ_s) := by
          rw [← mul_assoc, ← Real.rpow_add hlam_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  refine
    { contDiff_density := hg_smooth
      compactSupport_density := hg_supp
      nonneg_density := hg_nonneg
      mu_eq := rfl
      interval_lt := hab
      s_pos := hs0
      s_lt_one := hs1
      Cs_pos := zero_lt_one
      one_le_p := hp1
      p_le_m := hpm
      xi_gt := hξ
      localization_bound := ?_ }
  intro R₀ hR₀ _ μs _ hadm z _ hzim n₁ n₂ L _
  have hsingle : ∀ (v : B) {w : ℂ}, w.im ≠ 0 →
      ∫ t : ℝ, ‖((lam : ℂ) * (t : ℂ) + w)⁻¹‖ ^ s ∂(μs v) ≤ K₀ * lam ^ (-s) := by
    intro v w hw
    obtain ⟨ρ, hμv, hρ_meas, hρ_int, hρ_nn, hρ_le, hρ_one⟩ := hadm_bound origin hR₀ μs hadm v
    rw [hμv, integral_densityMeasure hρ_meas hρ_nn]
    simpa only [smul_eq_mul, mul_comm (ρ _), mul_comm (lam ^ (-s)) _] using
      integral_norm_linear_inv_rpow_mul_le hρ_int hρ_nn hρ_le hρ_one hlam_pos hs0 hs1 hw
  have htree_ind : ∀ (d : ℕ) (T : Finset B), IsPathConvex G T →
      ∀ m₁ m₂ : ↥T, G.dist m₁.1 m₂.1 = d →
        ∫ ω, ‖finiteSetGreen G hB.isRegular lam T (T.restrict ω) z m₁ m₂‖ ^ s
          ∂(Measure.infinitePi μs) ≤ (K₀ * lam ^ (-s)) ^ (d + 1) := by
    intro d
    induction d with
    | zero =>
      intro T _ m₁ m₂ hd0
      have hm_eq : m₁ = m₂ := Subtype.ext
        ((G.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
          (not_not.mpr (hB.isTree.connected m₁.1 m₂.1)))
      subst hm_eq
      let F : (↥T → ℝ) → ℝ := fun x ↦ ‖finiteSetGreen G hB.isRegular lam T x z m₁ m₁‖ ^ s
      have hF_cont : Continuous F :=
        ((continuous_finiteSetGreen G hB.isRegular lam T hzim.ne' m₁ m₁).norm).rpow_const
          fun _ ↦ Or.inr hs0.le
      have hF_bdd : ∀ x : ↥T → ℝ, ‖F x‖ ≤ |z.im|⁻¹ ^ s := fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _)
          (norm_finiteSetGreen_le G hB.isRegular lam T x hzim.ne' m₁ m₁) hs0.le
      rw [integral_comp_restrict_infinitePi T μs hF_cont.aestronglyMeasurable,
        finiteBallMeasure_def]
      have hF_int : Integrable F (Measure.pi fun i : ↥T ↦ μs i.1) :=
        Integrable.of_bound hF_cont.aestronglyMeasurable (|z.im|⁻¹ ^ s) (ae_of_all _ hF_bdd)
      obtain ⟨hg_int, hpi_eq⟩ := integrable_and_integral_pi_update (fun i : ↥T ↦ μs i.1) m₁ hF_int
      rw [hpi_eq, pow_one]
      have hinner_le : ∀ x : ↥T → ℝ,
          ∫ t, F (Function.update x m₁ t) ∂(μs m₁.1) ≤ K₀ * lam ^ (-s) := fun x ↦ by
        have him_lt := im_inv_finiteSetGreen_diag_lt_zero G hB.isRegular lam T
          (Function.update x m₁ 0) m₁ hzim
        have heq_fn : (fun t : ℝ ↦ F (Function.update x m₁ t)) =
            fun t : ℝ ↦ ‖((lam : ℂ) * (t : ℂ) +
              (finiteSetGreen G hB.isRegular lam T (Function.update x m₁ 0) z m₁ m₁)⁻¹)⁻¹‖ ^ s := by
          ext t
          dsimp [F]
          rw [finiteSetGreen_update_diag_eq G hB.isRegular lam T x m₁ t hzim]
        rw [heq_fn]
        exact hsingle m₁.1 him_lt.ne
      calc ∫ x, (∫ t, F (Function.update x m₁ t) ∂(μs m₁.1)) ∂(Measure.pi fun i : ↥T ↦ μs i.1)
          ≤ ∫ _x, (K₀ * lam ^ (-s)) ∂(Measure.pi fun i : ↥T ↦ μs i.1) :=
            integral_mono hg_int (integrable_const _) hinner_le
        _ = K₀ * lam ^ (-s) := by simp
    | succ d ih =>
      intro T hconv m₁ m₂ hd_succ
      have hne : m₂ ≠ m₁ := fun h ↦ by
        have h0 : G.dist m₁.1 m₂.1 = 0 := by rw [h, G.dist_self]
        omega
      obtain ⟨T', hsub, hm₂_not, hm₁', u, hu, hconv', _, hdist_u, hbridge⟩ :=
        finiteSetGreen_tree_bridge hB.isRegular hB.isTree lam hconv hne hzim.ne'
      have hdu : G.dist m₁.1 u = d := by omega
      let F : (↥T → ℝ) → ℝ := fun x ↦ ‖finiteSetGreen G hB.isRegular lam T x z m₁ m₂‖ ^ s
      let G_sub : (↥T' → ℝ) → ℝ := fun y ↦
        ‖finiteSetGreen G hB.isRegular lam T' y z ⟨m₁.1, hm₁'⟩ ⟨u, hu⟩‖ ^ s
      have hF_cont : Continuous F :=
        ((continuous_finiteSetGreen G hB.isRegular lam T hzim.ne' m₁ m₂).norm).rpow_const
          fun _ ↦ Or.inr hs0.le
      have hG_cont : Continuous G_sub :=
        ((continuous_finiteSetGreen G hB.isRegular lam T' hzim.ne' ⟨m₁.1, hm₁'⟩ ⟨u, hu⟩).norm
          ).rpow_const fun _ ↦ Or.inr hs0.le
      have hF_bdd : ∀ x : ↥T → ℝ, ‖F x‖ ≤ |z.im|⁻¹ ^ s := fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _)
          (norm_finiteSetGreen_le G hB.isRegular lam T x hzim.ne' m₁ m₂) hs0.le
      have hG_bdd : ∀ y : ↥T' → ℝ, ‖G_sub y‖ ≤ |z.im|⁻¹ ^ s := fun y ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _)
          (norm_finiteSetGreen_le G hB.isRegular lam T' y hzim.ne' ⟨m₁.1, hm₁'⟩ ⟨u, hu⟩) hs0.le
      rw [integral_comp_restrict_infinitePi T μs hF_cont.aestronglyMeasurable,
        finiteBallMeasure_def]
      have hF_int : Integrable F (Measure.pi fun i : ↥T ↦ μs i.1) :=
        Integrable.of_bound hF_cont.aestronglyMeasurable (|z.im|⁻¹ ^ s) (ae_of_all _ hF_bdd)
      obtain ⟨hg_int, hpi_eq⟩ := integrable_and_integral_pi_update (fun i : ↥T ↦ μs i.1) m₂ hF_int
      rw [hpi_eq]
      let res : (↥T → ℝ) → (↥T' → ℝ) := fun x w ↦ x ⟨w.1, hsub w.2⟩
      have hres_cont : Continuous res :=
        continuous_pi fun w ↦ continuous_apply (⟨w.1, hsub w.2⟩ : ↥T)
      have hinner_le : ∀ x : ↥T → ℝ,
          ∫ t, F (Function.update x m₂ t) ∂(μs m₂.1) ≤
            (K₀ * lam ^ (-s)) * G_sub (res x) := fun x ↦ by
        have hrest_indep : ∀ t : ℝ, res (Function.update x m₂ t) = res x := fun t ↦ by
          ext w
          have hw_ne : (⟨w.1, hsub w.2⟩ : ↥T) ≠ m₂ := fun h ↦
            hm₂_not (congrArg Subtype.val h ▸ w.2)
          simp [res, hw_ne]
        have hfn_eq : (fun t : ℝ ↦ F (Function.update x m₂ t)) =
            fun t : ℝ ↦ ‖((lam : ℂ) * (t : ℂ) +
              (finiteSetGreen G hB.isRegular lam T (Function.update x m₂ 0) z m₂ m₂)⁻¹)⁻¹‖ ^ s *
              G_sub (res x) := by
          ext t
          dsimp [F, G_sub, res]
          rw [hbridge (Function.update x m₂ t), norm_mul, norm_neg,
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
            finiteSetGreen_update_diag_eq G hB.isRegular lam T x m₂ t hzim]
          have h1 := hrest_indep t
          dsimp [res] at h1
          rw [h1]
        rw [hfn_eq, integral_mul_const]
        have him_lt := im_inv_finiteSetGreen_diag_lt_zero G hB.isRegular lam T
          (Function.update x m₂ 0) m₂ hzim
        exact mul_le_mul_of_nonneg_right (hsingle m₂.1 him_lt.ne)
          (Real.rpow_nonneg (norm_nonneg _) _)
      have hrhs_cont : Continuous (fun x : ↥T → ℝ ↦
          (K₀ * lam ^ (-s)) * G_sub (res x)) :=
        continuous_const.mul (hG_cont.comp hres_cont)
      have hrhs_int : Integrable (fun x : ↥T → ℝ ↦
          (K₀ * lam ^ (-s)) * G_sub (res x))
          (Measure.pi fun i : ↥T ↦ μs i.1) :=
        Integrable.of_bound hrhs_cont.aestronglyMeasurable
          ((K₀ * lam ^ (-s)) * |z.im|⁻¹ ^ s) (ae_of_all _ fun x ↦ by
            rw [norm_mul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hG_bdd _) (by positivity))
      have hmarg : ∫ x : ↥T → ℝ, G_sub (res x)
          ∂(Measure.pi fun i : ↥T ↦ μs i.1) =
          ∫ ω, G_sub (T'.restrict ω) ∂(Measure.infinitePi μs) := by
        have hL := integral_comp_restrict_infinitePi T μs
          (hG_cont.comp hres_cont).aestronglyMeasurable
        rw [finiteBallMeasure_def] at hL
        have hR : ∫ ω, G_sub (T'.restrict ω) ∂(Measure.infinitePi μs) =
            ∫ ω, (G_sub ∘ res) (T.restrict ω) ∂(Measure.infinitePi μs) := rfl
        rw [hR, hL]
        rfl
      calc ∫ x, (∫ t, F (Function.update x m₂ t) ∂(μs m₂.1)) ∂(Measure.pi fun i : ↥T ↦ μs i.1)
          ≤ ∫ x, (K₀ * lam ^ (-s)) * G_sub (res x)
              ∂(Measure.pi fun i : ↥T ↦ μs i.1) := integral_mono hg_int hrhs_int hinner_le
        _ = (K₀ * lam ^ (-s)) * ∫ ω, G_sub (T'.restrict ω) ∂(Measure.infinitePi μs) := by
            rw [integral_const_mul, hmarg]
        _ ≤ (K₀ * lam ^ (-s)) * (K₀ * lam ^ (-s)) ^ (d + 1) :=
            mul_le_mul_of_nonneg_left (ih T' hconv' ⟨m₁.1, hm₁'⟩ ⟨u, hu⟩ hdu) (by positivity)
        _ = (K₀ * lam ^ (-s)) ^ (d + 2) := (pow_succ' _ (d + 1)).symm
  by_cases h₁ : n₁ ∈ ballVertices G origin L
  · by_cases h₂ : n₂ ∈ ballVertices G origin L
    · have heq_fn : (fun ω ↦ ‖finiteGreen G hB.isRegular origin lam L ω z n₁ n₂‖ ^ s) =
          fun ω ↦ ‖finiteSetGreen G hB.isRegular lam (ballVertices G origin L)
            ((ballVertices G origin L).restrict ω) z ⟨n₁, h₁⟩ ⟨n₂, h₂⟩‖ ^ s := by
        ext ω
        rw [finiteGreen_eq_finiteSetGreen G hB.isRegular origin lam L ω z h₁ h₂]
      rw [heq_fn]
      have hle := htree_ind (G.dist n₁ n₂) (ballVertices G origin L)
        (isPathConvex_ballVertices hB.isTree origin L) ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ rfl
      refine hle.trans ?_
      calc (K₀ * lam ^ (-s)) ^ (G.dist n₁ n₂ + 1)
          ≤ (Real.exp (-ξ_s)) ^ (G.dist n₁ n₂ + 1) :=
            pow_le_pow_left₀ (by positivity) hC₀_le_exp _
        _ = (Real.exp (-ξ_s)) ^ G.dist n₁ n₂ * Real.exp (-ξ_s) := pow_succ _ _
        _ ≤ (Real.exp (-ξ_s)) ^ G.dist n₁ n₂ * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (by positivity)
        _ = 1 * Real.exp (-ξ_s * (G.dist n₁ n₂ : ℝ)) := by
            rw [mul_one, one_mul, ← Real.exp_nat_mul, mul_comm (G.dist n₁ n₂ : ℝ) (-ξ_s)]
    · have hzero : (fun ω : andersonSpace B ↦
          ‖finiteGreen G hB.isRegular origin lam L ω z n₁ n₂‖ ^ s) = 0 := by
        ext ω
        rw [finiteGreen_eq_zero_of_notMem_right G hB.isRegular origin lam L ω z n₁ h₂,
          norm_zero, Real.zero_rpow hs0.ne']
        rfl
      rw [hzero, Pi.zero_def, integral_zero]
      positivity
  · have hzero : (fun ω : andersonSpace B ↦
        ‖finiteGreen G hB.isRegular origin lam L ω z n₁ n₂‖ ^ s) = 0 := by
      ext ω
      rw [finiteGreen_eq_zero_of_notMem_left G hB.isRegular origin lam L ω z h₁ n₂,
        norm_zero, Real.zero_rpow hs0.ne']
      rfl
    rw [hzero, Pi.zero_def, integral_zero]
    positivity

/-- **Remark 1.2 (High-disorder proof of Hypothesis 1.1 on every Bethe lattice).**
For any Bethe lattice `G` of connectivity `K`, any compactly supported nonnegative probability
density $g \in C^m_c(\mathbb{R})$, any $1 \le p \le m$, any $a < b$, any $0 < s < 1$, and any
target decay rate $\xi_s > 2 \ln(K + 1)(3 + p)$, there exists $\lambda_0 > 0$ such that
`AndersonLocalizationHypothesis` holds with $C_s = 1$ for all $\lambda \ge \lambda_0$. -/
theorem andersonLocalizationHypothesis_of_high_disorder {B : Type*} (G : SimpleGraph B)
    [DecidableEq B] [G.LocallyFinite] {K : ℕ} {origin : B} (hB : IsBetheLattice G K origin)
    {g : ℝ → ℝ} {m p : ℕ} (hg_smooth : ContDiff ℝ m g) (hg_supp : HasCompactSupport g)
    (hg_nonneg : ∀ x : ℝ, 0 ≤ g x) (hg_int : ∫ x : ℝ, g x = 1)
    (hp1 : 1 ≤ p) (hpm : p ≤ m) {a b : ℝ} (hab : a < b) {s ξ_s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hξ : 2 * Real.log ((K : ℝ) + 1) * (3 + (p : ℝ)) < ξ_s) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀,
      let _ : IsProbabilityMeasure (densityMeasure g) :=
        isProbabilityMeasure_densityMeasure
          (hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp) hg_nonneg hg_int
      AndersonLocalizationHypothesis G hB.isRegular origin lam (densityMeasure g) g m p
        a b s 1 ξ_s := by
  obtain ⟨lam₀, hlam₀, h⟩ := exists_high_disorder_threshold G hB hg_smooth hg_supp hg_nonneg
    hg_int hp1 hpm hs0 hs1 hξ
  exact ⟨lam₀, hlam₀, fun lam hlam ↦ h lam hlam hab⟩

end HighDisorderLocalization

/-! ### Concrete Non-Vacuity and Non-Constancy of IDS on `SimpleGraph.regularTree` -/

section NonVacuity

/-- When `|x| ≤ R₀` holds `μ`-a.e. (`0 ≤ R₀`), the integrated density of states vanishes at `-R`
and equals `1` at `R` for every `R > (K + 1) + |lam| * R₀`. -/
theorem ids_neg_eq_zero_and_ids_pos_eq_one {B : Type*} (G : SimpleGraph B) [DecidableEq B]
    [G.LocallyFinite] {K : ℕ} (hd : G.IsRegularOfDegree (K + 1)) (hconn : G.Connected)
    (origin : B) (lam : ℝ) {μ : Measure ℝ} [IsProbabilityMeasure μ] {R₀ R : ℝ}
    (hR₀ : 0 ≤ R₀) (hsupp : ∀ᵐ x ∂μ, |x| ≤ R₀)
    (hR : (K : ℝ) + 1 + |lam| * R₀ < R) :
    ids G hd origin lam μ (-R) = 0 ∧ ids G hd origin lam μ R = 1 := by
  have := countable_of_connected_locallyFinite G hconn
  let M : ℝ := (K : ℝ) + 1 + |lam| * R₀
  have hae := ae_forall_abs_le_andersonMeasure (B := B) hsupp
  constructor
  · rw [ids_eq_integral G hd hconn origin lam μ (-R)]
    refine integral_eq_zero_of_ae (hae.mono fun ω hω ↦ ?_)
    have hbdd : ∃ R' : ℝ, ∀ n : B, |ω n| ≤ R' := ⟨R₀, hω⟩
    have hcompl := Dynamics.realSpectralPVM_diag_compl_Icc_eq_zero
      (isSelfAdjoint_andersonOp G hd lam ω hbdd)
      (norm_andersonOp_le G hd lam ω hbdd hR₀ hω) (delta B origin)
    have hsub : Set.Iic (-R) ⊆ (Set.Icc (-M) M)ᶜ := fun x hx ↦ by
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
      left
      change x ≤ -R at hx
      linarith
    have h0 : spectralMeasureFull G hd origin lam ω (Set.Iic (-R)) = 0 := by
      rw [spectralMeasureFull_eq_of_bounded G hd origin lam ω hbdd]
      exact le_antisymm ((measure_mono hsub).trans (le_of_eq hcompl)) bot_le
    simp [Measure.real, h0]
  · rw [ids_eq_integral G hd hconn origin lam μ R]
    have hae1 : (fun ω ↦ (spectralMeasureFull G hd origin lam ω).real (Set.Iic R)) =ᵐ[
        andersonMeasure B μ] fun _ ↦ (1 : ℝ) := hae.mono fun ω hω ↦ by
      have hbdd : ∃ R' : ℝ, ∀ n : B, |ω n| ≤ R' := ⟨R₀, hω⟩
      have hcompl := Dynamics.realSpectralPVM_diag_compl_Icc_eq_zero
        (isSelfAdjoint_andersonOp G hd lam ω hbdd)
        (norm_andersonOp_le G hd lam ω hbdd hR₀ hω) (delta B origin)
      have hsub : (Set.Iic R)ᶜ ⊆ (Set.Icc (-M) M)ᶜ := fun x hx ↦ by
        rw [Set.mem_compl_iff, Set.mem_Iic, not_le] at hx
        rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le]
        right
        linarith
      have hc0 : spectralMeasureFull G hd origin lam ω (Set.Iic R)ᶜ = 0 := by
        rw [spectralMeasureFull_eq_of_bounded G hd origin lam ω hbdd]
        exact le_antisymm ((measure_mono hsub).trans (le_of_eq hcompl)) bot_le
      have h1 : spectralMeasureFull G hd origin lam ω (Set.Iic R) = 1 :=
        prob_compl_eq_zero_iff measurableSet_Iic |>.mp hc0
      simp [Measure.real, h1]
    rw [integral_congr_ae hae1]
    simp

/-- **Concrete joint non-vacuity and strict non-constancy of IDS on `SimpleGraph.regularTree`.**
For every `K ≥ 1` and `1 ≤ p ≤ m`, there exist `lam > 0`, a smooth compactly supported probability
density `g`, `μ = densityMeasure g`, and `R > 0` such that `AndersonLocalizationHypothesis` holds
on `[-R, R]` for `SimpleGraph.regularTree (K + 1)` while `ids ... (-R) = 0` and `ids ... R = 1`
(hence `ids ... (-R) < ids ... R`). -/
theorem exists_regularTree_nonvacuous {K m p : ℕ} (hK : 1 ≤ K) (hp1 : 1 ≤ p) (hpm : p ≤ m) :
    ∃ (lam R : ℝ) (g : ℝ → ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (s C_s ξ_s : ℝ),
      0 < lam ∧ 0 < R ∧
      AndersonLocalizationHypothesis (SimpleGraph.regularTree (K + 1))
        (isBetheLattice_regularTree hK).isRegular (SimpleGraph.reducedTreeRoot (K + 1)) lam
        μ g m p (-R) R s C_s ξ_s ∧
      ids (SimpleGraph.regularTree (K + 1)) (isBetheLattice_regularTree hK).isRegular
        (SimpleGraph.reducedTreeRoot (K + 1)) lam μ (-R) = 0 ∧
      ids (SimpleGraph.regularTree (K + 1)) (isBetheLattice_regularTree hK).isRegular
        (SimpleGraph.reducedTreeRoot (K + 1)) lam μ R = 1 ∧
      ids (SimpleGraph.regularTree (K + 1)) (isBetheLattice_regularTree hK).isRegular
        (SimpleGraph.reducedTreeRoot (K + 1)) lam μ (-R) <
        ids (SimpleGraph.regularTree (K + 1)) (isBetheLattice_regularTree hK).isRegular
          (SimpleGraph.reducedTreeRoot (K + 1)) lam μ R := by
  let g : ℝ → ℝ := normalizedDensity (smoothBump 1)
  have hb_pos : 0 < ∫ t : ℝ, smoothBump 1 t := integral_smoothBump_pos zero_le_one
  have hfn : g = fun t ↦ smoothBump 1 t * (∫ u : ℝ, smoothBump 1 u)⁻¹ :=
    funext fun t ↦ by dsimp only [g]; rw [normalizedDensity_def, div_eq_mul_inv]
  have hg_smooth : ContDiff ℝ m g := by
    rw [hfn]
    exact (contDiff_smoothBump_of_enat 1 m).mul contDiff_const
  have hg_supp_Icc : tsupport g ⊆ Set.Icc (-2) 2 := by
    refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
    by_contra hnot
    apply Function.mem_support.mp ht
    have habs : (1 : ℝ) + 1 ≤ |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · exact (by linarith : (1 : ℝ) + 1 ≤ -t).trans (neg_le_abs t)
      · exact (by linarith : (1 : ℝ) + 1 ≤ t).trans (le_abs_self t)
    simp [g, normalizedDensity_def, smoothBump_eq_zero_of_abs_ge habs]
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport g).trans hg_supp_Icc)
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    rw [normalizedDensity_def]
    exact div_nonneg (smoothBump_nonneg 1 x) hb_pos.le
  have hg_int : ∫ x : ℝ, g x = 1 := by
    rw [hfn, integral_mul_const, mul_inv_cancel₀ hb_pos.ne']
  let ξ_s : ℝ := 2 * Real.log ((K : ℝ) + 1) * (3 + (p : ℝ)) + 1
  have hξ : 2 * Real.log ((K : ℝ) + 1) * (3 + (p : ℝ)) < ξ_s := lt_add_one _
  obtain ⟨lam₀, hlam₀, hHyp₀⟩ := exists_high_disorder_threshold
    (SimpleGraph.regularTree (K + 1)) (isBetheLattice_regularTree hK) hg_smooth hg_supp hg_nn
    hg_int hp1 hpm (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hξ
  let R : ℝ := (K : ℝ) + 1 + 2 * lam₀ + 1
  have hR_pos : 0 < R := by positivity
  have _ : IsProbabilityMeasure (densityMeasure g) :=
    isProbabilityMeasure_densityMeasure (hg_smooth.continuous.integrable_of_hasCompactSupport
      hg_supp) hg_nn hg_int
  have hHypR := hHyp₀ lam₀ le_rfl (a := -R) (b := R) (by linarith)
  have hae_two : ∀ᵐ x ∂(densityMeasure g), |x| ≤ 2 := by
    refine ae_abs_le_of_compl_Icc_eq_zero ?_
    rw [densityMeasure_def, withDensity_apply _ measurableSet_Icc.compl]
    have hzero : EqOn (fun x ↦ ENNReal.ofReal (g x)) 0 (Set.Icc (-2 : ℝ) 2)ᶜ := fun x hx ↦ by
      have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hg_supp_Icc h)
      simp [hgx]
    rw [setLIntegral_congr_fun measurableSet_Icc.compl hzero]
    simp
  have hR_gt : (K : ℝ) + 1 + |lam₀| * 2 < R := by
    rw [abs_of_pos hlam₀]
    dsimp [R]; linarith
  obtain ⟨hids_neg, hids_pos⟩ := ids_neg_eq_zero_and_ids_pos_eq_one
    (SimpleGraph.regularTree (K + 1)) (isBetheLattice_regularTree hK).isRegular
    (isBetheLattice_regularTree hK).isTree.connected (SimpleGraph.reducedTreeRoot (K + 1)) lam₀
    (by norm_num : (0 : ℝ) ≤ 2) hae_two hR_gt
  refine ⟨lam₀, R, g, densityMeasure g, inferInstance, 1 / 2, 1, ξ_s, hlam₀, hR_pos, hHypR,
    hids_neg, hids_pos, ?_⟩
  rw [hids_neg, hids_pos]
  exact zero_lt_one

end NonVacuity

end Papers.arxiv_2204_08660
