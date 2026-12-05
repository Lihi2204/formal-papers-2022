module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aman Deep, Rakesh Batra, "Common best
   proximity point theorems under proximal $F$-weak dominance in complete metric spaces",
   arXiv:2204.07831, https://arxiv.org/abs/2204.07831. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.Wardowski
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Preliminaries for Common Best Proximity Point Theorems under Proximal $F$-Weak Dominance

This module formalizes the topological, convex-analytic, and Wardowski fixed-point preliminaries
from Sections 1 and 2 of Aman Deep and Rakesh Batra, *"Common best proximity point theorems under
proximal $F$-weak dominance in complete metric spaces"* (`arXiv:2204.07831`).

## Main declarations

- `HasSeqClosedGraph`, `hasSeqClosedGraph_iff_isClosed_graph`, `Continuous.hasSeqClosedGraph`,
  `invZeroMap`, `exists_hasSeqClosedGraph_not_continuous`: sequentially closed maps (sequentially
  closed graphs), equivalence with closed graphs in first-countable spaces, implication from
  continuity in Hausdorff codomains, and the discontinuous reciprocal witness.
- `kyFan_best_approximation`, `kyFan_best_approximation_on`,
  `kyFan_best_approximation_Icc_witness`: Ky Fan's best approximation theorem on nonempty compact
  convex subsets of Hausdorff locally convex real topological vector spaces and its interval
  non-vacuity witness.
- `example_F1_mem_wardowski`, `example_F2_mem_wardowski`, `example_F3_mem_wardowski`,
  `example_F4_mem_wardowski`: membership of the four canonical Wardowski examples in
  `IsWardowskiFunction`.
- `ciricQuadMax`: four-point Ćirić-type distance functional $M_d$ with nonnegativity, component
  bounds, positivity under distinct first arguments, diagonal self-pair reduction, and consecutive
  step estimates.
- `IsWardowskiFunction.tendsto_zero_of_add_le`, `IsWardowskiFunction.summable_of_add_le`,
  `IsFWeakContractionWith`, `IsFWeakContraction`, `existsUnique_fixedPt_of_isFWeakContraction`,
  `existsUnique_fixedPt_of_isFWeakContraction_continuous`, `existsUnique_fixedPt_half`: Wardowski
  asymptotic series lemmas, $F$-weak contractions, the Wardowski–Dung fixed-point and global
  Picard convergence theorem, and its halving-map non-vacuity witness.

## Source correspondence

- Specification file: `main.tex`
- `\label{fan-theorem}` (Section 1): `kyFan_best_approximation`, `kyFan_best_approximation_on`,
  `kyFan_best_approximation_Icc_witness`.
- `\label{continuous-are-closed}` (Section 2, Definition 1 and Remark 1): `HasSeqClosedGraph`,
  `hasSeqClosedGraph_def`, `hasSeqClosedGraph_iff`, `hasSeqClosedGraph_iff_isSeqClosed_graph`,
  `hasSeqClosedGraph_iff_isClosed_graph`, `IsClosed.hasSeqClosedGraph`,
  `Continuous.hasSeqClosedGraph`, `invZeroMap`, `hasSeqClosedGraph_invZeroMap`,
  `not_continuous_invZeroMap`, `exists_hasSeqClosedGraph_not_continuous`.
- `\label{F-examples}` (Section 2, Example 1): `example_F1_mem_wardowski`,
  `example_F2_mem_wardowski`, `example_F3_mem_wardowski`, `example_F4_mem_wardowski`.
- Section 2, $M_d$ and Definition 5: `ciricQuadMax`, `ciricQuadMax_def`, `ciricQuadMax_apply`,
  `ciricQuadMax_nonneg`, `dist_right_pair_le_ciricQuadMax`, `dist_snd_le_ciricQuadMax`,
  `dist_fst_le_ciricQuadMax`, `dist_cross_avg_le_ciricQuadMax`, `ciricQuadMax_le_iff`,
  `ciricQuadMax_pos_of_ne`, `ciricQuadMax_self_pairs`, `ciricQuadMax_step_le`,
  `ciricQuadMax_step_eq`, `IsFWeakContractionWith`, `IsFWeakContraction`.
- `\label{F-weak-wardowski}` (Section 2, Theorem 2): `IsWardowskiFunction.tendsto_zero_of_add_le`,
  `IsWardowskiFunction.summable_of_add_le`, `existsUnique_fixedPt_of_isFWeakContraction`,
  `existsUnique_fixedPt_of_isFWeakContraction_continuous`, `isFWeakContraction_half`,
  `not_isFWeakContraction_id`, `existsUnique_fixedPt_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07831

section SequentiallyClosedMaps

open Filter
open scoped Topology

variable {M₁ M₂ : Type*}

/-- A map $\varphi : M_1 \to M_2$ between topological spaces has a *sequentially closed graph*
(often called a *closed mapping* in metric fixed-point literature) if whenever $(x_i)$ converges to
$a \in M_1$ and $(\varphi(x_i))$ converges to $b \in M_2$, one has $\varphi(a) = b$. -/
def HasSeqClosedGraph [TopologicalSpace M₁] [TopologicalSpace M₂] (φ : M₁ → M₂) : Prop :=
  ∀ (x : ℕ → M₁) (a : M₁) (b : M₂),
    Tendsto x atTop (𝓝 a) → Tendsto (fun i ↦ φ (x i)) atTop (𝓝 b) → φ a = b

/-- Definitional unfolding of `HasSeqClosedGraph`. -/
lemma hasSeqClosedGraph_def [TopologicalSpace M₁] [TopologicalSpace M₂] (φ : M₁ → M₂) :
    HasSeqClosedGraph φ =
      ∀ (x : ℕ → M₁) (a : M₁) (b : M₂),
        Tendsto x atTop (𝓝 a) → Tendsto (fun i ↦ φ (x i)) atTop (𝓝 b) → φ a = b := by
  rfl

/-- Unfolding characterization of `HasSeqClosedGraph`. -/
@[simp, grind =]
lemma hasSeqClosedGraph_iff [TopologicalSpace M₁] [TopologicalSpace M₂] {φ : M₁ → M₂} :
    HasSeqClosedGraph φ ↔
      ∀ (x : ℕ → M₁) (a : M₁) (b : M₂),
        Tendsto x atTop (𝓝 a) → Tendsto (fun i ↦ φ (x i)) atTop (𝓝 b) → φ a = b :=
  Iff.rfl

/-- A map $\varphi : M_1 \to M_2$ between topological spaces has a sequentially closed graph if and
only if its graph `φ.graph` is sequentially closed in $M_1 \times M_2$. -/
theorem hasSeqClosedGraph_iff_isSeqClosed_graph [TopologicalSpace M₁] [TopologicalSpace M₂]
    {φ : M₁ → M₂} : HasSeqClosedGraph φ ↔ IsSeqClosed φ.graph := by
  constructor
  · intro hφ p ⟨a, b⟩ hp hlim
    have hx : Tendsto (fun i ↦ (p i).1) atTop (𝓝 a) := continuous_fst.continuousAt.tendsto.comp hlim
    have hy : Tendsto (fun i ↦ φ (p i).1) atTop (𝓝 b) := by
      have hsub : (fun i ↦ φ (p i).1) = fun i ↦ (p i).2 := funext fun i ↦ hp i
      rw [hsub]
      exact continuous_snd.continuousAt.tendsto.comp hlim
    exact hφ (fun i ↦ (p i).1) a b hx hy
  · intro hclosed x a b hx hφx
    have hmem : ∀ i : ℕ, (x i, φ (x i)) ∈ φ.graph := fun _ ↦ rfl
    exact hclosed hmem (hx.prodMk_nhds hφx)

/-- If the graph `φ.graph` of $\varphi : M_1 \to M_2$ is closed in $M_1 \times M_2$, then $\varphi$
has a sequentially closed graph. -/
theorem IsClosed.hasSeqClosedGraph [TopologicalSpace M₁] [TopologicalSpace M₂] {φ : M₁ → M₂}
    (hclosed : IsClosed φ.graph) : HasSeqClosedGraph φ :=
  hasSeqClosedGraph_iff_isSeqClosed_graph.mpr hclosed.isSeqClosed

/-- When both $M_1$ and $M_2$ are first-countable topological spaces (in particular, pseudometric
or metric spaces), a map $\varphi : M_1 \to M_2$ has a sequentially closed graph if and only if
its graph `φ.graph` is closed in $M_1 \times M_2$. -/
theorem hasSeqClosedGraph_iff_isClosed_graph [TopologicalSpace M₁] [TopologicalSpace M₂]
    [FirstCountableTopology M₁] [FirstCountableTopology M₂] {φ : M₁ → M₂} :
    HasSeqClosedGraph φ ↔ IsClosed φ.graph :=
  hasSeqClosedGraph_iff_isSeqClosed_graph.trans isSeqClosed_iff_isClosed

/-- Every continuous map into a Hausdorff topological space has a sequentially closed graph. -/
theorem Continuous.hasSeqClosedGraph [TopologicalSpace M₁] [TopologicalSpace M₂] [T2Space M₂]
    {φ : M₁ → M₂} (hφ : Continuous φ) : HasSeqClosedGraph φ :=
  IsClosed.hasSeqClosedGraph hφ.isClosed_graph

/-- The extended reciprocal map on $\mathbb{R}$, sending $0 \mapsto 0$ and $x \mapsto x^{-1}$ for
$x \neq 0$, serving as a counterexample to the converse of `Continuous.hasSeqClosedGraph`. -/
noncomputable def invZeroMap (x : ℝ) : ℝ :=
  if x = 0 then 0 else x⁻¹

/-- Definitional unfolding of `invZeroMap`. -/
lemma invZeroMap_def : invZeroMap = fun x : ℝ ↦ if x = 0 then 0 else x⁻¹ := by
  rfl

/-- Evaluation formula for `invZeroMap x`. -/
@[simp, grind =]
lemma invZeroMap_apply (x : ℝ) : invZeroMap x = if x = 0 then 0 else x⁻¹ := by
  rfl

private lemma invZeroMap_eq_inv (x : ℝ) : invZeroMap x = x⁻¹ := by
  rw [invZeroMap_apply]
  split_ifs with h
  · simp [h]
  · rfl

/-- The map `invZeroMap` on $\mathbb{R}$ has a sequentially closed graph. -/
theorem hasSeqClosedGraph_invZeroMap : HasSeqClosedGraph invZeroMap := by
  intro x a b hx hy
  simp only [invZeroMap_eq_inv] at hy ⊢
  by_cases ha : a = 0
  · subst ha
    rw [inv_zero]
    by_cases hfreq : ∃ᶠ i in atTop, x i = 0
    · exact tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds hy
        (hfreq.mono fun i hi ↦ by simp [hi])
    · rw [Filter.not_frequently] at hfreq
      have hmul : Tendsto (fun i ↦ x i * (x i)⁻¹) atTop (𝓝 (0 * b)) := hx.mul hy
      rw [zero_mul] at hmul
      have hmul_one : Tendsto (fun i ↦ x i * (x i)⁻¹) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (hfreq.mono fun i hi ↦ (mul_inv_cancel₀ hi).symm)
      exact False.elim (one_ne_zero (tendsto_nhds_unique hmul_one hmul))
  · exact tendsto_nhds_unique (hx.inv₀ ha) hy

/-- The map `invZeroMap` on $\mathbb{R}$ is not continuous (it fails continuity at $0$). -/
theorem not_continuous_invZeroMap : ¬ Continuous invZeroMap := by
  intro hcont
  have htend0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have himg : Tendsto (fun n : ℕ ↦ invZeroMap (1 / ((n : ℝ) + 1))) atTop (𝓝 (invZeroMap 0)) :=
    (hcont.tendsto 0).comp htend0
  have hval : ∀ n : ℕ, invZeroMap (1 / ((n : ℝ) + 1)) = (n : ℝ) + 1 := fun n ↦ by
    rw [invZeroMap_eq_inv, one_div, inv_inv]
  simp only [hval, invZeroMap_apply, ↓reduceIte] at himg
  obtain ⟨N, hN⟩ := eventually_atTop.mp (himg (Iio_mem_nhds zero_lt_one))
  have hN' : (N : ℝ) + 1 < 1 := hN N le_rfl
  linarith [Nat.cast_nonneg (α := ℝ) N]

/-- Non-converse witness: there exists a real function with a sequentially closed graph that is
not continuous. -/
theorem exists_hasSeqClosedGraph_not_continuous :
    ∃ φ : ℝ → ℝ, HasSeqClosedGraph φ ∧ ¬ Continuous φ :=
  ⟨invZeroMap, hasSeqClosedGraph_invZeroMap, not_continuous_invZeroMap⟩

end SequentiallyClosedMaps

section KyFanBestApproximation

open Set

/-- **Ky Fan's Best Approximation Theorem**: let $M$ be a Hausdorff locally convex real topological
vector space, let $S \subseteq M$ be a nonempty compact convex set, and let $\varphi : S \to M$ be
continuous. Then either $\varphi$ has a fixed point in $S$, or there exist $x \in S$ and a
continuous seminorm $p$ on $M$ such that $0 < p(x - \varphi x) = \inf_{y \in S} p(y - \varphi x)$.
-/
theorem kyFan_best_approximation {M : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [LocallyConvexSpace ℝ M] [T2Space M]
    {S : Set M} (hS_ne : S.Nonempty) (hS_cpt : IsCompact S) (hS_conv : Convex ℝ S)
    {φ : S → M} (hφ_cont : Continuous φ) :
    (∃ x : S, φ x = x.1) ∨
      ∃ (x : S) (p : Seminorm ℝ M), Continuous p ∧ 0 < p (x.1 - φ x) ∧
        p (x.1 - φ x) = sInf ((fun y ↦ p (y - φ x)) '' S) := by
  classical
  by_contra hneg
  rw [not_or] at hneg
  rcases hneg with ⟨hno_fix, hno_approx⟩
  let ψ : M → M := fun y ↦ if hy : y ∈ S then φ ⟨y, hy⟩ else 0
  have hψ_mem : ∀ {y : M} (hy : y ∈ S), ψ y = φ ⟨y, hy⟩ := fun hy ↦ by
    simp only [ψ, hy, ↓reduceDIte]
  let K : {p : Seminorm ℝ M // Continuous p} → Set S := fun p ↦ {x : S | p.1 (x.1 - φ x) = 0}
  have hK_closed : ∀ p : {p : Seminorm ℝ M // Continuous p}, IsClosed (K p) := fun p ↦ by
    have hcont : Continuous fun x : S ↦ p.1 (x.1 - φ x) :=
      p.2.comp (continuous_subtype_val.sub hφ_cont)
    exact isClosed_singleton.preimage hcont
  have hK_nonempty : ∀ p : {p : Seminorm ℝ M // Continuous p}, (K p).Nonempty := fun p ↦ by
    let f : M → M → ℝ := fun y x ↦ p.1 (x - ψ x) - p.1 (y - ψ x)
    have hdiag : ∀ y ∈ S, f y y ≤ 0 := fun y _ ↦ by simp [f]
    have hpos_conv : ∀ y ∈ S, Convex ℝ (kyFanPosSet S f y) := fun y _ ↦ by
      have heq : kyFanPosSet S f y = S ∩ p.1.ball (ψ y) (p.1 (y - ψ y)) := by
        ext x
        simp only [mem_kyFanPosSet_iff, mem_inter_iff, Seminorm.mem_ball, f, sub_pos]
      rw [heq]
      exact hS_conv.inter (p.1.convex_ball _ _)
    have hclosed : ∀ y ∈ S, IsClosed (((↑) : S → M) ⁻¹' kyFanLevelSet S f y) :=
      fun y _ ↦ by
        have hcont : Continuous fun x : S ↦ p.1 (x.1 - φ x) - p.1 (y - φ x) :=
          (p.2.comp (continuous_subtype_val.sub hφ_cont)).sub
            (p.2.comp (continuous_const.sub hφ_cont))
        have heq : ((↑) : S → M) ⁻¹' kyFanLevelSet S f y =
            (fun x : S ↦ p.1 (x.1 - φ x) - p.1 (y - φ x)) ⁻¹' Set.Iic 0 := by
          ext x
          simp only [mem_preimage, mem_kyFanLevelSet_iff, Subtype.coe_prop, true_and,
            mem_Iic, f, hψ_mem x.2]
        rw [heq]
        exact isClosed_Iic.preimage hcont
    obtain ⟨x₀, hx₀S, hle⟩ := exists_isKyFanEquilibriumPtOn
      hS_ne hS_cpt hS_conv hdiag hpos_conv hclosed
    have hmin : ∀ y ∈ S, p.1 (x₀ - φ ⟨x₀, hx₀S⟩) ≤ p.1 (y - φ ⟨x₀, hx₀S⟩) := fun y hy ↦ by
      have h := hle y hy
      dsimp only [f] at h
      rw [hψ_mem hx₀S] at h
      linarith
    have hzero : p.1 (x₀ - φ ⟨x₀, hx₀S⟩) = 0 := by
      by_contra hne0
      have hpos : 0 < p.1 (x₀ - φ ⟨x₀, hx₀S⟩) :=
        lt_of_le_of_ne (apply_nonneg p.1 _) (Ne.symm hne0)
      have hinf : p.1 (x₀ - φ ⟨x₀, hx₀S⟩) = sInf ((fun y ↦ p.1 (y - φ ⟨x₀, hx₀S⟩)) '' S) := by
        refine le_antisymm ?_ (csInf_le ⟨0, ?_⟩ ⟨x₀, hx₀S, rfl⟩)
        · refine le_csInf (hS_ne.image _) ?_
          rintro _ ⟨y, hy, rfl⟩
          exact hmin y hy
        · rintro _ ⟨y, -, rfl⟩
          exact apply_nonneg p.1 _
      exact hno_approx ⟨⟨x₀, hx₀S⟩, p.1, p.2, hpos, hinf⟩
    exact ⟨⟨x₀, hx₀S⟩, hzero⟩
  have hK_fip : ∀ t : Finset {p : Seminorm ℝ M // Continuous p}, (⋂ p ∈ t, K p).Nonempty := by
    intro t
    let q : Seminorm ℝ M := t.sup Subtype.val
    have hq_cont : Continuous q := Seminorm.continuous_finsetSup fun p _ ↦ p.2
    obtain ⟨x, hx⟩ := hK_nonempty ⟨q, hq_cont⟩
    refine ⟨x, mem_iInter₂.mpr fun p hp ↦ ?_⟩
    have hle : p.1 (x.1 - φ x) ≤ q (x.1 - φ x) := Seminorm.le_finset_sup_apply hp
    have hzero : q (x.1 - φ x) = 0 := hx
    exact le_antisymm (hzero ▸ hle) (apply_nonneg p.1 _)
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_cpt
  obtain ⟨xStar, hxStar⟩ := CompactSpace.iInter_nonempty hK_closed hK_fip
  have hdiff0 : xStar.1 - φ xStar = 0 := by
    by_contra hne0
    have : PolynormableSpace ℝ M := LocallyConvexSpace.toPolynormableSpace
    obtain ⟨p, hp⟩ := (PolynormableSpace.withSeminorms ℝ M).separating_of_T1
      (xStar.1 - φ xStar) hne0
    exact hp (mem_iInter.mp hxStar p)
  exact hno_fix ⟨xStar, (sub_eq_zero.mp hdiff0).symm⟩

/-- **Ky Fan's Best Approximation Theorem** for an ambient map $\varphi : M \to M$ that is
continuous on a nonempty compact convex subset $S \subseteq M$. -/
theorem kyFan_best_approximation_on {M : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [LocallyConvexSpace ℝ M] [T2Space M]
    {S : Set M} (hS_ne : S.Nonempty) (hS_cpt : IsCompact S) (hS_conv : Convex ℝ S)
    {φ : M → M} (hφ_cont : ContinuousOn φ S) :
    (∃ x ∈ S, φ x = x) ∨
      ∃ x ∈ S, ∃ p : Seminorm ℝ M, Continuous p ∧ 0 < p (x - φ x) ∧
        p (x - φ x) = sInf ((fun y ↦ p (y - φ x)) '' S) := by
  rcases kyFan_best_approximation hS_ne hS_cpt hS_conv
    (continuousOn_iff_continuous_domRestrict.mp hφ_cont) with ⟨x, hx⟩ | ⟨x, p, hp, hpos, hinf⟩
  · exact Or.inl ⟨x.1, x.2, hx⟩
  · exact Or.inr ⟨x.1, x.2, p, hp, hpos, hinf⟩

/-- Non-vacuity witness for `kyFan_best_approximation`: on the nonempty compact convex interval
$[0, 1] \subseteq \mathbb{R}$, the translation $x \mapsto x + 2$ has no fixed point in $[0, 1]$ and
therefore satisfies the best-approximation alternative of Ky Fan's theorem. -/
theorem kyFan_best_approximation_Icc_witness :
    ∃ (x : Set.Icc (0 : ℝ) 1) (p : Seminorm ℝ ℝ), Continuous p ∧ 0 < p (x.1 - (x.1 + 2)) ∧
      p (x.1 - (x.1 + 2)) =
        sInf ((fun y ↦ p (y - (x.1 + 2))) '' Set.Icc (0 : ℝ) 1) := by
  have hS_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hS_cpt : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hS_conv : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
  have hφ_cont : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ x.1 + 2) :=
    continuous_subtype_val.add continuous_const
  rcases kyFan_best_approximation hS_ne hS_cpt hS_conv hφ_cont with ⟨x, hx⟩ | happrox
  · exfalso
    linarith
  · exact happrox

end KyFanBestApproximation

section WardowskiExamples

/-- The natural logarithm $F_1(\alpha) = \ln \alpha$ belongs to Wardowski's family $\mathcal{F}$.
-/
theorem example_F1_mem_wardowski : IsWardowskiFunction wardowskiF1 :=
  isWardowskiFunction_wardowskiF1

/-- The shifted logarithm $F_2(\alpha) = \ln \alpha + \alpha$ belongs to Wardowski's family
$\mathcal{F}$. -/
theorem example_F2_mem_wardowski : IsWardowskiFunction wardowskiF2 :=
  isWardowskiFunction_wardowskiF2

/-- The negative reciprocal square root $F_3(\alpha) = -1 / \sqrt{\alpha}$ belongs to Wardowski's
family $\mathcal{F}$. -/
theorem example_F3_mem_wardowski : IsWardowskiFunction wardowskiF3 :=
  isWardowskiFunction_wardowskiF3

/-- The function $F_4(\alpha) = \ln(\alpha^2 + \alpha)$ belongs to Wardowski's family
$\mathcal{F}$. -/
theorem example_F4_mem_wardowski : IsWardowskiFunction wardowskiF4 :=
  isWardowskiFunction_wardowskiF4

end WardowskiExamples

section CiricQuadMax

variable {M : Type*}

/-- The four-point Ćirić-type distance functional
$M_d(a_1, a_2, b_1, b_2) = \max\bigl\{d(b_1, b_2),\, d(a_2, b_2),\, d(a_1, b_1),\,
\tfrac{1}{2}(d(a_2, b_1) + d(a_1, b_2))\bigr\}$ on a pseudometric space. -/
noncomputable def ciricQuadMax [PseudoMetricSpace M] (a₁ a₂ b₁ b₂ : M) : ℝ :=
  max (dist b₁ b₂) (max (dist a₂ b₂) (max (dist a₁ b₁) ((dist a₂ b₁ + dist a₁ b₂) / 2)))

/-- Definitional unfolding of `ciricQuadMax`. -/
lemma ciricQuadMax_def [PseudoMetricSpace M] (a₁ a₂ b₁ b₂ : M) :
    ciricQuadMax a₁ a₂ b₁ b₂ =
      max (dist b₁ b₂) (max (dist a₂ b₂) (max (dist a₁ b₁) ((dist a₂ b₁ + dist a₁ b₂) / 2))) := by
  rfl

/-- Evaluation formula for `ciricQuadMax a₁ a₂ b₁ b₂`. -/
@[grind =]
lemma ciricQuadMax_apply [PseudoMetricSpace M] (a₁ a₂ b₁ b₂ : M) :
    ciricQuadMax a₁ a₂ b₁ b₂ =
      max (dist b₁ b₂) (max (dist a₂ b₂) (max (dist a₁ b₁) ((dist a₂ b₁ + dist a₁ b₂) / 2))) := by
  rfl

/-- `ciricQuadMax` is always nonnegative. -/
lemma ciricQuadMax_nonneg [PseudoMetricSpace M] (a₁ a₂ b₁ b₂ : M) :
    0 ≤ ciricQuadMax a₁ a₂ b₁ b₂ :=
  le_max_of_le_left dist_nonneg

/-- First component bound: $d(b_1, b_2) \le M_d(a_1, a_2, b_1, b_2)$. -/
lemma dist_right_pair_le_ciricQuadMax [PseudoMetricSpace M] (a₁ a₂ b₁ b₂ : M) :
    dist b₁ b₂ ≤ ciricQuadMax a₁ a₂ b₁ b₂ :=
  le_max_left _ _

/-- Second component bound: $d(a_2, b_2) \le M_d(a_1, a_2, b_1, b_2)$. -/
lemma dist_snd_le_ciricQuadMax [PseudoMetricSpace M] (a₁ a₂ b₁ b₂ : M) :
    dist a₂ b₂ ≤ ciricQuadMax a₁ a₂ b₁ b₂ :=
  le_max_of_le_right (le_max_left _ _)

/-- Third component bound: $d(a_1, b_1) \le M_d(a_1, a_2, b_1, b_2)$. -/
lemma dist_fst_le_ciricQuadMax [PseudoMetricSpace M] (a₁ a₂ b₁ b₂ : M) :
    dist a₁ b₁ ≤ ciricQuadMax a₁ a₂ b₁ b₂ :=
  le_max_of_le_right (le_max_of_le_right (le_max_left _ _))

/-- Cross-average component bound:
$\tfrac{1}{2}(d(a_2, b_1) + d(a_1, b_2)) \le M_d(a_1, a_2, b_1, b_2)$. -/
lemma dist_cross_avg_le_ciricQuadMax [PseudoMetricSpace M] (a₁ a₂ b₁ b₂ : M) :
    (dist a₂ b₁ + dist a₁ b₂) / 2 ≤ ciricQuadMax a₁ a₂ b₁ b₂ :=
  le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

/-- Upper-bound characterization of `ciricQuadMax`. -/
lemma ciricQuadMax_le_iff [PseudoMetricSpace M] {a₁ a₂ b₁ b₂ : M} {r : ℝ} :
    ciricQuadMax a₁ a₂ b₁ b₂ ≤ r ↔
      dist b₁ b₂ ≤ r ∧ dist a₂ b₂ ≤ r ∧ dist a₁ b₁ ≤ r ∧ (dist a₂ b₁ + dist a₁ b₂) / 2 ≤ r := by
  simp only [ciricQuadMax_def, max_le_iff]

/-- On a metric space, $a_1 \neq a_2$ guarantees $M_d(a_1, a_2, b_1, b_2) > 0$. -/
lemma ciricQuadMax_pos_of_ne [MetricSpace M] {a₁ a₂ : M} (b₁ b₂ : M) (hne : a₁ ≠ a₂) :
    0 < ciricQuadMax a₁ a₂ b₁ b₂ := by
  refine lt_of_le_of_ne (ciricQuadMax_nonneg a₁ a₂ b₁ b₂) ?_
  intro h0
  have hle : ciricQuadMax a₁ a₂ b₁ b₂ ≤ 0 := h0.symm.le
  obtain ⟨h23, h22, h11, -⟩ := ciricQuadMax_le_iff.mp hle
  have hb : b₁ = b₂ := dist_le_zero.mp h23
  have ha₂ : a₂ = b₂ := dist_le_zero.mp h22
  have ha₁ : a₁ = b₁ := dist_le_zero.mp h11
  exact hne (ha₁.trans (hb.trans ha₂.symm))

/-- Diagonal self-pair reduction: $M_d(a, b, a, b) = d(a, b)$. -/
@[simp, grind =]
lemma ciricQuadMax_self_pairs [PseudoMetricSpace M] (a b : M) :
    ciricQuadMax a b a b = dist a b := by
  rw [ciricQuadMax_apply, dist_self, dist_self, dist_comm b a, add_self_div_two]
  have hnonneg : 0 ≤ dist a b := dist_nonneg
  simp [hnonneg]

/-- Upper estimate on consecutive orbit quadruples:
$M_d(a_2, a_1, a_1, a_0) \le \max\{d(a_1, a_2),\, d(a_1, a_0)\}$. -/
lemma ciricQuadMax_step_le [PseudoMetricSpace M] (a₂ a₁ a₀ : M) :
    ciricQuadMax a₂ a₁ a₁ a₀ ≤ max (dist a₁ a₂) (dist a₁ a₀) := by
  refine ciricQuadMax_le_iff.mpr ⟨le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · rw [dist_comm]
    exact le_max_left _ _
  · rw [dist_self, zero_add]
    have htri : dist a₂ a₀ ≤ dist a₁ a₂ + dist a₁ a₀ := by
      rw [dist_comm a₁ a₂]
      exact dist_triangle a₂ a₁ a₀
    linarith [le_max_left (dist a₁ a₂) (dist a₁ a₀), le_max_right (dist a₁ a₂) (dist a₁ a₀)]

/-- Exact formula for consecutive orbit quadruples:
$M_d(a_2, a_1, a_1, a_0) = \max\{d(a_1, a_2),\, d(a_1, a_0)\}$. -/
lemma ciricQuadMax_step_eq [PseudoMetricSpace M] (a₂ a₁ a₀ : M) :
    ciricQuadMax a₂ a₁ a₁ a₀ = max (dist a₁ a₂) (dist a₁ a₀) := by
  refine le_antisymm (ciricQuadMax_step_le a₂ a₁ a₀) (max_le ?_ ?_)
  · rw [dist_comm]
    exact dist_fst_le_ciricQuadMax a₂ a₁ a₁ a₀
  · exact dist_snd_le_ciricQuadMax a₂ a₁ a₁ a₀

end CiricQuadMax

section FWeakContraction

open Set Filter
open scoped Topology NNReal

private lemma wardowski_add_le_iterate_bound {F : ℝ → ℝ} {τ : ℝ} {u : ℕ → ℝ}
    (hstep : ∀ n, τ + F (u (n + 1)) ≤ F (u n)) (n : ℕ) :
    F (u n) ≤ F (u 0) - (n : ℝ) * τ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk := hstep k
    push_cast
    linarith

/-- If $F \in \mathcal{F}$, $\tau > 0$, and a positive sequence $(u_n)$ satisfies
$\tau + F(u_{n+1}) \le F(u_n)$ for all $n \in \mathbb{N}$, then $u_n \to 0$ as $n \to \infty$. -/
theorem IsWardowskiFunction.tendsto_zero_of_add_le {F : ℝ → ℝ} (hF : IsWardowskiFunction F)
    {τ : ℝ} (hτ : 0 < τ) {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hstep : ∀ n, τ + F (u (n + 1)) ≤ F (u n)) : Tendsto u atTop (nhds 0) := by
  have htend_rhs : Tendsto (fun n : ℕ ↦ F (u 0) - (n : ℝ) * τ) atTop atBot := by
    have hmul : Tendsto (fun n : ℕ ↦ -((n : ℝ) * τ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hτ)
    simpa only [sub_eq_add_neg] using (tendsto_const_nhds (x := F (u 0))).add_atBot hmul
  exact (hF.tendsto_zero_iff_tendsto_atBot hu).mpr
    (tendsto_atBot_mono (wardowski_add_le_iterate_bound hstep) htend_rhs)

/-- If $F \in \mathcal{F}$, $\tau > 0$, and a positive sequence $(u_n)$ satisfies
$\tau + F(u_{n+1}) \le F(u_n)$ for all $n \in \mathbb{N}$, then $\sum_{n=0}^{\infty} u_n$ is
summable. -/
theorem IsWardowskiFunction.summable_of_add_le {F : ℝ → ℝ} (hF : IsWardowskiFunction F)
    {τ : ℝ} (hτ : 0 < τ) {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hstep : ∀ n, τ + F (u (n + 1)) ≤ F (u n)) : Summable u := by
  have hu_tend : Tendsto u atTop (nhds 0) :=
    IsWardowskiFunction.tendsto_zero_of_add_le hF hτ hu hstep
  obtain ⟨k, hk, hrpow⟩ := hF.exists_rpow_mul_tendsto
  have hu_within : Tendsto u atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend (Eventually.of_forall hu)
  have hprod : Tendsto (fun n : ℕ ↦ u n ^ k * F (u n)) atTop (nhds 0) := hrpow.comp hu_within
  have huk : Tendsto (fun n : ℕ ↦ u n ^ k) atTop (nhds 0) :=
    hu_tend.rpow_const_nhds_zero hk.1
  have hrhs : Tendsto (fun n : ℕ ↦ u n ^ k * F (u 0) - u n ^ k * F (u n)) atTop (nhds 0) := by
    simpa only [zero_mul, sub_zero] using (huk.mul_const (F (u 0))).sub hprod
  have hmul_tau : Tendsto (fun n : ℕ ↦ (n : ℝ) * u n ^ k * τ) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun n ↦ ?_)
      (fun n ↦ ?_)
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (hu n).le k)) hτ.le
    · have hpow_pos : 0 < u n ^ k := Real.rpow_pos_of_pos (hu n) k
      nlinarith [wardowski_add_le_iterate_bound hstep n]
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * u n ^ k) atTop (nhds 0) := by
    simpa only [mul_div_cancel_right₀ _ hτ.ne', zero_div] using hmul_tau.div_const τ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmul.eventually (gt_mem_nhds zero_lt_one))
  let M : ℕ := max N 1
  rw [← summable_nat_add_iff M]
  have hp_gt : 1 < 1 / k := one_lt_one_div hk.1 hk.2
  have hpseries : Summable (fun n : ℕ ↦ 1 / ((n + M : ℕ) : ℝ) ^ (1 / k)) :=
    (summable_nat_add_iff M).mpr (Real.summable_one_div_nat_rpow.mpr hp_gt)
  refine Summable.of_nonneg_of_le (fun n ↦ (hu (n + M)).le) (fun n ↦ ?_) hpseries
  have hnM : N ≤ n + M := le_trans (le_max_left N 1) (Nat.le_add_left M n)
  have hposM : (0 : ℝ) < ((n + M : ℕ) : ℝ) := by
    have : 1 ≤ n + M := le_trans (le_max_right N 1) (Nat.le_add_left M n)
    exact_mod_cast this
  have hlt1 : ((n + M : ℕ) : ℝ) * u (n + M) ^ k ≤ 1 := (hN (n + M) hnM).le
  have hpow_le : u (n + M) ^ k ≤ 1 / ((n + M : ℕ) : ℝ) := (le_div_iff₀' hposM).mpr hlt1
  have hinv_le := Real.rpow_le_rpow (Real.rpow_nonneg (hu (n + M)).le k) hpow_le
    (div_nonneg zero_le_one hk.1.le)
  rw [← Real.rpow_mul (hu (n + M)).le, mul_one_div_cancel hk.1.ne', Real.rpow_one,
    Real.div_rpow zero_le_one hposM.le, Real.one_rpow] at hinv_le
  exact hinv_le

variable {M : Type*} {F : ℝ → ℝ} {τ : ℝ} {φ : M → M}

/-- A self-map $\varphi : M \to M$ on a metric space is an *$(F, \tau)$-weak contraction* if
$F \in \mathcal{F}$, $\tau > 0$, and for all $x_1, x_2 \in M$ with $\varphi(x_1) \neq \varphi(x_2)$,
$\tau + F(d(\varphi x_1, \varphi x_2)) \le F(M_d(\varphi x_1, \varphi x_2, x_1, x_2))$. -/
def IsFWeakContractionWith [MetricSpace M] (F : ℝ → ℝ) (τ : ℝ) (φ : M → M) : Prop :=
  IsWardowskiFunction F ∧ 0 < τ ∧
    ∀ x₁ x₂ : M, φ x₁ ≠ φ x₂ →
      τ + F (dist (φ x₁) (φ x₂)) ≤ F (ciricQuadMax (φ x₁) (φ x₂) x₁ x₂)

/-- Definitional unfolding of `IsFWeakContractionWith`. -/
lemma isFWeakContractionWith_def [MetricSpace M] (F : ℝ → ℝ) (τ : ℝ) (φ : M → M) :
    IsFWeakContractionWith F τ φ = (IsWardowskiFunction F ∧ 0 < τ ∧
      ∀ x₁ x₂ : M, φ x₁ ≠ φ x₂ →
        τ + F (dist (φ x₁) (φ x₂)) ≤ F (ciricQuadMax (φ x₁) (φ x₂) x₁ x₂)) := by
  rfl

/-- Unfolding characterization of `IsFWeakContractionWith`. -/
@[simp, grind =]
lemma isFWeakContractionWith_iff [MetricSpace M] {F : ℝ → ℝ} {τ : ℝ} {φ : M → M} :
    IsFWeakContractionWith F τ φ ↔
      IsWardowskiFunction F ∧ 0 < τ ∧
        ∀ x₁ x₂ : M, φ x₁ ≠ φ x₂ →
          τ + F (dist (φ x₁) (φ x₂)) ≤ F (ciricQuadMax (φ x₁) (φ x₂) x₁ x₂) :=
  Iff.rfl

/-- The control function $F$ of an $(F, \tau)$-weak contraction belongs to Wardowski's family
$\mathcal{F}$. -/
lemma IsFWeakContractionWith.isWardowskiFunction [MetricSpace M]
    (h : IsFWeakContractionWith F τ φ) : IsWardowskiFunction F :=
  h.1

/-- The shift constant $\tau$ of an $(F, \tau)$-weak contraction is strictly positive. -/
lemma IsFWeakContractionWith.tau_pos [MetricSpace M] (h : IsFWeakContractionWith F τ φ) :
    0 < τ :=
  h.2.1

/-- The weak contractive inequality $\tau + F(d(\varphi x_1, \varphi x_2)) \le
F(M_d(\varphi x_1, \varphi x_2, x_1, x_2))$ whenever $\varphi(x_1) \neq \varphi(x_2)$. -/
lemma IsFWeakContractionWith.add_apply_le [MetricSpace M] (h : IsFWeakContractionWith F τ φ)
    {x₁ x₂ : M} (hne : φ x₁ ≠ φ x₂) :
    τ + F (dist (φ x₁) (φ x₂)) ≤ F (ciricQuadMax (φ x₁) (φ x₂) x₁ x₂) :=
  h.2.2 x₁ x₂ hne

/-- Whenever $\varphi(x_1) \neq \varphi(x_2)$, an $(F, \tau)$-weak contraction satisfies
$d(\varphi x_1, \varphi x_2) < M_d(\varphi x_1, \varphi x_2, x_1, x_2)$. -/
lemma IsFWeakContractionWith.dist_lt_ciricQuadMax [MetricSpace M]
    (h : IsFWeakContractionWith F τ φ) {x₁ x₂ : M} (hne : φ x₁ ≠ φ x₂) :
    dist (φ x₁) (φ x₂) < ciricQuadMax (φ x₁) (φ x₂) x₁ x₂ :=
  h.1.lt_of_add_le h.2.1 (h.add_apply_le hne) (dist_pos.mpr hne)
    (ciricQuadMax_pos_of_ne x₁ x₂ hne)

/-- A self-map $\varphi : M \to M$ on a metric space is an *$F$-weak contraction* if there exists
$\tau > 0$ witnessing `IsFWeakContractionWith F τ φ`. -/
def IsFWeakContraction [MetricSpace M] (F : ℝ → ℝ) (φ : M → M) : Prop :=
  ∃ τ : ℝ, IsFWeakContractionWith F τ φ

/-- Definitional unfolding of `IsFWeakContraction`. -/
lemma isFWeakContraction_def [MetricSpace M] (F : ℝ → ℝ) (φ : M → M) :
    IsFWeakContraction F φ = ∃ τ : ℝ, IsFWeakContractionWith F τ φ := by
  rfl

/-- Unfolding characterization of `IsFWeakContraction`. -/
@[simp, grind =]
lemma isFWeakContraction_iff [MetricSpace M] {F : ℝ → ℝ} {φ : M → M} :
    IsFWeakContraction F φ ↔ ∃ τ : ℝ, IsFWeakContractionWith F τ φ :=
  Iff.rfl

/-- Every $(F, \tau)$-weak contraction is an $F$-weak contraction. -/
lemma IsFWeakContractionWith.isFWeakContraction [MetricSpace M]
    (h : IsFWeakContractionWith F τ φ) : IsFWeakContraction F φ :=
  ⟨τ, h⟩

/-- The control function $F$ of an $F$-weak contraction belongs to Wardowski's family
$\mathcal{F}$. -/
lemma IsFWeakContraction.isWardowskiFunction [MetricSpace M] (h : IsFWeakContraction F φ) :
    IsWardowskiFunction F :=
  let ⟨_, hτ⟩ := h
  hτ.isWardowskiFunction

/-- Every Wardowski $(F, \tau)$-contraction on a metric space is an $(F, \tau)$-weak
contraction. -/
theorem IsFContractionWith.isFWeakContractionWith [MetricSpace M]
    (h : IsFContractionWith F τ φ) : IsFWeakContractionWith F τ φ := by
  refine ⟨h.isWardowskiFunction, h.tau_pos, fun x₁ x₂ hne ↦ ?_⟩
  have hpos : 0 < dist (φ x₁) (φ x₂) := dist_pos.mpr hne
  have hxy : 0 < dist x₁ x₂ := h.dist_pos_of_apply_pos hpos
  have hle : dist x₁ x₂ ≤ ciricQuadMax (φ x₁) (φ x₂) x₁ x₂ :=
    dist_right_pair_le_ciricQuadMax (φ x₁) (φ x₂) x₁ x₂
  exact (h.add_apply_le hpos).trans
    ((h.isWardowskiFunction.le_iff_le hxy (hxy.trans_le hle)).mpr hle)

/-- Every Wardowski $F$-contraction on a metric space is an $F$-weak contraction. -/
theorem IsFContraction.isFWeakContraction [MetricSpace M] (h : IsFContraction F φ) :
    IsFWeakContraction F φ :=
  let ⟨_, hτ⟩ := h
  ⟨_, IsFContractionWith.isFWeakContractionWith hτ⟩

/-- Every Picard orbit of an $(F, \tau)$-weak contraction on a metric space is a Cauchy sequence.
-/
theorem IsFWeakContractionWith.cauchySeq_iterate [MetricSpace M]
    (h : IsFWeakContractionWith F τ φ) (x₀ : M) : CauchySeq (fun i ↦ φ^[i] x₀) := by
  by_cases hhit : ∃ i₀ : ℕ, φ^[i₀] x₀ = φ^[i₀ + 1] x₀
  · obtain ⟨i₀, hi₀⟩ := hhit
    have hconst : ∀ k : ℕ, φ^[i₀ + k] x₀ = φ^[i₀] x₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply' φ, ih,
          ← Function.iterate_succ_apply' φ, ← hi₀]
    rw [Metric.cauchySeq_iff]
    intro ε hε
    refine ⟨i₀, fun m hm n hn ↦ ?_⟩
    have hm_eq : φ^[m] x₀ = φ^[i₀] x₀ := by
      rw [show m = i₀ + (m - i₀) from (Nat.add_sub_of_le hm).symm]
      exact hconst (m - i₀)
    have hn_eq : φ^[n] x₀ = φ^[i₀] x₀ := by
      rw [show n = i₀ + (n - i₀) from (Nat.add_sub_of_le hn).symm]
      exact hconst (n - i₀)
    rw [hm_eq, hn_eq, dist_self]
    exact hε
  · push Not at hhit
    let d : ℕ → ℝ := fun i ↦ dist (φ^[i] x₀) (φ^[i + 1] x₀)
    have hd_pos : ∀ i : ℕ, 0 < d i := fun i ↦ dist_pos.mpr (hhit i)
    have hstep : ∀ i : ℕ, τ + F (d (i + 1)) ≤ F (d i) := fun i ↦ by
      have hne : φ (φ^[i + 1] x₀) ≠ φ (φ^[i] x₀) := by
        rw [← Function.iterate_succ_apply' φ, ← Function.iterate_succ_apply' φ]
        exact (hhit (i + 1)).symm
      have hcontr := h.add_apply_le hne
      rw [← Function.iterate_succ_apply' φ, ← Function.iterate_succ_apply' φ] at hcontr
      have hquad_pos : 0 < ciricQuadMax (φ^[i + 2] x₀) (φ^[i + 1] x₀) (φ^[i + 1] x₀) (φ^[i] x₀) :=
        ciricQuadMax_pos_of_ne _ _ (hhit (i + 1)).symm
      have hmax_pos : 0 < max (d (i + 1)) (d i) := lt_max_of_lt_left (hd_pos (i + 1))
      have hle_max : F (ciricQuadMax (φ^[i + 2] x₀) (φ^[i + 1] x₀) (φ^[i + 1] x₀) (φ^[i] x₀)) ≤
          F (max (d (i + 1)) (d i)) := by
        refine (h.isWardowskiFunction.le_iff_le hquad_pos hmax_pos).mpr ?_
        have hstep_le := ciricQuadMax_step_le (φ^[i + 2] x₀) (φ^[i + 1] x₀) (φ^[i] x₀)
        simpa only [d, dist_comm (φ^[i + 1] x₀) (φ^[i] x₀)] using hstep_le
      have hle_both : τ + F (d (i + 1)) ≤ F (max (d (i + 1)) (d i)) := by
        have hcomb := hcontr.trans hle_max
        rwa [dist_comm (φ^[i + 2] x₀) (φ^[i + 1] x₀)] at hcomb
      have hlt_prev : d (i + 1) < d i := by
        by_contra hnot
        have hle_cur : d i ≤ d (i + 1) := not_lt.mp hnot
        rw [max_eq_left hle_cur] at hle_both
        linarith [h.tau_pos]
      rwa [max_eq_right hlt_prev.le] at hle_both
    exact cauchySeq_of_summable_dist
      (IsWardowskiFunction.summable_of_add_le h.isWardowskiFunction h.tau_pos hd_pos hstep)

/-- Every Picard orbit of an $F$-weak contraction on a metric space is a Cauchy sequence. -/
theorem IsFWeakContraction.cauchySeq_iterate [MetricSpace M] (h : IsFWeakContraction F φ)
    (x₀ : M) : CauchySeq (fun i ↦ φ^[i] x₀) :=
  let ⟨_, hτ⟩ := h
  hτ.cauchySeq_iterate x₀

private lemma exists_tendsto_isFixedPt_of_isFWeakContractionWith [MetricSpace M] [CompleteSpace M]
    (h : IsFWeakContractionWith F τ φ) (hcont : Continuous φ ∨ ContinuousOn F (Set.Ioi 0))
    (x₀ : M) :
    ∃ xStar : M, Tendsto (fun i ↦ φ^[i] x₀) atTop (𝓝 xStar) ∧ Function.IsFixedPt φ xStar := by
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate x₀)
  refine ⟨xStar, hxStar, ?_⟩
  rcases hcont with hφ | hFcont
  · exact isFixedPt_of_tendsto_iterate hxStar hφ.continuousAt
  · by_contra hne
    have hne' : xStar ≠ φ xStar := fun heq ↦ hne heq.symm
    have hx1 : Tendsto (fun i ↦ φ^[i + 1] x₀) atTop (𝓝 xStar) :=
      (tendsto_add_atTop_iff_nat 1).mpr hxStar
    have hev_ne : ∀ᶠ i in atTop, φ (φ^[i] x₀) ≠ φ xStar := by
      filter_upwards [hx1.eventually_ne hne'] with i hi
      rwa [← Function.iterate_succ_apply' φ]
    have hev_le : ∀ᶠ i in atTop,
        τ + F (dist (φ^[i + 1] x₀) (φ xStar)) ≤
          F (ciricQuadMax (φ^[i + 1] x₀) (φ xStar) (φ^[i] x₀) xStar) := by
      filter_upwards [hev_ne] with i hi
      have hcontr := h.add_apply_le hi
      rwa [← Function.iterate_succ_apply' φ] at hcontr
    let L : ℝ := dist xStar (φ xStar)
    have hL_pos : 0 < L := dist_pos.mpr hne'
    have hF_at : ContinuousAt F L := hFcont.continuousAt (isOpen_Ioi.mem_nhds hL_pos)
    have htend_lhs :
        Tendsto (fun i ↦ τ + F (dist (φ^[i + 1] x₀) (φ xStar))) atTop (𝓝 (τ + F L)) :=
      tendsto_const_nhds.add (hF_at.tendsto.comp (hx1.dist tendsto_const_nhds))
    have htend_arg :
        Tendsto (fun i ↦ ciricQuadMax (φ^[i + 1] x₀) (φ xStar) (φ^[i] x₀) xStar) atTop
          (𝓝 L) := by
      have ht1 : Tendsto (fun i ↦ dist (φ^[i] x₀) xStar) atTop (𝓝 0) := by
        simpa only [dist_self] using hxStar.dist (tendsto_const_nhds (x := xStar))
      have ht2 : Tendsto (fun _ : ℕ ↦ dist (φ xStar) xStar) atTop (𝓝 L) := by
        simpa only [L, dist_comm] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ dist (φ xStar) xStar) atTop
            (𝓝 (dist (φ xStar) xStar)))
      have ht3 : Tendsto (fun i ↦ dist (φ^[i + 1] x₀) (φ^[i] x₀)) atTop (𝓝 0) := by
        simpa only [dist_self] using hx1.dist hxStar
      have ht4 : Tendsto (fun i ↦ (dist (φ xStar) (φ^[i] x₀) + dist (φ^[i + 1] x₀) xStar) / 2)
          atTop (𝓝 (L / 2)) := by
        have ht4a : Tendsto (fun i ↦ dist (φ xStar) (φ^[i] x₀)) atTop (𝓝 L) := by
          simpa only [L, dist_comm] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ φ xStar) atTop (𝓝 (φ xStar))).dist hxStar
        have ht4b : Tendsto (fun i ↦ dist (φ^[i + 1] x₀) xStar) atTop (𝓝 0) := by
          simpa only [dist_self] using hx1.dist (tendsto_const_nhds (x := xStar))
        simpa only [add_zero] using (ht4a.add ht4b).div_const 2
      have hmax := ht1.max (ht2.max (ht3.max ht4))
      have hlim_eq : max 0 (max L (max 0 (L / 2))) = L := by
        have h0 : 0 ≤ L := hL_pos.le
        simp [h0, show L / 2 ≤ L by linarith]
      simpa only [ciricQuadMax_apply, hlim_eq] using hmax
    have htend_rhs :
        Tendsto (fun i ↦ F (ciricQuadMax (φ^[i + 1] x₀) (φ xStar) (φ^[i] x₀) xStar)) atTop
          (𝓝 (F L)) :=
      hF_at.tendsto.comp htend_arg
    have hlim_le : τ + F L ≤ F L := le_of_tendsto_of_tendsto htend_lhs htend_rhs hev_le
    linarith [h.tau_pos]

/-- **Wardowski–Dung Fixed-Point Theorem**: on a nonempty complete metric space, every $F$-weak
contraction $\varphi$ such that either $\varphi$ is continuous or $F$ is continuous on $(0, \infty)$
has a unique fixed point $x^*$, and every Picard orbit $(\varphi^{[i]}(x_0))_{i \in \mathbb{N}}$
converges to $x^*$. -/
theorem existsUnique_fixedPt_of_isFWeakContraction {M : Type*} [MetricSpace M] [CompleteSpace M]
    [Nonempty M] {F : ℝ → ℝ} {φ : M → M} (hF_weak : IsFWeakContraction F φ)
    (hcont : Continuous φ ∨ ContinuousOn F (Set.Ioi 0)) :
    ∃ xStar : M, Function.IsFixedPt φ xStar ∧ (∀ y : M, Function.IsFixedPt φ y → y = xStar) ∧
      (∀ x₀ : M, Tendsto (fun i ↦ φ^[i] x₀) atTop (𝓝 xStar)) := by
  obtain ⟨τ, h⟩ := hF_weak
  have huniq : ∀ y z : M, Function.IsFixedPt φ y → Function.IsFixedPt φ z → y = z := by
    intro y z hy hz
    by_contra hne
    have hφ_ne : φ y ≠ φ z := by
      rwa [hy.eq, hz.eq]
    have hcontr := h.add_apply_le hφ_ne
    rw [hy.eq, hz.eq, ciricQuadMax_self_pairs] at hcontr
    linarith [h.tau_pos]
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨xStar, -, hxStar_fp⟩ := exists_tendsto_isFixedPt_of_isFWeakContractionWith h hcont x₀
  refine ⟨xStar, hxStar_fp, fun y hy ↦ huniq y xStar hy hxStar_fp, fun y₀ ↦ ?_⟩
  obtain ⟨z, hz_tend, hz_fp⟩ := exists_tendsto_isFixedPt_of_isFWeakContractionWith h hcont y₀
  rwa [huniq z xStar hz_fp hxStar_fp] at hz_tend

/-- Variant of `existsUnique_fixedPt_of_isFWeakContraction` assuming global continuity of $F$ on
$\mathbb{R}$ when $\varphi$ is not assumed continuous. -/
theorem existsUnique_fixedPt_of_isFWeakContraction_continuous {M : Type*} [MetricSpace M]
    [CompleteSpace M] [Nonempty M] {F : ℝ → ℝ} {φ : M → M} (hF_weak : IsFWeakContraction F φ)
    (hcont : Continuous φ ∨ Continuous F) :
    ∃ xStar : M, Function.IsFixedPt φ xStar ∧ (∀ y : M, Function.IsFixedPt φ y → y = xStar) ∧
      (∀ x₀ : M, Tendsto (fun i ↦ φ^[i] x₀) atTop (𝓝 xStar)) :=
  existsUnique_fixedPt_of_isFWeakContraction hF_weak (hcont.imp id Continuous.continuousOn)

/-- Non-vacuity witness: the halving map $x \mapsto x / 2$ on $\mathbb{R}$ is an
$F$-weak contraction for $F = \ln$. -/
theorem isFWeakContraction_half : IsFWeakContraction Real.log (fun x : ℝ ↦ x / 2) :=
  IsFContraction.isFWeakContraction isFContraction_half

/-- Non-tautology witness: the identity map on $\mathbb{R}$ is not an $F$-weak contraction for any
$F : \mathbb{R} \to \mathbb{R}$. -/
theorem not_isFWeakContraction_id (F : ℝ → ℝ) : ¬ IsFWeakContraction F (id : ℝ → ℝ) := by
  intro ⟨τ, h⟩
  have hcontr := h.add_apply_le (show (id : ℝ → ℝ) 0 ≠ id 1 by norm_num)
  simp only [id_eq, ciricQuadMax_self_pairs] at hcontr
  linarith [h.tau_pos]

/-- Non-vacuity witness for `existsUnique_fixedPt_of_isFWeakContraction`: the halving map
$x \mapsto x / 2$ on $\mathbb{R}$ admits a unique fixed point ($0$), and every Picard orbit
converges to it. -/
theorem existsUnique_fixedPt_half :
    ∃ xStar : ℝ, Function.IsFixedPt (fun x : ℝ ↦ x / 2) xStar ∧
      (∀ y : ℝ, Function.IsFixedPt (fun x : ℝ ↦ x / 2) y → y = xStar) ∧
      (∀ x₀ : ℝ, Tendsto (fun i ↦ (fun x : ℝ ↦ x / 2)^[i] x₀) atTop (𝓝 xStar)) ∧
      xStar = 0 := by
  obtain ⟨xStar, hfp, huniq, htend⟩ :=
    existsUnique_fixedPt_of_isFWeakContraction isFWeakContraction_half
      (Or.inl (continuous_id.div_const 2))
  exact ⟨xStar, hfp, huniq, htend, (huniq 0 (by simp [Function.IsFixedPt])).symm⟩

end FWeakContraction

end Papers.arxiv_2204_07831
