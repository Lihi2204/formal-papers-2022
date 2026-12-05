module

public import PaperLib.Analysis.FixedPoint.AsymptoticallyNonexpansive
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2202_12728.Defs

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Separating Examples and Infinite-Dimensional Witnesses for Graph-Nonexpansive Maps

This module formalizes the separating construction on $\ell^2(\mathbb{N}; \mathbb{R})$ from
Section 3 together with infinite-dimensional intended-domain witnesses verifying the joint
satisfiability of all hypotheses in Sections 3 and 4 of Asrifa Sultana, *Weak convergence of the
iterations for asymptotically $G$-nonexpansive maps on Banach spaces with a graph*
(`arXiv:2202.12728v1`):

1. **Literal non-invariance disproof and coordinate-aligned separation on
   $\ell^2(\mathbb{N}; \mathbb{R})$**:
   On $K = \overline{B}(0, \frac{1}{2}) \cup \{e_0\}$ (`sultanaExampleSet`) with proximity digraph
   `sultanaExampleDigraph`, the literal right-shifted map `sultanaLiteralMap` sends $e_0 \in K$ to
   $e_1 \notin K$ (`not_mapsTo_sultanaLiteralMap`), whereas the coordinate-aligned map
   `sultanaRepairedMap` preserves $K$, is asymptotically $G$-nonexpansive on $K$, and is not
   asymptotically nonexpansive on $K$
   (`exists_isAsymptoticallyGNonexpansiveOn_not_isAsymptoticallyNonexpansiveOn`).
2. **Infinite-dimensional ordered $L^2(\mathbb{N})$ witness (`orderedL2WitnessSet`,
   `orderedL2WitnessMap`)**:
   On $L^2(\mathbb{N}, \mathrm{count})$ with `Digraph.leDigraph`,
   $K = \overline{B}(0, 1) \cap \{x \mid x \le e_0\}$, and
   $T(x) = \frac{1}{2} x + \frac{1}{2} e_0$ from $x_0 = 0$, all Section 3 hypotheses hold jointly
   (`orderedL2Witness_joint_satisfiability`).
3. **Infinite-dimensional multi-step locally nonexpansive witness (`localWitnessSet`,
   `localWitnessMap`, `localWitnessStart`)**:
   On $\ell^2(\mathbb{N}; \mathbb{R})$ with $K = \overline{B}(0, 1)$, $\varepsilon = \frac{1}{2}$,
   $T(x) = \frac{1}{2} x + \frac{1}{2} e_0$, and $x_0 = -e_0$, all Section 4 hypotheses hold with
   asymptotic radius $0 < \frac{1}{2}$ while $\|x_0 - T(x_0)\|_2 = 1 \ge \frac{1}{2}$ forces
   $L \ge 2$ convex-walk subdivision (`localWitness_joint_satisfiability`).

## Main declarations

- `sultanaExampleSet`, `sultanaExampleSet_def`, `mem_sultanaExampleSet_iff`,
  `sultanaExampleSet_nonempty`, `sultanaExampleDigraph`, `sultanaExampleDigraph_def`,
  `sultanaExampleDigraph_adj`, `isReflexive_sultanaExampleDigraph`,
  `sultanaExampleDigraph_adj_cases`
- `sultanaLiteralMap`, `sultanaLiteralMap_def`, `sultanaLiteralMap_apply_zero`,
  `sultanaLiteralMap_apply_one`, `sultanaLiteralMap_apply_add_two`,
  `sultanaLiteralMap_apply_add_two_of_mem_Icc`, `sultanaLiteralMap_single_zero`,
  `not_mapsTo_sultanaLiteralMap`
- `sultanaRepairedMap`, `sultanaRepairedMap_def`, `sultanaRepairedMap_apply_zero`,
  `sultanaRepairedMap_apply_succ`, `sultanaRepairedMap_apply_succ_of_mem_Icc`,
  `sultanaRepairedMap_zero`, `sultanaRepairedMap_single_zero_one`, `mapsTo_sultanaRepairedMap`,
  `isAsymptoticallyGNonexpansiveOn_sultanaRepairedMap`,
  `not_isAsymptoticallyNonexpansiveOn_sultanaRepairedMap`,
  `exists_isAsymptoticallyGNonexpansiveOn_not_isAsymptoticallyNonexpansiveOn`
- `orderedL2Basis`, `orderedL2Basis_def`, `not_finiteDimensional_orderedL2`,
  `orderedL2WitnessSet`, `orderedL2WitnessSet_def`, `mem_orderedL2WitnessSet_iff`,
  `orderedL2WitnessMap`, `orderedL2WitnessMap_def`, `orderedL2WitnessMap_apply`,
  `leDigraph_orderedL2_ne_top`, `leDigraph_orderedL2_ne_bot`,
  `orderedL2_weakLimit_le_of_monotone`, `orderedL2Witness_joint_satisfiability`
- `not_finiteDimensional_lp_two`, `localWitnessSet`, `localWitnessSet_def`,
  `mem_localWitnessSet_iff`, `localWitnessMap`, `localWitnessMap_def`, `localWitnessMap_apply`,
  `localWitnessStart`, `localWitnessStart_def`, `asymptoticRadiusOn_localWitnessStart`,
  `norm_localWitnessStart_sub_apply`, `not_adj_ltDistDigraph_localWitnessStart`,
  `exists_ge_two_mem_walkLengthSetOn_localWitnessStart`, `localWitness_joint_satisfiability`

## Source correspondence

- Specification file: `main.tex` (`arXiv:2202.12728v1`).
- Section 3, Remark 3.2 and Example 3.1 (lines 214–227): `sultanaExampleSet`,
  `sultanaExampleDigraph`, `sultanaLiteralMap`, `not_mapsTo_sultanaLiteralMap`,
  `sultanaRepairedMap`, `sultanaExampleDigraph_adj_cases`,
  `isAsymptoticallyGNonexpansiveOn_sultanaRepairedMap`,
  `not_isAsymptoticallyNonexpansiveOn_sultanaRepairedMap`,
  `exists_isAsymptoticallyGNonexpansiveOn_not_isAsymptoticallyNonexpansiveOn`.
- Section 3, Theorem 3.1, Theorem 3.2, and Corollary 3.1 (lines 247–345): `orderedL2Basis`,
  `orderedL2WitnessSet`, `orderedL2WitnessMap`, `orderedL2_weakLimit_le_of_monotone`,
  `orderedL2Witness_joint_satisfiability`.
- Section 4, Theorem 4.1 (lines 349–359): `localWitnessSet`, `localWitnessMap`,
  `localWitnessStart`, `asymptoticRadiusOn_localWitnessStart`, `norm_localWitnessStart_sub_apply`,
  `exists_ge_two_mem_walkLengthSetOn_localWitnessStart`, `localWitness_joint_satisfiability`.
-/

public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2202_12728

section SharedHelpers

private lemma norm_lp_two_le_of_forall_norm_le {u v : lp (fun _ : ℕ ↦ ℝ) 2} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : ℕ, ‖u i‖ ≤ C * ‖v i‖) : ‖u‖ ≤ C * ‖v‖ := by
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine lp.norm_le_of_forall_sum_le hp2 (mul_nonneg hC (norm_nonneg v)) fun s ↦ ?_
  calc ∑ i ∈ s, ‖u i‖ ^ (2 : ℝ≥0∞).toReal
      ≤ ∑ i ∈ s, C ^ 2 * ‖v i‖ ^ (2 : ℝ≥0∞).toReal := Finset.sum_le_sum fun i _ ↦ by
        rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two]
        nlinarith [h i, norm_nonneg (u i), (norm_nonneg (u i)).trans (h i)]
    _ = C ^ 2 * ∑ i ∈ s, ‖v i‖ ^ (2 : ℝ≥0∞).toReal := (Finset.mul_sum s _ _).symm
    _ ≤ C ^ 2 * ‖v‖ ^ (2 : ℝ≥0∞).toReal :=
        mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow hp2 v s) (sq_nonneg C)
    _ = (C * ‖v‖) ^ (2 : ℝ≥0∞).toReal := by
        rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two, mul_pow]

private lemma memℓp_two_of_tail_le {u : ℕ → ℝ} (p : ℕ) (v : lp (fun _ : ℕ ↦ ℝ) 2)
    (htail : ∀ k : ℕ, ‖u (p + k)‖ ≤ ‖v (k + 1)‖) : Memℓp u 2 := by
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine memℓp_gen' (C := (∑ i ∈ Finset.range p, ‖u i‖ ^ (2 : ℝ≥0∞).toReal) + ‖v‖ ^ (2 : ℝ))
    fun s ↦ ?_
  let N : ℕ := s.sup id + 1
  have hsub : s ⊆ Finset.range (p + N) := fun i hi ↦
    Finset.mem_range.mpr (by have hle : i ≤ s.sup id := Finset.le_sup (f := id) hi; omega)
  have hle1 : ∑ k ∈ Finset.range N, ‖u (p + k)‖ ^ (2 : ℝ≥0∞).toReal ≤
      ∑ k ∈ Finset.range N, ‖v (k + 1)‖ ^ (2 : ℝ≥0∞).toReal := Finset.sum_le_sum fun k _ ↦ by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two]
    nlinarith [htail k, norm_nonneg (u (p + k))]
  have hsum := lp.sum_rpow_le_norm_rpow hp2 v (Finset.range (N + 1))
  rw [Finset.sum_range_succ' _ N, ENNReal.toReal_ofNat] at hsum; rw [ENNReal.toReal_ofNat] at hle1
  calc ∑ i ∈ s, ‖u i‖ ^ (2 : ℝ≥0∞).toReal
      ≤ ∑ i ∈ Finset.range (p + N), ‖u i‖ ^ (2 : ℝ≥0∞).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (∑ i ∈ Finset.range p, ‖u i‖ ^ (2 : ℝ≥0∞).toReal) +
          ∑ k ∈ Finset.range N, ‖u (p + k)‖ ^ (2 : ℝ≥0∞).toReal := Finset.sum_range_add _ p N
    _ ≤ (∑ i ∈ Finset.range p, ‖u i‖ ^ (2 : ℝ≥0∞).toReal) + ‖v‖ ^ (2 : ℝ) := by
        rw [ENNReal.toReal_ofNat]
        linarith [Real.rpow_nonneg (norm_nonneg (v 0)) (2 : ℝ)]

private lemma iterate_half_smul_add_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (n : ℕ) (x : E) :
    (fun z : E ↦ (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • c)^[n] x - c = (1 / 2 : ℝ) ^ n • (x - c) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep : ((1 / 2 : ℝ) • (fun z : E ↦ (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • c)^[k] x +
        (1 / 2 : ℝ) • c) - c =
        (1 / 2 : ℝ) • ((fun z : E ↦ (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • c)^[k] x - c) := by module
    rw [hstep, ih, smul_smul, pow_succ']

private lemma isAsymptoticallyRegularOn_half_smul_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : Set E) (c : E) :
    IsAsymptoticallyRegularOn K (fun z : E ↦ (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • c) := by
  rw [isAsymptoticallyRegularOn_iff]; intro x _
  let T : E → E := fun z ↦ (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • c
  change Tendsto (fun n ↦ ‖T^[n + 1] x - T^[n] x‖) atTop (𝓝 0)
  have hnorm (n : ℕ) : ‖T^[n + 1] x - T^[n] x‖ = (1 / 2 : ℝ) ^ (n + 1) * ‖x - c‖ := by
    have hdiff : T^[n + 1] x - T^[n] x = (-((1 / 2 : ℝ) ^ (n + 1))) • (x - c) := by
      calc T^[n + 1] x - T^[n] x = (T^[n + 1] x - c) - (T^[n] x - c) := by abel
        _ = (1 / 2 : ℝ) ^ (n + 1) • (x - c) - (1 / 2 : ℝ) ^ n • (x - c) := by
            rw [iterate_half_smul_add_sub, iterate_half_smul_add_sub]
        _ = (-((1 / 2 : ℝ) ^ (n + 1))) • (x - c) := by rw [pow_succ]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  simp_rw [hnorm]
  simpa using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)).comp
      (tendsto_add_atTop_nat 1)).mul_const ‖x - c‖

/-- The real sequence space $\ell^2(\mathbb{N}; \mathbb{R})$ is infinite-dimensional over
$\mathbb{R}$. -/
theorem not_finiteDimensional_lp_two : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro _
  let δ : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ↦ lp.single 2 i (1 : ℝ)
  have hortho : Orthonormal ℝ δ := ⟨fun i ↦ by
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; norm_num,
    fun {i j} hij ↦ by
      dsimp only [δ]; rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hij,
        inner_zero_right]⟩
  have : Finite ℕ := hortho.linearIndependent.finite
  exact not_finite ℕ

end SharedHelpers

section SultanaExample

/-- The subset $\overline{B}(0, \frac{1}{2}) \cup \{e_0\} \subseteq \ell^2(\mathbb{N}; \mathbb{R})$
separating asymptotically $G$-nonexpansive maps from asymptotically nonexpansive maps. -/
noncomputable def sultanaExampleSet : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Metric.closedBall 0 (1 / 2) ∪ {lp.single 2 0 (1 : ℝ)}

/-- Definitional equality for `sultanaExampleSet`. -/
theorem sultanaExampleSet_def :
    sultanaExampleSet = Metric.closedBall 0 (1 / 2) ∪ {lp.single 2 0 (1 : ℝ)} := by rfl

@[simp, grind =]
theorem mem_sultanaExampleSet_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ sultanaExampleSet ↔ ‖x‖ ≤ 1 / 2 ∨ x = lp.single 2 0 (1 : ℝ) := by
  simp [sultanaExampleSet_def, Metric.mem_closedBall, dist_zero_right, or_comm]

/-- The domain `sultanaExampleSet` is nonempty. -/
theorem sultanaExampleSet_nonempty : sultanaExampleSet.Nonempty :=
  ⟨0, mem_sultanaExampleSet_iff.mpr (.inl (by norm_num))⟩

/-- The $\frac{1}{2}$-proximity threshold digraph on $\ell^2(\mathbb{N}; \mathbb{R})$, with an edge
$(x, y)$ precisely when $\|x - y\|_2 < \frac{1}{2}$. -/
noncomputable def sultanaExampleDigraph : Digraph (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Digraph.ltDistDigraph (lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2)

/-- Definitional equality for `sultanaExampleDigraph`. -/
theorem sultanaExampleDigraph_def :
    sultanaExampleDigraph = Digraph.ltDistDigraph (lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2) := by rfl

@[simp, grind =]
theorem sultanaExampleDigraph_adj {x y : lp (fun _ : ℕ ↦ ℝ) 2} :
    sultanaExampleDigraph.Adj x y ↔ ‖x - y‖ < 1 / 2 := by
  rw [sultanaExampleDigraph_def, Digraph.ltDistDigraph_adj_iff_norm_sub_lt]

/-- The proximity digraph `sultanaExampleDigraph` is reflexive. -/
theorem isReflexive_sultanaExampleDigraph : sultanaExampleDigraph.IsReflexive := by
  rw [sultanaExampleDigraph_def]; exact Digraph.isReflexive_ltDistDigraph (by norm_num)

/-- Every directed edge of `sultanaExampleDigraph` with both endpoints in `sultanaExampleSet`
either has both endpoints in $\overline{B}(0, \frac{1}{2})$ or is the self-loop $(e_0, e_0)$. -/
theorem sultanaExampleDigraph_adj_cases {x y : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x ∈ sultanaExampleSet)
    (hy : y ∈ sultanaExampleSet) (hxy : sultanaExampleDigraph.Adj x y) :
    (x ∈ Metric.closedBall 0 (1 / 2) ∧ y ∈ Metric.closedBall 0 (1 / 2)) ∨
      (x = lp.single 2 0 (1 : ℝ) ∧ y = lp.single 2 0 (1 : ℝ)) := by
  rw [sultanaExampleDigraph_adj] at hxy
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he0 : ‖e₀‖ = 1 := by rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; norm_num
  rcases mem_sultanaExampleSet_iff.mp hx with hxB | rfl <;>
    rcases mem_sultanaExampleSet_iff.mp hy with hyB | rfl
  · exact .inl ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hxB,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hyB⟩
  · exfalso
    have htri := norm_add_le (e₀ - x) x
    rw [sub_add_cancel, norm_sub_rev] at htri; linarith
  · exfalso
    have htri := norm_add_le (e₀ - y) y
    rw [sub_add_cancel] at htri; linarith
  · exact .inr ⟨rfl, rfl⟩

private noncomputable def sultanaLiteralCoord (b : ℕ → ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (x 0) ^ 2
  | m + 2 => (Set.projIcc (-1 : ℝ) 1 (by norm_num) (b (m + 2)) : ℝ) * x (m + 1)

private lemma memℓp_sultanaLiteralCoord (b : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (sultanaLiteralCoord b x) 2 := by
  refine memℓp_two_of_tail_le 2 x fun k ↦ ?_
  rw [show 2 + k = k + 2 by omega]
  change ‖(Set.projIcc (-1 : ℝ) 1 _ (b (k + 2)) : ℝ) * x (k + 1)‖ ≤ ‖x (k + 1)‖
  have habs : ‖(Set.projIcc (-1 : ℝ) 1 (by norm_num) (b (k + 2)) : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]; exact (Set.projIcc (-1 : ℝ) 1 (by norm_num) (b (k + 2))).2
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) habs

/-- The literal right-shifted map on $\ell^2(\mathbb{N}; \mathbb{R})$ given on coordinates by
$(f(x))_0 = 0$, $(f(x))_1 = x_0^2$, and
$(f(x))_{m + 2} = \mathrm{proj}_{[-1, 1]}(b_{m + 2})\, x_{m + 1}$, matching
$(0, x_0^2, b_2 x_1, b_3 x_2, \dots)$ whenever $b_n \in [-1, 1]$ for all $n \ge 2$. -/
noncomputable def sultanaLiteralMap (b : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp (fun _ : ℕ ↦ ℝ) 2 := ⟨sultanaLiteralCoord b x, memℓp_sultanaLiteralCoord b x⟩

/-- Definitional coordinate formula for `sultanaLiteralMap`. -/
theorem sultanaLiteralMap_def (b : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (sultanaLiteralMap b x : ℕ → ℝ) = fun i ↦ match i with
      | 0 => 0
      | 1 => (x 0) ^ 2
      | m + 2 => (Set.projIcc (-1 : ℝ) 1 (by norm_num) (b (m + 2)) : ℝ) * x (m + 1) := by
  ext (_ | _ | m) <;> rfl

@[simp, grind =]
theorem sultanaLiteralMap_apply_zero (b : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    sultanaLiteralMap b x 0 = 0 := by rfl

@[simp, grind =]
theorem sultanaLiteralMap_apply_one (b : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    sultanaLiteralMap b x 1 = (x 0) ^ 2 := by rfl

@[simp, grind =]
theorem sultanaLiteralMap_apply_add_two (b : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (m : ℕ) :
    sultanaLiteralMap b x (m + 2) =
      (Set.projIcc (-1 : ℝ) 1 (by norm_num) (b (m + 2)) : ℝ) * x (m + 1) := by rfl

/-- When $b_{m + 2} \in [-1, 1]$ (in particular when $b_{m + 2} \in (0, 1)$), coordinate $m + 2$ of
`sultanaLiteralMap b x` equals $b_{m + 2} x_{m + 1}$. -/
theorem sultanaLiteralMap_apply_add_two_of_mem_Icc {b : ℕ → ℝ} {m : ℕ}
    (hb : b (m + 2) ∈ Set.Icc (-1 : ℝ) 1) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    sultanaLiteralMap b x (m + 2) = b (m + 2) * x (m + 1) := by
  rw [sultanaLiteralMap_apply_add_two, congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) hb)]

/-- For every $b : \mathbb{N} \to \mathbb{R}$, `sultanaLiteralMap b` sends $e_0$ to $e_1$. -/
theorem sultanaLiteralMap_single_zero (b : ℕ → ℝ) :
    sultanaLiteralMap b (lp.single 2 0 (1 : ℝ)) = lp.single 2 1 (1 : ℝ) := by
  ext (_ | _ | m) <;> simp [lp.single_apply]

/-- For every weight sequence $b : \mathbb{N} \to \mathbb{R}$, `sultanaLiteralMap b` fails to map
`sultanaExampleSet` into itself because $e_0 \in K$ maps to $e_1 \notin K$. -/
theorem not_mapsTo_sultanaLiteralMap (b : ℕ → ℝ) :
    ¬ Set.MapsTo (sultanaLiteralMap b) sultanaExampleSet sultanaExampleSet := by
  intro hMaps
  have he0 : lp.single 2 0 (1 : ℝ) ∈ sultanaExampleSet := mem_sultanaExampleSet_iff.mpr (.inr rfl)
  have he1 : lp.single 2 1 (1 : ℝ) ∈ sultanaExampleSet := by
    simpa only [sultanaLiteralMap_single_zero] using hMaps he0
  rcases mem_sultanaExampleSet_iff.mp he1 with hnorm | heq
  · rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] at hnorm; norm_num at hnorm
  · have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) heq
    simp [lp.single_apply] at h0

private noncomputable def sultanaRepairedCoord (b : ℕ → ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => (x 0) ^ 2
  | m + 1 => (Set.projIcc (0 : ℝ) 1 zero_le_one (b (m + 1)) : ℝ) * x (m + 1)

private lemma memℓp_sultanaRepairedCoord (b : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (sultanaRepairedCoord b x) 2 := by
  refine memℓp_two_of_tail_le 1 x fun k ↦ ?_
  rw [show 1 + k = k + 1 by omega]
  change ‖(Set.projIcc (0 : ℝ) 1 zero_le_one (b (k + 1)) : ℝ) * x (k + 1)‖ ≤ ‖x (k + 1)‖
  obtain ⟨hc0, hc1⟩ := (Set.projIcc (0 : ℝ) 1 zero_le_one (b (k + 1))).2
  rw [norm_mul, Real.norm_of_nonneg hc0]; exact mul_le_of_le_one_left (norm_nonneg _) hc1

/-- Coordinate-aligned nonlinear map on $\ell^2(\mathbb{N}; \mathbb{R})$ defined by
$(g(x))_0 = x_0^2$ and $(g(x))_{m + 1} = \mathrm{proj}_{[0, 1]}(b_{m + 1})\, x_{m + 1}$. -/
noncomputable def sultanaRepairedMap (b : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp (fun _ : ℕ ↦ ℝ) 2 := ⟨sultanaRepairedCoord b x, memℓp_sultanaRepairedCoord b x⟩

/-- Definitional coordinate formula for `sultanaRepairedMap`. -/
theorem sultanaRepairedMap_def (b : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (sultanaRepairedMap b x : ℕ → ℝ) = fun i ↦ match i with
      | 0 => (x 0) ^ 2
      | m + 1 => (Set.projIcc (0 : ℝ) 1 zero_le_one (b (m + 1)) : ℝ) * x (m + 1) := by
  ext (_ | m) <;> rfl

@[simp, grind =]
theorem sultanaRepairedMap_apply_zero (b : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    sultanaRepairedMap b x 0 = (x 0) ^ 2 := by rfl

@[simp, grind =]
theorem sultanaRepairedMap_apply_succ (b : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (m : ℕ) :
    sultanaRepairedMap b x (m + 1) =
      (Set.projIcc (0 : ℝ) 1 zero_le_one (b (m + 1)) : ℝ) * x (m + 1) := by rfl

/-- When $b_{m + 1} \in [0, 1]$, coordinate $m + 1$ of `sultanaRepairedMap b x` simplifies to
$b_{m + 1} x_{m + 1}$. -/
theorem sultanaRepairedMap_apply_succ_of_mem_Icc {b : ℕ → ℝ} {m : ℕ}
    (hb : b (m + 1) ∈ Set.Icc (0 : ℝ) 1) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    sultanaRepairedMap b x (m + 1) = b (m + 1) * x (m + 1) := by
  rw [sultanaRepairedMap_apply_succ, congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hb)]

@[simp]
theorem sultanaRepairedMap_zero (b : ℕ → ℝ) : sultanaRepairedMap b 0 = 0 := by
  ext (_ | m) <;> simp

/-- `sultanaRepairedMap b` fixes the isolated basis vector $e_0 = (1, 0, 0, \dots)$. -/
theorem sultanaRepairedMap_single_zero_one (b : ℕ → ℝ) :
    sultanaRepairedMap b (lp.single 2 0 (1 : ℝ)) = lp.single 2 0 (1 : ℝ) := by
  ext (_ | m) <;> simp [lp.single_apply]

private lemma mapsTo_sultanaRepairedMap_closedBall (b : ℕ → ℝ) :
    Set.MapsTo (sultanaRepairedMap b) (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2))
      (Metric.closedBall 0 (1 / 2)) := by
  intro x hx; rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  have hx0 : |x 0| ≤ 1 / 2 := by
    simpa [Real.norm_eq_abs] using
      (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x 0).trans hx
  have hle : ‖sultanaRepairedMap b x‖ ≤ 1 * ‖x‖ := by
    refine norm_lp_two_le_of_forall_norm_le zero_le_one fun i ↦ ?_
    rw [one_mul]; rcases i with _ | m
    · rw [sultanaRepairedMap_apply_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_nonneg (x 0)]
    · obtain ⟨hc0, hc1⟩ := (Set.projIcc (0 : ℝ) 1 zero_le_one (b (m + 1))).2
      rw [sultanaRepairedMap_apply_succ, norm_mul, Real.norm_of_nonneg hc0]
      exact mul_le_of_le_one_left (norm_nonneg _) hc1
  linarith

private lemma isNonexpansiveOn_sultanaRepairedMap_closedBall (b : ℕ → ℝ) :
    IsNonexpansiveOn (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2))
      (sultanaRepairedMap b) := by
  rw [isNonexpansiveOn_iff]; intro x hx y hy
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  have hx0 : |x 0| ≤ 1 / 2 := by
    simpa [Real.norm_eq_abs] using
      (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x 0).trans hx
  have hy0 : |y 0| ≤ 1 / 2 := by
    simpa [Real.norm_eq_abs] using
      (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) y 0).trans hy
  simpa only [one_mul] using norm_lp_two_le_of_forall_norm_le (C := 1) zero_le_one fun i ↦ by
    rw [one_mul]; rcases i with _ | m
    · simp only [lp.coeFn_sub, Pi.sub_apply, sultanaRepairedMap_apply_zero, Real.norm_eq_abs]
      have hfac : (x 0) ^ 2 - (y 0) ^ 2 = (x 0 + y 0) * (x 0 - y 0) := by ring
      rw [hfac, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ((abs_add_le _ _).trans (by linarith))
    · obtain ⟨hc0, hc1⟩ := (Set.projIcc (0 : ℝ) 1 zero_le_one (b (m + 1))).2
      simp only [lp.coeFn_sub, Pi.sub_apply, sultanaRepairedMap_apply_succ, ← mul_sub, norm_mul,
        Real.norm_of_nonneg hc0]
      exact mul_le_of_le_one_left (norm_nonneg _) hc1

/-- For every weight sequence $b : \mathbb{N} \to \mathbb{R}$, `sultanaRepairedMap b` maps
`sultanaExampleSet` into itself. -/
theorem mapsTo_sultanaRepairedMap (b : ℕ → ℝ) :
    Set.MapsTo (sultanaRepairedMap b) sultanaExampleSet sultanaExampleSet := by
  intro x hx
  rcases mem_sultanaExampleSet_iff.mp hx with hxB | rfl
  · have hB := mapsTo_sultanaRepairedMap_closedBall b
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hxB)
    exact mem_sultanaExampleSet_iff.mpr (.inl (by simpa [Metric.mem_closedBall] using hB))
  · rw [sultanaRepairedMap_single_zero_one]; exact mem_sultanaExampleSet_iff.mpr (.inr rfl)

/-- For every $b : \mathbb{N} \to \mathbb{R}$, `sultanaRepairedMap b` is asymptotically
`sultanaExampleDigraph`-nonexpansive on `sultanaExampleSet`. -/
theorem isAsymptoticallyGNonexpansiveOn_sultanaRepairedMap (b : ℕ → ℝ) :
    IsAsymptoticallyGNonexpansiveOn sultanaExampleDigraph sultanaExampleSet
      (sultanaRepairedMap b) := by
  rw [isAsymptoticallyGNonexpansiveOn_iff]
  have hne := isNonexpansiveOn_sultanaRepairedMap_closedBall b
  have hMapsB := mapsTo_sultanaRepairedMap_closedBall b
  refine ⟨fun x hx y hy hxy ↦ ?_, ⟨fun _ ↦ 1, tendsto_const_nhds, fun n _ x hx y hy hxy ↦ ?_⟩⟩
  · rcases sultanaExampleDigraph_adj_cases hx hy hxy with ⟨hxB, hyB⟩ | ⟨rfl, rfl⟩
    · rw [sultanaExampleDigraph_adj] at hxy ⊢
      exact (isNonexpansiveOn_iff.mp hne hxB hyB).trans_lt hxy
    · rw [sultanaRepairedMap_single_zero_one]; exact isReflexive_sultanaExampleDigraph _
  · rw [one_mul]
    rcases sultanaExampleDigraph_adj_cases hx hy hxy with ⟨hxB, hyB⟩ | ⟨rfl, rfl⟩
    · have hiter (m : ℕ) :
          ‖(sultanaRepairedMap b)^[m] x - (sultanaRepairedMap b)^[m] y‖ ≤ ‖x - y‖ := by
        induction m with
        | zero => exact le_rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact (isNonexpansiveOn_iff.mp hne (hMapsB.iterate k hxB) (hMapsB.iterate k hyB)).trans ih
      exact hiter n
    · simp

/-- For every $b : \mathbb{N} \to \mathbb{R}$, `sultanaRepairedMap b` is **not** asymptotically
nonexpansive on `sultanaExampleSet`: for $x = \frac{1}{2} e_0 \in K$ and $y = e_0 \in K$,
$\|g^i(x) - g^i(y)\|_2 \ge \frac{3}{4} = \frac{3}{2} \|x - y\|_2$ for all $i \ge 1$. -/
theorem not_isAsymptoticallyNonexpansiveOn_sultanaRepairedMap (b : ℕ → ℝ) :
    ¬ IsAsymptoticallyNonexpansiveOn sultanaExampleSet (sultanaRepairedMap b) := by
  rw [isAsymptoticallyNonexpansiveOn_iff]; rintro ⟨α, hα, hbound⟩
  let x : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 / 2 : ℝ)
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hp : (0 : ℝ≥0∞) < 2 := by norm_num
  have hxK : x ∈ sultanaExampleSet := by
    rw [mem_sultanaExampleSet_iff]; left; rw [lp.norm_single hp]; norm_num
  have hyK : y ∈ sultanaExampleSet := mem_sultanaExampleSet_iff.mpr (.inr rfl)
  have hxy_eq : x - y = lp.single 2 0 (-1 / 2 : ℝ) := by
    ext (_ | m) <;> simp [x, y, lp.single_apply]; norm_num
  have hxy_norm : ‖x - y‖ = 1 / 2 := by rw [hxy_eq, lp.norm_single hp]; norm_num
  have hx_iter (m : ℕ) :
      0 ≤ ((sultanaRepairedMap b)^[m + 1] x) 0 ∧ ((sultanaRepairedMap b)^[m + 1] x) 0 ≤ 1 / 4 := by
    induction m with
    | zero =>
      have hx1 : ((sultanaRepairedMap b)^[1] x) 0 = (1 / 2 : ℝ) ^ 2 := by simp [x, lp.single_apply]
      rw [hx1]; constructor <;> norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply' (sultanaRepairedMap b) (k + 1) x,
        sultanaRepairedMap_apply_zero]
      exact ⟨sq_nonneg _, by nlinarith [ih.1, ih.2]⟩
  have hy_iter (i : ℕ) : (sultanaRepairedMap b)^[i] y = y :=
    Function.iterate_fixed (sultanaRepairedMap_single_zero_one b) i
  have hα_ge : ∀ᶠ i in atTop, (3 / 2 : ℝ) ≤ α i := by
    filter_upwards [eventually_ge_atTop 1] with i hi
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = m + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
    have hcoord := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ((sultanaRepairedMap b)^[m + 1] x - (sultanaRepairedMap b)^[m + 1] y) 0
    have hval : (3 / 4 : ℝ) ≤
        ‖((sultanaRepairedMap b)^[m + 1] x - (sultanaRepairedMap b)^[m + 1] y) 0‖ := by
      rw [lp.coeFn_sub, Pi.sub_apply, hy_iter (m + 1), Real.norm_eq_abs]
      have hy0 : y 0 = 1 := by simp [y, lp.single_apply]
      rw [hy0]; linarith [(hx_iter m).2, le_abs_self (1 - ((sultanaRepairedMap b)^[m + 1] x) 0),
        abs_sub_comm (((sultanaRepairedMap b)^[m + 1] x) 0) 1]
    have hb := hbound (m + 1) (Nat.succ_pos m) hxK hyK
    rw [hxy_norm] at hb; linarith
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hα hα_ge]

/-- On $\ell^2(\mathbb{N}; \mathbb{R})$ equipped with `sultanaExampleDigraph`, there exists a
self-map of `sultanaExampleSet` that is asymptotically `sultanaExampleDigraph`-nonexpansive on
`sultanaExampleSet` yet not asymptotically nonexpansive on `sultanaExampleSet`. -/
theorem exists_isAsymptoticallyGNonexpansiveOn_not_isAsymptoticallyNonexpansiveOn :
    ∃ f : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2,
      Set.MapsTo f sultanaExampleSet sultanaExampleSet ∧
      IsAsymptoticallyGNonexpansiveOn sultanaExampleDigraph sultanaExampleSet f ∧
      ¬ IsAsymptoticallyNonexpansiveOn sultanaExampleSet f :=
  ⟨sultanaRepairedMap (fun _ ↦ 1 / 2), mapsTo_sultanaRepairedMap _,
    isAsymptoticallyGNonexpansiveOn_sultanaRepairedMap _,
    not_isAsymptoticallyNonexpansiveOn_sultanaRepairedMap _⟩

end SultanaExample

section OrderedL2Witness

/-- Standard indicator basis vector $\mathbf{1}_{\{i\}} \in L^2(\mathbb{N}, \mathrm{count})$. -/
noncomputable def orderedL2Basis (i : ℕ) : MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ) :=
  MeasureTheory.indicatorConstLp 2 (MeasurableSet.singleton i) (by simp) (1 : ℝ)

/-- Definitional equality for `orderedL2Basis`. -/
theorem orderedL2Basis_def (i : ℕ) :
    orderedL2Basis i =
      MeasureTheory.indicatorConstLp 2 (MeasurableSet.singleton i) (by simp) (1 : ℝ) := by rfl

private lemma inner_orderedL2Basis_eq_apply (i : ℕ)
    (f : MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) :
    inner ℝ (orderedL2Basis i) f = (f : ℕ → ℝ) i := by
  rw [orderedL2Basis_def, L2.inner_indicatorConstLp_one, MeasureTheory.integral_singleton,
    Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]

private lemma inner_orderedL2Basis_orderedL2Basis (i j : ℕ) :
    inner ℝ (orderedL2Basis i) (orderedL2Basis j) = if i = j then 1 else 0 := by
  have h := L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    (μ := (Measure.count : Measure ℕ)) (MeasurableSet.singleton i) (MeasurableSet.singleton j)
    (by simp) (by simp)
  rw [orderedL2Basis_def, orderedL2Basis_def, h]
  split_ifs with hij
  · subst hij; rw [Set.inter_self, Measure.real_def, Measure.count_singleton, ENNReal.toReal_one]
  · have hempty : ({i} ∩ {j} : Set ℕ) = ∅ := by ext k; simp; omega
    rw [hempty, Measure.real_def, measure_empty, ENNReal.toReal_zero]

private lemma norm_orderedL2Basis (i : ℕ) : ‖orderedL2Basis i‖ = 1 := by
  rw [orderedL2Basis_def, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one,
    Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, Real.one_rpow, mul_one]

private lemma orderedL2_le_iff_forall_inner
    {f g : MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)} :
    f ≤ g ↔ ∀ i : ℕ, inner ℝ (orderedL2Basis i) f ≤ inner ℝ (orderedL2Basis i) g := by
  have hle : f ≤ g ↔ ((f : ℕ → ℝ) ≤ᵐ[Measure.count] (g : ℕ → ℝ)) := by
    rw [← Subtype.coe_le_coe, ← AEEqFun.coeFn_le]
  rw [hle, Filter.EventuallyLE, Measure.ae_count_iff]
  exact forall_congr' fun i ↦ by rw [inner_orderedL2Basis_eq_apply, inner_orderedL2Basis_eq_apply]

/-- The ordered real Hilbert space $L^2(\mathbb{N}, \mathrm{count})$ is infinite-dimensional over
$\mathbb{R}$. -/
theorem not_finiteDimensional_orderedL2 :
    ¬ FiniteDimensional ℝ (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) := by
  intro _
  have hortho : Orthonormal ℝ orderedL2Basis := ⟨norm_orderedL2Basis, fun {i j} hij ↦ by
    dsimp only; simp [inner_orderedL2Basis_orderedL2Basis, hij]⟩
  have : Finite ℕ := hortho.linearIndependent.finite
  exact not_finite ℕ

/-- The directed order digraph `Digraph.leDigraph` on $L^2(\mathbb{N}, \mathrm{count})$ is strictly
smaller than `⊤` (since $\mathbf{1}_{\{1\}} \not\le \mathbf{1}_{\{0\}}$). -/
theorem leDigraph_orderedL2_ne_top :
    Digraph.leDigraph (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) ≠ ⊤ := by
  intro htop
  have hadj : (Digraph.leDigraph (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ))).Adj
      (orderedL2Basis 1) (orderedL2Basis 0) := by rw [htop]; trivial
  have hle := (orderedL2_le_iff_forall_inner.mp (Digraph.leDigraph_adj.mp hadj)) 1
  rw [inner_orderedL2Basis_orderedL2Basis, inner_orderedL2Basis_orderedL2Basis] at hle
  norm_num at hle

/-- The directed order digraph `Digraph.leDigraph` on $L^2(\mathbb{N}, \mathrm{count})$ is nonempty
(`≠ ⊥`). -/
theorem leDigraph_orderedL2_ne_bot :
    Digraph.leDigraph (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) ≠ ⊥ := by
  intro hbot
  have hadj : (Digraph.leDigraph (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ))).Adj 0 0 :=
    le_rfl
  rw [hbot] at hadj; exact hadj

/-- Nonempty, closed, convex, bounded domain
$K = \overline{B}(0, 1) \cap \{x \mid x \le \mathbf{1}_{\{0\}}\}$ in
$L^2(\mathbb{N}, \mathrm{count})$. -/
noncomputable def orderedL2WitnessSet : Set (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) :=
  Metric.closedBall 0 1 ∩ {x | x ≤ orderedL2Basis 0}

/-- Definitional equality for `orderedL2WitnessSet`. -/
theorem orderedL2WitnessSet_def :
    orderedL2WitnessSet = Metric.closedBall 0 1 ∩ {x | x ≤ orderedL2Basis 0} := by rfl

@[simp, grind =]
theorem mem_orderedL2WitnessSet_iff {x : MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)} :
    x ∈ orderedL2WitnessSet ↔ ‖x‖ ≤ 1 ∧ x ≤ orderedL2Basis 0 := by
  simp [orderedL2WitnessSet_def, Metric.mem_closedBall, dist_zero_right]

private lemma zero_mem_orderedL2WitnessSet :
    (0 : Lp ℝ 2 (Measure.count : Measure ℕ)) ∈ orderedL2WitnessSet := by
  refine mem_orderedL2WitnessSet_iff.mpr ⟨by simp, orderedL2_le_iff_forall_inner.mpr fun i ↦ ?_⟩
  rw [inner_zero_right, inner_orderedL2Basis_orderedL2Basis]; split_ifs <;> norm_num

private lemma isClosed_orderedL2WitnessSet : IsClosed orderedL2WitnessSet := by
  have heq : {x : Lp ℝ 2 (Measure.count : Measure ℕ) | x ≤ orderedL2Basis 0} =
      ⋂ i : ℕ, {x | inner ℝ (orderedL2Basis i) x ≤
        inner ℝ (orderedL2Basis i) (orderedL2Basis 0)} := by
    ext x; simp [orderedL2_le_iff_forall_inner]
  rw [orderedL2WitnessSet_def, heq]
  exact Metric.isClosed_closedBall.inter
    (isClosed_iInter fun i ↦ isClosed_le (continuous_const.inner continuous_id) continuous_const)

private lemma convex_orderedL2WitnessSet : Convex ℝ orderedL2WitnessSet := by
  refine (convex_closedBall (0 : Lp ℝ 2 (Measure.count : Measure ℕ)) 1).inter ?_
  intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq, orderedL2_le_iff_forall_inner] at hx hy ⊢; intro i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc a * inner ℝ (orderedL2Basis i) x + b * inner ℝ (orderedL2Basis i) y
      ≤ a * inner ℝ (orderedL2Basis i) (orderedL2Basis 0) +
          b * inner ℝ (orderedL2Basis i) (orderedL2Basis 0) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = (a + b) * inner ℝ (orderedL2Basis i) (orderedL2Basis 0) := by ring
    _ = inner ℝ (orderedL2Basis i) (orderedL2Basis 0) := by rw [hab, one_mul]

/-- Affine contraction $T(x) = \frac{1}{2} x + \frac{1}{2} \mathbf{1}_{\{0\}}$ on
$L^2(\mathbb{N}, \mathrm{count})$. -/
noncomputable def orderedL2WitnessMap (x : MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) :
    MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ) :=
  (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • orderedL2Basis 0

/-- Definitional equality for `orderedL2WitnessMap`. -/
theorem orderedL2WitnessMap_def :
    orderedL2WitnessMap = fun x ↦ (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • orderedL2Basis 0 := by rfl

@[simp, grind =]
theorem orderedL2WitnessMap_apply (x : MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) :
    orderedL2WitnessMap x = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • orderedL2Basis 0 := by rfl

private lemma mapsTo_orderedL2WitnessMap :
    Set.MapsTo orderedL2WitnessMap orderedL2WitnessSet orderedL2WitnessSet :=
  fun _ hx ↦ convex_orderedL2WitnessSet hx
    (mem_orderedL2WitnessSet_iff.mpr ⟨(norm_orderedL2Basis 0).le, le_rfl⟩)
    (by norm_num) (by norm_num) (by norm_num)

private lemma isMonotoneAsymptoticallyNonexpansiveOn_orderedL2WitnessMap :
    IsMonotoneAsymptoticallyNonexpansiveOn orderedL2WitnessSet orderedL2WitnessMap := by
  rw [isMonotoneAsymptoticallyNonexpansiveOn_iff]
  refine ⟨fun x _ y _ hxy ↦ ?_, ⟨fun _ ↦ 1, tendsto_const_nhds, fun n _ x _ y _ _ ↦ ?_⟩⟩
  · rw [orderedL2_le_iff_forall_inner] at hxy ⊢; intro i
    simp only [orderedL2WitnessMap_apply, inner_add_right, real_inner_smul_right]
    linarith [hxy i]
  · rw [one_mul]
    have hx := iterate_half_smul_add_sub (orderedL2Basis 0) n x
    have hy := iterate_half_smul_add_sub (orderedL2Basis 0) n y
    rw [← orderedL2WitnessMap_def] at hx hy
    have hsub : orderedL2WitnessMap^[n] x - orderedL2WitnessMap^[n] y =
        (1 / 2 : ℝ) ^ n • (x - y) := by
      calc orderedL2WitnessMap^[n] x - orderedL2WitnessMap^[n] y
          = (orderedL2WitnessMap^[n] x - orderedL2Basis 0) -
              (orderedL2WitnessMap^[n] y - orderedL2Basis 0) := by abel
        _ = (1 / 2 : ℝ) ^ n • (x - orderedL2Basis 0) -
              (1 / 2 : ℝ) ^ n • (y - orderedL2Basis 0) := by rw [hx, hy]
        _ = (1 / 2 : ℝ) ^ n • (x - y) := by module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1))

private lemma self_le_orderedL2WitnessMap {z : Lp ℝ 2 (Measure.count : Measure ℕ)}
    (hz : z ∈ orderedL2WitnessSet) : z ≤ orderedL2WitnessMap z := by
  have hze0 := (mem_orderedL2WitnessSet_iff.mp hz).2
  rw [orderedL2_le_iff_forall_inner] at hze0 ⊢; intro i
  simp only [orderedL2WitnessMap_apply, inner_add_right, real_inner_smul_right]; linarith [hze0 i]

/-- Weak-limit order preservation on $L^2(\mathbb{N}, \mathrm{count})$: if a nondecreasing sequence
$(y_n)_{n \in \mathbb{N}}$ has a subsequence $(y_{\varphi(k)})_{k \in \mathbb{N}}$ with
$\varphi(k) \to \infty$ converging weakly to $y^*$, then $y_{\varphi(k)} \le y^*$ for all $k$. -/
theorem orderedL2_weakLimit_le_of_monotone
    {y : ℕ → MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)} (hmono : ∀ n, y n ≤ y (n + 1))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {y_star : MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)}
    (hw : Tendsto (fun j ↦ toWeakSpace ℝ (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ))
      (y (φ j))) atTop
      (𝓝 (toWeakSpace ℝ (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) y_star)))
    (k : ℕ) : y (φ k) ≤ y_star := by
  have hy_mono : Monotone y := monotone_nat_of_le_succ hmono
  rw [orderedL2_le_iff_forall_inner]; intro i
  have hL := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw
    (InnerProductSpace.toDualMap ℝ (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ))
      (orderedL2Basis i))
  simp only [InnerProductSpace.toDualMap_apply_apply] at hL
  have hle : ∀ᶠ j in atTop,
      inner ℝ (orderedL2Basis i) (y (φ k)) ≤ inner ℝ (orderedL2Basis i) (y (φ j)) := by
    filter_upwards [hφ.eventually_ge_atTop (φ k)] with j hj
    exact orderedL2_le_iff_forall_inner.mp (hy_mono hj) i
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hL hle

/-- Joint infinite-dimensional non-vacuity witness on $L^2(\mathbb{N}, \mathrm{count})$ equipped
with `Digraph.leDigraph`, domain `orderedL2WitnessSet`, map `orderedL2WitnessMap`, step length
$L = 1$, and initial point $x_0 = 0$: all Banach-space, domain, graph, regularity, monotonicity,
walk-reachability, and weak-subsequence order-preservation hypotheses hold simultaneously with
$T(0) \ne 0$ and `Digraph.leDigraph` strictly between `⊥` and `⊤`. -/
theorem orderedL2Witness_joint_satisfiability :
    ¬ FiniteDimensional ℝ (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) ∧
    UniformConvexSpace (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) ∧
    NormedSpace.HasWeaklyContinuousDualityMap
      (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) ∧
    (Digraph.leDigraph (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ))).IsReflexive ∧
    Digraph.leDigraph (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) ≠ ⊤ ∧
    Digraph.leDigraph (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) ≠ ⊥ ∧
    orderedL2WitnessSet.Nonempty ∧ IsClosed orderedL2WitnessSet ∧
    Convex ℝ orderedL2WitnessSet ∧ Bornology.IsBounded orderedL2WitnessSet ∧
    Set.MapsTo orderedL2WitnessMap orderedL2WitnessSet orderedL2WitnessSet ∧
    ContinuousOn orderedL2WitnessMap orderedL2WitnessSet ∧
    IsAsymptoticallyRegularOn orderedL2WitnessSet orderedL2WitnessMap ∧
    IsMonotoneAsymptoticallyNonexpansiveOn orderedL2WitnessSet orderedL2WitnessMap ∧
    IsAsymptoticallyGNonexpansiveOn
      (Digraph.leDigraph (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)))
      orderedL2WitnessSet orderedL2WitnessMap ∧
    (∀ z ∈ orderedL2WitnessSet,
      (Digraph.leDigraph (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ))).Adj z
        (orderedL2WitnessMap z)) ∧
    (0 : MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) ∈ orderedL2WitnessSet ∧
    orderedL2WitnessMap 0 ∈
      Digraph.walkLengthSetOn
        (Digraph.leDigraph (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)))
        orderedL2WitnessSet 1 0 ∧
    (0 : MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) ≤ orderedL2WitnessMap 0 ∧
    orderedL2WitnessMap 0 ≠ 0 ∧
    (∀ (y : ℕ → MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)),
      (∀ n, y n ∈ orderedL2WitnessSet) →
      (∀ n, (Digraph.leDigraph (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ))).Adj
        (y n) (y (n + 1))) →
      ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ (y_star : MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)),
        Tendsto (fun j ↦ toWeakSpace ℝ
          (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) (y (φ j))) atTop
          (𝓝 (toWeakSpace ℝ (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) y_star)) →
        ∀ k, (Digraph.leDigraph (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ))).Adj
          (y (φ k)) y_star) ∧
    ((∀ n, orderedL2WitnessMap^[n + 1] 0 ∈
        Digraph.walkLengthSetOn
          (Digraph.leDigraph (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)))
          orderedL2WitnessSet 1 (orderedL2WitnessMap^[n] 0)) →
      ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ (y_star : MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)),
        Tendsto (fun j ↦ toWeakSpace ℝ
          (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) (orderedL2WitnessMap^[φ j] 0))
          atTop (𝓝 (toWeakSpace ℝ (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)) y_star)) →
        ∀ k, (Digraph.leDigraph (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ))).Adj
          (orderedL2WitnessMap^[φ k] 0) y_star) := by
  have hcont : ContinuousOn orderedL2WitnessMap orderedL2WitnessSet := by
    rw [orderedL2WitnessMap_def]
    exact ((continuous_id.const_smul (1 / 2 : ℝ)).add continuous_const).continuousOn
  have hreg : IsAsymptoticallyRegularOn orderedL2WitnessSet orderedL2WitnessMap := by
    rw [orderedL2WitnessMap_def]
    exact isAsymptoticallyRegularOn_half_smul_add orderedL2WitnessSet (orderedL2Basis 0)
  have hwalk1 : orderedL2WitnessMap 0 ∈
      Digraph.walkLengthSetOn
        (Digraph.leDigraph (MeasureTheory.Lp ℝ 2 (Measure.count : Measure ℕ)))
        orderedL2WitnessSet 1 0 :=
    Digraph.mem_walkLengthSetOn_one_iff.mpr
      ⟨zero_mem_orderedL2WitnessSet, mapsTo_orderedL2WitnessMap zero_mem_orderedL2WitnessSet,
        self_le_orderedL2WitnessMap zero_mem_orderedL2WitnessSet⟩
  have hne0 : orderedL2WitnessMap 0 ≠ 0 := by
    intro h0; have hn := congrArg norm h0
    rw [orderedL2WitnessMap_apply, smul_zero, zero_add, norm_smul, norm_orderedL2Basis,
      norm_zero] at hn
    norm_num at hn
  have hGne := IsMonotoneAsymptoticallyNonexpansiveOn.isAsymptoticallyGNonexpansiveOn_leDigraph
    isMonotoneAsymptoticallyNonexpansiveOn_orderedL2WitnessMap
  exact ⟨not_finiteDimensional_orderedL2, inferInstance, inferInstance,
    Digraph.isReflexive_leDigraph, leDigraph_orderedL2_ne_top, leDigraph_orderedL2_ne_bot,
    ⟨0, zero_mem_orderedL2WitnessSet⟩, isClosed_orderedL2WitnessSet, convex_orderedL2WitnessSet,
    Metric.isBounded_closedBall.subset Set.inter_subset_left, mapsTo_orderedL2WitnessMap,
    hcont, hreg, isMonotoneAsymptoticallyNonexpansiveOn_orderedL2WitnessMap, hGne,
    fun _ hz ↦ self_le_orderedL2WitnessMap hz, zero_mem_orderedL2WitnessSet, hwalk1,
    self_le_orderedL2WitnessMap zero_mem_orderedL2WitnessSet, hne0,
    fun _ _ hAdj _ hφ _ hw k ↦ orderedL2_weakLimit_le_of_monotone hAdj hφ.tendsto_atTop hw k,
    fun hwalk _ hφ _ hw k ↦ orderedL2_weakLimit_le_of_monotone
      (fun n ↦ (Digraph.mem_walkLengthSetOn_one_iff.mp (hwalk n)).2.2) hφ.tendsto_atTop hw k⟩

end OrderedL2Witness

section LocalMultiStepWitness

/-- Closed unit ball $\overline{B}(0, 1) \subseteq \ell^2(\mathbb{N}; \mathbb{R})$ serving as the
convex domain for the multi-step locally nonexpansive witness. -/
noncomputable def localWitnessSet : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Metric.closedBall 0 1

/-- Definitional equality for `localWitnessSet`. -/
theorem localWitnessSet_def :
    localWitnessSet = Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by rfl

@[simp, grind =]
theorem mem_localWitnessSet_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ localWitnessSet ↔ ‖x‖ ≤ 1 := by
  simp [localWitnessSet_def, Metric.mem_closedBall, dist_zero_right]

/-- Affine contraction $T(x) = \frac{1}{2} x + \frac{1}{2} e_0$ on
$\ell^2(\mathbb{N}; \mathbb{R})$. -/
noncomputable def localWitnessMap (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • lp.single 2 0 (1 : ℝ)

/-- Definitional equality for `localWitnessMap`. -/
theorem localWitnessMap_def :
    localWitnessMap = fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
      (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • lp.single 2 0 (1 : ℝ) := by rfl

@[simp, grind =]
theorem localWitnessMap_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    localWitnessMap x = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • lp.single 2 0 (1 : ℝ) := by rfl

/-- Antipodal starting vector $x_0 = -e_0 \in \overline{B}(0, 1) \subseteq
\ell^2(\mathbb{N}; \mathbb{R})$. -/
noncomputable def localWitnessStart : lp (fun _ : ℕ ↦ ℝ) 2 := -lp.single 2 0 (1 : ℝ)

/-- Definitional equality for `localWitnessStart`. -/
theorem localWitnessStart_def : localWitnessStart = -lp.single 2 0 (1 : ℝ) := by rfl

private lemma single_zero_mem_localWitnessSet : lp.single 2 0 (1 : ℝ) ∈ localWitnessSet := by
  rw [mem_localWitnessSet_iff, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; norm_num

private lemma localWitnessStart_mem_localWitnessSet : localWitnessStart ∈ localWitnessSet := by
  rw [localWitnessStart_def, mem_localWitnessSet_iff, norm_neg,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; norm_num

private lemma mapsTo_localWitnessMap :
    Set.MapsTo localWitnessMap localWitnessSet localWitnessSet :=
  fun _ hx ↦ (convex_closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) hx single_zero_mem_localWitnessSet
    (by norm_num) (by norm_num) (by norm_num)

private lemma isUniformlyLocallyNonexpansiveOn_localWitnessMap :
    IsUniformlyLocallyNonexpansiveOn localWitnessSet (1 / 2) localWitnessMap := by
  rw [isUniformlyLocallyNonexpansiveOn_iff]; intro x _ y _ _
  have hsub : localWitnessMap x - localWitnessMap y = (1 / 2 : ℝ) • (x - y) := by
    rw [localWitnessMap_apply, localWitnessMap_apply]; module
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]; linarith [norm_nonneg (x - y)]

/-- Because `localWitnessMap^[n] localWitnessStart` converges in norm to $e_0 \in
\mathrm{localWitnessSet}$, its asymptotic radius in `localWitnessSet` equals $0$. -/
theorem asymptoticRadiusOn_localWitnessStart :
    asymptoticRadiusOn localWitnessSet (fun n ↦ localWitnessMap^[n] localWitnessStart) = 0 := by
  let u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ localWitnessMap^[n] localWitnessStart
  have hbdd : IsBounded (range u) := Metric.isBounded_closedBall.subset
    (range_subset_iff.mpr fun n ↦ mapsTo_localWitnessMap.iterate n
      localWitnessStart_mem_localWitnessSet)
  have h0_le : 0 ≤ asymptoticRadiusOn localWitnessSet u :=
    asymptoticRadiusOn_nonneg ⟨0, mem_localWitnessSet_iff.mpr (by simp)⟩ hbdd
  have htend : Tendsto (fun n ↦ ‖u n - lp.single 2 0 (1 : ℝ)‖) atTop (𝓝 0) := by
    have hnorm (n : ℕ) : ‖u n - lp.single 2 0 (1 : ℝ)‖ =
        (1 / 2 : ℝ) ^ n * ‖localWitnessStart - lp.single 2 0 (1 : ℝ)‖ := by
      dsimp only [u]; rw [localWitnessMap_def, iterate_half_smul_add_sub, norm_smul,
        Real.norm_of_nonneg (by positivity)]
    simp_rw [hnorm]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖localWitnessStart - lp.single 2 0 (1 : ℝ)‖
  have hfun_le : asymptoticRadiusFun u (lp.single 2 0 (1 : ℝ)) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add, asymptoticRadiusFun_def]
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε))
    exact csInf_le ⟨0, fun _ hR ↦ (mem_eventualNormBounds_iff.mp hR).1⟩
      (mem_eventualNormBounds_iff.mpr ⟨hε.le, N, fun n hn ↦ (hN n hn).le⟩)
  exact le_antisymm
    ((asymptoticRadiusOn_le hbdd single_zero_mem_localWitnessSet).trans hfun_le) h0_le

/-- The initial displacement $\|x_0 - T(x_0)\|_2$ at $x_0 = -e_0$ equals $1$. -/
theorem norm_localWitnessStart_sub_apply :
    ‖localWitnessStart - localWitnessMap localWitnessStart‖ = 1 := by
  have happly : localWitnessMap localWitnessStart = 0 := by
    rw [localWitnessMap_apply, localWitnessStart_def]; module
  rw [happly, sub_zero, localWitnessStart_def, norm_neg,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; norm_num

/-- Because $\|x_0 - T(x_0)\|_2 = 1 \ge \frac{1}{2}$, $(x_0, T(x_0))$ is **not** a single edge of
`Digraph.ltDistDigraph (lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2)`. -/
theorem not_adj_ltDistDigraph_localWitnessStart :
    ¬ (Digraph.ltDistDigraph (lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2)).Adj
        localWitnessStart (localWitnessMap localWitnessStart) := by
  rw [Digraph.ltDistDigraph_adj_iff_norm_sub_lt, norm_localWitnessStart_sub_apply]; norm_num

/-- Convex-walk subdivision connects `localWitnessStart` to `localWitnessMap localWitnessStart`
inside `localWitnessSet` by a walk of length $L \ge 2$ in
`Digraph.ltDistDigraph (lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2)`. -/
theorem exists_ge_two_mem_walkLengthSetOn_localWitnessStart :
    ∃ L ≥ 2, localWitnessMap localWitnessStart ∈
      Digraph.walkLengthSetOn (Digraph.ltDistDigraph (lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2))
        localWitnessSet L localWitnessStart := by
  obtain ⟨L, hL1, hmem⟩ := exists_mem_walkLengthSetOn_ltDistDigraph_of_convex
    (convex_closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) localWitnessStart_mem_localWitnessSet
    (mapsTo_localWitnessMap localWitnessStart_mem_localWitnessSet) (by norm_num : (0 : ℝ) < 1 / 2)
  have hL_ne_one : L ≠ 1 := fun h1 ↦ not_adj_ltDistDigraph_localWitnessStart
    (Digraph.mem_walkLengthSetOn_one_iff.mp (h1 ▸ hmem)).2.2
  exact ⟨L, by omega, hmem⟩

/-- Joint infinite-dimensional non-vacuity witness on $\ell^2(\mathbb{N}; \mathbb{R})$ verifying
simultaneous satisfiability of all space, domain, asymptotic-regularity, uniform local
nonexpansiveness, and strict asymptotic-radius threshold hypotheses at $\varepsilon = \frac{1}{2}$,
while $\|x_0 - T(x_0)\|_2 = 1 \ge \frac{1}{2}$ forces multi-step ($L \ge 2$) walk subdivision. -/
theorem localWitness_joint_satisfiability :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    UniformConvexSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    NormedSpace.HasWeaklyContinuousDualityMap (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    (Digraph.ltDistDigraph (lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2)).IsReflexive ∧
    Digraph.ltDistDigraph (lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2) ≠ ⊤ ∧
    Digraph.ltDistDigraph (lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2) ≠ ⊥ ∧
    localWitnessSet.Nonempty ∧ IsClosed localWitnessSet ∧
    Convex ℝ localWitnessSet ∧ Bornology.IsBounded localWitnessSet ∧
    Set.MapsTo localWitnessMap localWitnessSet localWitnessSet ∧
    IsAsymptoticallyRegularOn localWitnessSet localWitnessMap ∧
    IsUniformlyLocallyNonexpansiveOn localWitnessSet (1 / 2) localWitnessMap ∧
    localWitnessStart ∈ localWitnessSet ∧
    asymptoticRadiusOn localWitnessSet (fun n ↦ localWitnessMap^[n] localWitnessStart) = 0 ∧
    asymptoticRadiusOn localWitnessSet (fun n ↦ localWitnessMap^[n] localWitnessStart) < 1 / 2 ∧
    ‖localWitnessStart - localWitnessMap localWitnessStart‖ = 1 ∧
    ¬ (Digraph.ltDistDigraph (lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2)).Adj
        localWitnessStart (localWitnessMap localWitnessStart) ∧
    (∃ L ≥ 2, localWitnessMap localWitnessStart ∈
      Digraph.walkLengthSetOn (Digraph.ltDistDigraph (lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2))
        localWitnessSet L localWitnessStart) := by
  have hreg : IsAsymptoticallyRegularOn localWitnessSet localWitnessMap := by
    rw [localWitnessMap_def]
    exact isAsymptoticallyRegularOn_half_smul_add localWitnessSet (lp.single 2 0 (1 : ℝ))
  have hne_top : Digraph.ltDistDigraph (lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2) ≠ ⊤ := fun htop ↦
    not_adj_ltDistDigraph_localWitnessStart (by rw [htop]; trivial)
  have hne_bot : Digraph.ltDistDigraph (lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2) ≠ ⊥ := by
    intro hbot
    have hadj : (Digraph.ltDistDigraph (lp (fun _ : ℕ ↦ ℝ) 2) (1 / 2)).Adj 0 0 :=
      Digraph.isReflexive_ltDistDigraph (by norm_num) 0
    rw [hbot] at hadj; exact hadj
  exact ⟨not_finiteDimensional_lp_two, inferInstance, inferInstance,
    Digraph.isReflexive_ltDistDigraph (by norm_num), hne_top, hne_bot,
    ⟨0, mem_localWitnessSet_iff.mpr (by simp)⟩, Metric.isClosed_closedBall,
    convex_closedBall 0 1, Metric.isBounded_closedBall, mapsTo_localWitnessMap,
    hreg, isUniformlyLocallyNonexpansiveOn_localWitnessMap,
    localWitnessStart_mem_localWitnessSet, asymptoticRadiusOn_localWitnessStart,
    by rw [asymptoticRadiusOn_localWitnessStart]; norm_num,
    norm_localWitnessStart_sub_apply, not_adj_ltDistDigraph_localWitnessStart,
    exists_ge_two_mem_walkLengthSetOn_localWitnessStart⟩

end LocalMultiStepWitness

end Papers.arxiv_2202_12728

end
