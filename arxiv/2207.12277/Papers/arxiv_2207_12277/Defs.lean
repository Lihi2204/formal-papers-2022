module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Abdul Halim, Mohammad El Smaily,
   "Asymptotic regimes of an integro-difference equation with discontinuous kernel",
   arXiv:2207.12277 (v1), https://arxiv.org/abs/2207.12277. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Domain Measure, Partitions, Hypotheses, and Operators (`arXiv:2207.12277v1`)

Foundational definitions and APIs for Omar Abdul Halim and Mohammad El Smaily,
*Asymptotic regimes of an integro-difference equation with discontinuous kernel*
(`arXiv:2207.12277v1`, `paper-Final.tex`), modeling the discrete-time
population dynamics
$$u_{n+1}(x) = \int_{-a}^{a} k(x, y)\,F(u_n(y))\,dy$$
on the symmetric open interval $\Omega = (-a, a)$ with Lebesgue measure.

## Main declarations

- **Domain measure**:
  `Papers.arxiv_2207_12277.omegaMeasure`, `omegaMeasure_def`,
  `instIsFiniteMeasureOmegaMeasure`, `omegaMeasure_univ`, `omegaMeasure_real_univ`,
  `omegaMeasure_real_univ_pos`, `ae_omegaMeasure_iff`, `mem_Ioo_ae_omegaMeasure`.
- **Partition subintervals**:
  `Papers.arxiv_2207_12277.partitionEndpoint`, `partitionInterval`,
  `strictMono_partitionEndpoint`, `partitionInterval_subset_Ioo`,
  `pairwise_disjoint_partitionInterval`, `iUnion_partitionInterval_eq`,
  `omegaMeasure_range_eq_zero`, `integral_eq_sum_partitionInterval`.
- **Kernel hypothesis (H1)**:
  `Papers.arxiv_2207_12277.IsPiecewiseContinuousKernel`,
  `isPiecewiseContinuousKernel_def`, `isPiecewiseContinuousKernel_iff`,
  `aestronglyMeasurable_uncurry_of_isPiecewiseContinuousKernel`,
  `memLp_kernel_of_isPiecewiseContinuousKernel`.
- **Nonlinearity hypotheses (H2) and (H3)**:
  `Papers.arxiv_2207_12277.IsBoundedContinuousNonneg`,
  `IsBoundedRightContinuousNonneg`, `IsSublinearGrowth`, `IsGrowthNonlinearity`,
  with `_def`, `_iff`, `monotone_of_isSublinearGrowth`, `measurable_of_isSublinearGrowth`,
  `pos_of_pos_of_isSublinearGrowth`, `deriv_pos_of_isSublinearGrowth`,
  `apply_lt_mul_of_isSublinearGrowth`, and `mul_apply_lt_apply_mul`.
- **Operators, stationary solutions, space $X$, and equicontinuity**:
  `Papers.arxiv_2207_12277.ideOp`, `IsStationarySolution`, `isStationarySolution_zero`,
  `ideLinearKernelL2`, `ideLinearOp`, `coeFn_ideLinearOp`, `ideLinearOp_congr`,
  `IsPiecewiseContinuousOn`, `MemPiecewiseContinuousL2`, `memPiecewiseContinuousL2_zero`,
  `IsPointwiseEquicontinuousOn`, `IsUniformlyEquicontinuousOn`.

## Source correspondence

- , :
  `Papers.arxiv_2207_12277.partitionEndpoint`,
  `Papers.arxiv_2207_12277.partitionInterval`,
  `Papers.arxiv_2207_12277.IsPiecewiseContinuousKernel`.
- :
  `Papers.arxiv_2207_12277.IsBoundedContinuousNonneg`,
  `Papers.arxiv_2207_12277.IsBoundedRightContinuousNonneg`.
- , , :
  `Papers.arxiv_2207_12277.IsSublinearGrowth`,
  `Papers.arxiv_2207_12277.IsGrowthNonlinearity`.
- , :
  `Papers.arxiv_2207_12277.ideOp`, `Papers.arxiv_2207_12277.IsStationarySolution`.
- , :
  `Papers.arxiv_2207_12277.ideLinearOp`,
  `Papers.arxiv_2207_12277.IsPiecewiseContinuousOn`,
  `Papers.arxiv_2207_12277.MemPiecewiseContinuousL2`.
- , :
  `Papers.arxiv_2207_12277.IsPointwiseEquicontinuousOn`,
  `Papers.arxiv_2207_12277.IsUniformlyEquicontinuousOn`.

## Formalization Notes

- **Erratum 1a**: the source writes $1 \le i, j \le n$ for the
  continuity rectangles $\Omega_i \times \Omega_j$, omitting $i = 0$ and $j = 0$ (i.e., the
  leftmost piece $\Omega_0 = (-a, a_1)$) as well as the no-jump case $n = 0$; formalized uniformly
  over `Fin (n + 1)` ($0 \le i, j \le n$).
- **Erratum 1b**: continuity of $k$ on each open rectangle
  $\Omega_i \times \Omega_j$ leaves $k(x, \cdot)$ unconstrained along the measure-zero partition
  lines $x = a_i$, whereas pointwise evaluation of $\mathcal{T}$ requires measurability at every
  $x \in (-a, a)$; `IsPiecewiseContinuousKernel` explicitly includes the slice condition
  `∀ x ∈ Set.Ioo (-a) a, AEStronglyMeasurable (k x) (omegaMeasure a)`.
- **Erratum 2**: since $F$ vanishes on $(-\infty, 0)$ while
  $r_0 > 1$ (and in the $F(0) > 0$ regime $F$ jumps at $0$), $F$ cannot be two-sided
  differentiable at $0$; `IsSublinearGrowth` uses the right derivative
  `HasDerivWithinAt F r₀ (Set.Ici 0) 0`.
- **Erratum 4**: requiring global continuity of $F$ is incompatible with
  $F = 0$ on $(-\infty, 0)$ and $F(0) > 0$; `IsBoundedRightContinuousNonneg` relaxes global
  continuity to `ContinuousOn F (Set.Ici 0)`, with `IsBoundedContinuousNonneg` preserved and
  embedding into it.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_12277

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### 1. Domain measure on $\Omega = (-a, a)$ -/

section DomainMeasure

/-- The Lebesgue measure restricted to the symmetric open interval `(-a, a)`. -/
def omegaMeasure (a : ℝ) : Measure ℝ :=
  volume.restrict (Set.Ioo (-a) a)

/-- Definitional unfolding of `omegaMeasure`. -/
theorem omegaMeasure_def (a : ℝ) :
    omegaMeasure a = volume.restrict (Set.Ioo (-a) a) := rfl

/-- `omegaMeasure a` is a finite measure for every `a : ℝ`. -/
scoped instance instIsFiniteMeasureOmegaMeasure (a : ℝ) : IsFiniteMeasure (omegaMeasure a) :=
  ⟨by
    rw [omegaMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩

/-- The total extended mass of `omegaMeasure a` is `ENNReal.ofReal (2 * a)`. -/
theorem omegaMeasure_univ (a : ℝ) :
    omegaMeasure a Set.univ = ENNReal.ofReal (2 * a) := by
  rw [omegaMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo]
  ring_nf

/-- For `0 ≤ a`, the real total mass of `omegaMeasure a` equals `2 * a`. -/
theorem omegaMeasure_real_univ {a : ℝ} (ha : 0 ≤ a) :
    (omegaMeasure a).real Set.univ = 2 * a := by
  rw [Measure.real_def, omegaMeasure_univ, ENNReal.toReal_ofReal (by linarith)]

/-- For `0 < a`, the real total mass of `omegaMeasure a` is strictly positive. -/
theorem omegaMeasure_real_univ_pos {a : ℝ} (ha : 0 < a) :
    0 < (omegaMeasure a).real Set.univ := by
  rw [omegaMeasure_real_univ ha.le]
  linarith

/-- Characterization of almost-everywhere properties with respect to `omegaMeasure a`. -/
theorem ae_omegaMeasure_iff {a : ℝ} {p : ℝ → Prop} :
    (∀ᵐ x ∂(omegaMeasure a), p x) ↔ ∀ᵐ x, x ∈ Set.Ioo (-a) a → p x := by
  rw [omegaMeasure_def, ae_restrict_iff' measurableSet_Ioo]

/-- Points lie in `Set.Ioo (-a) a` almost everywhere with respect to `omegaMeasure a`. -/
theorem mem_Ioo_ae_omegaMeasure (a : ℝ) :
    ∀ᵐ x ∂(omegaMeasure a), x ∈ Set.Ioo (-a) a := by
  rw [omegaMeasure_def]
  exact ae_restrict_mem measurableSet_Ioo

end DomainMeasure

/-! ### 2. Partition subintervals -/

section Partition

/-- Endpoints `-a < pts 0 < ... < pts (n - 1) < a` indexed by `Fin (n + 2)` (safe for `n = 0`). -/
def partitionEndpoint (a : ℝ) {n : ℕ} (pts : Fin n → ℝ) (i : Fin (n + 2)) : ℝ :=
  if h0 : i.val = 0 then -a
  else if hlast : i.val = n + 1 then a
  else pts ⟨i.val - 1, by omega⟩

/-- Definitional unfolding of `partitionEndpoint`. -/
theorem partitionEndpoint_def (a : ℝ) {n : ℕ} (pts : Fin n → ℝ) (i : Fin (n + 2)) :
    partitionEndpoint a pts i =
      if h0 : i.val = 0 then -a
      else if hlast : i.val = n + 1 then a
      else pts ⟨i.val - 1, by omega⟩ := rfl

@[simp]
theorem partitionEndpoint_zero (a : ℝ) {n : ℕ} (pts : Fin n → ℝ) :
    partitionEndpoint a pts 0 = -a := by
  rw [partitionEndpoint_def]
  split_ifs with h0
  · rfl
  · exact absurd (Fin.val_zero _) h0
  · exact absurd (Fin.val_zero _) h0

@[simp]
theorem partitionEndpoint_last (a : ℝ) {n : ℕ} (pts : Fin n → ℝ) :
    partitionEndpoint a pts (Fin.last (n + 1)) = a := by
  rw [partitionEndpoint_def]
  split_ifs with h0 hlast
  · simp at h0
  · rfl
  · simp at hlast

@[simp]
theorem partitionEndpoint_castSucc_succ (a : ℝ) {n : ℕ} (pts : Fin n → ℝ) (j : Fin n) :
    partitionEndpoint a pts j.castSucc.succ = pts j := by
  rw [partitionEndpoint_def]
  split_ifs with h0 hlast
  · simp at h0
  · simp [Fin.val_succ, Fin.val_castSucc] at hlast; omega
  · simp

/-- Open partition subinterval between consecutive endpoints `i.castSucc` and `i.succ`. -/
def partitionInterval (a : ℝ) {n : ℕ} (pts : Fin n → ℝ) (i : Fin (n + 1)) : Set ℝ :=
  Set.Ioo (partitionEndpoint a pts i.castSucc) (partitionEndpoint a pts i.succ)

/-- Definitional unfolding of `partitionInterval`. -/
theorem partitionInterval_def (a : ℝ) {n : ℕ} (pts : Fin n → ℝ) (i : Fin (n + 1)) :
    partitionInterval a pts i =
      Set.Ioo (partitionEndpoint a pts i.castSucc) (partitionEndpoint a pts i.succ) := rfl

@[simp, grind =]
theorem mem_partitionInterval (a : ℝ) {n : ℕ} (pts : Fin n → ℝ) (i : Fin (n + 1)) (x : ℝ) :
    x ∈ partitionInterval a pts i ↔
      partitionEndpoint a pts i.castSucc < x ∧ x < partitionEndpoint a pts i.succ := Iff.rfl

/-- Each partition subinterval is open. -/
theorem isOpen_partitionInterval (a : ℝ) {n : ℕ} (pts : Fin n → ℝ) (i : Fin (n + 1)) :
    IsOpen (partitionInterval a pts i) :=
  isOpen_Ioo

/-- Each partition subinterval is measurable. -/
theorem measurableSet_partitionInterval (a : ℝ) {n : ℕ} (pts : Fin n → ℝ) (i : Fin (n + 1)) :
    MeasurableSet (partitionInterval a pts i) :=
  measurableSet_Ioo

/-- The augmented endpoints `partitionEndpoint a pts` are strictly increasing when `0 < a` and
`pts` is strictly increasing inside `(-a, a)`. -/
theorem strictMono_partitionEndpoint {a : ℝ} {n : ℕ} {pts : Fin n → ℝ}
    (ha : 0 < a) (hpts : StrictMono pts) (hmem : ∀ i, pts i ∈ Set.Ioo (-a) a) :
    StrictMono (partitionEndpoint a pts) := by
  intro i j hij
  have hij_lt : i.val < j.val := hij
  rw [partitionEndpoint_def, partitionEndpoint_def]
  split_ifs with hi0 hj0 hjlast hilast hj0' hjlast' hj0'' hjlast''
  · exfalso; omega
  · linarith
  · exact (hmem ⟨j.val - 1, by omega⟩).1
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact (hmem ⟨i.val - 1, by omega⟩).2
  · exact hpts (by simp only [Fin.mk_lt_mk]; omega)

/-- Every partition subinterval is contained in `(-a, a)` whenever all breakpoints lie in
`(-a, a)`. -/
theorem partitionInterval_subset_Ioo {a : ℝ} {n : ℕ} {pts : Fin n → ℝ}
    (hmem : ∀ j, pts j ∈ Set.Ioo (-a) a) (i : Fin (n + 1)) :
    partitionInterval a pts i ⊆ Set.Ioo (-a) a := by
  intro x hx
  rw [mem_partitionInterval] at hx
  have hlo : -a ≤ partitionEndpoint a pts i.castSucc := by
    rw [partitionEndpoint_def]
    split_ifs with h0 hlast
    · rfl
    · rw [Fin.val_castSucc] at hlast; omega
    · exact (hmem ⟨i.castSucc.val - 1, by omega⟩).1.le
  have hhi : partitionEndpoint a pts i.succ ≤ a := by
    rw [partitionEndpoint_def]
    split_ifs with h0 hlast
    · simp at h0
    · rfl
    · exact (hmem ⟨i.succ.val - 1, by omega⟩).2.le
  exact ⟨hlo.trans_lt hx.1, hx.2.trans_le hhi⟩

/-- Distinct partition subintervals are pairwise disjoint when `0 < a` and `pts` is strictly
increasing inside `(-a, a)`. -/
theorem pairwise_disjoint_partitionInterval {a : ℝ} {n : ℕ} {pts : Fin n → ℝ}
    (ha : 0 < a) (hpts : StrictMono pts) (hmem : ∀ j, pts j ∈ Set.Ioo (-a) a) :
    Pairwise (Disjoint on partitionInterval a pts) := by
  have he := strictMono_partitionEndpoint ha hpts hmem
  intro i j hij
  dsimp only [onFun]
  rw [partitionInterval_def, partitionInterval_def, Set.Ioo_disjoint_Ioo]
  rcases hij.lt_or_gt with h | h
  · exact le_trans (min_le_left _ _)
      ((he.monotone (Fin.succ_le_castSucc_iff.mpr h)).trans (le_max_right _ _))
  · exact le_trans (min_le_right _ _)
      ((he.monotone (Fin.succ_le_castSucc_iff.mpr h)).trans (le_max_left _ _))

/-- The union of the partition subintervals equals `(-a, a) \ Set.range pts` when `0 < a` and
`pts` is strictly increasing inside `(-a, a)`. -/
theorem iUnion_partitionInterval_eq {a : ℝ} {n : ℕ} {pts : Fin n → ℝ}
    (ha : 0 < a) (hpts : StrictMono pts) (hmem : ∀ j, pts j ∈ Set.Ioo (-a) a) :
    (⋃ i, partitionInterval a pts i) = Set.Ioo (-a) a \ Set.range pts := by
  have he := strictMono_partitionEndpoint ha hpts hmem
  ext x
  simp only [Set.mem_iUnion, mem_partitionInterval, Set.mem_sdiff, Set.mem_Ioo, Set.mem_range,
    not_exists]
  constructor
  · rintro ⟨i, hxlo, hxhi⟩
    refine ⟨partitionInterval_subset_Ioo hmem i ⟨hxlo, hxhi⟩, fun j hj ↦ ?_⟩
    rw [← hj, ← partitionEndpoint_castSucc_succ a pts j] at hxlo hxhi
    have h1 := he.lt_iff_lt.mp hxlo
    have h2 := he.lt_iff_lt.mp hxhi
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  · rintro ⟨⟨hlo, hhi⟩, hnot⟩
    have hne : ∀ k : Fin (n + 2), x ≠ partitionEndpoint a pts k := by
      intro k hk
      rw [partitionEndpoint_def] at hk
      split_ifs at hk with hk0 hklast
      · linarith
      · linarith
      · exact hnot ⟨k.val - 1, by omega⟩ hk.symm
    let S : Finset (Fin (n + 2)) := Finset.univ.filter (fun k ↦ x < partitionEndpoint a pts k)
    have hS : S.Nonempty := ⟨Fin.last (n + 1), by simp [S, hhi]⟩
    let m := S.min' hS
    have hm_gt : x < partitionEndpoint a pts m := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hm_ne_zero : m.val ≠ 0 := by
      intro h0
      have hm0 : m = 0 := Fin.ext h0
      rw [hm0, partitionEndpoint_zero] at hm_gt
      linarith
    let i : Fin (n + 1) := ⟨m.val - 1, by omega⟩
    have hi_succ : i.succ = m := Fin.ext (by simp only [Fin.val_succ, i]; omega)
    have hi_castSucc_lt : i.castSucc < m := by
      simp only [Fin.lt_def, Fin.val_castSucc, i]; omega
    have hi_le : partitionEndpoint a pts i.castSucc ≤ x := by
      simpa [S] using fun h ↦ (not_lt_of_ge (S.min'_le i.castSucc h)) hi_castSucc_lt
    exact ⟨i, lt_of_le_of_ne hi_le (hne i.castSucc).symm, hi_succ ▸ hm_gt⟩

/-- The finite set `Set.range pts` has `omegaMeasure a`-measure zero. -/
theorem omegaMeasure_range_eq_zero (a : ℝ) {n : ℕ} (pts : Fin n → ℝ) :
    omegaMeasure a (Set.range pts) = 0 := by
  rw [omegaMeasure_def]
  exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq
    ((Set.finite_range pts).countable.measure_zero volume))

private theorem ae_notMem_range (a : ℝ) {n : ℕ} (pts : Fin n → ℝ) :
    ∀ᵐ x ∂(omegaMeasure a), x ∉ Set.range pts := by
  rw [ae_iff]
  convert omegaMeasure_range_eq_zero a pts
  simp

/-- The integral over `omegaMeasure a` splits as a finite sum over the partition subintervals
whenever `0 < a`, `pts` is strictly increasing inside `(-a, a)`, and `f` is integrable. -/
theorem integral_eq_sum_partitionInterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} {n : ℕ} {pts : Fin n → ℝ} (ha : 0 < a) (hpts : StrictMono pts)
    (hmem : ∀ j, pts j ∈ Set.Ioo (-a) a) {f : ℝ → E} (hf : Integrable f (omegaMeasure a)) :
    ∫ x, f x ∂(omegaMeasure a) = ∑ i : Fin (n + 1), ∫ x in partitionInterval a pts i, f x := by
  have hae : ∀ᵐ x ∂(omegaMeasure a), x ∈ Set.Ioo (-a) a \ Set.range pts :=
    (mem_Ioo_ae_omegaMeasure a).and (ae_notMem_range a pts)
  rw [integral_eq_setIntegral hae, ← iUnion_partitionInterval_eq ha hpts hmem,
    integral_iUnion_fintype (fun i ↦ measurableSet_partitionInterval a pts i)
      (pairwise_disjoint_partitionInterval ha hpts hmem) (fun _ ↦ hf.integrableOn)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [omegaMeasure_def, Measure.restrict_restrict (measurableSet_partitionInterval a pts i),
    Set.inter_eq_self_of_subset_left (partitionInterval_subset_Ioo hmem i)]

end Partition

/-! ### 3. Kernel hypothesis (H1) -/

section Kernel

/-- A kernel `k : ℝ → ℝ → ℝ` is piecewise continuous on `(-a, a)^2` with bounds `(δ, Λ]` if
`δ < k x y ≤ Λ` for all `x, y ∈ (-a, a)`, each slice `k x` (`x ∈ (-a, a)`) is
`AEStronglyMeasurable` with respect to `omegaMeasure a`, and there exist interior partition
breakpoints `pts : Fin n → ℝ` (`StrictMono pts`, `∀ i, pts i ∈ Set.Ioo (-a) a`) such that
`Function.uncurry k` is continuous on every open rectangle
`partitionInterval a pts i ×ˢ partitionInterval a pts j`. -/
def IsPiecewiseContinuousKernel (a δ Λ : ℝ) (k : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo (-a) a, ∀ y ∈ Set.Ioo (-a) a, δ < k x y ∧ k x y ≤ Λ) ∧
  (∀ x ∈ Set.Ioo (-a) a, AEStronglyMeasurable (k x) (omegaMeasure a)) ∧
  ∃ (n : ℕ) (pts : Fin n → ℝ), StrictMono pts ∧ (∀ i, pts i ∈ Set.Ioo (-a) a) ∧
    ∀ i j : Fin (n + 1), ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2)
      (partitionInterval a pts i ×ˢ partitionInterval a pts j)

/-- Definitional unfolding of `IsPiecewiseContinuousKernel`. -/
theorem isPiecewiseContinuousKernel_def (a δ Λ : ℝ) (k : ℝ → ℝ → ℝ) :
    IsPiecewiseContinuousKernel a δ Λ k ↔
      (∀ x ∈ Set.Ioo (-a) a, ∀ y ∈ Set.Ioo (-a) a, δ < k x y ∧ k x y ≤ Λ) ∧
      (∀ x ∈ Set.Ioo (-a) a, AEStronglyMeasurable (k x) (omegaMeasure a)) ∧
      ∃ (n : ℕ) (pts : Fin n → ℝ), StrictMono pts ∧ (∀ i, pts i ∈ Set.Ioo (-a) a) ∧
        ∀ i j : Fin (n + 1), ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2)
          (partitionInterval a pts i ×ˢ partitionInterval a pts j) := Iff.rfl

@[simp, grind =]
theorem isPiecewiseContinuousKernel_iff (a δ Λ : ℝ) (k : ℝ → ℝ → ℝ) :
    IsPiecewiseContinuousKernel a δ Λ k ↔
      (∀ x ∈ Set.Ioo (-a) a, ∀ y ∈ Set.Ioo (-a) a, δ < k x y ∧ k x y ≤ Λ) ∧
      (∀ x ∈ Set.Ioo (-a) a, AEStronglyMeasurable (k x) (omegaMeasure a)) ∧
      ∃ (n : ℕ) (pts : Fin n → ℝ), StrictMono pts ∧ (∀ i, pts i ∈ Set.Ioo (-a) a) ∧
        ∀ i j : Fin (n + 1), ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2)
          (partitionInterval a pts i ×ˢ partitionInterval a pts j) := Iff.rfl

/-- For `0 < a` and a piecewise continuous kernel `IsPiecewiseContinuousKernel a δ Λ k`, the
uncurried kernel `Function.uncurry k` is `AEStronglyMeasurable` on the product measure
`(omegaMeasure a).prod (omegaMeasure a)`. -/
theorem aestronglyMeasurable_uncurry_of_isPiecewiseContinuousKernel {a δ Λ : ℝ}
    {k : ℝ → ℝ → ℝ} (ha : 0 < a) (hk : IsPiecewiseContinuousKernel a δ Λ k) :
    AEStronglyMeasurable (Function.uncurry k) ((omegaMeasure a).prod (omegaMeasure a)) := by
  rcases hk with ⟨_, _, n, pts, hpts, hmem, hcont⟩
  let U : Fin (n + 1) × Fin (n + 1) → Set (ℝ × ℝ) := fun p ↦
    partitionInterval a pts p.1 ×ˢ partitionInterval a pts p.2
  have hU_open : ∀ p, IsOpen (U p) := fun p ↦
    (isOpen_partitionInterval a pts p.1).prod (isOpen_partitionInterval a pts p.2)
  let S : Set (ℝ × ℝ) := ⋃ p, U p
  have hcontS : ContinuousOn (Function.uncurry k) S := by
    intro q hq
    rcases Set.mem_iUnion.mp hq with ⟨p, hqp⟩
    exact ((hcont p.1 p.2).continuousAt ((hU_open p).mem_nhds hqp)).continuousWithinAt
  have hmeasS : AEStronglyMeasurable (Function.uncurry k)
      (((omegaMeasure a).prod (omegaMeasure a)).restrict S) :=
    hcontS.aestronglyMeasurable (isOpen_iUnion hU_open).measurableSet
  have hae_part : ∀ᵐ x ∂(omegaMeasure a), x ∈ ⋃ i, partitionInterval a pts i := by
    rw [iUnion_partitionInterval_eq ha hpts hmem]
    exact (mem_Ioo_ae_omegaMeasure a).and (ae_notMem_range a pts)
  have haeS : ∀ᵐ q ∂((omegaMeasure a).prod (omegaMeasure a)), q ∈ S := by
    have h1 := Measure.quasiMeasurePreserving_fst (μ := omegaMeasure a) (ν := omegaMeasure a)
      |>.ae hae_part
    have h2 := Measure.quasiMeasurePreserving_snd (μ := omegaMeasure a) (ν := omegaMeasure a)
      |>.ae hae_part
    filter_upwards [h1, h2] with q hq1 hq2
    rcases Set.mem_iUnion.mp hq1 with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hq2 with ⟨j, hj⟩
    exact Set.mem_iUnion.mpr ⟨(i, j), hi, hj⟩
  rwa [Measure.restrict_eq_self_of_ae_mem haeS] at hmeasS

/-- For `0 < a` and a piecewise continuous kernel `IsPiecewiseContinuousKernel a δ Λ k`, the
scaled kernel `(x, y) ↦ r₀ * k x y` belongs to `L²((omegaMeasure a).prod (omegaMeasure a))`. -/
theorem memLp_kernel_of_isPiecewiseContinuousKernel {a δ Λ r₀ : ℝ} {k : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hk : IsPiecewiseContinuousKernel a δ Λ k) :
    MemLp (Function.uncurry fun x y ↦ r₀ * k x y) 2 ((omegaMeasure a).prod (omegaMeasure a)) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry fun x y ↦ r₀ * k x y)
      ((omegaMeasure a).prod (omegaMeasure a)) :=
    (aestronglyMeasurable_uncurry_of_isPiecewiseContinuousKernel ha hk).const_mul r₀
  have hae_dom : ∀ᵐ q ∂((omegaMeasure a).prod (omegaMeasure a)),
      q.1 ∈ Set.Ioo (-a) a ∧ q.2 ∈ Set.Ioo (-a) a :=
    (Measure.quasiMeasurePreserving_fst.ae (mem_Ioo_ae_omegaMeasure a)).and
      (Measure.quasiMeasurePreserving_snd.ae (mem_Ioo_ae_omegaMeasure a))
  refine MemLp.of_bound hmeas (|r₀| * max |δ| |Λ|) ?_
  filter_upwards [hae_dom] with q ⟨hq1, hq2⟩
  obtain ⟨hlo, hhi⟩ := hk.1 q.1 hq1 q.2 hq2
  have hk_abs : |k q.1 q.2| ≤ max |δ| |Λ| := abs_le.mpr
    ⟨by linarith [neg_abs_le δ, le_max_left |δ| |Λ|],
     by linarith [le_abs_self Λ, le_max_right |δ| |Λ|]⟩
  calc ‖(Function.uncurry fun x y ↦ r₀ * k x y) q‖
      = |r₀| * |k q.1 q.2| := by simp [Function.uncurry, Real.norm_eq_abs]
    _ ≤ |r₀| * max |δ| |Λ| := mul_le_mul_of_nonneg_left hk_abs (abs_nonneg r₀)

end Kernel

/-! ### 4. Nonlinearity hypotheses (H2) and (H3) -/

section Nonlinearity

/-- Global continuity and uniform bounds: `F : ℝ → ℝ` is globally continuous on `ℝ` and satisfies
`0 ≤ F x ≤ M` for all `x : ℝ`. -/
def IsBoundedContinuousNonneg (F : ℝ → ℝ) (M : ℝ) : Prop :=
  Continuous F ∧ ∀ x, 0 ≤ F x ∧ F x ≤ M

/-- Definitional unfolding of `IsBoundedContinuousNonneg`. -/
theorem isBoundedContinuousNonneg_def (F : ℝ → ℝ) (M : ℝ) :
    IsBoundedContinuousNonneg F M ↔ Continuous F ∧ ∀ x, 0 ≤ F x ∧ F x ≤ M := Iff.rfl

@[simp, grind =]
theorem isBoundedContinuousNonneg_iff (F : ℝ → ℝ) (M : ℝ) :
    IsBoundedContinuousNonneg F M ↔ Continuous F ∧ ∀ x, 0 ≤ F x ∧ F x ≤ M := Iff.rfl

/-- Right-half-line continuity and uniform bounds: `F : ℝ → ℝ` is continuous on `[0, ∞)` and
satisfies `0 ≤ F x ≤ M` for all `x : ℝ`, accommodating functions that vanish on `(-∞, 0)` with
`0 < F 0`. -/
def IsBoundedRightContinuousNonneg (F : ℝ → ℝ) (M : ℝ) : Prop :=
  ContinuousOn F (Set.Ici 0) ∧ ∀ x, 0 ≤ F x ∧ F x ≤ M

/-- Definitional unfolding of `IsBoundedRightContinuousNonneg`. -/
theorem isBoundedRightContinuousNonneg_def (F : ℝ → ℝ) (M : ℝ) :
    IsBoundedRightContinuousNonneg F M ↔ ContinuousOn F (Set.Ici 0) ∧ ∀ x, 0 ≤ F x ∧ F x ≤ M :=
  Iff.rfl

@[simp, grind =]
theorem isBoundedRightContinuousNonneg_iff (F : ℝ → ℝ) (M : ℝ) :
    IsBoundedRightContinuousNonneg F M ↔ ContinuousOn F (Set.Ici 0) ∧ ∀ x, 0 ≤ F x ∧ F x ≤ M :=
  Iff.rfl

/-- Global continuity and boundedness in `[0, M]` implies right continuity on `[0, ∞)` and
boundedness in `[0, M]`. -/
theorem IsBoundedContinuousNonneg.isBoundedRightContinuousNonneg {F : ℝ → ℝ} {M : ℝ}
    (hF : IsBoundedContinuousNonneg F M) : IsBoundedRightContinuousNonneg F M :=
  ⟨hF.1.continuousOn, hF.2⟩

/-- Sublinear growth predicate with slope parameter `r₀`: `F : ℝ → ℝ` is strictly increasing on
`[0, ∞)`, vanishes on `(-∞, 0)`, has right derivative `r₀` at `0`, and satisfies `F u / u < F v / v`
whenever `0 < v < u`. -/
def IsSublinearGrowth (F : ℝ → ℝ) (r₀ : ℝ) : Prop :=
  StrictMonoOn F (Set.Ici 0) ∧ (∀ x < 0, F x = 0) ∧ HasDerivWithinAt F r₀ (Set.Ici 0) 0 ∧
    ∀ ⦃u v : ℝ⦄, 0 < v → v < u → F u / u < F v / v

/-- Definitional unfolding of `IsSublinearGrowth`. -/
theorem isSublinearGrowth_def (F : ℝ → ℝ) (r₀ : ℝ) :
    IsSublinearGrowth F r₀ ↔ StrictMonoOn F (Set.Ici 0) ∧ (∀ x < 0, F x = 0) ∧
      HasDerivWithinAt F r₀ (Set.Ici 0) 0 ∧ ∀ ⦃u v : ℝ⦄, 0 < v → v < u → F u / u < F v / v :=
  Iff.rfl

@[simp, grind =]
theorem isSublinearGrowth_iff (F : ℝ → ℝ) (r₀ : ℝ) :
    IsSublinearGrowth F r₀ ↔ StrictMonoOn F (Set.Ici 0) ∧ (∀ x < 0, F x = 0) ∧
      HasDerivWithinAt F r₀ (Set.Ici 0) 0 ∧ ∀ ⦃u v : ℝ⦄, 0 < v → v < u → F u / u < F v / v :=
  Iff.rfl

/-- Supercritical sublinear growth nonlinearity: `IsSublinearGrowth F r₀` together with `1 < r₀`.
-/
def IsGrowthNonlinearity (F : ℝ → ℝ) (r₀ : ℝ) : Prop :=
  IsSublinearGrowth F r₀ ∧ 1 < r₀

/-- Definitional unfolding of `IsGrowthNonlinearity`. -/
theorem isGrowthNonlinearity_def (F : ℝ → ℝ) (r₀ : ℝ) :
    IsGrowthNonlinearity F r₀ ↔ IsSublinearGrowth F r₀ ∧ 1 < r₀ := Iff.rfl

@[simp, grind =]
theorem isGrowthNonlinearity_iff (F : ℝ → ℝ) (r₀ : ℝ) :
    IsGrowthNonlinearity F r₀ ↔ IsSublinearGrowth F r₀ ∧ 1 < r₀ := Iff.rfl

private theorem nonneg_zero_of_isSublinearGrowth {F : ℝ → ℝ} {r₀ : ℝ}
    (hF : IsSublinearGrowth F r₀) : 0 ≤ F 0 := by
  have hcont : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
    (hF.2.2.1.continuousWithinAt).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have htend_mul : Tendsto (fun v : ℝ ↦ v * F 1) (𝓝[>] 0) (𝓝 0) := by
    simpa using
      ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).mul_const (F 1)
  have hle : ∀ᶠ v in 𝓝[>] (0 : ℝ), v * F 1 ≤ F v := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
    have hdiv := hF.2.2.2 hv.1 hv.2
    rw [div_one] at hdiv
    exact ((lt_div_iff₀' hv.1).mp hdiv).le
  exact le_of_tendsto_of_tendsto htend_mul hcont hle

/-- A function satisfying `IsSublinearGrowth` is monotone on all of `ℝ`. -/
theorem monotone_of_isSublinearGrowth {F : ℝ → ℝ} {r₀ : ℝ}
    (hF : IsSublinearGrowth F r₀) : Monotone F := by
  have h0 : 0 ≤ F 0 := nonneg_zero_of_isSublinearGrowth hF
  intro x y hxy
  by_cases hx : x < 0
  · rw [hF.2.1 x hx]
    by_cases hy : y < 0
    · rw [hF.2.1 y hy]
    · push Not at hy; exact h0.trans (hF.1.monotoneOn (Set.mem_Ici.mpr le_rfl) hy hy)
  · push Not at hx; exact hF.1.monotoneOn hx (hx.trans hxy) hxy

/-- A function satisfying `IsSublinearGrowth` is Borel measurable. -/
theorem measurable_of_isSublinearGrowth {F : ℝ → ℝ} {r₀ : ℝ}
    (hF : IsSublinearGrowth F r₀) : Measurable F :=
  (monotone_of_isSublinearGrowth hF).measurable

/-- Under `IsSublinearGrowth`, `F x > 0` for all `x > 0`. -/
theorem pos_of_pos_of_isSublinearGrowth {F : ℝ → ℝ} {r₀ : ℝ}
    (hF : IsSublinearGrowth F r₀) {x : ℝ} (hx : 0 < x) : 0 < F x :=
  (nonneg_zero_of_isSublinearGrowth hF).trans_lt (hF.1 (Set.mem_Ici.mpr le_rfl) hx.le hx)

private theorem div_le_deriv_of_isSublinearGrowth {F : ℝ → ℝ} {r₀ : ℝ}
    (hF : IsSublinearGrowth F r₀) (h0 : F 0 = 0) {y : ℝ} (hy : 0 < y) :
    F y / y ≤ r₀ := by
  have hslope : Tendsto (fun v : ℝ ↦ (F v - F 0) / v) (𝓝[>] 0) (𝓝 r₀) := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hF.2.2.1).mono_left
      (nhdsWithin_mono 0 (Set.subset_sdiff_singleton Set.Ioi_subset_Ici_self
        (Set.mem_Ioi.not.mpr (lt_irrefl 0))))
    change Tendsto (fun v : ℝ ↦ slope F 0 v) (𝓝[>] 0) (𝓝 r₀) at hs
    simpa [slope_def_field] using hs
  have hle : ∀ᶠ v in 𝓝[>] (0 : ℝ), F y / y ≤ (F v - F 0) / v := by
    filter_upwards [Ioo_mem_nhdsGT hy] with v hv
    simpa [h0] using (hF.2.2.2 hv.1 hv.2).le
  exact ge_of_tendsto hslope hle

/-- Under `IsSublinearGrowth` and `F 0 = 0`, the right derivative satisfies `0 < r₀`. -/
theorem deriv_pos_of_isSublinearGrowth {F : ℝ → ℝ} {r₀ : ℝ}
    (hF : IsSublinearGrowth F r₀) (h0 : F 0 = 0) : 0 < r₀ := by
  have h1 : 0 < F 1 / 1 := by simpa using pos_of_pos_of_isSublinearGrowth hF zero_lt_one
  exact h1.trans_le (div_le_deriv_of_isSublinearGrowth hF h0 zero_lt_one)

/-- Under `IsSublinearGrowth` and `F 0 = 0`, `F x < r₀ * x` for all `x > 0`. -/
theorem apply_lt_mul_of_isSublinearGrowth {F : ℝ → ℝ} {r₀ : ℝ}
    (hF : IsSublinearGrowth F r₀) (h0 : F 0 = 0) {x : ℝ} (hx : 0 < x) : F x < r₀ * x := by
  have hx2 : 0 < x / 2 := half_pos hx
  have hlt : F x / x < F (x / 2) / (x / 2) := hF.2.2.2 hx2 (half_lt_self hx)
  exact (div_lt_iff₀ hx).mp (hlt.trans_le (div_le_deriv_of_isSublinearGrowth hF h0 hx2))

/-- Under `IsSublinearGrowth`, scaling by `1 < c` satisfies `F (c * x) < c * F x` for `x > 0`. -/
theorem mul_apply_lt_apply_mul {F : ℝ → ℝ} {r₀ : ℝ}
    (hF : IsSublinearGrowth F r₀) {c x : ℝ} (hc : 1 < c) (hx : 0 < x) :
    F (c * x) < c * F x := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hdiv : F (c * x) / (c * x) < F x / x := hF.2.2.2 hx (lt_mul_of_one_lt_left hx hc)
  rw [div_lt_div_iff₀ (mul_pos hc0 hx) hx] at hdiv
  nlinarith

end Nonlinearity

/-! ### 5. Operators, stationary solutions, space $X$, and equicontinuity -/

section OperatorsAndSpaces

/-- The nonlinear integro-difference operator mapping `u` and `x` to
`∫ y, k x y * F (u y) ∂(omegaMeasure a)`. -/
def ideOp (a : ℝ) (k : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, k x y * F (u y) ∂(omegaMeasure a)

/-- Definitional unfolding of `ideOp`. -/
theorem ideOp_def (a : ℝ) (k : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (u : ℝ → ℝ) :
    ideOp a k F u = fun x ↦ ∫ y, k x y * F (u y) ∂(omegaMeasure a) := rfl

/-- Pointwise evaluation of `ideOp`. -/
theorem ideOp_apply (a : ℝ) (k : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    ideOp a k F u x = ∫ y, k x y * F (u y) ∂(omegaMeasure a) := rfl

/-- `ideOp` respects `omegaMeasure a`-a.e. equality of inputs. -/
theorem ideOp_congr_ae {a : ℝ} {k : ℝ → ℝ → ℝ} {F u v : ℝ → ℝ}
    (h : u =ᵐ[omegaMeasure a] v) : ideOp a k F u = ideOp a k F v := by
  funext x
  rw [ideOp_apply, ideOp_apply]
  exact integral_congr_ae (h.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Integrability of `y ↦ k x y * F (u y)` with respect to `omegaMeasure a` at `x ∈ (-a, a)`
when `IsPiecewiseContinuousKernel a δ Λ k`, `Measurable F`, `∀ y, 0 ≤ F y ∧ F y ≤ M`, and
`AEStronglyMeasurable u (omegaMeasure a)`. -/
theorem integrable_kernel_mul_of_bounded {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ} {F u : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Ioo (-a) a) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hFm : Measurable F) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M)
    (hu : AEStronglyMeasurable u (omegaMeasure a)) :
    Integrable (fun y ↦ k x y * F (u y)) (omegaMeasure a) := by
  have hmeas : AEStronglyMeasurable (fun y ↦ k x y * F (u y)) (omegaMeasure a) :=
    (hk.2.1 x hx).mul (hFm.comp_aemeasurable hu.aemeasurable).aestronglyMeasurable
  refine Integrable.of_bound hmeas (max |δ| |Λ| * M) ?_
  filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
  obtain ⟨hlo, hhi⟩ := hk.1 x hx y hy
  have hk_abs : |k x y| ≤ max |δ| |Λ| := abs_le.mpr
    ⟨by linarith [neg_abs_le δ, le_max_left |δ| |Λ|],
     by linarith [le_abs_self Λ, le_max_right |δ| |Λ|]⟩
  have hFy := hFb (u y)
  have hF_abs : |F (u y)| ≤ M := abs_le.mpr ⟨by linarith [hFy.1, hFy.2], hFy.2⟩
  calc ‖k x y * F (u y)‖ = |k x y| * |F (u y)| := by rw [Real.norm_eq_abs, abs_mul]
    _ ≤ max |δ| |Λ| * M :=
      mul_le_mul hk_abs hF_abs (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))

/-- Nonnegativity of `ideOp a k F u x` for `x ∈ (-a, a)` when `0 ≤ δ` and `F ≥ 0`. -/
theorem ideOp_nonneg {a δ Λ : ℝ} {k : ℝ → ℝ → ℝ} {F u : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Ioo (-a) a) (hδ : 0 ≤ δ) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hF : ∀ y, 0 ≤ F y) : 0 ≤ ideOp a k F u x := by
  rw [ideOp_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
  exact mul_nonneg (hδ.trans (hk.1 x hx y hy).1.le) (hF (u y))

/-- Uniform upper bound `ideOp a k F u x ≤ 2 * a * Λ * M` for `x ∈ (-a, a)` whenever `0 ≤ a`,
`0 ≤ Λ`, `IsPiecewiseContinuousKernel a δ Λ k`, and `∀ y, 0 ≤ F y ∧ F y ≤ M`. -/
theorem ideOp_le_bound {a δ Λ M : ℝ} {k : ℝ → ℝ → ℝ} {F u : ℝ → ℝ} {x : ℝ}
    (ha : 0 ≤ a) (hx : x ∈ Set.Ioo (-a) a) (hΛ : 0 ≤ Λ)
    (hk : IsPiecewiseContinuousKernel a δ Λ k) (hFb : ∀ y, 0 ≤ F y ∧ F y ≤ M) :
    ideOp a k F u x ≤ 2 * a * Λ * M := by
  have hM : 0 ≤ M := (hFb 0).1.trans (hFb 0).2
  rw [ideOp_apply]
  by_cases hint : Integrable (fun y ↦ k x y * F (u y)) (omegaMeasure a)
  · calc ∫ y, k x y * F (u y) ∂(omegaMeasure a)
        ≤ ∫ _ : ℝ, Λ * M ∂(omegaMeasure a) := by
          refine integral_mono_ae hint (integrable_const _) ?_
          filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
          have hFy := hFb (u y)
          exact mul_le_mul (hk.1 x hx y hy).2 hFy.2 hFy.1 hΛ
      _ = 2 * a * Λ * M := by rw [integral_const, smul_eq_mul, omegaMeasure_real_univ ha]; ring
  · rw [integral_undef hint]; positivity

/-- Monotonicity of `ideOp` under pointwise order on `(-a, a)` when `0 ≤ δ`,
`IsPiecewiseContinuousKernel a δ Λ k`, `Monotone F`, and both `y ↦ k x y * F (u y)` and
`y ↦ k x y * F (v y)` are integrable with respect to `omegaMeasure a`. -/
theorem ideOp_mono_on {a δ Λ : ℝ} {k : ℝ → ℝ → ℝ} {F u v : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Ioo (-a) a) (hδ : 0 ≤ δ) (hk : IsPiecewiseContinuousKernel a δ Λ k)
    (hF : Monotone F) (hu : Integrable (fun y ↦ k x y * F (u y)) (omegaMeasure a))
    (hv : Integrable (fun y ↦ k x y * F (v y)) (omegaMeasure a))
    (huv : ∀ y ∈ Set.Ioo (-a) a, u y ≤ v y) :
    ideOp a k F u x ≤ ideOp a k F v x := by
  rw [ideOp_apply, ideOp_apply]
  refine integral_mono_ae hu hv ?_
  filter_upwards [mem_Ioo_ae_omegaMeasure a] with y hy
  exact mul_le_mul_of_nonneg_left (hF (huv y hy)) (hδ.trans (hk.1 x hx y hy).1.le)

/-- A measurable function `w` is a stationary solution of the IDE on `(-a, a)` if
`w = ideOp a k F w` on `(-a, a)`. -/
def IsStationarySolution (a : ℝ) (k : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (w : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable w (omegaMeasure a) ∧ Set.EqOn w (ideOp a k F w) (Set.Ioo (-a) a)

/-- Definitional unfolding of `IsStationarySolution`. -/
theorem isStationarySolution_def (a : ℝ) (k : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (w : ℝ → ℝ) :
    IsStationarySolution a k F w ↔
      AEStronglyMeasurable w (omegaMeasure a) ∧ Set.EqOn w (ideOp a k F w) (Set.Ioo (-a) a) :=
  Iff.rfl

@[simp, grind =]
theorem isStationarySolution_iff (a : ℝ) (k : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (w : ℝ → ℝ) :
    IsStationarySolution a k F w ↔
      AEStronglyMeasurable w (omegaMeasure a) ∧ Set.EqOn w (ideOp a k F w) (Set.Ioo (-a) a) :=
  Iff.rfl

/-- The zero function is a stationary solution of the IDE whenever `F 0 = 0`. -/
theorem isStationarySolution_zero {a : ℝ} {k : ℝ → ℝ → ℝ} {F : ℝ → ℝ} (hF0 : F 0 = 0) :
    IsStationarySolution a k F 0 := by
  refine ⟨aestronglyMeasurable_zero, fun x _ ↦ ?_⟩
  simp [ideOp_apply, hF0]

/-- The scaled kernel `(x, y) ↦ r₀ * k x y` realized as an element of
`L²(omegaMeasure a ⊗ omegaMeasure a)`. -/
def ideLinearKernelL2 (a r₀ δ Λ : ℝ) (k : ℝ → ℝ → ℝ) (ha : 0 < a)
    (hk : IsPiecewiseContinuousKernel a δ Λ k) :
    Lp ℝ 2 ((omegaMeasure a).prod (omegaMeasure a)) :=
  (memLp_kernel_of_isPiecewiseContinuousKernel (r₀ := r₀) ha hk).toLp
    (Function.uncurry fun x y ↦ r₀ * k x y)

/-- `ideLinearKernelL2` agrees a.e. with `(x, y) ↦ r₀ * k x y`. -/
theorem coeFn_ideLinearKernelL2 (a r₀ δ Λ : ℝ) (k : ℝ → ℝ → ℝ) (ha : 0 < a)
    (hk : IsPiecewiseContinuousKernel a δ Λ k) :
    (ideLinearKernelL2 a r₀ δ Λ k ha hk : ℝ × ℝ → ℝ) =ᵐ[(omegaMeasure a).prod (omegaMeasure a)]
      Function.uncurry fun x y ↦ r₀ * k x y :=
  MemLp.coeFn_toLp _

/-- The linearized integro-difference operator mapping `u` to
`x ↦ r₀ * ∫ y, k x y * u y ∂(omegaMeasure a)` as a bounded linear operator on
`Lp ℝ 2 (omegaMeasure a)`. -/
def ideLinearOp (a r₀ δ Λ : ℝ) (k : ℝ → ℝ → ℝ) (ha : 0 < a)
    (hk : IsPiecewiseContinuousKernel a δ Λ k) :
    Lp ℝ 2 (omegaMeasure a) →L[ℝ] Lp ℝ 2 (omegaMeasure a) :=
  hilbertSchmidtIntegralCLM (ideLinearKernelL2 a r₀ δ Λ k ha hk)

/-- Definitional unfolding of `ideLinearOp`. -/
theorem ideLinearOp_def (a r₀ δ Λ : ℝ) (k : ℝ → ℝ → ℝ) (ha : 0 < a)
    (hk : IsPiecewiseContinuousKernel a δ Λ k) :
    ideLinearOp a r₀ δ Λ k ha hk =
      hilbertSchmidtIntegralCLM (ideLinearKernelL2 a r₀ δ Λ k ha hk) := rfl

/-- `ideLinearOp` agrees `omegaMeasure a`-a.e. with the scaled integral
`x ↦ r₀ * ∫ y, k x y * u y ∂(omegaMeasure a)`. -/
theorem coeFn_ideLinearOp (a r₀ δ Λ : ℝ) (k : ℝ → ℝ → ℝ) (ha : 0 < a)
    (hk : IsPiecewiseContinuousKernel a δ Λ k) (u : Lp ℝ 2 (omegaMeasure a)) :
    (ideLinearOp a r₀ δ Λ k ha hk u : ℝ → ℝ) =ᵐ[omegaMeasure a]
      fun x ↦ r₀ * ∫ y, k x y * u y ∂(omegaMeasure a) := by
  rw [ideLinearOp_def]
  have h1 := coeFn_hilbertSchmidtIntegralCLM (ideLinearKernelL2 a r₀ δ Λ k ha hk) u
  have h2 := Measure.ae_ae_of_ae_prod (coeFn_ideLinearKernelL2 a r₀ δ Λ k ha hk)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1]
  calc ∫ y, ideLinearKernelL2 a r₀ δ Λ k ha hk (x, y) * u y ∂(omegaMeasure a)
      = ∫ y, (r₀ * k x y) * u y ∂(omegaMeasure a) :=
        integral_congr_ae (hx2.mono fun y hy ↦ by
          dsimp only [Function.uncurry] at hy; dsimp only; rw [hy])
    _ = r₀ * ∫ y, k x y * u y ∂(omegaMeasure a) := by
        simp_rw [mul_assoc]; exact integral_const_mul r₀ _

/-- `ideLinearOp` is independent of the bounds `(δ, Λ)` and witness `hk`. -/
theorem ideLinearOp_congr {a r₀ δ₁ Λ₁ δ₂ Λ₂ : ℝ} {k : ℝ → ℝ → ℝ} (ha : 0 < a)
    (hk₁ : IsPiecewiseContinuousKernel a δ₁ Λ₁ k)
    (hk₂ : IsPiecewiseContinuousKernel a δ₂ Λ₂ k) :
    ideLinearOp a r₀ δ₁ Λ₁ k ha hk₁ = ideLinearOp a r₀ δ₂ Λ₂ k ha hk₂ := by
  rw [ideLinearOp_def, ideLinearOp_def]
  congr 1

/-- A function `u : ℝ → ℝ` is continuous on `s` except at finitely many points. -/
def IsPiecewiseContinuousOn (s : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ S : Finset ℝ, ContinuousOn u (s \ S)

/-- Definitional unfolding of `IsPiecewiseContinuousOn`. -/
theorem isPiecewiseContinuousOn_def (s : Set ℝ) (u : ℝ → ℝ) :
    IsPiecewiseContinuousOn s u ↔ ∃ S : Finset ℝ, ContinuousOn u (s \ S) := Iff.rfl

@[simp, grind =]
theorem isPiecewiseContinuousOn_iff (s : Set ℝ) (u : ℝ → ℝ) :
    IsPiecewiseContinuousOn s u ↔ ∃ S : Finset ℝ, ContinuousOn u (s \ S) := Iff.rfl

/-- A function piecewise continuous on `(-a, a)` is `AEStronglyMeasurable` with respect to
`omegaMeasure a`. -/
theorem IsPiecewiseContinuousOn.aestronglyMeasurable_of_Ioo {a : ℝ} {u : ℝ → ℝ}
    (hu : IsPiecewiseContinuousOn (Set.Ioo (-a) a) u) :
    AEStronglyMeasurable u (omegaMeasure a) := by
  rcases hu with ⟨S, hcont⟩
  have hopen : IsOpen (Set.Ioo (-a) a \ (S : Set ℝ)) :=
    isOpen_Ioo.sdiff S.finite_toSet.isClosed
  have hmeas : AEStronglyMeasurable u (volume.restrict (Set.Ioo (-a) a \ (S : Set ℝ))) :=
    hcont.aestronglyMeasurable hopen.measurableSet
  have hae : (Set.Ioo (-a) a \ (S : Set ℝ) : Set ℝ) =ᵐ[volume] Set.Ioo (-a) a :=
    sdiff_null_ae_eq_self (S.countable_toSet.measure_zero volume)
  rwa [Measure.restrict_congr_set hae, ← omegaMeasure_def] at hmeas

/-- Membership in the space of `L²(omegaMeasure a)` functions that are continuous on
`(-a, a)` except at finitely many points. -/
def MemPiecewiseContinuousL2 (a : ℝ) (u : ℝ → ℝ) : Prop :=
  MemLp u 2 (omegaMeasure a) ∧ IsPiecewiseContinuousOn (Set.Ioo (-a) a) u

/-- Definitional unfolding of `MemPiecewiseContinuousL2`. -/
theorem memPiecewiseContinuousL2_def (a : ℝ) (u : ℝ → ℝ) :
    MemPiecewiseContinuousL2 a u ↔
      MemLp u 2 (omegaMeasure a) ∧ IsPiecewiseContinuousOn (Set.Ioo (-a) a) u := Iff.rfl

@[simp, grind =]
theorem memPiecewiseContinuousL2_iff (a : ℝ) (u : ℝ → ℝ) :
    MemPiecewiseContinuousL2 a u ↔
      MemLp u 2 (omegaMeasure a) ∧ IsPiecewiseContinuousOn (Set.Ioo (-a) a) u := Iff.rfl

/-- Any function satisfying `MemPiecewiseContinuousL2 a` is `AEStronglyMeasurable` with respect to
`omegaMeasure a`. -/
theorem MemPiecewiseContinuousL2.aestronglyMeasurable {a : ℝ} {u : ℝ → ℝ}
    (hu : MemPiecewiseContinuousL2 a u) : AEStronglyMeasurable u (omegaMeasure a) :=
  hu.1.aestronglyMeasurable

/-- The zero function belongs to the piecewise-continuous `L²` space on `(-a, a)`. -/
theorem memPiecewiseContinuousL2_zero (a : ℝ) : MemPiecewiseContinuousL2 a 0 :=
  ⟨MemLp.zero, ∅, continuousOn_const⟩

/-- Pointwise equicontinuity of a sequence `f : ℕ → ℝ → ℝ` on a set `J`. -/
def IsPointwiseEquicontinuousOn (f : ℕ → ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ ε > 0, ∀ z ∈ J, ∃ δ > 0, ∀ n : ℕ, ∀ x ∈ J, |x - z| < δ → |f n x - f n z| < ε

/-- Definitional unfolding of `IsPointwiseEquicontinuousOn`. -/
theorem isPointwiseEquicontinuousOn_def (f : ℕ → ℝ → ℝ) (J : Set ℝ) :
    IsPointwiseEquicontinuousOn f J ↔
      ∀ ε > 0, ∀ z ∈ J, ∃ δ > 0, ∀ n : ℕ, ∀ x ∈ J, |x - z| < δ → |f n x - f n z| < ε := Iff.rfl

@[simp, grind =]
theorem isPointwiseEquicontinuousOn_iff (f : ℕ → ℝ → ℝ) (J : Set ℝ) :
    IsPointwiseEquicontinuousOn f J ↔
      ∀ ε > 0, ∀ z ∈ J, ∃ δ > 0, ∀ n : ℕ, ∀ x ∈ J, |x - z| < δ → |f n x - f n z| < ε := Iff.rfl

/-- Uniform equicontinuity of a sequence `f : ℕ → ℝ → ℝ` on a set `J`. -/
def IsUniformlyEquicontinuousOn (f : ℕ → ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ n : ℕ, ∀ x ∈ J, ∀ y ∈ J, |x - y| < δ → |f n x - f n y| < ε

/-- Definitional unfolding of `IsUniformlyEquicontinuousOn`. -/
theorem isUniformlyEquicontinuousOn_def (f : ℕ → ℝ → ℝ) (J : Set ℝ) :
    IsUniformlyEquicontinuousOn f J ↔
      ∀ ε > 0, ∃ δ > 0, ∀ n : ℕ, ∀ x ∈ J, ∀ y ∈ J, |x - y| < δ → |f n x - f n y| < ε := Iff.rfl

@[simp, grind =]
theorem isUniformlyEquicontinuousOn_iff (f : ℕ → ℝ → ℝ) (J : Set ℝ) :
    IsUniformlyEquicontinuousOn f J ↔
      ∀ ε > 0, ∃ δ > 0, ∀ n : ℕ, ∀ x ∈ J, ∀ y ∈ J, |x - y| < δ → |f n x - f n y| < ε := Iff.rfl

end OperatorsAndSpaces

end Papers.arxiv_2207_12277
