module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gwo Dong Lin, Jordan M. Stoyanov, "New
   Characterizations of the Gamma Distribution via Independence of Two Statistics by Using
   Anosov's Theorem", arXiv:2207.11473, https://arxiv.org/abs/2207.11473v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Statistics.Clustering.Standardization
public import Papers.arxiv_2207_11473.HelmertProfile
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import TauCeti.Probability.Independence.InfinitePi

/-!
# Studentized Order-Statistic Transformations and Chambers

This module formalizes in Lean with standard axioms the Studentized order-statistic
transformations $T_1^*$, $(T_1^*)^{-1}$, $T_2^*$, and $(T_2^*)^{-1}$, the positive ordered
chamber $\mathbf{D}_n^*$ and Studentized range $\mathbf{R}_n^*$, their strict open interiors,
the exact bijection between $\mathbf{D}_n^{*,\circ}$ and $\mathbf{R}_n^{*,\circ}$, and
measure-zero boundary theorems.

## Main declarations
* `Papers.arxiv_2207_11473.studentizedTransform1`,
  `Papers.arxiv_2207_11473.studentizedTransform1Inv`,
  `Papers.arxiv_2207_11473.studentizedTransform2`,
  `Papers.arxiv_2207_11473.studentizedTransform2Inv`: the Studentized transformations $T_1^*$,
  $(T_1^*)^{-1}$, $T_2^*$, and $(T_2^*)^{-1}$.
* `Papers.arxiv_2207_11473.orderedPosDomain`,
  `Papers.arxiv_2207_11473.orderedPosStrictDomain`,
  `Papers.arxiv_2207_11473.studentizedRange`,
  `Papers.arxiv_2207_11473.studentizedStrictRange`: ordered chambers and Studentized ranges.
* `Papers.arxiv_2207_11473.bijOn_studentizedTransform2`,
  `Papers.arxiv_2207_11473.bijOn_studentizedTransform2Inv`: exact bijections between the
  strict open interiors $\mathbf{D}_n^{*,\circ}$ and $\mathbf{R}_n^{*,\circ}$.
* `Papers.arxiv_2207_11473.volume_orderedPosDomain_diff_strict_eq_zero`,
  `Papers.arxiv_2207_11473.volume_studentizedRange_diff_strict_eq_zero`,
  `Papers.arxiv_2207_11473.orderStatistic_mem_orderedPosStrictDomain_ae`: measure-zero
  boundary lemmas and almost-sure membership of order statistics in $\mathbf{D}_n^{*,\circ}$.

## Source correspondence
`main.tex`:
* Section 4, $T_1^*$, $(T_1^*)^{-1}$, $T_2^*$, and Eq. (13)--(16), lines 471--515:
  `studentizedTransform1`, `studentizedTransform1Inv`, `studentizedTransform2`,
  `studentizedTransform2Inv`, `orderedPosDomain`, `studentizedRange`.
* Section 4, Lemma 3 (bijection part), lines 516--529: `orderedPosStrictDomain`,
  `studentizedStrictRange`, `bijOn_studentizedTransform2`, `bijOn_studentizedTransform2Inv`.
* Section 5, lines 631--643: `mem_studentizedRange_iff_mem_studentizedDomain`,
  `orderStatistic_mem_orderedPosStrictDomain_ae`.

## Formalization Notes
None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti TauCeti.Probability
open scoped Topology ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2207_11473

/-! ### Studentized Transformations, Chambers, and Ranges -/

/-- The first Studentized order-statistic transformation
$T_1^* : \mathbb{R}^n \to \mathbb{R}^{n-2} \times \mathbb{R} \times \mathbb{R}$, sending
`x` to `(t, sampleMean x, unbiasedSampleStdDev x)`. -/
def studentizedTransform1 {n : ℕ} (x : Fin n → ℝ) : (Fin (n - 2) → ℝ) × ℝ × ℝ :=
  let w₁ : ℝ := sampleMean x
  let w₂ : ℝ := unbiasedSampleStdDev x
  (fun idx : Fin (n - 2) ↦
    Real.sqrt (((n : ℝ) - (idx : ℕ)) / (((n : ℝ) - 1) * ((n : ℝ) - ((idx : ℕ) + 1 : ℕ)))) *
      ((x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.sub_le n 2)⟩ - w₁) / w₂ +
        (1 / ((n : ℝ) - (idx : ℕ))) *
          ∑ k : Fin n, if (k : ℕ) < (idx : ℕ) then (x k - w₁) / w₂ else 0),
    w₁, w₂)

/-- Definitional unfolding of `studentizedTransform1`. -/
theorem studentizedTransform1_def {n : ℕ} (x : Fin n → ℝ) :
    studentizedTransform1 x =
      (fun idx : Fin (n - 2) ↦
        Real.sqrt (((n : ℝ) - (idx : ℕ)) /
            (((n : ℝ) - 1) * ((n : ℝ) - ((idx : ℕ) + 1 : ℕ)))) *
          ((x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.sub_le n 2)⟩ - sampleMean x) /
              unbiasedSampleStdDev x +
            (1 / ((n : ℝ) - (idx : ℕ))) *
              ∑ k : Fin n,
                if (k : ℕ) < (idx : ℕ) then
                  (x k - sampleMean x) / unbiasedSampleStdDev x
                else 0),
        sampleMean x, unbiasedSampleStdDev x) := by unfold studentizedTransform1; rfl

/-- The inverse Studentized transformation
$(T_1^*)^{-1}(t, w_1, w_2) = (w_1 + w_2 \tilde{\lambda}_i(t))_{i=1}^n$. -/
def studentizedTransform1Inv {n : ℕ} (p : (Fin (n - 2) → ℝ) × ℝ × ℝ) : Fin n → ℝ :=
  fun i ↦ p.2.1 + p.2.2 * lambdaTilde p.1 i

/-- Definitional unfolding of `studentizedTransform1Inv`. -/
theorem studentizedTransform1Inv_def {n : ℕ} (p : (Fin (n - 2) → ℝ) × ℝ × ℝ) :
    studentizedTransform1Inv p = fun i ↦ p.2.1 + p.2.2 * lambdaTilde p.1 i := by
  unfold studentizedTransform1Inv; rfl

/-- The second Studentized order-statistic transformation
$T_2^*(x) = (t, w_1, w_2 / w_1)$. -/
def studentizedTransform2 {n : ℕ} (x : Fin n → ℝ) : (Fin (n - 2) → ℝ) × ℝ × ℝ :=
  let p := studentizedTransform1 x; (p.1, p.2.1, p.2.2 / p.2.1)

/-- Definitional unfolding of `studentizedTransform2`. -/
theorem studentizedTransform2_def {n : ℕ} (x : Fin n → ℝ) :
    studentizedTransform2 x =
      ((studentizedTransform1 x).1, (studentizedTransform1 x).2.1,
        (studentizedTransform1 x).2.2 / (studentizedTransform1 x).2.1) := by
  unfold studentizedTransform2; rfl

/-- The inverse second Studentized transformation
$(T_2^*)^{-1}(t, w_1, w_3) = (w_1 (1 + w_3 \tilde{\lambda}_i(t)))_{i=1}^n$. -/
def studentizedTransform2Inv {n : ℕ} (p : (Fin (n - 2) → ℝ) × ℝ × ℝ) : Fin n → ℝ :=
  fun i ↦ p.2.1 * (1 + p.2.2 * lambdaTilde p.1 i)

/-- Definitional unfolding of `studentizedTransform2Inv`. -/
theorem studentizedTransform2Inv_def {n : ℕ} (p : (Fin (n - 2) → ℝ) × ℝ × ℝ) :
    studentizedTransform2Inv p = fun i ↦ p.2.1 * (1 + p.2.2 * lambdaTilde p.1 i) := by
  unfold studentizedTransform2Inv; rfl

/-- Relates `studentizedTransform2Inv` to `studentizedTransform1Inv` via `w₂ = w₁ * w₃`. -/
theorem studentizedTransform2Inv_eq_transform1Inv {n : ℕ} (p : (Fin (n - 2) → ℝ) × ℝ × ℝ) :
    studentizedTransform2Inv p = studentizedTransform1Inv (p.1, p.2.1, p.2.1 * p.2.2) := by
  ext i; simp only [studentizedTransform2Inv_def, studentizedTransform1Inv_def]; ring

/-- Borel measurability of `studentizedTransform1`. -/
@[fun_prop]
theorem measurable_studentizedTransform1 {n : ℕ} :
    Measurable (studentizedTransform1 (n := n)) := by
  have hmean : Measurable (sampleMean : (Fin n → ℝ) → ℝ) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const _
  have hstd : Measurable (unbiasedSampleStdDev : (Fin n → ℝ) → ℝ) :=
    measurable_unbiasedSampleStdDev
  refine Measurable.prodMk (measurable_pi_iff.mpr fun idx ↦ ?_) (hmean.prodMk hstd)
  have h1 : Measurable fun x : Fin n → ℝ ↦
      (x ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.sub_le n 2)⟩ - sampleMean x) /
        unbiasedSampleStdDev x :=
    ((measurable_pi_apply _).sub hmean).div hstd
  have h2 : Measurable fun x : Fin n → ℝ ↦
      ∑ k : Fin n, if (k : ℕ) < (idx : ℕ) then (x k - sampleMean x) / unbiasedSampleStdDev x
        else 0 := by
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    by_cases hk : (k : ℕ) < (idx : ℕ)
    · simp only [ite_eq_left hk]; exact ((measurable_pi_apply k).sub hmean).div hstd
    · simp only [ite_eq_right hk]; exact measurable_const
  exact measurable_const.mul (h1.add (measurable_const.mul h2))

/-- Borel measurability of `studentizedTransform2`. -/
@[fun_prop]
theorem measurable_studentizedTransform2 {n : ℕ} :
    Measurable (studentizedTransform2 (n := n)) := by
  have h := measurable_studentizedTransform1 (n := n)
  exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.div h.snd.fst))

/-- Borel measurability of `studentizedTransform1Inv` (`3 ≤ n`). -/
@[fun_prop]
theorem measurable_studentizedTransform1Inv {n : ℕ} (hn : 3 ≤ n) :
    Measurable (studentizedTransform1Inv (n := n)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_snd.fst.add
    (measurable_snd.snd.mul (((measurable_pi_apply i).comp (measurable_lambdaTilde hn)).comp
      measurable_fst))

/-- Borel measurability of `studentizedTransform2Inv` (`3 ≤ n`). -/
@[fun_prop]
theorem measurable_studentizedTransform2Inv {n : ℕ} (hn : 3 ≤ n) :
    Measurable (studentizedTransform2Inv (n := n)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_snd.fst.mul
    (measurable_const.add (measurable_snd.snd.mul
      (((measurable_pi_apply i).comp (measurable_lambdaTilde hn)).comp measurable_fst)))

/-- The positive ordered chamber $\mathbf{D}_n^* = \{x \in \mathbb{R}^n : 0 < x_0 \le \cdots \le
x_{n-1}\}$. -/
def orderedPosDomain (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ h : 0 < n, 0 < x ⟨0, h⟩) ∧ Monotone x}

/-- Definitional unfolding of `orderedPosDomain`. -/
theorem orderedPosDomain_def (n : ℕ) :
    orderedPosDomain n = {x | (∀ h : 0 < n, 0 < x ⟨0, h⟩) ∧ Monotone x} := by
  unfold orderedPosDomain; rfl

/-- On `1 ≤ n`, `x ∈ orderedPosDomain n` iff all coordinates are positive and `Monotone x`. -/
theorem orderedPosDomain_iff_forall_pos {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    x ∈ orderedPosDomain n ↔ (∀ i : Fin n, 0 < x i) ∧ Monotone x := by
  rw [orderedPosDomain_def]
  exact ⟨fun ⟨h0, hmono⟩ ↦ ⟨fun i ↦ (h0 hn).trans_le (hmono (Nat.zero_le (i : ℕ))), hmono⟩,
    fun ⟨hpos, hmono⟩ ↦ ⟨fun _ ↦ hpos ⟨0, hn⟩, hmono⟩⟩

/-- `orderedPosDomain n` is Borel measurable in `Fin n → ℝ`. -/
theorem measurableSet_orderedPosDomain (n : ℕ) : MeasurableSet (orderedPosDomain n) := by
  rw [orderedPosDomain_def, Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · by_cases hn : 0 < n
    · have heq : {x : Fin n → ℝ | ∀ h : 0 < n, 0 < x ⟨0, h⟩} =
          {x | 0 < x (⟨0, hn⟩ : Fin n)} := by
        ext x; simp [hn]
      rw [heq]; exact measurableSet_lt measurable_const (measurable_pi_apply (⟨0, hn⟩ : Fin n))
    · have heq : {x : Fin n → ℝ | ∀ h : 0 < n, 0 < x ⟨0, h⟩} = Set.univ := by
        ext x; simp [hn]
      rw [heq]; exact MeasurableSet.univ
  · simp only [Monotone, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)

/-- The strict open interior $\mathbf{D}_n^{*,\circ} = \{x \in \mathbb{R}^n : 0 < x_0 < \cdots <
x_{n-1}\}$ of the positive ordered chamber. -/
def orderedPosStrictDomain (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ h : 0 < n, 0 < x ⟨0, h⟩) ∧ StrictMono x}

/-- Definitional unfolding of `orderedPosStrictDomain`. -/
theorem orderedPosStrictDomain_def (n : ℕ) :
    orderedPosStrictDomain n = {x | (∀ h : 0 < n, 0 < x ⟨0, h⟩) ∧ StrictMono x} := by
  unfold orderedPosStrictDomain; rfl

/-- On `1 ≤ n`, `x ∈ orderedPosStrictDomain n` iff all coordinates are positive and
`StrictMono x`. -/
theorem orderedPosStrictDomain_iff_forall_pos {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    x ∈ orderedPosStrictDomain n ↔ (∀ i : Fin n, 0 < x i) ∧ StrictMono x := by
  rw [orderedPosStrictDomain_def]
  exact ⟨fun ⟨h0, hs⟩ ↦ ⟨fun i ↦ (h0 hn).trans_le (hs.monotone (Nat.zero_le (i : ℕ))), hs⟩,
    fun ⟨hpos, hs⟩ ↦ ⟨fun _ ↦ hpos ⟨0, hn⟩, hs⟩⟩

/-- Inclusion of `orderedPosStrictDomain n` inside `orderedPosDomain n`. -/
theorem orderedPosStrictDomain_subset_orderedPosDomain (n : ℕ) :
    orderedPosStrictDomain n ⊆ orderedPosDomain n := by
  intro x hx; rw [orderedPosStrictDomain_def] at hx; rw [orderedPosDomain_def]
  exact ⟨hx.1, hx.2.monotone⟩

/-- `orderedPosStrictDomain n` is open in `Fin n → ℝ`. -/
theorem isOpen_orderedPosStrictDomain (n : ℕ) : IsOpen (orderedPosStrictDomain n) := by
  rw [orderedPosStrictDomain_def, Set.ofPred_and]
  refine IsOpen.inter ?_ ?_
  · by_cases hn : 0 < n
    · have heq : {x : Fin n → ℝ | ∀ h : 0 < n, 0 < x ⟨0, h⟩} =
          {x | 0 < x (⟨0, hn⟩ : Fin n)} := by
        ext x; simp [hn]
      rw [heq]; exact isOpen_lt continuous_const (continuous_apply (⟨0, hn⟩ : Fin n))
    · have heq : {x : Fin n → ℝ | ∀ h : 0 < n, 0 < x ⟨0, h⟩} = Set.univ := by
        ext x; simp [hn]
      rw [heq]; exact isOpen_univ
  · have heq : {x : Fin n → ℝ | StrictMono x} =
        ⋂ p : {p : Fin n × Fin n // p.1 < p.2}, {x | x p.1.1 < x p.1.2} := by
      ext x; simp [StrictMono]
    rw [heq]
    exact isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_apply _) (continuous_apply _)

/-- `orderedPosStrictDomain n` is Borel measurable in `Fin n → ℝ`. -/
theorem measurableSet_orderedPosStrictDomain (n : ℕ) :
    MeasurableSet (orderedPosStrictDomain n) :=
  (isOpen_orderedPosStrictDomain n).measurableSet

/-- The full strictly ordered chamber $\{x \in \mathbb{R}^n : x_0 < \cdots < x_{n-1}\}$. -/
def orderedStrictChamber (n : ℕ) : Set (Fin n → ℝ) := {x : Fin n → ℝ | StrictMono x}

/-- Definitional unfolding of `orderedStrictChamber`. -/
theorem orderedStrictChamber_def (n : ℕ) :
    orderedStrictChamber n = {x : Fin n → ℝ | StrictMono x} := by unfold orderedStrictChamber; rfl

/-- The Studentized range $\mathbf{R}_n^* \subset \mathbb{R}^{n-2} \times \mathbb{R} \times
\mathbb{R}$. -/
def studentizedRange (n : ℕ) : Set ((Fin (n - 2) → ℝ) × ℝ × ℝ) :=
  {p | 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ Real.sqrt n ∧
    ∀ idx : Fin (n - 2),
      if (idx : ℕ) = 0 then
        max (-1 : ℝ) (-Real.sqrt n / (((n : ℝ) - 1) * p.2.2)) ≤ p.1 idx ∧
          p.1 idx ≤ -1 / ((n : ℝ) - 1)
      else
        let k : ℕ := (idx : ℕ) + 1
        let prev : Fin (n - 2) := ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
        max (Real.sqrt (((n : ℝ) - (k : ℝ) + 2) / ((n : ℝ) - (k : ℝ))) * p.1 prev)
            (-Real.sqrt (sphereResidual (k - 1) p.1)) ≤ p.1 idx ∧
          p.1 idx ≤ -Real.sqrt (sphereResidual (k - 1) p.1) / ((n : ℝ) - (k : ℝ))}

/-- Definitional unfolding of `studentizedRange`. -/
theorem studentizedRange_def (n : ℕ) :
    studentizedRange n =
      {p | 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ Real.sqrt n ∧
        ∀ idx : Fin (n - 2),
          if (idx : ℕ) = 0 then
            max (-1 : ℝ) (-Real.sqrt n / (((n : ℝ) - 1) * p.2.2)) ≤ p.1 idx ∧
              p.1 idx ≤ -1 / ((n : ℝ) - 1)
          else
            let k : ℕ := (idx : ℕ) + 1
            let prev : Fin (n - 2) :=
              ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
            max (Real.sqrt (((n : ℝ) - (k : ℝ) + 2) / ((n : ℝ) - (k : ℝ))) * p.1 prev)
                (-Real.sqrt (sphereResidual (k - 1) p.1)) ≤ p.1 idx ∧
              p.1 idx ≤ -Real.sqrt (sphereResidual (k - 1) p.1) / ((n : ℝ) - (k : ℝ))} := by
  unfold studentizedRange; rfl

/-- The strict open interior $\mathbf{R}_n^{*,\circ}$ of `studentizedRange n`. -/
def studentizedStrictRange (n : ℕ) : Set ((Fin (n - 2) → ℝ) × ℝ × ℝ) :=
  {p | 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 < Real.sqrt n ∧
    ∀ idx : Fin (n - 2),
      if (idx : ℕ) = 0 then
        max (-1 : ℝ) (-Real.sqrt n / (((n : ℝ) - 1) * p.2.2)) < p.1 idx ∧
          p.1 idx < -1 / ((n : ℝ) - 1)
      else
        let k : ℕ := (idx : ℕ) + 1
        let prev : Fin (n - 2) := ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
        max (Real.sqrt (((n : ℝ) - (k : ℝ) + 2) / ((n : ℝ) - (k : ℝ))) * p.1 prev)
            (-Real.sqrt (sphereResidual (k - 1) p.1)) < p.1 idx ∧
          p.1 idx < -Real.sqrt (sphereResidual (k - 1) p.1) / ((n : ℝ) - (k : ℝ))}

/-- Definitional unfolding of `studentizedStrictRange`. -/
theorem studentizedStrictRange_def (n : ℕ) :
    studentizedStrictRange n =
      {p | 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 < Real.sqrt n ∧
        ∀ idx : Fin (n - 2),
          if (idx : ℕ) = 0 then
            max (-1 : ℝ) (-Real.sqrt n / (((n : ℝ) - 1) * p.2.2)) < p.1 idx ∧
              p.1 idx < -1 / ((n : ℝ) - 1)
          else
            let k : ℕ := (idx : ℕ) + 1
            let prev : Fin (n - 2) :=
              ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
            max (Real.sqrt (((n : ℝ) - (k : ℝ) + 2) / ((n : ℝ) - (k : ℝ))) * p.1 prev)
                (-Real.sqrt (sphereResidual (k - 1) p.1)) < p.1 idx ∧
              p.1 idx < -Real.sqrt (sphereResidual (k - 1) p.1) / ((n : ℝ) - (k : ℝ))} := by
  unfold studentizedStrictRange; rfl

/-- Inclusion of `studentizedStrictRange n` inside `studentizedRange n`. -/
theorem studentizedStrictRange_subset_studentizedRange (n : ℕ) :
    studentizedStrictRange n ⊆ studentizedRange n := by
  rintro ⟨t, w₁, w₃⟩ hp
  rw [studentizedStrictRange_def] at hp; rw [studentizedRange_def]
  refine ⟨hp.1, hp.2.1, hp.2.2.1.le, fun idx ↦ ?_⟩
  have h := hp.2.2.2 idx; split_ifs with h0
  · simp only [ite_eq_left h0] at h; exact ⟨h.1.le, h.2.le⟩
  · simp only [ite_eq_right h0] at h; exact ⟨h.1.le, h.2.le⟩

/-- Every point `(t, w₁, w₃) ∈ studentizedRange n` has `t ∈ studentizedDomain n`. -/
theorem fst_mem_studentizedDomain_of_mem_studentizedRange {n : ℕ}
    {p : (Fin (n - 2) → ℝ) × ℝ × ℝ} (hp : p ∈ studentizedRange n) :
    p.1 ∈ studentizedDomain n := by
  rw [studentizedRange_def] at hp; rw [studentizedDomain_def]; intro idx
  have h := hp.2.2.2 idx; split_ifs with h0
  · simp only [ite_eq_left h0] at h; exact ⟨(le_max_left _ _).trans h.1, h.2⟩
  · simp only [ite_eq_right h0] at h; exact h

/-- Every point `(t, w₁, w₃) ∈ studentizedStrictRange n` has `t ∈ studentizedStrictDomain n`. -/
theorem fst_mem_studentizedStrictDomain_of_mem_studentizedStrictRange {n : ℕ}
    {p : (Fin (n - 2) → ℝ) × ℝ × ℝ} (hp : p ∈ studentizedStrictRange n) :
    p.1 ∈ studentizedStrictDomain n := by
  rw [studentizedStrictRange_def] at hp; rw [studentizedStrictDomain_def]; intro idx
  have h := hp.2.2.2 idx; split_ifs with h0
  · simp only [ite_eq_left h0] at h; exact ⟨(le_max_left _ _).trans_lt h.1, h.2⟩
  · simp only [ite_eq_right h0] at h; exact h

private lemma max_neg_one_div_eq_neg_one {n : ℕ} (hn : 3 ≤ n) {w₃ : ℝ} (hw₃ : 0 < w₃)
    (hw₃_le : w₃ ≤ Real.sqrt n / ((n : ℝ) - 1)) :
    max (-1 : ℝ) (-Real.sqrt n / (((n : ℝ) - 1) * w₃)) = -1 ∧ w₃ < Real.sqrt n := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hmul : ((n : ℝ) - 1) * w₃ ≤ Real.sqrt n := (le_div_iff₀' hn1_pos).mp hw₃_le
  have hdiv : 1 ≤ Real.sqrt n / (((n : ℝ) - 1) * w₃) :=
    (one_le_div (mul_pos hn1_pos hw₃)).mpr hmul
  exact ⟨max_eq_left (by rw [neg_div]; linarith),
    hw₃_le.trans_lt (div_lt_self (Real.sqrt_pos.mpr (by linarith)) (by linarith))⟩

/-- Whenever `0 < w₁` and `0 < w₃ ≤ √n / (n - 1)` (`3 ≤ n`), `(t, w₁, w₃) ∈ studentizedRange n`
holds iff `t ∈ studentizedDomain n`. -/
theorem mem_studentizedRange_iff_mem_studentizedDomain {n : ℕ} (hn : 3 ≤ n)
    {t : Fin (n - 2) → ℝ} {w₁ w₃ : ℝ} (hw₁ : 0 < w₁) (hw₃ : 0 < w₃)
    (hw₃_le : w₃ ≤ Real.sqrt n / ((n : ℝ) - 1)) :
    (t, w₁, w₃) ∈ studentizedRange n ↔ t ∈ studentizedDomain n := by
  obtain ⟨hmax_eq, hw₃_lt⟩ := max_neg_one_div_eq_neg_one hn hw₃ hw₃_le
  refine ⟨fst_mem_studentizedDomain_of_mem_studentizedRange, fun ht ↦ ?_⟩
  rw [studentizedDomain_def] at ht; rw [studentizedRange_def]
  refine ⟨hw₁, hw₃, hw₃_lt.le, fun idx ↦ ?_⟩
  have h := ht idx; split_ifs with h0
  · simp only [ite_eq_left h0] at h ⊢; rwa [hmax_eq]
  · simp only [ite_eq_right h0] at h ⊢; exact h

/-- Strict-interior version of `mem_studentizedRange_iff_mem_studentizedDomain` (`3 ≤ n`). -/
theorem mem_studentizedStrictRange_iff_mem_studentizedStrictDomain {n : ℕ} (hn : 3 ≤ n)
    {t : Fin (n - 2) → ℝ} {w₁ w₃ : ℝ} (hw₁ : 0 < w₁) (hw₃ : 0 < w₃)
    (hw₃_le : w₃ ≤ Real.sqrt n / ((n : ℝ) - 1)) :
    (t, w₁, w₃) ∈ studentizedStrictRange n ↔ t ∈ studentizedStrictDomain n := by
  obtain ⟨hmax_eq, hw₃_lt⟩ := max_neg_one_div_eq_neg_one hn hw₃ hw₃_le
  refine ⟨fst_mem_studentizedStrictDomain_of_mem_studentizedStrictRange, fun ht ↦ ?_⟩
  rw [studentizedStrictDomain_def] at ht; rw [studentizedStrictRange_def]
  refine ⟨hw₁, hw₃, hw₃_lt, fun idx ↦ ?_⟩
  have h := ht idx; split_ifs with h0
  · simp only [ite_eq_left h0] at h ⊢; rwa [hmax_eq]
  · simp only [ite_eq_right h0] at h ⊢; exact h

/-- `studentizedStrictRange n` is open in `(Fin (n - 2) → ℝ) × ℝ × ℝ` (`3 ≤ n`). -/
theorem isOpen_studentizedStrictRange {n : ℕ} (hn : 3 ≤ n) :
    IsOpen (studentizedStrictRange n) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have heq : studentizedStrictRange n =
      {p : (Fin (n - 2) → ℝ) × ℝ × ℝ | 0 < p.2.1} ∩
      ({p | 0 < p.2.2} ∩ ({p | p.2.2 < Real.sqrt n} ∩
        ⋂ idx : Fin (n - 2),
          if (idx : ℕ) = 0 then
            {p | -1 < p.1 idx ∧ -Real.sqrt n < ((n : ℝ) - 1) * p.2.2 * p.1 idx ∧
              p.1 idx < -1 / ((n : ℝ) - 1)}
          else
            let k : ℕ := (idx : ℕ) + 1
            let prev : Fin (n - 2) :=
              ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
            {p | max (Real.sqrt (((n : ℝ) - (k : ℝ) + 2) / ((n : ℝ) - (k : ℝ))) * p.1 prev)
                  (-Real.sqrt (sphereResidual (k - 1) p.1)) < p.1 idx ∧
                p.1 idx < -Real.sqrt (sphereResidual (k - 1) p.1) / ((n : ℝ) - (k : ℝ))})) := by
    ext p; rw [studentizedStrictRange_def]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨hw₁, hw₃, hw₃_lt, hidx⟩
      refine ⟨hw₁, hw₃, hw₃_lt, fun idx ↦ ?_⟩
      have h := hidx idx; split_ifs with h0
      · simp only [ite_eq_left h0] at h
        have hlt2 : -Real.sqrt n / (((n : ℝ) - 1) * p.2.2) < p.1 idx :=
          (le_max_right (-1 : ℝ) _).trans_lt h.1
        have hmul := (div_lt_iff₀' (mul_pos hn1_pos hw₃)).mp hlt2
        exact ⟨(le_max_left (-1 : ℝ) _).trans_lt h.1, by linarith, h.2⟩
      · simp only [ite_eq_right h0] at h; exact h
    · rintro ⟨hw₁, hw₃, hw₃_lt, hidx⟩
      refine ⟨hw₁, hw₃, hw₃_lt, fun idx ↦ ?_⟩
      have h := hidx idx; split_ifs with h0
      · simp only [ite_eq_left h0] at h
        have hdiv : -Real.sqrt n / (((n : ℝ) - 1) * p.2.2) < p.1 idx :=
          (div_lt_iff₀' (mul_pos hn1_pos hw₃)).mpr (by linarith [h.2.1])
        exact ⟨max_lt h.1 hdiv, h.2.2⟩
      · simp only [ite_eq_right h0] at h; exact h
  rw [heq]
  refine (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
    ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
      ((isOpen_lt (continuous_snd.comp continuous_snd) continuous_const).inter
        (isOpen_iInter_of_finite fun idx ↦ ?_)))
  by_cases h0 : (idx : ℕ) = 0
  · simp only [ite_eq_left h0]
    exact (isOpen_lt continuous_const ((continuous_apply idx).comp continuous_fst)).inter
      ((isOpen_lt continuous_const ((continuous_const.mul (continuous_snd.comp continuous_snd)).mul
          ((continuous_apply idx).comp continuous_fst))).inter
        (isOpen_lt ((continuous_apply idx).comp continuous_fst) continuous_const))
  · simp only [ite_eq_right h0]
    let k : ℕ := (idx : ℕ) + 1
    let prev : Fin (n - 2) := ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
    have hsqrt : Continuous (fun p : (Fin (n - 2) → ℝ) × ℝ × ℝ ↦
        Real.sqrt (sphereResidual (k - 1) p.1)) :=
      Real.continuous_sqrt.comp ((continuous_sphereResidual (k - 1)).comp continuous_fst)
    exact (isOpen_lt ((continuous_const.mul ((continuous_apply prev).comp continuous_fst)).max
        hsqrt.neg) ((continuous_apply idx).comp continuous_fst)).inter
      (isOpen_lt ((continuous_apply idx).comp continuous_fst) (hsqrt.neg.div_const _))

/-- `studentizedStrictRange n` is Borel measurable (`3 ≤ n`). -/
theorem measurableSet_studentizedStrictRange {n : ℕ} (hn : 3 ≤ n) :
    MeasurableSet (studentizedStrictRange n) :=
  (isOpen_studentizedStrictRange hn).measurableSet

/-- `studentizedRange n` is Borel measurable (`3 ≤ n`). -/
theorem measurableSet_studentizedRange {n : ℕ} (hn : 3 ≤ n) :
    MeasurableSet (studentizedRange n) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have heq : studentizedRange n =
      {p : (Fin (n - 2) → ℝ) × ℝ × ℝ | 0 < p.2.1} ∩
      ({p | 0 < p.2.2} ∩ ({p | p.2.2 ≤ Real.sqrt n} ∩
        ⋂ idx : Fin (n - 2),
          if (idx : ℕ) = 0 then
            {p | -1 ≤ p.1 idx ∧ -Real.sqrt n ≤ ((n : ℝ) - 1) * p.2.2 * p.1 idx ∧
              p.1 idx ≤ -1 / ((n : ℝ) - 1)}
          else
            let k : ℕ := (idx : ℕ) + 1
            let prev : Fin (n - 2) :=
              ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
            {p | max (Real.sqrt (((n : ℝ) - (k : ℝ) + 2) / ((n : ℝ) - (k : ℝ))) * p.1 prev)
                  (-Real.sqrt (sphereResidual (k - 1) p.1)) ≤ p.1 idx ∧
                p.1 idx ≤ -Real.sqrt (sphereResidual (k - 1) p.1) / ((n : ℝ) - (k : ℝ))})) := by
    ext p; rw [studentizedRange_def]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨hw₁, hw₃, hw₃_le, hidx⟩
      refine ⟨hw₁, hw₃, hw₃_le, fun idx ↦ ?_⟩
      have h := hidx idx; split_ifs with h0
      · simp only [ite_eq_left h0] at h
        have hle2 : -Real.sqrt n / (((n : ℝ) - 1) * p.2.2) ≤ p.1 idx :=
          (le_max_right (-1 : ℝ) _).trans h.1
        have hmul := (div_le_iff₀' (mul_pos hn1_pos hw₃)).mp hle2
        exact ⟨(le_max_left (-1 : ℝ) _).trans h.1, by linarith, h.2⟩
      · simp only [ite_eq_right h0] at h; exact h
    · rintro ⟨hw₁, hw₃, hw₃_le, hidx⟩
      refine ⟨hw₁, hw₃, hw₃_le, fun idx ↦ ?_⟩
      have h := hidx idx; split_ifs with h0
      · simp only [ite_eq_left h0] at h
        have hdiv : -Real.sqrt n / (((n : ℝ) - 1) * p.2.2) ≤ p.1 idx :=
          (div_le_iff₀' (mul_pos hn1_pos hw₃)).mpr (by linarith [h.2.1])
        exact ⟨max_le h.1 hdiv, h.2.2⟩
      · simp only [ite_eq_right h0] at h; exact h
  rw [heq]
  refine (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
    ((measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)).inter
      ((measurableSet_le (measurable_snd.comp measurable_snd) measurable_const).inter
        (MeasurableSet.iInter fun idx ↦ ?_)))
  by_cases h0 : (idx : ℕ) = 0
  · simp only [ite_eq_left h0]
    exact (measurableSet_le measurable_const ((measurable_pi_apply idx).comp measurable_fst)).inter
      ((measurableSet_le measurable_const
          ((measurable_const.mul (measurable_snd.comp measurable_snd)).mul
            ((measurable_pi_apply idx).comp measurable_fst))).inter
        (measurableSet_le ((measurable_pi_apply idx).comp measurable_fst) measurable_const))
  · simp only [ite_eq_right h0]
    let k : ℕ := (idx : ℕ) + 1
    let prev : Fin (n - 2) := ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
    have hsqrt : Measurable (fun p : (Fin (n - 2) → ℝ) × ℝ × ℝ ↦
        Real.sqrt (sphereResidual (k - 1) p.1)) :=
      ((continuous_sphereResidual (k - 1)).comp continuous_fst).measurable.sqrt
    exact (measurableSet_le ((measurable_const.mul
          ((measurable_pi_apply prev).comp measurable_fst)).max hsqrt.neg)
        ((measurable_pi_apply idx).comp measurable_fst)).inter
      (measurableSet_le ((measurable_pi_apply idx).comp measurable_fst) (hsqrt.neg.div_const _))

/-! ### Bijection and Measure-Zero Boundaries Between Chambers and Ranges -/

private lemma sampleMean_studentizedTransform1Inv {n : ℕ} (hn : 3 ≤ n)
    (p : (Fin (n - 2) → ℝ) × ℝ × ℝ) :
    sampleMean (studentizedTransform1Inv p) = p.2.1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [sampleMean_apply, Fintype.card_fin]
  simp_rw [studentizedTransform1Inv_def, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_lambdaTilde_eq_zero hn, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']

private lemma unbiasedSampleStdDev_studentizedTransform1Inv {n : ℕ} (hn : 3 ≤ n)
    {t : Fin (n - 2) → ℝ} (hres : 0 ≤ sphereResidual (n - 2) t) (w₁ w₂ : ℝ) (hw₂ : 0 ≤ w₂) :
    unbiasedSampleStdDev (studentizedTransform1Inv (t, w₁, w₂)) = w₂ := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [unbiasedSampleStdDev_def, unbiasedSampleVariance_def, Fintype.card_fin,
    sampleMean_studentizedTransform1Inv hn]
  have hterm : ∀ i : Fin n, (studentizedTransform1Inv (t, w₁, w₂) i - w₁) ^ 2 =
      w₂ ^ 2 * lambdaTilde t i ^ 2 := fun i ↦ by
    rw [studentizedTransform1Inv_def]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_sq_lambdaTilde_eq_of_nonneg hn hres]
  rw [mul_div_cancel_right₀ _ hn1_pos.ne', Real.sqrt_sq hw₂]

/-- Left-inverse identity `studentizedTransform1 (studentizedTransform1Inv (t, w₁, w₂)) =
(t, w₁, w₂)` whenever `0 < w₂` and `0 ≤ sphereResidual (n - 2) t` (`3 ≤ n`). -/
theorem studentizedTransform1_studentizedTransform1Inv {n : ℕ} (hn : 3 ≤ n)
    {t : Fin (n - 2) → ℝ} (hres : 0 ≤ sphereResidual (n - 2) t)
    {w₁ w₂ : ℝ} (hw₂ : 0 < w₂) :
    studentizedTransform1 (studentizedTransform1Inv (t, w₁, w₂)) = (t, w₁, w₂) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hmean := sampleMean_studentizedTransform1Inv hn (t, w₁, w₂)
  have hstd := unbiasedSampleStdDev_studentizedTransform1Inv hn hres w₁ w₂ hw₂.le
  rw [studentizedTransform1_def, hmean, hstd]
  refine Prod.ext (funext fun idx ↦ ?_) rfl
  have hz : ∀ j : Fin n,
      (studentizedTransform1Inv (t, w₁, w₂) j - w₁) / w₂ = lambdaTilde t j := fun j ↦ by
    rw [studentizedTransform1Inv_def]; field_simp [hw₂.ne']; ring
  have hsumz : ∑ j : Fin n, lambdaTilde t j = 0 := sum_lambdaTilde_eq_zero hn t
  have hk_lt : (idx : ℕ) + 1 < n := by have := idx.isLt; omega
  let idx' : Fin n := ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.sub_le n 2)⟩
  simp_rw [hz]
  have hfwd := helmertMatrix_mulVec_eq_forward hsumz (k := idx') hk_lt
  have hlam : helmertMatrix n *ᵥ lambdaTilde t =
      Real.sqrt ((n : ℝ) - 1) • helmertPreimage t := by
    have hfun : lambdaTilde t = Real.sqrt ((n : ℝ) - 1) •
        ((helmertMatrix n)ᵀ *ᵥ helmertPreimage t) := funext fun i ↦
      lambdaTilde_eq_sqrt_mul_transpose_mulVec hn t i
    rw [hfun, Matrix.mulVec_smul, Matrix.mulVec_mulVec, helmertMatrix_mul_transpose,
      Matrix.one_mulVec]
  have hentry : (helmertMatrix n *ᵥ lambdaTilde t) idx' =
      Real.sqrt ((n : ℝ) - 1) * t idx := by
    rw [hlam, Pi.smul_apply, smul_eq_mul, helmertPreimage_lt t idx.isLt]
  have hcoef : Real.sqrt (((n : ℝ) - (idx : ℕ)) /
        (((n : ℝ) - 1) * ((n : ℝ) - ((idx : ℕ) + 1 : ℕ)))) =
      Real.sqrt (((n : ℝ) - (idx : ℕ)) / ((n : ℝ) - ((idx : ℕ) + 1 : ℕ))) /
        Real.sqrt ((n : ℝ) - 1) := by
    have ha : 0 ≤ (n : ℝ) - (idx : ℕ) := by
      have : ((idx : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega); linarith
    have hb : 0 ≤ (n : ℝ) - ((idx : ℕ) + 1 : ℕ) := by
      have : (((idx : ℕ) + 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk_lt; linarith
    rw [← Real.sqrt_div (div_nonneg ha hb) ((n : ℝ) - 1)]
    congr 1; field_simp [hn1_pos.ne']
  rw [hcoef, div_mul_eq_mul_div, ← show (helmertMatrix n *ᵥ lambdaTilde t) idx' = _ from hfwd,
    hentry, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hn1_pos).ne']

private lemma helmert_forward_std_props {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hstd : 0 < unbiasedSampleStdDev x) :
    let z : Fin n → ℝ := fun j ↦ (x j - sampleMean x) / unbiasedSampleStdDev x
    let y : Fin n → ℝ := helmertMatrix n *ᵥ z
    (∑ j : Fin n, z j = 0) ∧ (∑ r : Fin n, y r ^ 2 = (n : ℝ) - 1) ∧
      (y ⟨n - 1, by omega⟩ = 0) ∧
      (∀ k : Fin (n - 2), y ⟨k.val, by omega⟩ =
        Real.sqrt ((n : ℝ) - 1) * (studentizedTransform1 x).1 k) := by
  intro z y
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hz_sum : ∑ j : Fin n, z j = 0 := by
    simp only [z, ← Finset.sum_div]
    rw [show ∑ j : Fin n, (x j - sampleMean x) = ∑ j : Fin n, centerVec x j from rfl,
      sum_centerVec, zero_div]
  have hss_pos : 0 < ∑ j : Fin n, (x j - sampleMean x) ^ 2 := by
    have hs2 := unbiasedSampleStdDev_sq x
    rw [unbiasedSampleVariance_def, Fintype.card_fin] at hs2
    have hsq_pos : 0 < unbiasedSampleStdDev x ^ 2 := sq_pos_of_pos hstd
    rw [hs2] at hsq_pos
    exact (div_pos_iff.mp hsq_pos).resolve_right (fun h ↦ by linarith [h.2]) |>.1
  have hz_sq : ∑ j : Fin n, z j ^ 2 = (n : ℝ) - 1 := by
    have hs2 : unbiasedSampleStdDev x ^ 2 =
        (∑ j : Fin n, (x j - sampleMean x) ^ 2) / ((n : ℝ) - 1) := by
      rw [unbiasedSampleStdDev_sq, unbiasedSampleVariance_def, Fintype.card_fin]
    have hexp : ∑ j : Fin n, z j ^ 2 =
        (∑ j : Fin n, (x j - sampleMean x) ^ 2) / unbiasedSampleStdDev x ^ 2 := by
      simp only [z, div_pow, ← Finset.sum_div]
    rw [hexp, hs2]; field_simp [hss_pos.ne', hn1_pos.ne']
  have hy_sq : ∑ r : Fin n, y r ^ 2 = (n : ℝ) - 1 := by
    have hsq : ∀ v : Fin n → ℝ, ∑ i : Fin n, v i ^ 2 = v ⬝ᵥ v := fun v ↦ by
      simp only [dotProduct, sq]
    rw [hsq, ← hz_sq, hsq]
    calc (helmertMatrix n *ᵥ z) ⬝ᵥ (helmertMatrix n *ᵥ z)
        = ((helmertMatrix n *ᵥ z) ᵥ* helmertMatrix n) ⬝ᵥ z := Matrix.dotProduct_mulVec _ _ _
      _ = ((helmertMatrix n)ᵀ *ᵥ (helmertMatrix n *ᵥ z)) ⬝ᵥ z := by rw [← Matrix.mulVec_transpose]
      _ = (((helmertMatrix n)ᵀ * helmertMatrix n) *ᵥ z) ⬝ᵥ z := by rw [Matrix.mulVec_mulVec]
      _ = z ⬝ᵥ z := by rw [transpose_mul_helmertMatrix, Matrix.one_mulVec]
  have hy_last : y ⟨n - 1, by omega⟩ = 0 := by
    dsimp only [y]; rw [helmertMatrix_last_mulVec (by omega) z, hz_sum, mul_zero]
  have hy_lt : ∀ k : Fin (n - 2),
      y ⟨k.val, by omega⟩ = Real.sqrt ((n : ℝ) - 1) * (studentizedTransform1 x).1 k := by
    intro k; dsimp only [y]
    rw [helmertMatrix_mulVec_eq_forward hz_sum (k := ⟨k.val, by omega⟩) (by dsimp; omega),
      studentizedTransform1_def]
    dsimp only
    have hcoef : Real.sqrt (((n : ℝ) - (k : ℕ)) / ((n : ℝ) - ((k : ℕ) + 1 : ℕ))) =
        Real.sqrt ((n : ℝ) - 1) *
          Real.sqrt (((n : ℝ) - (k : ℕ)) / (((n : ℝ) - 1) * ((n : ℝ) - ((k : ℕ) + 1 : ℕ)))) := by
      rw [← Real.sqrt_mul hn1_pos.le,
        show ((n : ℝ) - 1) * (((n : ℝ) - (k : ℕ)) / (((n : ℝ) - 1) *
          ((n : ℝ) - ((k : ℕ) + 1 : ℕ)))) = ((n : ℝ) - (k : ℕ)) /
          ((n : ℝ) - ((k : ℕ) + 1 : ℕ)) by field_simp [hn1_pos.ne']]
    rw [hcoef]; ring
  exact ⟨hz_sum, hy_sq, hy_last, hy_lt⟩

/-- Right-inverse identity `studentizedTransform1Inv (studentizedTransform1 x) = x` whenever
`x` is monotone and has positive sample standard deviation (`3 ≤ n`). -/
theorem studentizedTransform1Inv_studentizedTransform1 {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hmono : Monotone x) (hstd : 0 < unbiasedSampleStdDev x) :
    studentizedTransform1Inv (studentizedTransform1 x) = x := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  obtain ⟨_, hy_sq, hy_last, hy_lt⟩ := helmert_forward_std_props hn hstd
  let z : Fin n → ℝ := fun j ↦ (x j - sampleMean x) / unbiasedSampleStdDev x
  let y : Fin n → ℝ := helmertMatrix n *ᵥ z
  set t : Fin (n - 2) → ℝ := (studentizedTransform1 x).1
  have hy_sub_two_sq : y ⟨n - 2, by omega⟩ ^ 2 = ((n : ℝ) - 1) * sphereResidual (n - 2) t := by
    have hy_last' : y ⟨n - 1, by omega⟩ = 0 := hy_last
    rw [sum_fin_split_head hn (fun r ↦ y r ^ 2) (by rw [hy_last', zero_pow two_ne_zero])] at hy_sq
    have hsum_t : ∑ k : Fin (n - 2), y ⟨k.val, by omega⟩ ^ 2 =
        ((n : ℝ) - 1) * ∑ k : Fin (n - 2), t k ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      change y ⟨k.val, by omega⟩ ^ 2 = _
      rw [show y ⟨k.val, by omega⟩ = Real.sqrt ((n : ℝ) - 1) * t k from hy_lt k,
        mul_pow, Real.sq_sqrt hn1_pos.le]
    rw [hsum_t] at hy_sq; rw [sphereResidual_full]; linarith
  have hy_sub_two_nonpos : y ⟨n - 2, by omega⟩ ≤ 0 := by
    dsimp only [y]; rw [helmertMatrix_sub_two_mulVec hn z]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) ?_
    have hle : (⟨n - 2, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    have hm : z ⟨n - 2, by omega⟩ ≤ z ⟨n - 1, by omega⟩ :=
      div_le_div_of_nonneg_right (sub_le_sub_right (hmono hle) _) hstd.le
    linarith
  have hy_sub_two : y ⟨n - 2, by omega⟩ =
      -Real.sqrt ((n : ℝ) - 1) * Real.sqrt (sphereResidual (n - 2) t) := by
    have hneg : -y ⟨n - 2, by omega⟩ =
        Real.sqrt ((n : ℝ) - 1) * Real.sqrt (sphereResidual (n - 2) t) := by
      rw [← Real.sqrt_sq (neg_nonneg.mpr hy_sub_two_nonpos), neg_sq, hy_sub_two_sq,
        Real.sqrt_mul hn1_pos.le]
    linarith
  have hy_eq_preimage : y = Real.sqrt ((n : ℝ) - 1) • helmertPreimage t := by
    ext r; rcases lt_trichotomy (r : ℕ) (n - 2) with hlt | heq | hgt
    · rw [Pi.smul_apply, smul_eq_mul, helmertPreimage_lt t hlt]; exact hy_lt ⟨r.val, hlt⟩
    · rw [show r = ⟨n - 2, by omega⟩ from Fin.ext heq, Pi.smul_apply, smul_eq_mul,
        helmertPreimage_eq_sub_two t rfl, hy_sub_two]; ring
    · have := r.isLt
      have hrlast : r = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hrlast, Pi.smul_apply, smul_eq_mul,
        helmertPreimage_last hn t (show ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n by dsimp; omega),
        mul_zero]; exact hy_last
  have hz_eq_lam : z = lambdaTilde t := by
    ext i
    have hmul : z = (helmertMatrix n)ᵀ *ᵥ y := by
      rw [show y = helmertMatrix n *ᵥ z from rfl, Matrix.mulVec_mulVec,
        transpose_mul_helmertMatrix, Matrix.one_mulVec]
    rw [hmul, hy_eq_preimage, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      lambdaTilde_eq_sqrt_mul_transpose_mulVec hn t i]
  ext i
  change sampleMean x + unbiasedSampleStdDev x * lambdaTilde t i = x i
  rw [← congrFun hz_eq_lam i]; dsimp only [z]; field_simp [hstd.ne']; ring

/-- Forward-inverse identity for `studentizedTransform2` and `studentizedTransform2Inv`
(`3 ≤ n`). -/
theorem studentizedTransform2_studentizedTransform2Inv {n : ℕ} (hn : 3 ≤ n)
    {p : (Fin (n - 2) → ℝ) × ℝ × ℝ} (hw₁ : 0 < p.2.1) (hw₃ : 0 < p.2.2)
    (hres : 0 ≤ sphereResidual (n - 2) p.1) :
    studentizedTransform2 (studentizedTransform2Inv p) = p := by
  rw [studentizedTransform2_def, studentizedTransform2Inv_eq_transform1Inv,
    studentizedTransform1_studentizedTransform1Inv hn hres (mul_pos hw₁ hw₃)]
  exact Prod.ext rfl (Prod.ext rfl (mul_div_cancel_left₀ _ hw₁.ne'))

/-- Right-inverse identity for `studentizedTransform2Inv ∘ studentizedTransform2` (`3 ≤ n`). -/
theorem studentizedTransform2Inv_studentizedTransform2 {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hmean : 0 < sampleMean x) (hstd : 0 < unbiasedSampleStdDev x) (hmono : Monotone x) :
    studentizedTransform2Inv (studentizedTransform2 x) = x := by
  rw [studentizedTransform2Inv_eq_transform1Inv, studentizedTransform2_def]
  have hmul : (studentizedTransform1 x).2.1 *
      ((studentizedTransform1 x).2.2 / (studentizedTransform1 x).2.1) =
      (studentizedTransform1 x).2.2 := by
    rw [studentizedTransform1_def]; exact mul_div_cancel₀ _ hmean.ne'
  rw [hmul]
  exact studentizedTransform1Inv_studentizedTransform1 hn hmono hstd

private lemma sampleMean_and_std_pos_of_strictPos {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ orderedPosStrictDomain n) :
    0 < sampleMean x ∧ 0 < unbiasedSampleStdDev x := by
  have hx' := (orderedPosStrictDomain_iff_forall_pos (by omega) x).mp hx
  have hmean : 0 < sampleMean x := by
    rw [sampleMean_apply, Fintype.card_fin]
    exact div_pos (Finset.sum_pos (fun i _ ↦ hx'.1 i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
      (by positivity)
  have hstd : 0 < unbiasedSampleStdDev x := by
    rw [unbiasedSampleStdDev_def]
    refine Real.sqrt_pos.mpr (lt_of_le_of_ne (unbiasedSampleVariance_nonneg x) ?_)
    intro hzero
    have h01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr zero_lt_one
    exact (hx'.2 h01).ne
      (((unbiasedSampleVariance_eq_zero_iff (by simp; omega) x).mp hzero.symm) _ _)
  exact ⟨hmean, hstd⟩

private lemma w₃_lt_sqrt_of_forall_pos {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, 0 < x i) :
    unbiasedSampleStdDev x / sampleMean x < Real.sqrt n := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hmean_pos : 0 < sampleMean x := by
    rw [sampleMean_apply, Fintype.card_fin]
    exact div_pos (Finset.sum_pos (fun i _ ↦ hx i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) hn_pos
  have hcross : 0 < ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else x i * x j := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne zero_ne_one
    refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (hx i).le (hx j).le])
      ⟨⟨0, by omega⟩, Finset.mem_univ _, Finset.sum_pos' (fun j _ ↦ by
        split_ifs <;> [exact le_rfl; exact mul_nonneg (hx _).le (hx j).le])
        ⟨⟨1, by omega⟩, Finset.mem_univ _, by
          rw [ite_eq_right h01]; exact mul_pos (hx _) (hx _)⟩⟩
  have hsum_sq_lt : ∑ i : Fin n, x i ^ 2 < (∑ i : Fin n, x i) ^ 2 := by
    have hsq : (∑ i : Fin n, x i) ^ 2 = (∑ i : Fin n, x i ^ 2) +
        ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else x i * x j := by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpart : ∀ j : Fin n, x i * x j =
          (if j = i then x i ^ 2 else 0) + (if i = j then 0 else x i * x j) := fun j ↦ by
        by_cases h : i = j
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, add_zero, sq]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_add]
      rw [Finset.sum_congr rfl fun j _ ↦ hpart j, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    linarith
  have hss : ∑ i : Fin n, (x i - sampleMean x) ^ 2 =
      (∑ i : Fin n, x i ^ 2) - (n : ℝ) * sampleMean x ^ 2 := by
    have hsumx : ∑ i : Fin n, x i = (n : ℝ) * sampleMean x := by
      rw [sampleMean_apply, Fintype.card_fin, mul_div_cancel₀ _ hn_pos.ne']
    have hexp : ∀ i : Fin n, (x i - sampleMean x) ^ 2 =
        x i ^ 2 - 2 * sampleMean x * x i + sampleMean x ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsumx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hvar_lt : unbiasedSampleVariance x < (n : ℝ) * sampleMean x ^ 2 := by
    rw [unbiasedSampleVariance_def, Fintype.card_fin, hss]
    have hsum_eq : (∑ i : Fin n, x i) ^ 2 = (n : ℝ) ^ 2 * sampleMean x ^ 2 := by
      rw [sampleMean_apply, Fintype.card_fin, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hn_pos.ne')]
    have hnum : (∑ i : Fin n, x i ^ 2) - (n : ℝ) * sampleMean x ^ 2 <
        (n : ℝ) * ((n : ℝ) - 1) * sampleMean x ^ 2 := by linarith
    exact (div_lt_iff₀ hn1_pos).mpr (by linarith)
  rw [div_lt_iff₀ hmean_pos, ← Real.sqrt_sq (unbiasedSampleStdDev_nonneg x),
    unbiasedSampleStdDev_sq, ← Real.sqrt_sq hmean_pos.le, ← Real.sqrt_mul hn_pos.le]
  exact Real.sqrt_lt_sqrt (unbiasedSampleVariance_nonneg x) hvar_lt

/-- The sphere residual $g_{n-2}(t)$ of the first `n - 2` coordinates of
`studentizedTransform1 x` is nonnegative whenever `0 < unbiasedSampleStdDev x` (`3 ≤ n`). -/
theorem sphereResidual_studentizedTransform1_nonneg {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hstd : 0 < unbiasedSampleStdDev x) :
    0 ≤ sphereResidual (n - 2) (studentizedTransform1 x).1 := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  obtain ⟨_, hy_sq, hy_last, hy_lt⟩ := helmert_forward_std_props hn hstd
  let y : Fin n → ℝ := helmertMatrix n *ᵥ fun j ↦ (x j - sampleMean x) / unbiasedSampleStdDev x
  have hsub : ∑ k : Fin (n - 2), y ⟨k.val, by omega⟩ ^ 2 ≤ ∑ r : Fin n, y r ^ 2 := by
    have hy_last' : y ⟨n - 1, by omega⟩ = 0 := hy_last
    rw [sum_fin_split_head hn (fun r ↦ y r ^ 2) (by rw [hy_last', zero_pow two_ne_zero])]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hsum_t_le : ((n : ℝ) - 1) * ∑ k : Fin (n - 2), (studentizedTransform1 x).1 k ^ 2 ≤
      (n : ℝ) - 1 := by
    have heq : ∑ k : Fin (n - 2), y ⟨k.val, by omega⟩ ^ 2 =
        ((n : ℝ) - 1) * ∑ k : Fin (n - 2), (studentizedTransform1 x).1 k ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      change y ⟨k.val, by omega⟩ ^ 2 = _
      rw [show y ⟨k.val, by omega⟩ = Real.sqrt ((n : ℝ) - 1) * (studentizedTransform1 x).1 k
        from hy_lt k, mul_pow, Real.sq_sqrt hn1_pos.le]
    rw [← heq]; exact hsub.trans_eq hy_sq
  have hle1 : ∑ k : Fin (n - 2), (studentizedTransform1 x).1 k ^ 2 ≤ 1 := by nlinarith
  rw [sphereResidual_full]; linarith

/-- `studentizedTransform2` maps `orderedPosStrictDomain n` into `studentizedStrictRange n`
(`3 ≤ n`). -/
theorem studentizedTransform2_mem_studentizedStrictRange {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ orderedPosStrictDomain n) :
    studentizedTransform2 x ∈ studentizedStrictRange n := by
  have hx' := (orderedPosStrictDomain_iff_forall_pos (by omega) x).mp hx
  obtain ⟨hmean, hstd⟩ := sampleMean_and_std_pos_of_strictPos (by omega) hx
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hw₃ : 0 < unbiasedSampleStdDev x / sampleMean x := div_pos hstd hmean
  have hw₃_lt : unbiasedSampleStdDev x / sampleMean x < Real.sqrt n :=
    w₃_lt_sqrt_of_forall_pos (by omega) hx'.1
  have hinv := studentizedTransform2Inv_studentizedTransform2 hn hmean hstd hx'.2.monotone
  set p := studentizedTransform2 x
  have hp_w1 : p.2.1 = sampleMean x := by
    simp [p, studentizedTransform2_def, studentizedTransform1_def]
  have hp_w3 : p.2.2 = unbiasedSampleStdDev x / sampleMean x := by
    simp [p, studentizedTransform2_def, studentizedTransform1_def]
  have hstrict_lam : StrictMono (lambdaTilde p.1) := by
    have hfn : (fun i ↦ p.2.1 * (1 + p.2.2 * lambdaTilde p.1 i)) = x := by
      simpa only [studentizedTransform2Inv_def] using hinv
    intro i j hij
    have hlt := hx'.2 hij
    rw [← hfn] at hlt
    have h1 : 1 + p.2.2 * lambdaTilde p.1 i < 1 + p.2.2 * lambdaTilde p.1 j :=
      lt_of_mul_lt_mul_left hlt (hp_w1 ▸ hmean.le)
    exact lt_of_mul_lt_mul_left (by linarith) (hp_w3 ▸ hw₃.le)
  have hres_nn : 0 ≤ sphereResidual (n - 2) p.1 := by
    simpa [p, studentizedTransform2_def] using sphereResidual_studentizedTransform1_nonneg hn hstd
  have hdom : p.1 ∈ studentizedStrictDomain n :=
    (strictMono_lambdaTilde_iff hn hres_nn).mp hstrict_lam
  have h0_bound : -Real.sqrt n / (((n : ℝ) - 1) * p.2.2) < p.1 ⟨0, by omega⟩ := by
    have hx0 : 0 < studentizedTransform2Inv p ⟨0, by omega⟩ := by
      rw [hinv]; exact hx'.1 ⟨0, by omega⟩
    rw [studentizedTransform2Inv_def, hp_w1, hp_w3] at hx0
    have hfac : 0 < 1 + p.2.2 * lambdaTilde p.1 ⟨0, by omega⟩ :=
      pos_of_mul_pos_right (hp_w3 ▸ hx0) hmean.le
    rw [lambdaTilde_zero_apply hn] at hfac
    have hmul : -1 < p.2.2 * (((n : ℝ) - 1) / Real.sqrt n * p.1 ⟨0, by omega⟩) := by linarith
    rw [div_lt_iff₀' (mul_pos hn1_pos (hp_w3 ▸ hw₃))]
    have h1 : -1 * Real.sqrt n <
        (p.2.2 * (((n : ℝ) - 1) / Real.sqrt n * p.1 ⟨0, by omega⟩)) * Real.sqrt n :=
      mul_lt_mul_of_pos_right hmul (Real.sqrt_pos.mpr hn_pos)
    have heq : (p.2.2 * (((n : ℝ) - 1) / Real.sqrt n * p.1 ⟨0, by omega⟩)) * Real.sqrt n =
        (((n : ℝ) - 1) * p.2.2) * p.1 ⟨0, by omega⟩ := by
      field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
    linarith
  rw [studentizedStrictRange_def]
  refine ⟨hp_w1 ▸ hmean, hp_w3 ▸ hw₃, hp_w3 ▸ hw₃_lt, fun idx ↦ ?_⟩
  rw [studentizedStrictDomain_def] at hdom
  have h := hdom idx
  split_ifs with h0
  · simp only [ite_eq_left h0] at h ⊢
    refine ⟨max_lt h.1 ?_, h.2⟩
    rwa [show idx = ⟨0, by omega⟩ from Fin.ext h0]
  · simp only [ite_eq_right h0] at h ⊢; exact h

/-- `studentizedTransform2Inv` maps `studentizedStrictRange n` into `orderedPosStrictDomain n`
(`3 ≤ n`). -/
theorem studentizedTransform2Inv_mem_orderedPosStrictDomain {n : ℕ} (hn : 3 ≤ n)
    {p : (Fin (n - 2) → ℝ) × ℝ × ℝ} (hp : p ∈ studentizedStrictRange n) :
    studentizedTransform2Inv p ∈ orderedPosStrictDomain n := by
  have hdom : p.1 ∈ studentizedStrictDomain n :=
    fst_mem_studentizedStrictDomain_of_mem_studentizedStrictRange hp
  have hres_pos : 0 < sphereResidual (n - 2) p.1 :=
    sphereResidual_pos_of_mem_studentizedStrictDomain hdom (n - 2) le_rfl
  have hstrict : StrictMono (lambdaTilde p.1) :=
    (strictMono_lambdaTilde_iff hn hres_pos.le).mpr hdom
  rw [studentizedStrictRange_def] at hp
  have h0_mem := hp.2.2.2 ⟨0, by omega⟩
  simp only [↓reduceIte] at h0_mem
  have hlow : -Real.sqrt n / (((n : ℝ) - 1) * p.2.2) < p.1 ⟨0, by omega⟩ :=
    (le_max_right (-1 : ℝ) _).trans_lt h0_mem.1
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hx0 : 0 < studentizedTransform2Inv p ⟨0, by omega⟩ := by
    change 0 < p.2.1 * (1 + p.2.2 * lambdaTilde p.1 ⟨0, by omega⟩)
    rw [lambdaTilde_zero_apply hn]
    refine mul_pos hp.1 ?_
    have hmul : -Real.sqrt n < ((n : ℝ) - 1) * p.2.2 * p.1 ⟨0, by omega⟩ :=
      (div_lt_iff₀' (mul_pos hn1_pos hp.2.1)).mp hlow
    have hdiv' : -1 < (((n : ℝ) - 1) * p.2.2 * p.1 ⟨0, by omega⟩) / Real.sqrt n := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr hn_pos)]; linarith
    have heq : p.2.2 * (((n : ℝ) - 1) / Real.sqrt n * p.1 ⟨0, by omega⟩) =
        (((n : ℝ) - 1) * p.2.2 * p.1 ⟨0, by omega⟩) / Real.sqrt n := by ring
    linarith
  rw [orderedPosStrictDomain_def]
  refine ⟨fun _ ↦ hx0, fun i j hij ↦ ?_⟩
  rw [studentizedTransform2Inv_def]
  exact mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_left (hstrict hij) hp.2.1) 1)
    hp.1

/-- `studentizedTransform2` establishes a bijection between `orderedPosStrictDomain n` and
`studentizedStrictRange n` with inverse `studentizedTransform2Inv` (`3 ≤ n`). -/
theorem bijOn_studentizedTransform2 {n : ℕ} (hn : 3 ≤ n) :
    Set.BijOn (studentizedTransform2 (n := n))
      (orderedPosStrictDomain n) (studentizedStrictRange n) := by
  refine ⟨fun _ hx ↦ studentizedTransform2_mem_studentizedStrictRange hn hx,
    fun x₁ hx₁ x₂ hx₂ heq ↦ ?_, fun p hp ↦ ⟨studentizedTransform2Inv p,
      studentizedTransform2Inv_mem_orderedPosStrictDomain hn hp, ?_⟩⟩
  · have hx₁' := (orderedPosStrictDomain_iff_forall_pos (by omega) x₁).mp hx₁
    have hx₂' := (orderedPosStrictDomain_iff_forall_pos (by omega) x₂).mp hx₂
    obtain ⟨hm₁, hs₁⟩ := sampleMean_and_std_pos_of_strictPos (by omega) hx₁
    obtain ⟨hm₂, hs₂⟩ := sampleMean_and_std_pos_of_strictPos (by omega) hx₂
    rw [← studentizedTransform2Inv_studentizedTransform2 hn hm₁ hs₁ hx₁'.2.monotone,
      ← studentizedTransform2Inv_studentizedTransform2 hn hm₂ hs₂ hx₂'.2.monotone, heq]
  · have hdom := fst_mem_studentizedStrictDomain_of_mem_studentizedStrictRange hp
    have hres := (sphereResidual_pos_of_mem_studentizedStrictDomain hdom (n - 2) le_rfl).le
    rw [studentizedStrictRange_def] at hp
    exact studentizedTransform2_studentizedTransform2Inv hn hp.1 hp.2.1 hres

/-- Inverse bijection `BijOn studentizedTransform2Inv (studentizedStrictRange n)
(orderedPosStrictDomain n)` (`3 ≤ n`). -/
theorem bijOn_studentizedTransform2Inv {n : ℕ} (hn : 3 ≤ n) :
    Set.BijOn (studentizedTransform2Inv (n := n))
      (studentizedStrictRange n) (orderedPosStrictDomain n) := by
  refine ⟨fun _ hp ↦ studentizedTransform2Inv_mem_orderedPosStrictDomain hn hp,
    fun p₁ hp₁ p₂ hp₂ heq ↦ ?_, fun x hx ↦ ⟨studentizedTransform2 x,
      studentizedTransform2_mem_studentizedStrictRange hn hx, ?_⟩⟩
  · have h1 := studentizedTransform2_studentizedTransform2Inv hn hp₁.1 hp₁.2.1
      (sphereResidual_pos_of_mem_studentizedStrictDomain
        (fst_mem_studentizedStrictDomain_of_mem_studentizedStrictRange hp₁) (n - 2) le_rfl).le
    have h2 := studentizedTransform2_studentizedTransform2Inv hn hp₂.1 hp₂.2.1
      (sphereResidual_pos_of_mem_studentizedStrictDomain
        (fst_mem_studentizedStrictDomain_of_mem_studentizedStrictRange hp₂) (n - 2) le_rfl).le
    rw [← h1, ← h2, heq]
  · have hx' := (orderedPosStrictDomain_iff_forall_pos (by omega) x).mp hx
    obtain ⟨hm, hs⟩ := sampleMean_and_std_pos_of_strictPos (by omega) hx
    exact studentizedTransform2Inv_studentizedTransform2 hn hm hs hx'.2.monotone

private lemma volume_pi_graph_eq_zero {m : ℕ} (i : Fin (m + 1))
    (g : (Fin m → ℝ) → ℝ) (hg : Measurable g) :
    volume {x : Fin (m + 1) → ℝ | x i = g (i.removeNth x)} = 0 := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
  have hpre : e ⁻¹' {x : Fin (m + 1) → ℝ | x i = g (i.removeNth x)} =
      {p : ℝ × (Fin m → ℝ) | p.1 = g p.2} := by
    ext ⟨r, y⟩
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, i.removeNth_insertNth]
  have hmset : MeasurableSet {x : Fin (m + 1) → ℝ | x i = g (i.removeNth x)} :=
    measurableSet_eq_fun (measurable_pi_apply i)
      (hg.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i.succAbove j)))
  have hm2 : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 = g p.2} :=
    measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  rw [← hmp.measure_preimage hmset.nullMeasurableSet, hpre, Measure.prod_apply_symm hm2]
  simp_rw [show ∀ y : Fin m → ℝ,
      ((fun r : ℝ ↦ (r, y)) ⁻¹' {p : ℝ × (Fin m → ℝ) | p.1 = g p.2}) = {g y}
    from fun _ ↦ by ext r; simp, Real.volume_singleton, lintegral_zero]

/-- `orderedPosDomain n \ orderedPosStrictDomain n` has `n`-dimensional Lebesgue measure zero. -/
theorem volume_orderedPosDomain_diff_strict_eq_zero (n : ℕ) :
    volume (orderedPosDomain n \ orderedPosStrictDomain n) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : orderedPosDomain 0 \ orderedPosStrictDomain 0 = ∅ := by
      ext x; simp [orderedPosDomain_def, orderedPosStrictDomain_def, StrictMono]
    rw [this, measure_empty]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hsub : orderedPosDomain (m + 1) \ orderedPosStrictDomain (m + 1) ⊆
        ⋃ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2},
          {x : Fin (m + 1) → ℝ | x p.1.1 = x p.1.2} := by
      rintro x ⟨hxD, hxS⟩
      rw [orderedPosDomain_def] at hxD; rw [orderedPosStrictDomain_def] at hxS
      have hnots : ¬ StrictMono x := fun hs ↦ hxS ⟨hxD.1, hs⟩
      simp only [StrictMono, not_forall, not_lt] at hnots
      obtain ⟨i, j, hij, hle⟩ := hnots
      exact Set.mem_iUnion.mpr ⟨⟨(i, j), hij⟩, le_antisymm (hxD.2 hij.le) hle⟩
    refine measure_mono_null hsub (measure_iUnion_null fun ⟨⟨i, j⟩, hij⟩ ↦ ?_)
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.ne'
    have heq : {x : Fin (m + 1) → ℝ | x i = x j} =
        {x : Fin (m + 1) → ℝ | x i = (fun y : Fin m → ℝ ↦ y j') (i.removeNth x)} := by
      ext x; simp [Fin.removeNth_apply, hj']
    rw [heq]
    exact volume_pi_graph_eq_zero i (fun y ↦ y j') (measurable_pi_apply j')

/-- `studentizedRange n \ studentizedStrictRange n` has Lebesgue measure zero (`3 ≤ n`). -/
theorem volume_studentizedRange_diff_strict_eq_zero {n : ℕ} (hn : 3 ≤ n) :
    volume (studentizedRange n \ studentizedStrictRange n) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n - 2 = m + 1 := ⟨n - 3, by omega⟩
  let eCast : (Fin (m + 1) → ℝ) ≃ᵐ (Fin (n - 2) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finCongr hm.symm)
  have hmpCast : MeasurePreserving eCast volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (finCongr hm.symm)
  let bnd : (Fin (n - 2) → ℝ) × ℝ × ℝ → Prop := fun p ↦
    p.2.2 = Real.sqrt n ∨ ∃ idx : Fin (n - 2),
      if (idx : ℕ) = 0 then
        p.1 idx = max (-1 : ℝ) (-Real.sqrt n / (((n : ℝ) - 1) * p.2.2)) ∨
          p.1 idx = -1 / ((n : ℝ) - 1)
      else
        let k : ℕ := (idx : ℕ) + 1
        let prev : Fin (n - 2) := ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
        p.1 idx = max (Real.sqrt (((n : ℝ) - (k : ℝ) + 2) / ((n : ℝ) - (k : ℝ))) * p.1 prev)
            (-Real.sqrt (sphereResidual (k - 1) p.1)) ∨
          p.1 idx = -Real.sqrt (sphereResidual (k - 1) p.1) / ((n : ℝ) - (k : ℝ))
  have hsub : studentizedRange n \ studentizedStrictRange n ⊆ {p | bnd p} := by
    rintro ⟨t, w₁, w₃⟩ ⟨hpR, hpS⟩
    rw [studentizedRange_def] at hpR; rw [studentizedStrictRange_def] at hpS
    by_contra hbnd; simp only [Set.mem_ofPred_eq, bnd, not_or, not_exists] at hbnd
    apply hpS
    refine ⟨hpR.1, hpR.2.1, lt_of_le_of_ne hpR.2.2.1 hbnd.1, fun idx ↦ ?_⟩
    have hR := hpR.2.2.2 idx; have hb := hbnd.2 idx
    split_ifs with h0
    · simp only [ite_eq_left h0, not_or] at hR hb ⊢
      exact ⟨lt_of_le_of_ne hR.1 (Ne.symm hb.1), lt_of_le_of_ne hR.2 hb.2⟩
    · simp only [ite_eq_right h0, not_or] at hR hb ⊢
      exact ⟨lt_of_le_of_ne hR.1 (Ne.symm hb.1), lt_of_le_of_ne hR.2 hb.2⟩
  refine measure_mono_null hsub ?_
  have hw3_null : volume {p : (Fin (n - 2) → ℝ) × ℝ × ℝ | p.2.2 = Real.sqrt n} = 0 := by
    have hm : MeasurableSet {p : (Fin (n - 2) → ℝ) × ℝ × ℝ | p.2.2 = Real.sqrt n} :=
      measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const
    rw [Measure.volume_eq_prod, Measure.prod_apply hm]
    have hslice : ∀ t : Fin (n - 2) → ℝ,
        volume (Prod.mk t ⁻¹' {p : (Fin (n - 2) → ℝ) × ℝ × ℝ | p.2.2 = Real.sqrt n}) = 0 :=
      fun _ ↦ by
        have hmq : MeasurableSet {q : ℝ × ℝ | q.2 = Real.sqrt n} :=
          measurableSet_eq_fun measurable_snd measurable_const
        change volume {q : ℝ × ℝ | q.2 = Real.sqrt n} = 0
        rw [Measure.volume_eq_prod, Measure.prod_apply hmq]
        simp_rw [show ∀ x : ℝ, Prod.mk x ⁻¹' {q : ℝ × ℝ | q.2 = Real.sqrt n} = {Real.sqrt n}
          from fun _ ↦ by ext r; simp, Real.volume_singleton, lintegral_zero]
    simp_rw [hslice, lintegral_zero]
  have hgraph : ∀ (idx : Fin (n - 2)) (g : (Fin m → ℝ) × ℝ × ℝ → ℝ), Measurable g →
      volume {p : (Fin (n - 2) → ℝ) × ℝ × ℝ |
        p.1 idx = g ((finCongr hm idx).removeNth (p.1 ∘ finCongr hm.symm), p.2)} = 0 := by
    intro idx g hg
    let idx' : Fin (m + 1) := finCongr hm idx
    have hmset : MeasurableSet {p : (Fin (n - 2) → ℝ) × ℝ × ℝ |
        p.1 idx = g (idx'.removeNth (p.1 ∘ finCongr hm.symm), p.2)} :=
      measurableSet_eq_fun ((measurable_pi_apply idx).comp measurable_fst)
        (hg.comp ((measurable_pi_iff.mpr fun j ↦
          (measurable_pi_apply (finCongr hm.symm (idx'.succAbove j))).comp measurable_fst).prodMk
          measurable_snd))
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmset]
    have hslice : ∀ q : ℝ × ℝ,
        volume ((·, q) ⁻¹' {p : (Fin (n - 2) → ℝ) × ℝ × ℝ |
          p.1 idx = g (idx'.removeNth (p.1 ∘ finCongr hm.symm), p.2)}) = 0 := fun q ↦ by
      have hm_t : MeasurableSet {t : Fin (n - 2) → ℝ |
          t idx = g (idx'.removeNth (t ∘ finCongr hm.symm), q)} :=
        measurableSet_eq_fun (measurable_pi_apply idx)
          (hg.comp ((measurable_pi_iff.mpr fun j ↦
            measurable_pi_apply (finCongr hm.symm (idx'.succAbove j))).prodMk measurable_const))
      have hpre : eCast ⁻¹' {t : Fin (n - 2) → ℝ |
            t idx = g (idx'.removeNth (t ∘ finCongr hm.symm), q)} =
          {u : Fin (m + 1) → ℝ | u idx' = g (idx'.removeNth u, q)} := by
        ext u; simp [eCast, idx', MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]; rfl
      change volume {t : Fin (n - 2) → ℝ |
        t idx = g (idx'.removeNth (t ∘ finCongr hm.symm), q)} = 0
      rw [← hmpCast.measure_preimage hm_t.nullMeasurableSet, hpre]
      exact volume_pi_graph_eq_zero idx' (fun y ↦ g (y, q))
        (hg.comp (measurable_id.prodMk measurable_const))
    simp_rw [hslice, lintegral_zero]
  have hidx_null : ∀ idx : Fin (n - 2),
      volume {p : (Fin (n - 2) → ℝ) × ℝ × ℝ |
        if (idx : ℕ) = 0 then
          p.1 idx = max (-1 : ℝ) (-Real.sqrt n / (((n : ℝ) - 1) * p.2.2)) ∨
            p.1 idx = -1 / ((n : ℝ) - 1)
        else
          let k : ℕ := (idx : ℕ) + 1
          let prev : Fin (n - 2) :=
            ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
          p.1 idx = max (Real.sqrt (((n : ℝ) - (k : ℝ) + 2) / ((n : ℝ) - (k : ℝ))) * p.1 prev)
              (-Real.sqrt (sphereResidual (k - 1) p.1)) ∨
            p.1 idx = -Real.sqrt (sphereResidual (k - 1) p.1) / ((n : ℝ) - (k : ℝ))} = 0 := by
    intro idx
    by_cases h0 : (idx : ℕ) = 0
    · simp only [ite_eq_left h0, Set.ofPred_or]
      exact measure_union_null
        (hgraph idx (fun q ↦ max (-1 : ℝ) (-Real.sqrt n / (((n : ℝ) - 1) * q.2.2)))
          (measurable_const.max (measurable_const.div
            (measurable_const.mul (measurable_snd.comp measurable_snd)))))
        (hgraph idx (fun _ ↦ -1 / ((n : ℝ) - 1)) measurable_const)
    · simp only [ite_eq_right h0, Set.ofPred_or]
      let k : ℕ := (idx : ℕ) + 1
      let prev : Fin (n - 2) := ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
      let idx' : Fin (m + 1) := finCongr hm idx
      let lift : (Fin m → ℝ) → Fin (n - 2) → ℝ := fun y j ↦
        (Fin.insertNth (α := fun _ ↦ ℝ) idx' (0 : ℝ) y) (finCongr hm j)
      have hlift_meas : Measurable lift := measurable_pi_iff.mpr fun j ↦ by
        dsimp only [lift]
        by_cases hj : finCongr hm j = idx'
        · simp [hj, measurable_const]
        · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hj
          simp only [← hj', Fin.insertNth_apply_succAbove]; exact measurable_pi_apply j'
      have hprev_eq : ∀ p : (Fin (n - 2) → ℝ) × ℝ × ℝ,
          p.1 prev = lift (idx'.removeNth (p.1 ∘ finCongr hm.symm)) prev := fun p ↦ by
        dsimp only [lift]
        have hne : finCongr hm prev ≠ idx' := by
          intro h; have := congrArg Fin.val h; simp [idx', prev] at this; omega
        obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hne
        rw [← hj', Fin.insertNth_apply_succAbove, Fin.removeNth_apply]; simp [hj']
      have hres_eq : ∀ p : (Fin (n - 2) → ℝ) × ℝ × ℝ,
          sphereResidual (k - 1) p.1 =
            sphereResidual (k - 1) (lift (idx'.removeNth (p.1 ∘ finCongr hm.symm))) := by
        intro p
        have hagree : ∀ q : Fin (n - 2), (q : ℕ) < k - 1 →
            p.1 q = lift (idx'.removeNth (p.1 ∘ finCongr hm.symm)) q := fun q hq ↦ by
          dsimp only [lift]
          have hne : finCongr hm q ≠ idx' := by
            intro h; have := congrArg Fin.val h
            simp only [idx', finCongr_apply, Fin.val_cast] at this; dsimp only [k] at hq; omega
          obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hne
          rw [← hj', Fin.insertNth_apply_succAbove, Fin.removeNth_apply]; simp [hj']
        rw [sphereResidual_def, sphereResidual_def]
        refine congrArg (1 - ·) (Finset.sum_congr rfl fun q _ ↦ ?_)
        split_ifs with hq
        · rw [hagree q hq]
        · rfl
      refine measure_union_null ?_ ?_
      · let g1 : (Fin m → ℝ) × ℝ × ℝ → ℝ := fun q ↦
          max (Real.sqrt (((n : ℝ) - (k : ℝ) + 2) / ((n : ℝ) - (k : ℝ))) * lift q.1 prev)
            (-Real.sqrt (sphereResidual (k - 1) (lift q.1)))
        have heq1 : {p : (Fin (n - 2) → ℝ) × ℝ × ℝ |
              p.1 idx = max (Real.sqrt (((n : ℝ) - (k : ℝ) + 2) / ((n : ℝ) - (k : ℝ))) * p.1 prev)
                (-Real.sqrt (sphereResidual (k - 1) p.1))} =
            {p | p.1 idx = g1 (idx'.removeNth (p.1 ∘ finCongr hm.symm), p.2)} := by
          ext p; dsimp only [g1]; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hprev_eq p, hres_eq p]
        rw [heq1]
        exact hgraph idx g1 ((measurable_const.mul ((measurable_pi_apply prev).comp
          (hlift_meas.comp measurable_fst))).max
          (((continuous_sphereResidual (k - 1)).measurable.comp
            (hlift_meas.comp measurable_fst)).sqrt.neg))
      · let g2 : (Fin m → ℝ) × ℝ × ℝ → ℝ := fun q ↦
          -Real.sqrt (sphereResidual (k - 1) (lift q.1)) / ((n : ℝ) - (k : ℝ))
        have heq2 : {p : (Fin (n - 2) → ℝ) × ℝ × ℝ |
              p.1 idx = -Real.sqrt (sphereResidual (k - 1) p.1) / ((n : ℝ) - (k : ℝ))} =
            {p | p.1 idx = g2 (idx'.removeNth (p.1 ∘ finCongr hm.symm), p.2)} := by
          ext p; dsimp only [g2]; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hres_eq p]
        rw [heq2]
        exact hgraph idx g2 (((continuous_sphereResidual (k - 1)).measurable.comp
          (hlift_meas.comp measurable_fst)).sqrt.neg.div_const _)
  rw [Set.ofPred_or, Set.ofPred_exists]
  exact measure_union_null hw3_null (measure_iUnion_null hidx_null)

/-- For any positive-density sample law, the order statistics lie in `orderedPosStrictDomain n`
almost surely (`1 ≤ n`). -/
theorem orderStatistic_mem_orderedPosStrictDomain_ae {n : ℕ} (hn : 1 ≤ n)
    {F : Measure ℝ} [IsProbabilityMeasure F] [NullSingletonClass F]
    (hpos : ∀ᵐ x ∂F, 0 < x) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ F),
      (fun i : Fin n ↦ orderStatistic i x) ∈ orderedPosStrictDomain n := by
  have hall_pos : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ F), ∀ i : Fin n, 0 < x i :=
    ae_all_iff.mpr fun i ↦ by
      have hm : (Measure.pi fun _ : Fin n ↦ F).map (fun x ↦ x i) = F :=
        (measurePreserving_eval (fun _ : Fin n ↦ F) i).map_eq
      have hpos' : ∀ᵐ y ∂((Measure.pi fun _ : Fin n ↦ F).map (fun x ↦ x i)), 0 < y :=
        hm.symm ▸ hpos
      exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hpos'
  have hne : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ F), ∀ i j : Fin n, i ≠ j → x i ≠ x j := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ (h hij).elim
    · simpa only [Measure.infinitePi_eq_pi] using
        (ae_eval_ne_eval_infinitePi (fun _ : Fin n ↦ F) hij).mono fun _ hx _ ↦ hx
  filter_upwards [hall_pos, hne] with x hxp hxne
  rw [orderedPosStrictDomain_iff_forall_pos hn]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [orderStatistic_def]; exact hxp (Tuple.sort x i)
  · have h1 : (fun i ↦ orderStatistic i x) = x ∘ Tuple.sort x := by
      ext i; exact orderStatistic_def i x
    rw [h1]
    exact (Tuple.monotone_sort x).strictMono_of_injective
      ((Function.injective_iff_pairwise_ne.mpr hxne).comp (Tuple.sort x).injective)

end Papers.arxiv_2207_11473
