module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song He,
   "Spectral Radius of Biased Random Walks on Regular Trees", arXiv:2207.06685 (v1),
   https://arxiv.org/abs/2207.06685. Original paper copyright (c) 2022 Song He, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2207_06685.BiasedWalk
public import Papers.arxiv_2207_06685.CatalanSeries
public import Papers.arxiv_2207_06685.GreenSpectral

import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
import Mathlib.Combinatorics.Enumerative.DyckWord

/-!
# Radial Markov Projection and First-Return Enumeration on Regular Trees

Formalization of the radial Markov projection, parity vanishing, exact Catalan first-return
probabilities, and repaired first-return asymptotics from Section 2 (lines 248–296) and
Theorem 1.1 (`\eqref{f_regular_tree}`) of Song He, *Spectral Radius of Biased Random Walks on
Regular Trees* (`arXiv:2207.06685v1`, `Spectral.tex`):

- **Radial projection (`Papers.arxiv_2207_06685.radialTreeWalkKernel`)**: explicit birth-and-death
  transition kernel on `ℕ` representing `{|X_n|}_{n=0}^\infty` for $\mathrm{RW}_\lambda$ on any
  locally finite $d$-regular tree `(T, o)` with `2 ≤ d` and `0 < lam`, path-law equality via
  `Measure.eq_markovChainLaw`, and reduction of return transition probabilities `transProbPow`,
  first-return probabilities `firstReturnProb`, and recurrence to `radialTreeWalkKernel`.
- **Parity vanishing & exact first-return enumeration**: `transProbPow ... (2 * n + 1) o o = 0`,
  `firstReturnProb ... o (2 * n + 1) = 0`, and exact Catalan-weighted formula
  $f_\lambda^{(2n)}(o, o) = C_{n-1} \left(\frac{d-1}{d-1+\lambda}\right)^{n-1}
  \left(\frac{\lambda}{d-1+\lambda}\right)^n$ via bijection with `DyckWord`.
- **Repaired first-return asymptotic (`\eqref{f_regular_tree}`)**:
  `isEquivalent_firstReturnProb_biasedWalkKernel_two_mul`.

## Main declarations

- `Papers.arxiv_2207_06685.radialTreeWalkKernel`,
  `Papers.arxiv_2207_06685.radialTreeWalkKernel_def`,
  `Papers.arxiv_2207_06685.instIsMarkovKernelRadialTreeWalkKernel`,
  `Papers.arxiv_2207_06685.map_dist_biasedWalkKernel_eq_radialTreeWalkKernel`,
  `Papers.arxiv_2207_06685.map_dist_markovChainLaw_biasedWalkKernel`,
  `Papers.arxiv_2207_06685.transProbPow_biasedWalkKernel_eq_radial`,
  `Papers.arxiv_2207_06685.firstReturnProb_biasedWalkKernel_eq_radial`,
  `Papers.arxiv_2207_06685.isRecurrent_biasedWalkKernel_iff_radial`
- `Papers.arxiv_2207_06685.transProbPow_biasedWalkKernel_two_mul_add_one`,
  `Papers.arxiv_2207_06685.firstReturnProb_biasedWalkKernel_two_mul_add_one`,
  `Papers.arxiv_2207_06685.firstReturnProb_biasedWalkKernel_two_mul`,
  `Papers.arxiv_2207_06685.isEquivalent_firstReturnProb_biasedWalkKernel_two_mul`

## Source correspondence

Corresponds to Section 2 (lines 248–296) and the first-return asymptotic `\eqref{f_regular_tree}`
of Theorem 1.1 in `Spectral.tex`
(`arXiv:2207.06685v1`).

## Formalization Notes

- **Equation `\eqref{f_regular_tree}` (`Spectral.tex`, lines 204–209 & 295)**: the text writes
  $f_\lambda^{(2n)}(o, o) \sim \pi^{-1/2} \left(\frac{2\sqrt{(d-1)\lambda}}{d-1+\lambda}
  \right)^{2n} n^{-3/2}$. From the exact identity at line 292 and
  $C_{n-1} \sim \frac{4^{n-1}}{\sqrt{\pi} n^{3/2}}$, the actual leading prefactor is
  $\frac{d - 1 + \lambda}{4 (d - 1) \sqrt{\pi}}$, proved in
  `Papers.arxiv_2207_06685.isEquivalent_firstReturnProb_biasedWalkKernel_two_mul`.
- **Radial transition display (`Spectral.tex`, lines 250–258)**: the "otherwise" branch denotes
  transitions $x \to x + 1$ when $x \ne 0$, formalized directly in
  `Papers.arxiv_2207_06685.radialTreeWalkKernel`.
-/

@[expose] public section

namespace Papers.arxiv_2207_06685

open Filter MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology BigOperators Asymptotics

/-! ### 1. Radial Markov Kernel on `ℕ` -/

section RadialKernel

/-- The one-dimensional radial transition kernel on `ℕ` representing `{|X_n|}_{n=0}^\infty` for
the `lam`-biased random walk on a `d`-regular tree when `2 ≤ d` and `0 < lam` (defaulting to
`Kernel.id` outside that parameter domain so `IsMarkovKernel` holds unconditionally). -/
noncomputable def radialTreeWalkKernel (d : ℕ) (lam : ℝ) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun n ↦
    if 2 ≤ d ∧ 0 < lam then
      match n with
      | 0 => Measure.dirac 1
      | k + 1 =>
          ENNReal.ofReal (lam / ((d : ℝ) - 1 + lam)) • Measure.dirac k +
            ENNReal.ofReal (((d : ℝ) - 1) / ((d : ℝ) - 1 + lam)) • Measure.dirac (k + 2)
    else Measure.dirac n

/-- Definitional unfolding of `Papers.arxiv_2207_06685.radialTreeWalkKernel`. -/
lemma radialTreeWalkKernel_def (d : ℕ) (lam : ℝ) :
    radialTreeWalkKernel d lam = Kernel.ofFunOfCountable fun n ↦
      if 2 ≤ d ∧ 0 < lam then
        match n with
        | 0 => Measure.dirac 1
        | k + 1 =>
            ENNReal.ofReal (lam / ((d : ℝ) - 1 + lam)) • Measure.dirac k +
              ENNReal.ofReal (((d : ℝ) - 1) / ((d : ℝ) - 1 + lam)) • Measure.dirac (k + 2)
      else Measure.dirac n := rfl

private lemma isProbabilityMeasure_radialTreeWalk (d : ℕ) (lam : ℝ) (n : ℕ) :
    IsProbabilityMeasure
      (if 2 ≤ d ∧ 0 < lam then
        match n with
        | 0 => Measure.dirac 1
        | k + 1 =>
            ENNReal.ofReal (lam / ((d : ℝ) - 1 + lam)) • Measure.dirac k +
              ENNReal.ofReal (((d : ℝ) - 1) / ((d : ℝ) - 1 + lam)) • Measure.dirac (k + 2)
      else Measure.dirac n) := by
  split_ifs with h
  · obtain ⟨hd, hlam⟩ := h
    cases n with
    | zero => infer_instance
    | succ k =>
      refine ⟨?_⟩
      have hd1 : 0 < (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
      have hp1 : 0 ≤ lam / ((d : ℝ) - 1 + lam) := div_nonneg hlam.le hden.le
      have hp2 : 0 ≤ ((d : ℝ) - 1) / ((d : ℝ) - 1 + lam) := div_nonneg hd1.le hden.le
      simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add hp1 hp2, ← add_div, add_comm lam ((d : ℝ) - 1),
        div_self hden.ne', ENNReal.ofReal_one]
  · infer_instance

/-- `radialTreeWalkKernel d lam` is unconditionally a Markov kernel on `ℕ`. -/
instance instIsMarkovKernelRadialTreeWalkKernel (d : ℕ) (lam : ℝ) :
    IsMarkovKernel (radialTreeWalkKernel d lam) := by
  rw [radialTreeWalkKernel_def]
  exact ⟨fun n ↦ isProbabilityMeasure_radialTreeWalk d lam n⟩

/-- Measure evaluation of `radialTreeWalkKernel d lam` at `0` when `2 ≤ d` and `0 < lam`. -/
@[simp, grind =]
lemma radialTreeWalkKernel_zero {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam) :
    radialTreeWalkKernel d lam 0 = Measure.dirac 1 := by
  change (if 2 ≤ d ∧ 0 < lam then Measure.dirac 1 else Measure.dirac 0) = Measure.dirac 1
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hd, hlam⟩ h

/-- Measure evaluation of `radialTreeWalkKernel d lam` at `k + 1` when `2 ≤ d` and `0 < lam`. -/
@[simp, grind =]
lemma radialTreeWalkKernel_succ {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam) (k : ℕ) :
    radialTreeWalkKernel d lam (k + 1) =
      ENNReal.ofReal (lam / ((d : ℝ) - 1 + lam)) • Measure.dirac k +
        ENNReal.ofReal (((d : ℝ) - 1) / ((d : ℝ) - 1 + lam)) • Measure.dirac (k + 2) := by
  change (if 2 ≤ d ∧ 0 < lam then _ else _) = _
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hd, hlam⟩ h

/-- Singleton evaluation `(radialTreeWalkKernel d lam 0) {y}` for `2 ≤ d` and `0 < lam`. -/
lemma radialTreeWalkKernel_zero_singleton {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam)
    (y : ℕ) :
    radialTreeWalkKernel d lam 0 {y} = if y = 1 then 1 else 0 := by
  rw [radialTreeWalkKernel_zero hd hlam, Measure.dirac_apply' 1 (measurableSet_singleton y)]
  by_cases hy : y = 1 <;> simp [hy]

/-- Singleton evaluation `(radialTreeWalkKernel d lam (k + 1)) {k}` for `2 ≤ d` and `0 < lam`. -/
lemma radialTreeWalkKernel_succ_singleton_left {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam)
    (k : ℕ) :
    radialTreeWalkKernel d lam (k + 1) {k} = ENNReal.ofReal (lam / ((d : ℝ) - 1 + lam)) := by
  rw [radialTreeWalkKernel_succ hd hlam k, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.dirac_apply' k (measurableSet_singleton k),
    Measure.dirac_apply' (k + 2) (measurableSet_singleton k)]
  simp

/-- Singleton evaluation `(radialTreeWalkKernel d lam (k + 1)) {k + 2}` for `2 ≤ d` and `0 < lam`.
-/
lemma radialTreeWalkKernel_succ_singleton_right {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam)
    (k : ℕ) :
    radialTreeWalkKernel d lam (k + 1) {k + 2} =
      ENNReal.ofReal (((d : ℝ) - 1) / ((d : ℝ) - 1 + lam)) := by
  rw [radialTreeWalkKernel_succ hd hlam k, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.dirac_apply' k (measurableSet_singleton (k + 2)),
    Measure.dirac_apply' (k + 2) (measurableSet_singleton (k + 2))]
  simp

/-- Vanishing of `radialTreeWalkKernel d lam x {y}` outside nearest neighbors. -/
lemma radialTreeWalkKernel_singleton_eq_zero {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam)
    {x y : ℕ} (hy1 : y ≠ x + 1) (hy2 : x = 0 ∨ y ≠ x - 1) :
    radialTreeWalkKernel d lam x {y} = 0 := by
  cases x with
  | zero =>
    rw [radialTreeWalkKernel_zero_singleton hd hlam]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    exact fun h ↦ hy1 (by omega)
  | succ k =>
    have hyk : y ≠ k := by
      rcases hy2 with h0 | hne
      · omega
      · exact fun h ↦ hne (by omega)
    have hyk2 : y ≠ k + 2 := fun h ↦ hy1 (by omega)
    rw [radialTreeWalkKernel_succ hd hlam k, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Measure.dirac_apply' k (measurableSet_singleton y),
      Measure.dirac_apply' (k + 2) (measurableSet_singleton y)]
    simp [Set.mem_singleton_iff, hyk.symm, hyk2.symm]

/-- Full `ENNReal` singleton characterization for `radialTreeWalkKernel d lam`. -/
lemma radialTreeWalkKernel_singleton_eq_ite {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam)
    (x y : ℕ) :
    radialTreeWalkKernel d lam x {y} =
      match x with
      | 0 => if y = 1 then 1 else 0
      | k + 1 =>
          if y = k then ENNReal.ofReal (lam / ((d : ℝ) - 1 + lam))
          else if y = k + 2 then ENNReal.ofReal (((d : ℝ) - 1) / ((d : ℝ) - 1 + lam))
          else 0 := by
  cases x with
  | zero => exact radialTreeWalkKernel_zero_singleton hd hlam y
  | succ k =>
    by_cases hyk : y = k
    · subst hyk; simp [hd, hlam]
    · by_cases hyk2 : y = k + 2
      · subst hyk2; simp [hd, hlam]
      · simp only [hyk, ↓reduceIte, hyk2]
        exact radialTreeWalkKernel_singleton_eq_zero hd hlam hyk2 (Or.inr hyk)

end RadialKernel

/-! ### 2. Exact Radial Lumping of `biasedWalkKernel` on $d$-Regular Trees -/

section RadialProjection

private lemma biasedWalkKernel_apply_singleton_of_isTree_isRegularOfDegree {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V) {lam : ℝ}
    (hlam : 0 < lam) (v u : V) :
    biasedWalkKernel T o lam v {u} =
      @ite ℝ≥0∞ (T.Adj v u) (Classical.propDecidable _)
        (@ite ℝ≥0∞ (v = o) (Classical.propDecidable _) (ENNReal.ofReal (1 / (d : ℝ)))
          (@ite ℝ≥0∞ (u ∈ T.metricSphere o (T.dist o v - 1)) (Classical.propDecidable _)
            (ENNReal.ofReal (lam / ((d : ℝ) - 1 + lam)))
            (ENNReal.ofReal (1 / ((d : ℝ) - 1 + lam)))))
        0 := by
  classical
  have hden_eq : (d : ℝ) + lam - 1 = (d : ℝ) - 1 + lam := by ring
  by_cases hadj : T.Adj v u
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hadj hc]
    have hreal := biasedWalkKernel_real_singleton_of_isTree_isRegularOfDegree hTree hReg o hlam hadj
    have hfin : biasedWalkKernel T o lam v {u} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    change ENNReal.ofReal ((biasedWalkKernel T o lam v).real {u}) = _
    rw [hreal]
    by_cases hvo : v = o
    · simp only [hvo, ↓reduceIte]
    · simp only [hvo, ↓reduceIte]
      by_cases hsph : u ∈ T.metricSphere o (T.dist o v - 1)
      · simp only [hsph, ↓reduceIte, hden_eq]
      · simp only [hsph, ↓reduceIte, hden_eq]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hadj]
    have hfin : biasedWalkKernel T o lam v {u} ≠ ⊤ := measure_ne_top _ _
    have hdeg_pos : 0 < T.degree v := by
      rw [hReg v]
      omega
    have h0 := biasedWalkKernel_real_singleton_of_not_adj o hlam hdeg_pos hadj
    rw [← ENNReal.ofReal_toReal hfin]
    change ENNReal.ofReal ((biasedWalkKernel T o lam v).real {u}) = 0
    rw [h0, ENNReal.ofReal_zero]

private lemma measure_set_eq_tsum_indicator_singleton {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α) (E : Set α) :
    μ E = ∑' x : α, E.indicator (fun x ↦ μ {x}) x := by
  have h1 : μ E = ∑' x : α, (μ.restrict E) {x} := by
    have h := (lintegral_countable' (μ := μ.restrict E) (f := fun _ ↦ 1)).symm
    simp only [one_mul, setLIntegral_one] at h
    exact h.symm
  refine h1.trans (tsum_congr fun x ↦ ?_)
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx, Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hx)]
  · rw [Set.indicator_of_notMem hx, Set.singleton_inter_eq_empty.mpr hx, measure_empty]

private lemma biasedWalkKernel_apply_set_eq_sum_neighborFinset {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V) {lam : ℝ}
    (hlam : 0 < lam) (v : V) (s : Set V) [DecidablePred (· ∈ s)] :
    biasedWalkKernel T o lam v s =
      ∑ u ∈ (T.neighborFinset v).filter (· ∈ s), biasedWalkKernel T o lam v {u} := by
  classical
  rw [measure_set_eq_tsum_indicator_singleton]
  refine (tsum_eq_sum fun u hu ↦ ?_).trans (Finset.sum_congr rfl fun u hu ↦ ?_)
  · by_cases hus : u ∈ s
    · have hadj : ¬ T.Adj v u := fun hadj ↦
        hu (Finset.mem_filter.mpr ⟨(mem_neighborFinset T v u).mpr hadj, hus⟩)
      rw [Set.indicator_of_mem hus,
        biasedWalkKernel_apply_singleton_of_isTree_isRegularOfDegree hTree hReg hd o hlam,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hadj]
    · exact Set.indicator_of_notMem hus _
  · exact Set.indicator_of_mem (Finset.mem_filter.mp hu).2 _

/-- **One-step radial Markov projection**: pushing forward `biasedWalkKernel T o lam v` along the
root-distance map `T.dist o` yields `radialTreeWalkKernel d lam (T.dist o v)` on any locally
finite `d`-regular tree (`2 ≤ d`, `0 < lam`). -/
theorem map_dist_biasedWalkKernel_eq_radialTreeWalkKernel {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (v : V) :
    (biasedWalkKernel T o lam v).map (T.dist o) = radialTreeWalkKernel d lam (T.dist o v) := by
  classical
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply (measurable_of_countable (T.dist o)) (measurableSet_singleton y),
    biasedWalkKernel_apply_set_eq_sum_neighborFinset hTree hReg hd o hlam v ((T.dist o) ⁻¹' {y})]
  by_cases hvo : v = o
  · subst hvo
    rw [SimpleGraph.dist_self, radialTreeWalkKernel_zero_singleton hd hlam y]
    have hall : ∀ u ∈ T.neighborFinset v, T.dist v u = 1 := fun u hu ↦
      T.dist_eq_one_iff_adj.mpr ((mem_neighborFinset T v u).mp hu)
    by_cases hy1 : y = 1
    · subst hy1
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
      have hfil : (T.neighborFinset v).filter (· ∈ (T.dist v) ⁻¹' {1}) = T.neighborFinset v := by
        ext u
        simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff,
          and_iff_left_iff_imp]
        exact fun hu ↦ hall u hu
      rw [hfil, Finset.sum_congr rfl fun u hu ↦ by
        rw [biasedWalkKernel_apply_singleton_of_isTree_isRegularOfDegree hTree hReg hd v hlam,
          ite_eq_left_iff.mpr fun hc ↦ absurd ((mem_neighborFinset T v u).mp hu) hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]]
      rw [Finset.sum_const, T.card_neighborFinset_eq_degree v, hReg v, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
        mul_one_div_cancel (by exact_mod_cast (by omega : d ≠ 0)), ENNReal.ofReal_one]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hy1]
      have hfil : (T.neighborFinset v).filter (· ∈ (T.dist v) ⁻¹' {y}) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff,
          Finset.notMem_empty, iff_false, not_and]
        intro hu hd1
        exact hy1 (hd1.symm.trans (hall u hu))
      rw [hfil, Finset.sum_empty]
  · have hv_pos : 0 < T.dist o v := hTree.connected.pos_dist_of_ne (Ne.symm hvo)
    let k : ℕ := T.dist o v - 1
    have hdist_v : T.dist o v = k + 1 := (Nat.sub_add_cancel hv_pos).symm
    rw [hdist_v, radialTreeWalkKernel_singleton_eq_ite hd hlam (k + 1) y]
    dsimp only
    let par : V := hTree.treeParent o v
    have hpar_child : hTree.IsChild o par v := hTree.isChild_treeParent hvo
    have hpar_adj : T.Adj v par := hpar_child.adj.symm
    have hpar_dist : T.dist o par = k := by
      have h1 := (hTree.isChild_iff_adj_and_dist_eq.mp hpar_child).2
      omega
    have hpar_sph : par ∈ T.metricSphere o (T.dist o v - 1) :=
      (mem_metricSphere_iff_dist_eq hTree.connected).mpr (by omega)
    have hch_not_sph : ∀ u : V, hTree.IsChild o v u →
        u ∉ T.metricSphere o (T.dist o v - 1) := fun u hu hmem ↦ by
      have hdu := (mem_metricSphere_iff_dist_eq hTree.connected).mp hmem
      have hdu' := (hTree.isChild_iff_adj_and_dist_eq.mp hu).2
      omega
    have hch_dist : ∀ u : V, hTree.IsChild o v u → T.dist o u = k + 2 := fun u hu ↦ by
      have hdu' := (hTree.isChild_iff_adj_and_dist_eq.mp hu).2
      omega
    have hpar_not_mem : par ∉ hTree.childrenFinset o v := fun hc ↦
      hpar_child.ne <| hTree.isAncestor_antisymm hpar_child.isAncestor
        (hTree.mem_childrenFinset_iff.mp hc).isAncestor
    have hnb : T.neighborFinset v = insert par (hTree.childrenFinset o v) := by
      ext u
      simp only [mem_neighborFinset, Finset.mem_insert, hTree.mem_childrenFinset_iff]
      exact ⟨fun hadj ↦ ((hTree.adj_iff_isChild_or_isChild (o := o)).mp hadj).elim Or.inr
        fun hp ↦ Or.inl (hTree.isAncestor_treeParent_of_isChild hp).symm,
        fun h ↦ h.elim (fun h' ↦ h' ▸ hpar_adj) IsTree.IsChild.adj⟩
    have hch_card : (hTree.childrenFinset o v).card = d - 1 := by
      have hdeg := (T.card_neighborFinset_eq_degree v).trans (hReg v)
      rw [hnb, Finset.card_insert_of_notMem hpar_not_mem] at hdeg
      omega
    by_cases hyk : y = k
    · subst hyk
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
      have hfil : (T.neighborFinset v).filter (· ∈ (T.dist o) ⁻¹' {k}) = {par} := by
        ext u
        simp only [hnb, Finset.mem_filter, Finset.mem_insert, hTree.mem_childrenFinset_iff,
          Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hu, _⟩
          · rfl
          · have := hch_dist u hu; omega
        · rintro rfl
          exact ⟨Or.inl rfl, hpar_dist⟩
      rw [hfil, Finset.sum_singleton,
        biasedWalkKernel_apply_singleton_of_isTree_isRegularOfDegree hTree hReg hd o hlam,
        ite_eq_left_iff.mpr fun hc ↦ absurd hpar_adj hc,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hvo,
        ite_eq_left_iff.mpr fun hc ↦ absurd hpar_sph hc]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hyk]
      by_cases hyk2 : y = k + 2
      · subst hyk2
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
        have hfil : (T.neighborFinset v).filter (· ∈ (T.dist o) ⁻¹' {k + 2}) =
            hTree.childrenFinset o v := by
          ext u
          simp only [hnb, Finset.mem_filter, Finset.mem_insert, hTree.mem_childrenFinset_iff,
            Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | hu, hdu⟩
            · omega
            · exact hu
          · intro hu
            exact ⟨Or.inr hu, hch_dist u hu⟩
        rw [hfil, Finset.sum_congr rfl fun u hu ↦ by
          have hch := hTree.mem_childrenFinset_iff.mp hu
          rw [biasedWalkKernel_apply_singleton_of_isTree_isRegularOfDegree hTree hReg hd o hlam,
            ite_eq_left_iff.mpr fun hc ↦ absurd hch.adj hc,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc hvo,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc (hch_not_sph u hch)]]
        rw [Finset.sum_const, hch_card, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_sub (by omega : 1 ≤ d),
          Nat.cast_one, mul_one_div]
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hyk2]
        have hfil : (T.neighborFinset v).filter (· ∈ (T.dist o) ⁻¹' {y}) = ∅ := by
          ext u
          simp only [hnb, Finset.mem_filter, Finset.mem_insert, hTree.mem_childrenFinset_iff,
            Set.mem_preimage, Set.mem_singleton_iff, Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | hu) hdu
          · exact hyk (hdu.symm.trans hpar_dist)
          · exact hyk2 (hdu.symm.trans (hch_dist u hu))
        rw [hfil, Finset.sum_empty]

/-- **Path-law radial projection**: under the Markov chain law of `biasedWalkKernel T o lam`
started at `v`, the distance process `ω ↦ (T.dist o (ω n))_{n=0}^\infty` has law
`markovChainLaw (Measure.dirac (T.dist o v)) (radialTreeWalkKernel d lam)`. -/
theorem map_dist_markovChainLaw_biasedWalkKernel {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (v : V) :
    (markovChainLaw (Measure.dirac v) (biasedWalkKernel T o lam)).map
        (fun ω k ↦ T.dist o (ω k)) =
      markovChainLaw (Measure.dirac (T.dist o v)) (radialTreeWalkKernel d lam) := by
  let κ := biasedWalkKernel T o lam
  let ρ := radialTreeWalkKernel d lam
  let P := markovChainLaw (Measure.dirac v) κ
  let proj : (ℕ → V) → (ℕ → ℕ) := fun ω k ↦ T.dist o (ω k)
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.mpr fun k ↦ (measurable_of_countable (T.dist o)).comp (measurable_pi_apply k)
  let μ : Measure (ℕ → ℕ) := P.map proj
  have h0 : μ.map (fun η ↦ η 0) = Measure.dirac (T.dist o v) := by
    rw [Measure.map_map (measurable_pi_apply 0) hproj_meas]
    change (P.map (T.dist o ∘ fun ω : ℕ → V ↦ ω 0)) = Measure.dirac (T.dist o v)
    rw [← Measure.map_map (measurable_of_countable (T.dist o)) (measurable_pi_apply 0),
      markovChainLaw_map_eval_zero, Measure.map_dirac' (measurable_of_countable (T.dist o))]
  have hstep : ∀ n : ℕ,
      μ.map (fun η ↦ ((fun i : Fin (n + 1) ↦ η i.1), η (n + 1))) =
        (μ.map fun η (i : Fin (n + 1)) ↦ η i.1) ⊗ₘ
          ρ.comap (fun w : Fin (n + 1) → ℕ ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n)) := by
    intro n
    refine Measure.ext_of_singleton fun ⟨w, y⟩ ↦ ?_
    let f_V : (ℕ → V) → (Fin (n + 1) → V) := fun ω i ↦ ω i.1
    let f_N : (ℕ → ℕ) → (Fin (n + 1) → ℕ) := fun η i ↦ η i.1
    let g : (Fin (n + 1) → V) → (Fin (n + 1) → ℕ) := fun u i ↦ T.dist o (u i)
    have hfV : Measurable f_V := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hfN : Measurable f_N := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hg : Measurable g := measurable_pi_iff.mpr fun i ↦
      (measurable_of_countable (T.dist o)).comp (measurable_pi_apply i)
    have hL_meas : Measurable (fun η : ℕ → ℕ ↦ (f_N η, η (n + 1))) :=
      hfN.prodMk (measurable_pi_apply (n + 1))
    have hV_meas : Measurable (fun ω : ℕ → V ↦ (f_V ω, ω (n + 1))) :=
      hfV.prodMk (measurable_pi_apply (n + 1))
    have hcomp_L : (fun η : ℕ → ℕ ↦ (f_N η, η (n + 1))) ∘ proj =
        Prod.map g (T.dist o) ∘ (fun ω : ℕ → V ↦ (f_V ω, ω (n + 1))) := rfl
    have hLHS :
        (μ.map (fun η ↦ (f_N η, η (n + 1)))) {(w, y)} =
          ∫⁻ u in g ⁻¹' {w}, κ (u (Fin.last n)) ((T.dist o) ⁻¹' {y}) ∂(P.map f_V) := by
      rw [Measure.map_map hL_meas hproj_meas, hcomp_L,
        ← Measure.map_map (hg.prodMap (measurable_of_countable (T.dist o))) hV_meas,
        markovChainLaw_map_prefix_succ_eq_compProd,
        Measure.map_apply (hg.prodMap (measurable_of_countable (T.dist o)))
          (measurableSet_singleton (w, y)),
        Measure.compProd_apply ((measurableSet_singleton (w, y)).preimage
          (hg.prodMap (measurable_of_countable (T.dist o))))]
      have hsec : ∀ u : Fin (n + 1) → V,
          (κ.comap (fun z : Fin (n + 1) → V ↦ z (Fin.last n))
              (measurable_pi_apply (Fin.last n))) u
            (Prod.mk u ⁻¹' (Prod.map g (T.dist o) ⁻¹' {(w, y)})) =
              (g ⁻¹' {w}).indicator
                (fun u ↦ κ (u (Fin.last n)) ((T.dist o) ⁻¹' {y})) u := fun u ↦ by
        by_cases hu : u ∈ g ⁻¹' {w}
        · have hpre : Prod.mk u ⁻¹' (Prod.map g (T.dist o) ⁻¹' {(w, y)}) =
              (T.dist o) ⁻¹' {y} := by
            ext z
            simp only [Set.mem_preimage, Prod.map_apply, Set.mem_singleton_iff, Prod.mk.injEq]
            have hgu : g u = w := hu
            simp [hgu]
          rw [Set.indicator_of_mem hu, hpre, Kernel.comap_apply]
        · have hpre : Prod.mk u ⁻¹' (Prod.map g (T.dist o) ⁻¹' {(w, y)}) = ∅ := by
            ext z
            simp only [Set.mem_preimage, Prod.map_apply, Set.mem_singleton_iff, Prod.mk.injEq,
              Set.mem_empty_iff_false, iff_false]
            intro h
            exact hu h.1
          rw [Set.indicator_of_notMem hu, hpre, measure_empty]
      rw [lintegral_congr hsec, lintegral_indicator (hg (measurableSet_singleton w))]
    have hRHS :
        ((μ.map f_N) ⊗ₘ ρ.comap (fun z : Fin (n + 1) → ℕ ↦ z (Fin.last n))
            (measurable_pi_apply (Fin.last n))) {(w, y)} =
          ∫⁻ z in ({w} : Set (Fin (n + 1) → ℕ)),
            ρ (z (Fin.last n)) {y} ∂((P.map f_V).map g) := by
      rw [Measure.compProd_apply (measurableSet_singleton (w, y))]
      have hmap_eq : μ.map f_N = (P.map f_V).map g := by
        rw [Measure.map_map hfN hproj_meas, Measure.map_map hg hfV]
        rfl
      rw [hmap_eq]
      have hsec : ∀ z : Fin (n + 1) → ℕ,
          (ρ.comap (fun a : Fin (n + 1) → ℕ ↦ a (Fin.last n))
              (measurable_pi_apply (Fin.last n))) z (Prod.mk z ⁻¹' {(w, y)}) =
            ({w} : Set (Fin (n + 1) → ℕ)).indicator
              (fun z ↦ ρ (z (Fin.last n)) {y}) z := fun z ↦ by
        by_cases hz : z = w
        · subst hz
          have hpre : Prod.mk z ⁻¹' {(z, y)} = {y} := by ext a; simp
          rw [Set.indicator_of_mem (Set.mem_singleton z), hpre, Kernel.comap_apply]
        · have hpre : Prod.mk z ⁻¹' {(w, y)} = ∅ := by ext a; simp [hz]
          rw [Set.indicator_of_notMem hz, hpre, measure_empty]
      rw [lintegral_congr hsec, lintegral_indicator (measurableSet_singleton w)]
    rw [hLHS, hRHS,
      setLIntegral_map (f := fun z : Fin (n + 1) → ℕ ↦ ρ (z (Fin.last n)) {y})
        (measurableSet_singleton w)
        ((ρ.measurable_coe (measurableSet_singleton y)).comp (measurable_pi_apply (Fin.last n))) hg]
    refine setLIntegral_congr_fun (hg (measurableSet_singleton w)) (fun u _ ↦ ?_)
    have h1 := map_dist_biasedWalkKernel_eq_radialTreeWalkKernel hTree hReg hd o hlam
      (u (Fin.last n))
    have h1y := congrArg (fun m : Measure ℕ ↦ m {y}) h1
    rw [Measure.map_apply (measurable_of_countable (T.dist o)) (measurableSet_singleton y)] at h1y
    exact h1y
  change μ = markovChainLaw (Measure.dirac (T.dist o v)) ρ
  exact Measure.eq_markovChainLaw (Measure.dirac (T.dist o v)) ρ h0 hstep

/-- Root return transition probabilities `transProbPow (biasedWalkKernel T o lam) n o o` coincide
with `(radialTreeWalkKernel d lam).transProbPow n 0 0`. -/
theorem transProbPow_biasedWalkKernel_eq_radial {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (biasedWalkKernel T o lam).transProbPow n o o =
      (radialTreeWalkKernel d lam).transProbPow n 0 0 := by
  have hproj_meas : Measurable (fun (ω : ℕ → V) k ↦ T.dist o (ω k)) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_of_countable (T.dist o)).comp (measurable_pi_apply k)
  have hpre : {ω : ℕ → V | ω n = o} =
      (fun ω k ↦ T.dist o (ω k)) ⁻¹' ((fun η : ℕ → ℕ ↦ η n) ⁻¹' {0}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      hTree.connected.dist_eq_zero_iff, eq_comm]
  have hev : markovChainLaw (Measure.dirac o) (biasedWalkKernel T o lam) {ω | ω n = o} =
      markovChainLaw (Measure.dirac 0) (radialTreeWalkKernel d lam) {η | η n = 0} := by
    have hmap := map_dist_markovChainLaw_biasedWalkKernel hTree hReg hd o hlam o
    rw [SimpleGraph.dist_self] at hmap
    have h1 := congrArg (fun m : Measure (ℕ → ℕ) ↦ m ((fun η : ℕ → ℕ ↦ η n) ⁻¹' {0})) hmap
    rw [Measure.map_apply hproj_meas ((measurableSet_singleton 0).preimage (measurable_pi_apply n)),
      ← hpre] at h1
    exact h1
  rw [Kernel.transProbPow_def, Kernel.transProbPow_def]
  have hL := Measure.markovChainLaw_setOf_apply_eq_comp
    (Measure.dirac o) (biasedWalkKernel T o lam) n o
  have hR := Measure.markovChainLaw_setOf_apply_eq_comp
    (Measure.dirac 0) (radialTreeWalkKernel d lam) n 0
  rw [Measure.dirac_bind ((biasedWalkKernel T o lam) ^ n).measurable] at hL
  rw [Measure.dirac_bind ((radialTreeWalkKernel d lam) ^ n).measurable] at hR
  rw [← hL, ← hR, hev]

private lemma withTop_nat_eq_of_le_iff {a b : WithTop ℕ}
    (h : ∀ m : ℕ, a ≤ WithTop.some m ↔ b ≤ WithTop.some m) : a = b := by
  cases a with
  | top =>
    cases b with
    | top => rfl
    | coe n => exact absurd ((h n).mpr le_rfl) (not_le.mpr (WithTop.coe_lt_top n))
  | coe m =>
    cases b with
    | top => exact absurd ((h m).mp le_rfl) (not_le.mpr (WithTop.coe_lt_top m))
    | coe n =>
      congr 1
      exact le_antisymm (WithTop.coe_le_coe.mp ((h n).mpr le_rfl))
        (WithTop.coe_le_coe.mp ((h m).mp le_rfl))

/-- First-return probabilities `firstReturnProb (biasedWalkKernel T o lam) o n` coincide with
`firstReturnProb (radialTreeWalkKernel d lam) 0 n`. -/
theorem firstReturnProb_biasedWalkKernel_eq_radial {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    firstReturnProb (biasedWalkKernel T o lam) o n =
      firstReturnProb (radialTreeWalkKernel d lam) 0 n := by
  have hproj_meas : Measurable (fun (ω : ℕ → V) k ↦ T.dist o (ω k)) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_of_countable (T.dist o)).comp (measurable_pi_apply k)
  have hhit : ∀ ω : ℕ → V,
      hittingAfter (fun k ω ↦ ω k) {o} 1 ω =
        hittingAfter (fun k η ↦ η k) {0} 1 (fun k ↦ T.dist o (ω k)) := fun ω ↦ by
    refine withTop_nat_eq_of_le_iff fun m ↦ ?_
    rw [hittingAfter_le_iff, hittingAfter_le_iff]
    simp only [Set.mem_singleton_iff, hTree.connected.dist_eq_zero_iff, eq_comm]
  have hpre : {ω : ℕ → V | hittingAfter (fun k ω ↦ ω k) {o} 1 ω = (n : WithTop ℕ)} =
      (fun ω k ↦ T.dist o (ω k)) ⁻¹'
        {η : ℕ → ℕ | hittingAfter (fun k η ↦ η k) {0} 1 η = (n : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hhit]
  have hmeas : MeasurableSet
      {η : ℕ → ℕ | hittingAfter (fun k η ↦ η k) {0} 1 η = (n : WithTop ℕ)} :=
    (measurableSet_singleton (n : WithTop ℕ)).preimage
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton 0)).measurable'
  have hmap := map_dist_markovChainLaw_biasedWalkKernel hTree hReg hd o hlam o
  rw [SimpleGraph.dist_self] at hmap
  have heq := congrArg (fun m : Measure (ℕ → ℕ) ↦ m.real
    {η : ℕ → ℕ | hittingAfter (fun k η ↦ η k) {0} 1 η = (n : WithTop ℕ)}) hmap
  rw [Measure.real, Measure.real, Measure.map_apply hproj_meas hmeas, ← hpre] at heq
  rw [firstReturnProb_def, firstReturnProb_def]
  exact heq

/-- Recurrence equivalence between `biasedWalkKernel T o lam` at `o` and
`radialTreeWalkKernel d lam` at `0`. -/
theorem isRecurrent_biasedWalkKernel_iff_radial {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) :
    (biasedWalkKernel T o lam).IsRecurrent o ↔ (radialTreeWalkKernel d lam).IsRecurrent 0 := by
  rw [isRecurrent_iff_tsum_firstReturnProb_eq_one,
    isRecurrent_iff_tsum_firstReturnProb_eq_one]
  simp_rw [firstReturnProb_biasedWalkKernel_eq_radial hTree hReg hd o hlam]

end RadialProjection

/-! ### 3. Parity Vanishing and Exact Dyck-Word First-Return Formula -/

section ParityAndDyck

private lemma radialTreeWalkKernel_pow_eq_zero_of_not_even {d : ℕ} {lam : ℝ}
    (hd : 2 ≤ d) (hlam : 0 < lam) (n : ℕ) :
    ∀ k j : ℕ, ¬ Even (k + j + n) → ((radialTreeWalkKernel d lam) ^ n) k {j} = 0 := by
  induction n with
  | zero =>
    intro k j hnot
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' k (measurableSet_singleton j)]
    have hkj : k ≠ j := fun h ↦ hnot ⟨k, by omega⟩
    exact Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hkj) _
  | succ n ih =>
    intro k j hnot
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply,
      Measure.bind_apply (measurableSet_singleton j) (Kernel.aemeasurable _)]
    have hsupp : ∀ y : ℕ, radialTreeWalkKernel d lam k {y} *
        ((radialTreeWalkKernel d lam) ^ n) y {j} = 0 := fun y ↦ by
      by_cases hev : Even (k + y + 1)
      · have hnot' : ¬ Even (y + j + n) := by
          intro hyn
          apply hnot
          obtain ⟨a, ha⟩ := hev
          obtain ⟨b, hb⟩ := hyn
          refine ⟨a + b - y, ?_⟩
          omega
        rw [ih y j hnot', mul_zero]
      · have hy1 : y ≠ k + 1 := fun h ↦ hev ⟨k + 1, by omega⟩
        have hy2 : k = 0 ∨ y ≠ k - 1 := by
          cases k with
          | zero => exact Or.inl rfl
          | succ m => exact Or.inr fun h ↦ hev ⟨m + 1, by omega⟩
        rw [radialTreeWalkKernel_singleton_eq_zero hd hlam hy1 hy2, zero_mul]
    rw [lintegral_countable', tsum_congr (fun y ↦ (mul_comm _ _).trans (hsupp y)), tsum_zero]

/-- Odd-step return transition probabilities vanish on `d`-regular trees (`2 ≤ d`, `0 < lam`). -/
theorem transProbPow_biasedWalkKernel_two_mul_add_one {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (biasedWalkKernel T o lam).transProbPow (2 * n + 1) o o = 0 := by
  rw [transProbPow_biasedWalkKernel_eq_radial hTree hReg hd o hlam, Kernel.transProbPow_def,
    radialTreeWalkKernel_pow_eq_zero_of_not_even hd hlam (2 * n + 1) 0 0 (by simp)]
  simp

/-- Odd-step first-return probabilities vanish on `d`-regular trees (`2 ≤ d`, `0 < lam`). -/
theorem firstReturnProb_biasedWalkKernel_two_mul_add_one {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    firstReturnProb (biasedWalkKernel T o lam) o (2 * n + 1) = 0 := by
  have hle : firstReturnProb (biasedWalkKernel T o lam) o (2 * n + 1) ≤
      (biasedWalkKernel T o lam).transProbPow (2 * n + 1) o o := by
    have hrec := transProbPow_succ_self_eq_sum_firstReturnProb
      (biasedWalkKernel T o lam) o (2 * n)
    have h1 := Finset.single_le_sum
      (f := fun k ↦ firstReturnProb (biasedWalkKernel T o lam) o (k + 1) *
        (biasedWalkKernel T o lam).transProbPow (2 * n - k) o o)
      (fun k _ ↦ mul_nonneg (firstReturnProb_nonneg _ _ _)
        (Kernel.transProbPow_nonneg _ _ _ _))
      (Finset.mem_range.mpr (Nat.lt_succ_self (2 * n)))
    have hzero : (biasedWalkKernel T o lam).transProbPow (2 * n - 2 * n) o o = 1 := by
      classical
      rw [Nat.sub_self, Kernel.transProbPow_zero]
      simp
    rw [hzero, mul_one] at h1
    exact h1.trans hrec.symm.le
  rw [transProbPow_biasedWalkKernel_two_mul_add_one hTree hReg hd o hlam n] at hle
  exact le_antisymm hle (firstReturnProb_nonneg _ _ _)

private def dyckHeight (p : DyckWord) (t : ℕ) : ℕ :=
  1 + ((p.toList.take t).count .U - (p.toList.take t).count .D)

private lemma dyckHeight_zero (p : DyckWord) : dyckHeight p 0 = 1 := by
  simp [dyckHeight]

private lemma dyckHeight_end (p : DyckWord) : dyckHeight p (2 * p.semilength) = 1 := by
  rw [dyckHeight, DyckWord.two_mul_semilength_eq_length, List.take_length, p.count_U_eq_count_D,
    Nat.sub_self]

private lemma one_le_dyckHeight (p : DyckWord) (t : ℕ) : 1 ≤ dyckHeight p t := by
  dsimp [dyckHeight]
  omega

private lemma dyckHeight_succ_eq {p : DyckWord} {t : ℕ} (ht : t < p.toList.length) :
    (p.toList[t] = .U → dyckHeight p (t + 1) = dyckHeight p t + 1) ∧
      (p.toList[t] = .D → dyckHeight p (t + 1) + 1 = dyckHeight p t) := by
  have htake : p.toList.take (t + 1) = p.toList.take t ++ [p.toList[t]] :=
    List.take_add_one.trans (by simp [ht])
  have hle_t := p.count_D_le_count_U t
  have hle_s := p.count_D_le_count_U (t + 1)
  dsimp only [dyckHeight]
  rw [htake, List.count_append, List.count_append] at hle_s ⊢
  cases hstep : p.toList[t]
  · rw [hstep] at hle_s
    simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte,
      show (DyckStep.U == DyckStep.D) = false from rfl, Bool.false_eq_true, add_zero] at hle_s ⊢
    exact ⟨fun _ ↦ by omega, fun h ↦ absurd h (by decide)⟩
  · rw [hstep] at hle_s
    simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte,
      show (DyckStep.D == DyckStep.U) = false from rfl, Bool.false_eq_true, add_zero] at hle_s ⊢
    exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by omega⟩

private def dyckToWalk (m : ℕ) (p : {p : DyckWord // p.semilength = m}) : Fin (2 * m + 3) → ℕ :=
  fun i ↦ if i.1 = 0 then 0 else if i.1 = 2 * m + 2 then 0 else dyckHeight p.1 (i.1 - 1)

private lemma dyckToWalk_injective (m : ℕ) : Function.Injective (dyckToWalk m) := by
  intro p q hpq
  ext1
  rw [DyckWord.ext_iff]
  have hlenp : p.1.toList.length = 2 * m := by rw [← DyckWord.two_mul_semilength_eq_length, p.2]
  have hlenq : q.1.toList.length = 2 * m := by rw [← DyckWord.two_mul_semilength_eq_length, q.2]
  refine List.ext_getElem (hlenp.trans hlenq.symm) fun t htp htq ↦ ?_
  have ht2m : t < 2 * m := hlenp ▸ htp
  have h1 := congrFun hpq ⟨t + 1, by omega⟩
  have h2 := congrFun hpq ⟨t + 2, by omega⟩
  simp only [dyckToWalk, show t + 1 ≠ 0 by omega, ↓reduceIte,
    show t + 1 ≠ 2 * m + 2 by omega, Nat.add_sub_cancel,
    show t + 2 ≠ 0 by omega, show t + 2 ≠ 2 * m + 2 by omega,
    show t + 2 - 1 = t + 1 by omega] at h1 h2
  have hp_step := dyckHeight_succ_eq htp
  have hq_step := dyckHeight_succ_eq htq
  cases hpt : p.1.toList[t] <;> cases hqt : q.1.toList[t]
  · rfl
  · exfalso
    have a := hp_step.1 hpt
    have b := hq_step.2 hqt
    omega
  · exfalso
    have a := hp_step.2 hpt
    have b := hq_step.1 hqt
    omega
  · rfl

private lemma prod_dyckToWalk {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam) (m : ℕ)
    (p : {p : DyckWord // p.semilength = m}) :
    (∏ i : Fin (2 * m + 2),
        radialTreeWalkKernel d lam (dyckToWalk m p i.castSucc) {dyckToWalk m p i.succ}) =
      ENNReal.ofReal (((d : ℝ) - 1) / ((d : ℝ) - 1 + lam)) ^ m *
        ENNReal.ofReal (lam / ((d : ℝ) - 1 + lam)) ^ (m + 1) := by
  let U_wt := ENNReal.ofReal (((d : ℝ) - 1) / ((d : ℝ) - 1 + lam))
  let D_wt := ENNReal.ofReal (lam / ((d : ℝ) - 1 + lam))
  let f : ℕ → ℝ≥0∞ := fun i ↦
    if hi : i < 2 * m + 2 then
      radialTreeWalkKernel d lam (dyckToWalk m p ⟨i, by omega⟩) {dyckToWalk m p ⟨i + 1, by omega⟩}
    else 1
  have hprod_fin :
      (∏ i : Fin (2 * m + 2),
        radialTreeWalkKernel d lam (dyckToWalk m p i.castSucc) {dyckToWalk m p i.succ}) =
          ∏ i ∈ Finset.range (2 * m + 2), f i := by
    rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ f i) (2 * m + 2)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [f, i.isLt, ↓reduceDIte]
    rfl
  rw [hprod_fin, Finset.prod_range_succ, Finset.prod_range_succ']
  have hf0 : f 0 = 1 := by
    simp [f, dyckToWalk, dyckHeight_zero, hd, hlam]
  have hflast : f (2 * m + 1) = D_wt := by
    simp only [f, show 2 * m + 1 < 2 * m + 2 by omega, ↓reduceDIte, dyckToWalk,
      show 2 * m + 1 ≠ 0 by omega, ↓reduceIte, show 2 * m + 1 ≠ 2 * m + 2 by omega,
      show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m + 1 + 1 = 2 * m + 2 by omega]
    have hend : dyckHeight p.1 (2 * m) = 1 := by simpa [p.2] using dyckHeight_end p.1
    rw [hend]
    simpa [D_wt] using radialTreeWalkKernel_succ_singleton_left hd hlam 0
  have hlen : p.1.toList.length = 2 * m := by
    rw [← DyckWord.two_mul_semilength_eq_length, p.2]
  have hmid : (∏ t ∈ Finset.range (2 * m), f (t + 1)) =
      ∏ t : Fin (2 * m),
        if p.1.toList[t.1]'(Nat.lt_of_lt_of_eq t.isLt hlen.symm) = .U then
          U_wt else D_wt := by
    rw [← Fin.prod_univ_eq_prod_range (fun t : ℕ ↦ f (t + 1)) (2 * m)]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hlt : t.1 < p.1.toList.length := Nat.lt_of_lt_of_eq t.isLt hlen.symm
    have hstep := dyckHeight_succ_eq hlt
    simp only [f, show t.1 + 1 < 2 * m + 2 by omega, ↓reduceDIte, dyckToWalk,
      show t.1 + 1 ≠ 0 by omega, ↓reduceIte, show t.1 + 1 ≠ 2 * m + 2 by omega,
      Nat.add_sub_cancel, show t.1 + 1 + 1 ≠ 0 by omega, show t.1 + 1 + 1 ≠ 2 * m + 2 by omega]
    have hge1 : 1 ≤ dyckHeight p.1 t.1 := one_le_dyckHeight p.1 t.1
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge1
    rw [hk]
    cases hst : p.1.toList[t.1]
    · simp only [↓reduceIte]
      have ha := hstep.1 hst
      rw [hk] at ha
      rw [ha]
      simpa [U_wt] using radialTreeWalkKernel_succ_singleton_right hd hlam k
    · simp only [show DyckStep.D ≠ DyckStep.U by decide, ↓reduceIte]
      have hb := hstep.2 hst
      rw [hk] at hb
      have heq : dyckHeight p.1 (t.1 + 1) = k := by omega
      rw [heq]
      simpa [D_wt] using radialTreeWalkKernel_succ_singleton_left hd hlam k
  have hcount :
      (∏ t : Fin (2 * m),
        if p.1.toList[t.1]'(Nat.lt_of_lt_of_eq t.isLt hlen.symm) = .U then
          U_wt else D_wt) = U_wt ^ m * D_wt ^ m := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hofFn : List.ofFn (fun t : Fin (2 * m) ↦
        p.1.toList[t.1]'(Nat.lt_of_lt_of_eq t.isLt hlen.symm)) = p.1.toList := by
      refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ by simp
    have hU : ((Finset.univ : Finset (Fin (2 * m))).filter fun t ↦
        p.1.toList[t.1]'(Nat.lt_of_lt_of_eq t.isLt hlen.symm) = .U).card = m := by
      have hcard := congrArg (List.count DyckStep.U) hofFn
      rw [List.count_ofFn] at hcard
      have hcU : p.1.toList.count .U = m := p.2
      rw [hcU] at hcard
      simpa only [beq_iff_eq] using hcard
    have hD : ((Finset.univ : Finset (Fin (2 * m))).filter fun t ↦
        ¬ p.1.toList[t.1]'(Nat.lt_of_lt_of_eq t.isLt hlen.symm) = .U).card = m := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * m))))
        (p := fun t ↦ p.1.toList[t.1]'(Nat.lt_of_lt_of_eq t.isLt hlen.symm) = .U)
      rw [hU, Finset.card_univ, Fintype.card_fin] at htot
      omega
    rw [hU, hD]
  rw [hflast, hf0, mul_one, hmid, hcount, pow_succ D_wt m]
  ring

private lemma exists_dyck_of_valid_walk {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam)
    (m : ℕ) (w : Fin (2 * m + 3) → ℕ) (hw0 : w 0 = 0)
    (hwlast : w ⟨2 * m + 2, by omega⟩ = 0)
    (hwpos : ∀ i : Fin (2 * m + 1), 1 ≤ w ⟨i.1 + 1, by omega⟩)
    (hstep : ∀ i : Fin (2 * m + 2),
      radialTreeWalkKernel d lam (w i.castSucc) {w i.succ} ≠ 0) :
    ∃ p : {p : DyckWord // p.semilength = m}, dyckToWalk m p = w := by
  have hw1 : w ⟨1, by omega⟩ = 1 := by
    have h := hstep ⟨0, by omega⟩
    simp only [Fin.castSucc_mk, Fin.succ_mk, zero_add] at h
    change radialTreeWalkKernel d lam (w 0) {w ⟨1, by omega⟩} ≠ 0 at h
    rw [hw0, radialTreeWalkKernel_zero_singleton hd hlam] at h
    by_contra hne
    rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hne)] at h
    exact h rfl
  have hw2m1 : w ⟨2 * m + 1, by omega⟩ = 1 := by
    have h := hstep ⟨2 * m + 1, by omega⟩
    simp only [Fin.castSucc_mk, Fin.succ_mk] at h
    have hge := hwpos ⟨2 * m, by omega⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge
    have hk' : w ⟨2 * m + 1, by omega⟩ = k + 1 := hk
    have hw_end : w ⟨2 * m + 1 + 1, by omega⟩ = 0 := by
      simpa only [show (2 * m + 1 + 1 : ℕ) = 2 * m + 2 by omega] using hwlast
    rw [hk', hw_end, radialTreeWalkKernel_singleton_eq_ite hd hlam (k + 1) 0] at h
    by_cases hk0 : k = 0
    · exact hk'.trans (by rw [hk0])
    · exfalso
      have hne1 : (0 : ℕ) ≠ k := fun he ↦ hk0 he.symm
      simp [hne1] at h
  have hadj : ∀ t : ℕ, (ht : t < 2 * m) →
      w ⟨t + 2, by omega⟩ = w ⟨t + 1, by omega⟩ + 1 ∨
        w ⟨t + 2, by omega⟩ + 1 = w ⟨t + 1, by omega⟩ := fun t ht ↦ by
    have h := hstep ⟨t + 1, by omega⟩
    simp only [Fin.castSucc_mk, Fin.succ_mk] at h
    have hge := hwpos ⟨t, by omega⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge
    have hk' : w ⟨t + 1, by omega⟩ = k + 1 := hk
    have heq_idx : (⟨t + 1 + 1, by omega⟩ : Fin (2 * m + 3)) = ⟨t + 2, by omega⟩ := rfl
    rw [hk', heq_idx, radialTreeWalkKernel_singleton_eq_ite hd hlam (k + 1)] at h
    dsimp only at h
    by_cases heq1 : w ⟨t + 2, by omega⟩ = k
    · right; omega
    · rw [ite_eq_right_iff.mpr (fun he ↦ absurd he heq1)] at h
      by_cases heq2 : w ⟨t + 2, by omega⟩ = k + 2
      · left; omega
      · exfalso
        rw [ite_eq_right_iff.mpr (fun he ↦ absurd he heq2)] at h
        exact h rfl
  let l : List DyckStep := List.ofFn fun t : Fin (2 * m) ↦
    if w ⟨t.1 + 2, by omega⟩ = w ⟨t.1 + 1, by omega⟩ + 1 then .U else .D
  have hl_len : l.length = 2 * m := List.length_ofFn
  have hbal : ∀ k : ℕ, (hk : k ≤ 2 * m) →
      ((l.take k).count .U : ℤ) - ((l.take k).count .D : ℤ) + 1 =
        (w ⟨k + 1, by omega⟩ : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1_idx : (1 : Fin (2 * m + 3)) = ⟨0 + 1, by omega⟩ := Fin.ext (by simp)
      simp only [List.take_zero, List.count_nil, CharP.cast_eq_zero, sub_self, zero_add]
      exact_mod_cast (congrArg w h1_idx |>.trans hw1).symm
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hklt : k < l.length := by rw [hl_len]; omega
      have htake : l.take (k + 1) = l.take k ++ [l[k]] :=
        List.take_add_one.trans (by simp [hklt])
      have hget : l[k] = if w ⟨k + 2, by omega⟩ = w ⟨k + 1, by omega⟩ + 1 then .U else .D := by
        simp [l]
      rw [htake, List.count_append, List.count_append, hget]
      rcases hadj k (by omega) with hup | hdn
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hup hc]
        simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte,
          show (DyckStep.U == DyckStep.D) = false from rfl, Bool.false_eq_true, add_zero]
        push_cast
        have hz : (w ⟨k + 2, by omega⟩ : ℤ) = (w ⟨k + 1, by omega⟩ : ℤ) + 1 := by
          exact_mod_cast hup
        change _ = (w ⟨k + 2, by omega⟩ : ℤ)
        linarith
      · have hnot : w ⟨k + 2, by omega⟩ ≠ w ⟨k + 1, by omega⟩ + 1 := by omega
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot]
        simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte,
          show (DyckStep.D == DyckStep.U) = false from rfl, Bool.false_eq_true, add_zero]
        push_cast
        have hz : (w ⟨k + 2, by omega⟩ : ℤ) + 1 = (w ⟨k + 1, by omega⟩ : ℤ) := by
          exact_mod_cast hdn
        change _ = (w ⟨k + 2, by omega⟩ : ℤ)
        linarith
  have hcount_eq : l.count .U = l.count .D := by
    have h2m := hbal (2 * m) le_rfl
    conv_lhs at h2m => rw [← hl_len, List.take_length]
    rw [hw2m1] at h2m
    omega
  have hpref : ∀ i : ℕ, (l.take i).count .D ≤ (l.take i).count .U := fun i ↦ by
    by_cases hi : i ≤ 2 * m
    · have hbi := hbal i hi
      have hge := hwpos ⟨i, by omega⟩
      have hgeZ : (1 : ℤ) ≤ (w ⟨i + 1, by omega⟩ : ℤ) := by exact_mod_cast hge
      omega
    · rw [List.take_of_length_le (by rw [hl_len]; omega), hcount_eq]
  let p : DyckWord := ⟨l, hcount_eq, hpref⟩
  have hp_semi : p.semilength = m := by
    have h2 := DyckWord.two_mul_semilength_eq_length (p := p)
    have hlen' : p.toList.length = 2 * m := hl_len
    omega
  refine ⟨⟨p, hp_semi⟩, funext fun i ↦ ?_⟩
  by_cases hi0 : i.1 = 0
  · have hi' : i = 0 := Fin.ext hi0
    rw [hi', hw0]
    simp [dyckToWalk]
  · by_cases hil : i.1 = 2 * m + 2
    · have hi' : i = ⟨2 * m + 2, by omega⟩ := Fin.ext hil
      rw [hi', hwlast]
      simp [dyckToWalk]
    · have hb := hbal (i.1 - 1) (by omega)
      have hle := hpref (i.1 - 1)
      have hwi : w ⟨i.1 - 1 + 1, by omega⟩ = w i := congrArg w (Fin.ext (by simp; omega))
      rw [hwi] at hb
      simp only [dyckToWalk, hi0, ↓reduceIte, hil, dyckHeight]
      change 1 + ((l.take (i.1 - 1)).count .U - (l.take (i.1 - 1)).count .D) = w i
      omega

/-- Exact Catalan formula for positive even first-return probabilities on any locally finite
`d`-regular tree (`2 ≤ d`, `0 < lam`, `1 ≤ n`):
$$f_\lambda^{(2n)}(o, o) = C_{n-1} \left(\frac{d-1}{d-1+\lambda}\right)^{n-1}
\left(\frac{\lambda}{d-1+\lambda}\right)^n.$$ -/
theorem firstReturnProb_biasedWalkKernel_two_mul {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    firstReturnProb (biasedWalkKernel T o lam) o (2 * n) =
      (catalan (n - 1) : ℝ) *
        (((d : ℝ) - 1) / ((d : ℝ) - 1 + lam)) ^ (n - 1) *
        (lam / ((d : ℝ) - 1 + lam)) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  rw [Nat.add_sub_cancel, firstReturnProb_biasedWalkKernel_eq_radial hTree hReg hd o hlam,
    firstReturnProb_def, show 2 * (m + 1) = 2 * m + 2 by ring]
  let ρ := radialTreeWalkKernel d lam
  let P := markovChainLaw (Measure.dirac 0) ρ
  let E : Set (Fin (2 * m + 3) → ℕ) :=
    {w | w ⟨2 * m + 2, by omega⟩ = 0 ∧ ∀ i : Fin (2 * m + 1), 1 ≤ w ⟨i.1 + 1, by omega⟩}
  have hpre : {η : ℕ → ℕ | hittingAfter (fun k η ↦ η k) {0} 1 η =
        ((2 * m + 2 : ℕ) : WithTop ℕ)} =
      (fun (η : ℕ → ℕ) (i : Fin (2 * m + 3)) ↦ η i.1) ⁻¹' E := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E]
    constructor
    · intro hhit
      have hmem := hittingAfter_mem_set_of_ne_top (u := fun k (η : ℕ → ℕ) ↦ η k) (s := {0}) (n := 1)
        (ω := η) (by rw [hhit]; exact WithTop.coe_ne_top)
      change stoppedValue (fun k (η : ℕ → ℕ) ↦ η k)
        (hittingAfter (fun k (η : ℕ → ℕ) ↦ η k) {0} 1) η ∈ ({0} : Set ℕ) at hmem
      rw [stoppedValue_of_eq hhit] at hmem
      refine ⟨Set.mem_singleton_iff.mp hmem, fun i ↦ ?_⟩
      by_contra hlt
      have h0 : η (i.1 + 1) = 0 := by omega
      have hle : hittingAfter (fun k (η : ℕ → ℕ) ↦ η k) {0} 1 η ≤
          WithTop.some (i.1 + 1) :=
        hittingAfter_le_of_mem (i := i.1 + 1) (Nat.le_add_left 1 i.1)
          (Set.mem_singleton_iff.mpr h0)
      have hhit' : hittingAfter (fun k (η : ℕ → ℕ) ↦ η k) {0} 1 η =
          WithTop.some (2 * m + 2) := by
        simpa only [Nat.cast_withTop] using hhit
      rw [hhit'] at hle
      have hle' := WithTop.coe_le_coe.mp hle
      have hi := i.isLt
      omega
    · rintro ⟨hend, hpos⟩
      have hle : hittingAfter (fun k (η : ℕ → ℕ) ↦ η k) {0} 1 η ≤
          ((2 * m + 2 : ℕ) : WithTop ℕ) :=
        hittingAfter_le_of_mem (i := 2 * m + 2) (Nat.le_add_left 1 (2 * m + 1))
          (Set.mem_singleton_iff.mpr hend)
      have hnot_lt : ¬ hittingAfter (fun k (η : ℕ → ℕ) ↦ η k) {0} 1 η <
          ((2 * m + 2 : ℕ) : WithTop ℕ) := by
        intro hlt
        rw [Nat.cast_withTop] at hlt
        obtain ⟨j, hj, hj0⟩ := (hittingAfter_lt_iff (i := 2 * m + 2)).mp hlt
        have hj_eq : η j = 0 := Set.mem_singleton_iff.mp hj0
        have hge := hpos ⟨j - 1, by have := hj.2; omega⟩
        rw [show j - 1 + 1 = j by have := hj.1; omega, hj_eq] at hge
        omega
      exact le_antisymm hle (not_lt.mp hnot_lt)
  have hprefix_meas : Measurable (fun (η : ℕ → ℕ) (i : Fin (2 * m + 3)) ↦ η i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hPE : P.real {η | hittingAfter (fun k η ↦ η k) {0} 1 η =
        ((2 * m + 2 : ℕ) : WithTop ℕ)} =
      (prefixLaw P (fun i η ↦ η i) (2 * m + 3) E).toReal := by
    rw [Measure.real, hpre, prefixLaw_def, blockLaw_def,
      Measure.map_apply hprefix_meas MeasurableSet.of_discrete]
  rw [hPE]
  let wt : ℝ≥0∞ := ENNReal.ofReal (((d : ℝ) - 1) / ((d : ℝ) - 1 + lam)) ^ m *
    ENNReal.ofReal (lam / ((d : ℝ) - 1 + lam)) ^ (m + 1)
  have hsupp : ∀ w : Fin (2 * m + 3) → ℕ,
      E.indicator (fun w ↦ prefixLaw P (fun i η ↦ η i) (2 * m + 3) {w}) w =
        (Set.range (dyckToWalk m)).indicator (fun _ ↦ wt) w := by
    intro w
    by_cases hwr : w ∈ Set.range (dyckToWalk m)
    · obtain ⟨p, rfl⟩ := hwr
      have hpE : dyckToWalk m p ∈ E := by
        refine ⟨by simp [dyckToWalk], fun i ↦ ?_⟩
        simp only [dyckToWalk, show i.1 + 1 ≠ 0 by omega, ↓reduceIte,
          show i.1 + 1 ≠ 2 * m + 2 by omega]
        exact one_le_dyckHeight p.1 _
      rw [Set.indicator_of_mem hpE, Set.indicator_of_mem (Set.mem_range_self p),
        Measure.markovChainLaw_prefixLaw_singleton (Measure.dirac 0) ρ (2 * m + 2)
          (dyckToWalk m p)]
      have hw0 : dyckToWalk m p 0 = 0 := by simp [dyckToWalk]
      rw [hw0, Measure.dirac_apply' 0 (measurableSet_singleton 0),
        Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply, one_mul]
      exact prod_dyckToWalk hd hlam m p
    · rw [Set.indicator_of_notMem hwr]
      by_cases hwE : w ∈ E
      · rw [Set.indicator_of_mem hwE,
          Measure.markovChainLaw_prefixLaw_singleton (Measure.dirac 0) ρ (2 * m + 2) w]
        by_cases hw0 : w 0 = 0
        · rw [hw0, Measure.dirac_apply' 0 (measurableSet_singleton 0),
            Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply, one_mul]
          by_contra hne
          rw [Finset.prod_eq_zero_iff] at hne
          push Not at hne
          obtain ⟨p, hp⟩ := exists_dyck_of_valid_walk hd hlam m w hw0 hwE.1 hwE.2
            (fun i ↦ hne i (Finset.mem_univ i))
          exact hwr ⟨p, hp⟩
        · rw [Measure.dirac_apply' 0 (measurableSet_singleton (w 0)),
            Set.indicator_of_notMem (fun hc ↦ hw0 (Set.mem_singleton_iff.mp hc).symm), zero_mul]
      · exact Set.indicator_of_notMem hwE _
  have hE_sum : prefixLaw P (fun i η ↦ η i) (2 * m + 3) E =
      ∑' w : Fin (2 * m + 3) → ℕ,
        E.indicator (fun w ↦ prefixLaw P (fun i η ↦ η i) (2 * m + 3) {w}) w :=
    measure_set_eq_tsum_indicator_singleton _ E
  let S : Finset (Fin (2 * m + 3) → ℕ) := Finset.univ.image (dyckToWalk m)
  rw [hE_sum, tsum_congr hsupp, tsum_eq_sum (s := S) fun w hw ↦ ?_]
  · have hsum_wt : (∑ w ∈ S, (Set.range (dyckToWalk m)).indicator (fun _ ↦ wt) w) =
        ∑ _w ∈ S, wt :=
      Finset.sum_congr rfl fun w hw ↦ by
        rw [Finset.mem_image] at hw
        obtain ⟨p, _, rfl⟩ := hw
        exact Set.indicator_of_mem (Set.mem_range_self p) _
    rw [hsum_wt, Finset.sum_const, Finset.card_image_of_injective _ (dyckToWalk_injective m),
      Finset.card_univ, DyckWord.card_dyckWord_semilength_eq_catalan m, nsmul_eq_mul]
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd1 : 0 ≤ ((d : ℝ) - 1) / ((d : ℝ) - 1 + lam) :=
      div_nonneg (by linarith) (by linarith)
    have hlam_nn : 0 ≤ lam / ((d : ℝ) - 1 + lam) :=
      div_nonneg hlam.le (by linarith)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    dsimp only [wt]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hd1, ENNReal.toReal_ofReal hlam_nn]
    ring
  · exact Set.indicator_of_notMem (fun hmem ↦ by
      obtain ⟨p, hp⟩ := hmem
      exact hw (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)) _

/-- **Repaired first-return asymptotic `\eqref{f_regular_tree}`**: on any locally finite `d`-regular
tree (`2 ≤ d`, `0 < lam`), as $n \to \infty$,
$$f_\lambda^{(2n)}(o, o) \sim \frac{d - 1 + \lambda}{4 (d - 1) \sqrt{\pi}}
\left(\frac{2\sqrt{(d - 1)\lambda}}{d - 1 + \lambda}\right)^{2n} n^{-3/2}.$$ -/
theorem isEquivalent_firstReturnProb_biasedWalkKernel_two_mul {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) :
    (fun n : ℕ ↦ firstReturnProb (biasedWalkKernel T o lam) o (2 * n)) ~[atTop]
      fun n : ℕ ↦ (((d : ℝ) - 1 + lam) / (4 * ((d : ℝ) - 1) * √Real.pi)) *
        (2 * √(((d : ℝ) - 1) * lam) / ((d : ℝ) - 1 + lam)) ^ (2 * n) *
        (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  let c : ℝ := ((d : ℝ) - 1 + lam) / (4 * ((d : ℝ) - 1))
  let ρ : ℝ := 2 * √(((d : ℝ) - 1) * lam) / ((d : ℝ) - 1 + lam)
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
  have hev : (fun n : ℕ ↦ firstReturnProb (biasedWalkKernel T o lam) o (2 * n)) =ᶠ[atTop]
      fun n : ℕ ↦ (c * ρ ^ (2 * n)) * ((catalan (n - 1) : ℝ) / 4 ^ (n - 1)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [firstReturnProb_biasedWalkKernel_two_mul hTree hReg hd o hlam hn]
    have hρ2 : ρ ^ 2 = 4 * (((d : ℝ) - 1) * lam) / ((d : ℝ) - 1 + lam) ^ 2 := by
      dsimp only [ρ]
      rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hd1 hlam).le]
      ring
    have hpow_ρ : ρ ^ (2 * n) = (4 ^ n : ℝ) * (((d : ℝ) - 1) * lam) ^ n /
        ((d : ℝ) - 1 + lam) ^ (2 * n) := by
      rw [pow_mul, hρ2, div_pow, mul_pow, ← pow_mul ((d : ℝ) - 1 + lam) 2 n]
    have hpow4 : (4 : ℝ) ^ n = 4 * (4 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have hpow_d : ((d : ℝ) - 1) ^ n = ((d : ℝ) - 1) * ((d : ℝ) - 1) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have hpow_den : ((d : ℝ) - 1 + lam) ^ (2 * n) =
        ((d : ℝ) - 1 + lam) * ((d : ℝ) - 1 + lam) ^ (n - 1) * ((d : ℝ) - 1 + lam) ^ n := by
      rw [show 2 * n = (1 + (n - 1)) + n by omega, pow_add, pow_add, pow_one]
    dsimp only [c]
    rw [hpow_ρ, hpow4, mul_pow, hpow_d, hpow_den]
    have h4_ne : (4 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    have hd_ne : ((d : ℝ) - 1) ^ (n - 1) ≠ 0 := pow_ne_zero _ hd1.ne'
    have hden1_ne : ((d : ℝ) - 1 + lam) ^ (n - 1) ≠ 0 := pow_ne_zero _ hden.ne'
    have hden2_ne : ((d : ℝ) - 1 + lam) ^ n ≠ 0 := pow_ne_zero _ hden.ne'
    rw [div_pow, div_pow]
    field_simp [hd1.ne', hden.ne', h4_ne, hd_ne, hden1_ne, hden2_ne]
  have hmul := (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ c * ρ ^ (2 * n))).mul
    isEquivalent_catalan_pred_div_four_pow
  refine (hmul.congr_left hev.symm).trans ?_
  refine Asymptotics.IsEquivalent.congr_right Asymptotics.IsEquivalent.refl
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Pi.mul_apply, c, ρ]
  have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hd1.ne', hden.ne', hpi_ne]

end ParityAndDyck

end Papers.arxiv_2207_06685

end
