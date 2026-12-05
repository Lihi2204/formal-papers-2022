module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyang Xiong, Fangshuo Liao, Anastasios
   Kyrillidis, "Strong Lottery Ticket Hypothesis with $\varepsilon$--perturbation",
   arXiv:2210.16589 (v1), https://arxiv.org/abs/2210.16589. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Subset Sum with $\varepsilon$-Perturbation and Measure-Preserving Extensions

Formalizes the deterministic and measure-theoretic core of the $\varepsilon$-perturbed subset
sum problem from Section 4 and Appendix A of Xiong, Liao, and Kyrillidis
(`arXiv:2210.16589v1`).

## Main declarations

- `Papers.arxiv_2210_16589.subsetSum`: unperturbed subset sum $\sum_{i=1}^k s_i x_i$.
- `Papers.arxiv_2210_16589.perturbedSubsetSum`: $\varepsilon$-perturbed subset sum
  $\sum_{i=1}^k s_i (x_i + y_i)$.
- `Papers.arxiv_2210_16589.HasSubsetApprox`,
  `Papers.arxiv_2210_16589.HasPerturbedSubsetApprox`: unperturbed and $\varepsilon$-perturbed
  $\eta$-approximability predicates.
- `Papers.arxiv_2210_16589.perturbedSubsetSumOpt`,
  `Papers.arxiv_2210_16589.exists_perturbedSubsetSum_eq_opt`: minimum approximation error and
  its attainment on $s \in \{0, 1\}^k$, $y \in [-\varepsilon, \varepsilon]^k$.
- `Papers.arxiv_2210_16589.feasibleSet`: the $(k, \eta)$-feasible set
  $\mathcal{F}_{k,\eta} \subseteq [-1/2, 1/2]$.
- `Papers.arxiv_2210_16589.IsEpsExtensionOnIcc`,
  `Papers.arxiv_2210_16589.IsEpsExtension`: $\varepsilon$-extension predicates
  $\Xi_\varepsilon(I)$ and $\Xi_\varepsilon(\mathcal{F})$.
- `Papers.arxiv_2210_16589.exists_isEpsExtension`,
  `Papers.arxiv_2210_16589.canonicalEpsExtension`: existence and constructive measurable
  realization of $\varepsilon$-extensions.
- `Papers.arxiv_2210_16589.approxInd`, `Papers.arxiv_2210_16589.lowerInd`,
  `Papers.arxiv_2210_16589.coveredFraction`: indicator functions $f_{k,\eta}$, lower-bound
  indicators $\hat{f}_k$, and covered Lebesgue fraction $\tilde{p}_k$.
- `Papers.arxiv_2210_16589.lowerInd_le_approxInd`: pointwise lower bound
  $\hat{f}_k(z) \le f_{k,\eta}(z)$.
- `Papers.arxiv_2210_16589.coveredFraction_succ_le`: deterministic step growth bound
  $\tilde{p}_{k+1} \le \min\{1, 2 \tilde{p}_k + \varepsilon\}$.
- `Papers.arxiv_2210_16589.forall_hasPerturbedSubsetApprox_two_mul_of_coveredFraction`:
  conversion of $\tilde{p}_m \ge 1 - \eta$ into uniform $2\eta$-approximability on $[-1/2, 1/2]$.

## Source correspondence

- `sample_paper.tex`, Section 4, Appendix A Definitions 1–2 (L627–654), Appendix A Lemma 2
  (`\label{eps_extend}`, L655–665), Appendix A Lemma 3 (L666–692), and Appendix A step-growth and
  $2\eta$-coverage bounds (L693–705, L881).

## Formalization Notes

See `README.md#formalization-notes` (Item 2) and
`Papers/arxiv_2210_16589/ErrataSubsetSum.lean` for the repaired tracked lower-bound support
in `lowerFeasibleIntervals` / `lowerInd`.
-/

open MeasureTheory Set

@[expose] public section

namespace Papers.arxiv_2210_16589

/-! ### Subset sum and perturbed subset sum -/

section SubsetSumDefs

/-- Unperturbed subset sum $\sum_{i=1}^k s_i x_i$ for a Boolean selection vector `s`. -/
def subsetSum {k : ℕ} (x : Fin k → ℝ) (s : Fin k → Bool) : ℝ :=
  ∑ i : Fin k, if s i then x i else 0

/-- Perturbed subset sum $\sum_{i=1}^k s_i (x_i + y_i)$ for selection `s` and perturbation `y`. -/
def perturbedSubsetSum {k : ℕ} (x y : Fin k → ℝ) (s : Fin k → Bool) : ℝ :=
  ∑ i : Fin k, if s i then x i + y i else 0

/-- `HasSubsetApprox x η z` holds if `z` lies within `η` of some unperturbed subset sum of `x`. -/
def HasSubsetApprox {k : ℕ} (x : Fin k → ℝ) (η z : ℝ) : Prop :=
  ∃ s : Fin k → Bool, |subsetSum x s - z| ≤ η

/-- `HasPerturbedSubsetApprox x ε η z` holds if `z` lies within `η` of some `ε`-perturbed
subset sum of `x`. -/
def HasPerturbedSubsetApprox {k : ℕ} (x : Fin k → ℝ) (ε η z : ℝ) : Prop :=
  ∃ s : Fin k → Bool, ∃ y : Fin k → ℝ,
    (∀ i : Fin k, y i ∈ Set.Icc (-ε) ε) ∧ |perturbedSubsetSum x y s - z| ≤ η

/-- Indicator function $f_{k,\eta}(z) \in \{0, 1\}$ for existence of an $\eta$-approximation of
`z` by the first `k` candidates with $\varepsilon$-perturbation. -/
noncomputable def approxInd {k : ℕ} (x : Fin k → ℝ) (ε η z : ℝ) : ℝ :=
  by classical exact if HasPerturbedSubsetApprox x ε η z then 1 else 0

end SubsetSumDefs

section SubsetSumBasic

theorem subsetSum_def {k : ℕ} (x : Fin k → ℝ) (s : Fin k → Bool) :
    subsetSum x s = ∑ i : Fin k, if s i then x i else 0 := rfl

theorem perturbedSubsetSum_def {k : ℕ} (x y : Fin k → ℝ) (s : Fin k → Bool) :
    perturbedSubsetSum x y s = ∑ i : Fin k, if s i then x i + y i else 0 := rfl

theorem hasSubsetApprox_iff {k : ℕ} (x : Fin k → ℝ) (η z : ℝ) :
    HasSubsetApprox x η z ↔ ∃ s : Fin k → Bool, |subsetSum x s - z| ≤ η := Iff.rfl

theorem hasPerturbedSubsetApprox_iff {k : ℕ} (x : Fin k → ℝ) (ε η z : ℝ) :
    HasPerturbedSubsetApprox x ε η z ↔
      ∃ s : Fin k → Bool, ∃ y : Fin k → ℝ,
        (∀ i : Fin k, y i ∈ Set.Icc (-ε) ε) ∧ |perturbedSubsetSum x y s - z| ≤ η := Iff.rfl

@[simp]
theorem subsetSum_zero (x : Fin 0 → ℝ) (s : Fin 0 → Bool) : subsetSum x s = 0 := by
  simp [subsetSum]

@[simp]
theorem perturbedSubsetSum_zero (x y : Fin 0 → ℝ) (s : Fin 0 → Bool) :
    perturbedSubsetSum x y s = 0 := by
  simp [perturbedSubsetSum]

theorem subsetSum_snoc {k : ℕ} (x : Fin (k + 1) → ℝ) (s : Fin (k + 1) → Bool) :
    subsetSum x s =
      subsetSum (Fin.init x) (Fin.init s) + if s (Fin.last k) then x (Fin.last k) else 0 := by
  simp only [subsetSum, Fin.sum_univ_castSucc]
  rfl

theorem perturbedSubsetSum_snoc {k : ℕ} (x y : Fin (k + 1) → ℝ) (s : Fin (k + 1) → Bool) :
    perturbedSubsetSum x y s =
      perturbedSubsetSum (Fin.init x) (Fin.init y) (Fin.init s) +
        if s (Fin.last k) then x (Fin.last k) + y (Fin.last k) else 0 := by
  simp only [perturbedSubsetSum, Fin.sum_univ_castSucc]
  rfl

theorem hasSubsetApprox_zero_iff (x : Fin 0 → ℝ) (η z : ℝ) :
    HasSubsetApprox x η z ↔ |z| ≤ η := by
  simp [HasSubsetApprox]

theorem hasPerturbedSubsetApprox_zero_iff (x : Fin 0 → ℝ) (ε η z : ℝ) :
    HasPerturbedSubsetApprox x ε η z ↔ |z| ≤ η := by
  simp [HasPerturbedSubsetApprox]

theorem hasPerturbedSubsetApprox_of_hasSubsetApprox {k : ℕ} {x : Fin k → ℝ} {ε η z : ℝ}
    (hε : 0 ≤ ε) (h : HasSubsetApprox x η z) : HasPerturbedSubsetApprox x ε η z := by
  rcases h with ⟨s, hs⟩
  refine ⟨s, 0, fun _ => ⟨neg_nonpos.mpr hε, hε⟩, ?_⟩
  simpa [perturbedSubsetSum, subsetSum] using hs

theorem hasPerturbedSubsetApprox_mono_eta {k : ℕ} {x : Fin k → ℝ} {ε η₁ η₂ z : ℝ}
    (hη : η₁ ≤ η₂) (h : HasPerturbedSubsetApprox x ε η₁ z) :
    HasPerturbedSubsetApprox x ε η₂ z := by
  rcases h with ⟨s, y, hy, hle⟩
  exact ⟨s, y, hy, hle.trans hη⟩

theorem hasPerturbedSubsetApprox_add_eps_of_hasSubsetApprox {k : ℕ} {x : Fin k → ℝ}
    {ε η z w : ℝ} (hε : 0 ≤ ε) (hw : |w - z| ≤ ε) (h : HasSubsetApprox x η w) :
    HasPerturbedSubsetApprox x ε (η + ε) z := by
  rcases h with ⟨s, hs⟩
  refine ⟨s, 0, fun _ => ⟨neg_nonpos.mpr hε, hε⟩, ?_⟩
  have hsub : subsetSum x s - z = (subsetSum x s - w) + (w - z) := by ring
  calc
    |perturbedSubsetSum x 0 s - z| = |subsetSum x s - z| := by
      simp [perturbedSubsetSum, subsetSum]
    _ ≤ |subsetSum x s - w| + |w - z| := by rw [hsub]; exact abs_add_le _ _
    _ ≤ η + ε := add_le_add hs hw

/-- Recurrence for `HasPerturbedSubsetApprox` when appending candidate `x (Fin.last k)`. -/
theorem hasPerturbedSubsetApprox_snoc_iff {k : ℕ} (x : Fin (k + 1) → ℝ)
    {ε η z : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    HasPerturbedSubsetApprox x ε η z ↔
      HasPerturbedSubsetApprox (Fin.init x) ε η z ∨
        HasPerturbedSubsetApprox (Fin.init x) ε (η + ε) (z - x (Fin.last k)) := by
  constructor
  · rintro ⟨s, y, hy, hle⟩
    rw [perturbedSubsetSum_snoc] at hle
    cases hs : s (Fin.last k)
    · left
      refine ⟨Fin.init s, Fin.init y, fun i => hy i.castSucc, ?_⟩
      simpa [hs] using hle
    · right
      refine ⟨Fin.init s, Fin.init y, fun i => hy i.castSucc, ?_⟩
      have hy_last : |y (Fin.last k)| ≤ ε := abs_le.mpr (hy (Fin.last k))
      have htri : |perturbedSubsetSum (Fin.init x) (Fin.init y) (Fin.init s) -
          (z - x (Fin.last k))| ≤
          |perturbedSubsetSum (Fin.init x) (Fin.init y) (Fin.init s) +
            (x (Fin.last k) + y (Fin.last k)) - z| + |y (Fin.last k)| := by
        have hid : perturbedSubsetSum (Fin.init x) (Fin.init y) (Fin.init s) -
            (z - x (Fin.last k)) =
            (perturbedSubsetSum (Fin.init x) (Fin.init y) (Fin.init s) +
              (x (Fin.last k) + y (Fin.last k)) - z) - y (Fin.last k) := by ring
        rw [hid]
        exact abs_sub _ _
      simp only [hs, ↓reduceIte] at hle
      exact htri.trans (add_le_add hle hy_last)
  · rintro (⟨s', y', hy', hle⟩ | ⟨s', y', hy', hle⟩)
    · refine ⟨Fin.snoc s' false, Fin.snoc y' 0, ?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last => simp [hε]
        | cast i => simpa using hy' i
      · rw [perturbedSubsetSum_snoc]
        simpa [Fin.init_snoc] using hle
    · set d := perturbedSubsetSum (Fin.init x) y' s' - (z - x (Fin.last k))
      set yLast : ℝ := max (-ε) (min ε (-d))
      have hyLast_mem : yLast ∈ Set.Icc (-ε) ε :=
        ⟨le_max_left _ _, max_le (neg_le_self hε) (min_le_left _ _)⟩
      have hd_abs : -η - ε ≤ d ∧ d ≤ η + ε := by
        have habs := abs_le.mp hle
        exact ⟨by linarith, by linarith⟩
      have hd_add : |d + yLast| ≤ η := by
        have h1 : d + yLast ≤ η := by
          rcases le_total (-d) ε with hle1 | hle1
          · have hmin : min ε (-d) = -d := min_eq_right hle1
            rcases le_total (-ε) (-d) with hle2 | hle2
            · have hmax : yLast = -d := by simp [yLast, hmin, hle2]
              rw [hmax, add_neg_cancel]
              exact hη
            · have hmax : yLast = -ε := by simp [yLast, hmin, hle2]
              rw [hmax]
              linarith
          · have hmin : min ε (-d) = ε := min_eq_left hle1
            have hmax : yLast = ε := by simp [yLast, hmin, neg_le_self hε]
            rw [hmax]
            linarith
        have h2 : -(d + yLast) ≤ η := by
          rcases le_total (-ε) (min ε (-d)) with hle1 | hle1
          · have hmax : yLast = min ε (-d) := max_eq_right hle1
            rcases le_total ε (-d) with hle2 | hle2
            · rw [hmax, min_eq_left hle2]
              linarith
            · rw [hmax, min_eq_right hle2]
              linarith
          · have hmax : yLast = -ε := max_eq_left hle1
            rw [hmax]
            rcases min_le_iff.mp hle1 with hε_neg | hd_neg
            · have hε0 : ε = 0 := by linarith
              linarith
            · linarith
        exact abs_le.mpr ⟨by linarith, h1⟩
      refine ⟨Fin.snoc s' true, Fin.snoc y' yLast, ?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last => simpa using hyLast_mem
        | cast i => simpa using hy' i
      · rw [perturbedSubsetSum_snoc]
        simp only [Fin.init_snoc, Fin.snoc_last, ↓reduceIte]
        have hid : perturbedSubsetSum (Fin.init x) y' s' + (x (Fin.last k) + yLast) - z =
            d + yLast := by simp [d]; ring
        rw [hid]
        exact hd_add

/-- Minimum $\varepsilon$-perturbed subset-sum approximation error
$\eta^\star = \min_{s \in \{0,1\}^k, y \in [-\varepsilon,\varepsilon]^k}
\left|\sum_{i=1}^k s_i(x_i + y_i) - z\right|$. -/
noncomputable def perturbedSubsetSumOpt {k : ℕ} (x : Fin k → ℝ) (ε z : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ s : Fin k → Bool, ∃ y : Fin k → ℝ,
    (∀ i : Fin k, y i ∈ Set.Icc (-ε) ε) ∧ r = |perturbedSubsetSum x y s - z|}

/-- Attainment of `perturbedSubsetSumOpt` on the compact feasible set. -/
theorem exists_perturbedSubsetSum_eq_opt {k : ℕ} (x : Fin k → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (z : ℝ) :
    ∃ s : Fin k → Bool, ∃ y : Fin k → ℝ,
      (∀ i : Fin k, y i ∈ Set.Icc (-ε) ε) ∧
        |perturbedSubsetSum x y s - z| = perturbedSubsetSumOpt x ε z := by
  let S : Set ((Fin k → Bool) × (Fin k → ℝ)) :=
    {p | ∀ i : Fin k, p.2 i ∈ Set.Icc (-ε) ε}
  have hS_eq : S = Set.univ ×ˢ Set.pi Set.univ fun _ : Fin k => Set.Icc (-ε) ε := by
    ext ⟨s, y⟩
    simp only [S, mem_ofPred_eq, mem_prod, mem_univ, mem_pi, true_and, true_implies]
  have hS_comp : IsCompact S := by
    rw [hS_eq]
    exact isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hS_ne : S.Nonempty := ⟨⟨fun _ => false, 0⟩, fun _ => ⟨neg_nonpos.mpr hε, hε⟩⟩
  let obj : (Fin k → Bool) × (Fin k → ℝ) → ℝ := fun p => |perturbedSubsetSum x p.2 p.1 - z|
  have hobj_cont : Continuous obj := by
    refine continuous_abs.comp (Continuous.sub ?_ continuous_const)
    unfold perturbedSubsetSum
    have hsum : ∀ T : Finset (Fin k),
        Continuous (fun p : (Fin k → Bool) × (Fin k → ℝ) =>
          ∑ i ∈ T, if p.1 i then x i + p.2 i else 0) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hterm : Continuous (fun p : (Fin k → Bool) × (Fin k → ℝ) =>
            if p.1 a then x a + p.2 a else 0) := by
          have heq : (fun p : (Fin k → Bool) × (Fin k → ℝ) =>
              if p.1 a then x a + p.2 a else 0) =
              fun p => (if p.1 a then (1 : ℝ) else 0) * (x a + p.2 a) := by
            ext p; cases p.1 a <;> simp
          have hfst : Continuous (fun p : (Fin k → Bool) × (Fin k → ℝ) => p.1 a) :=
            (continuous_apply a).comp continuous_fst
          have hsnd : Continuous (fun p : (Fin k → Bool) × (Fin k → ℝ) => p.2 a) :=
            (continuous_apply a).comp continuous_snd
          have h1 : Continuous (fun p : (Fin k → Bool) × (Fin k → ℝ) =>
              if p.1 a then (1 : ℝ) else 0) :=
            (continuous_of_discreteTopology
              (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp hfst
          have h2 : Continuous (fun p : (Fin k → Bool) × (Fin k → ℝ) => x a + p.2 a) :=
            continuous_const.add hsnd
          rw [heq]
          exact h1.mul h2
        exact hterm.add ih
    exact hsum Finset.univ
  obtain ⟨⟨s, y⟩, hmem, hmin⟩ := hS_comp.exists_isMinOn hS_ne hobj_cont.continuousOn
  refine ⟨s, y, hmem, le_antisymm ?_ ?_⟩
  · apply le_csInf
    · exact ⟨obj ⟨s, y⟩, s, y, hmem, rfl⟩
    · rintro r ⟨s', y', hy', rfl⟩
      exact hmin (show (s', y') ∈ S from hy')
  · exact csInf_le ⟨0, by rintro r ⟨s', y', _, rfl⟩; exact abs_nonneg _⟩ ⟨s, y, hmem, rfl⟩

theorem approxInd_eq_one_iff {k : ℕ} (x : Fin k → ℝ) (ε η z : ℝ) :
    approxInd x ε η z = 1 ↔ HasPerturbedSubsetApprox x ε η z := by
  classical
  simp [approxInd]

theorem approxInd_eq_zero_iff {k : ℕ} (x : Fin k → ℝ) (ε η z : ℝ) :
    approxInd x ε η z = 0 ↔ ¬HasPerturbedSubsetApprox x ε η z := by
  classical
  simp [approxInd]

theorem approxInd_nonneg {k : ℕ} (x : Fin k → ℝ) (ε η z : ℝ) : 0 ≤ approxInd x ε η z := by
  classical
  unfold approxInd
  split_ifs <;> norm_num

theorem approxInd_le_one {k : ℕ} (x : Fin k → ℝ) (ε η z : ℝ) : approxInd x ε η z ≤ 1 := by
  classical
  unfold approxInd
  split_ifs <;> norm_num

theorem approxInd_snoc_eq {k : ℕ} (x : Fin (k + 1) → ℝ)
    {ε η z : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    approxInd x ε η z =
      approxInd (Fin.init x) ε η z +
        (1 - approxInd (Fin.init x) ε η z) *
          approxInd (Fin.init x) ε (η + ε) (z - x (Fin.last k)) := by
  classical
  have hiff := hasPerturbedSubsetApprox_snoc_iff x (η := η) (z := z) hε hη
  by_cases h1 : HasPerturbedSubsetApprox (Fin.init x) ε η z <;>
    by_cases h2 : HasPerturbedSubsetApprox (Fin.init x) ε (η + ε) (z - x (Fin.last k))
  · have h3 : HasPerturbedSubsetApprox x ε η z := hiff.mpr (Or.inl h1)
    simp [approxInd, h1, h2, h3]
  · have h3 : HasPerturbedSubsetApprox x ε η z := hiff.mpr (Or.inl h1)
    simp [approxInd, h1, h2, h3]
  · have h3 : HasPerturbedSubsetApprox x ε η z := hiff.mpr (Or.inr h2)
    simp [approxInd, h1, h2, h3]
  · have h3 : ¬HasPerturbedSubsetApprox x ε η z := fun h => (hiff.mp h).elim h1 h2
    simp [approxInd, h1, h2, h3]

end SubsetSumBasic

/-! ### Finite unions of closed intervals and $\varepsilon$-extensions -/

section IntervalLists

/-- Finite union of closed intervals `⋃ p ∈ L, Set.Icc p.1 p.2`. -/
def evalIntervals (L : List (ℝ × ℝ)) : Set ℝ :=
  ⋃ p ∈ L, Set.Icc p.1 p.2

/-- Intersection of two interval lists. -/
def interIntervals (L₁ L₂ : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  L₁.flatMap fun p₁ => L₂.map fun p₂ => (max p₁.1 p₂.1, min p₁.2 p₂.2)

/-- Translation of an interval list by `v`. -/
def shiftIntervals (L : List (ℝ × ℝ)) (v : ℝ) : List (ℝ × ℝ) :=
  L.map fun p => (p.1 + v, p.2 + v)

/-- Truncation of an interval list to `(-∞, t]`. -/
def truncateIntervals (L : List (ℝ × ℝ)) (t : ℝ) : List (ℝ × ℝ) :=
  L.map fun p => (p.1, min p.2 t)

/-- Complement in `[-1/2, 1/2]` of the open interiors `(p.1, p.2)` of intervals in `L`. -/
noncomputable def complOpenIntervals (L : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  L.foldl (fun acc p => interIntervals acc [(-1 / 2, p.1), (p.2, 1 / 2)]) [(-1 / 2, 1 / 2)]

/-- $\varepsilon$-fattening of `L` clipped to `[-1/2, 1/2]`. -/
noncomputable def fattenIntervals (L : List (ℝ × ℝ)) (ε : ℝ) : List (ℝ × ℝ) :=
  L.filterMap fun p =>
    if p.1 ≤ p.2 then some (max (-1 / 2) (p.1 - ε), min (1 / 2) (p.2 + ε)) else none

@[simp]
theorem evalIntervals_nil : evalIntervals [] = ∅ := by
  simp [evalIntervals]

@[simp]
theorem evalIntervals_cons (p : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    evalIntervals (p :: L) = Set.Icc p.1 p.2 ∪ evalIntervals L := by
  simp [evalIntervals]

theorem evalIntervals_append (L₁ L₂ : List (ℝ × ℝ)) :
    evalIntervals (L₁ ++ L₂) = evalIntervals L₁ ∪ evalIntervals L₂ := by
  induction L₁ with
  | nil => simp
  | cons p L₁ ih => simp [ih, Set.union_assoc]

theorem measurableSet_evalIntervals (L : List (ℝ × ℝ)) : MeasurableSet (evalIntervals L) := by
  induction L with
  | nil => simp
  | cons p L ih => rw [evalIntervals_cons]; exact measurableSet_Icc.union ih

theorem isCompact_evalIntervals (L : List (ℝ × ℝ)) : IsCompact (evalIntervals L) := by
  induction L with
  | nil => simp
  | cons p L ih => rw [evalIntervals_cons]; exact isCompact_Icc.union ih

theorem evalIntervals_interIntervals (L₁ L₂ : List (ℝ × ℝ)) :
    evalIntervals (interIntervals L₁ L₂) = evalIntervals L₁ ∩ evalIntervals L₂ := by
  ext z
  simp only [evalIntervals, interIntervals, mem_iUnion, List.mem_flatMap, List.mem_map,
    mem_Icc, mem_inter_iff]
  constructor
  · rintro ⟨_, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, hz1, hz2⟩
    exact ⟨⟨p₁, hp₁, le_trans (le_max_left _ _) hz1, le_trans hz2 (min_le_left _ _)⟩,
      ⟨p₂, hp₂, le_trans (le_max_right _ _) hz1, le_trans hz2 (min_le_right _ _)⟩⟩
  · rintro ⟨⟨p₁, hp₁, ha₁, hb₁⟩, ⟨p₂, hp₂, ha₂, hb₂⟩⟩
    exact ⟨_, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, max_le ha₁ ha₂, le_min hb₁ hb₂⟩

theorem evalIntervals_shiftIntervals (L : List (ℝ × ℝ)) (v : ℝ) :
    evalIntervals (shiftIntervals L v) = (· + v) '' evalIntervals L := by
  ext z
  simp only [evalIntervals, shiftIntervals, mem_iUnion, List.mem_map, mem_Icc, mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h1, h2⟩
    exact ⟨z - v, ⟨p, hp, by linarith, by linarith⟩, sub_add_cancel z v⟩
  · rintro ⟨w, ⟨p, hp, h1, h2⟩, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, by linarith, by linarith⟩

theorem evalIntervals_truncateIntervals (L : List (ℝ × ℝ)) (t : ℝ) :
    evalIntervals (truncateIntervals L t) = evalIntervals L ∩ Set.Iic t := by
  ext z
  simp only [evalIntervals, truncateIntervals, mem_iUnion, List.mem_map, mem_Icc,
    mem_inter_iff, mem_Iic]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h1, h2⟩
    exact ⟨⟨p, hp, h1, le_trans h2 (min_le_left _ _)⟩, le_trans h2 (min_le_right _ _)⟩
  · rintro ⟨⟨p, hp, h1, h2⟩, ht⟩
    exact ⟨_, ⟨p, hp, rfl⟩, h1, le_min h2 ht⟩

theorem evalIntervals_complOpenIntervals (L : List (ℝ × ℝ)) :
    evalIntervals (complOpenIntervals L) =
      Set.Icc (-1 / 2 : ℝ) (1 / 2) \ (⋃ p ∈ L, Set.Ioo p.1 p.2) := by
  have hstep : ∀ (acc : List (ℝ × ℝ)) (M : List (ℝ × ℝ)),
      evalIntervals acc ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
      evalIntervals (M.foldl (fun a p => interIntervals a [(-1 / 2, p.1), (p.2, 1 / 2)]) acc) =
        (evalIntervals acc ∩ Set.Icc (-1 / 2 : ℝ) (1 / 2)) \ (⋃ p ∈ M, Set.Ioo p.1 p.2) := by
    intro acc M hacc
    induction M generalizing acc with
    | nil =>
      rw [List.foldl_nil]
      have hempty : (⋃ p ∈ ([] : List (ℝ × ℝ)), Set.Ioo p.1 p.2) = ∅ := by simp
      rw [hempty, sdiff_empty, inter_eq_left.mpr hacc]
    | cons p M ih =>
      have hacc' : evalIntervals (interIntervals acc [(-1 / 2, p.1), (p.2, 1 / 2)]) ⊆
          Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        rw [evalIntervals_interIntervals]
        exact inter_subset_left.trans hacc
      rw [List.foldl_cons, ih _ hacc', evalIntervals_interIntervals]
      ext z
      simp only [evalIntervals_cons, evalIntervals_nil, union_empty, mem_inter_iff,
        mem_union, mem_Icc, mem_sdiff, mem_iUnion, mem_Ioo, not_exists, not_and]
      constructor
      · rintro ⟨⟨⟨hzacc, hpair⟩, hzIcc⟩, hM⟩
        refine ⟨⟨hzacc, hzIcc⟩, ?_⟩
        intro q hq h1 h2
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · rcases hpair with ⟨_, hzp⟩ | ⟨hpz, _⟩ <;> linarith
        · exact hM q hq h1 h2
      · rintro ⟨⟨hzacc, hzIcc⟩, hq⟩
        refine ⟨⟨⟨hzacc, ?_⟩, hzIcc⟩, fun q hqM => hq q (List.mem_cons_of_mem p hqM)⟩
        by_cases hzp : z ≤ p.1
        · exact Or.inl ⟨hzIcc.1, hzp⟩
        · have hpz : p.1 < z := lt_of_not_ge hzp
          have hpz2 : p.2 ≤ z := by
            by_contra hlt
            exact hq p List.mem_cons_self hpz (lt_of_not_ge hlt)
          exact Or.inr ⟨hpz2, hzIcc.2⟩
  rw [complOpenIntervals,
    hstep [(-1 / 2, 1 / 2)] L (fun z hz => by simpa [evalIntervals] using hz)]
  ext z
  simp only [evalIntervals_cons, evalIntervals_nil, union_empty, mem_inter_iff, mem_sdiff,
    mem_iUnion, mem_Ioo, mem_Icc]
  tauto

theorem evalIntervals_fattenIntervals (L : List (ℝ × ℝ)) {ε : ℝ} (hε : 0 ≤ ε) :
    evalIntervals (fattenIntervals L ε) =
      {z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) | ∃ a ∈ evalIntervals L, |z - a| ≤ ε} := by
  ext z
  simp only [evalIntervals, fattenIntervals, mem_iUnion, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨_, ⟨p, hp, hp_le, rfl⟩, h1, h2⟩
    have hzIcc : z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
      ⟨le_trans (le_max_left _ _) h1, le_trans h2 (min_le_left _ _)⟩
    have hp1 : p.1 - ε ≤ z := le_trans (le_max_right _ _) h1
    have hp2 : z ≤ p.2 + ε := le_trans h2 (min_le_right _ _)
    refine ⟨hzIcc, ?_⟩
    by_cases hzp1 : z < p.1
    · exact ⟨p.1, ⟨p, hp, le_rfl, hp_le⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · by_cases hp2z : p.2 < z
      · exact ⟨p.2, ⟨p, hp, hp_le, le_rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · exact ⟨z, ⟨p, hp, le_of_not_gt hzp1, le_of_not_gt hp2z⟩, by simpa using hε⟩
  · rintro ⟨hzIcc, a, ⟨p, hp, ha1, ha2⟩, hza⟩
    rw [abs_sub_comm, abs_le] at hza
    refine ⟨_, ⟨p, hp, ha1.trans ha2, rfl⟩, ?_, ?_⟩
    · exact max_le hzIcc.1 (by linarith)
    · exact le_min hzIcc.2 (by linarith)

end IntervalLists

/-! ### Feasible sets and $\varepsilon$-extensions -/

section EpsExtensions

/-- The $(k, \eta)$-feasible set $\mathcal{F}_{k,\eta} \subseteq [-1/2, 1/2]$ of points
$\eta$-approximated by unperturbed subset sums of `x`. -/
def feasibleSet {k : ℕ} (x : Fin k → ℝ) (η : ℝ) : Set ℝ :=
  {z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) | HasSubsetApprox x η z}

/-- `IsEpsExtensionOnIcc ε I S` means $S \in \Xi_\varepsilon(I)$ for a closed interval $I$. -/
def IsEpsExtensionOnIcc (ε : ℝ) (I S : Set ℝ) : Prop :=
  S ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) \ I ∧
    (∀ s ∈ S, ∃ a ∈ I, |s - a| ≤ ε) ∧
    volume S = ENNReal.ofReal (min ε (1 - (volume I).toReal))

/-- `IsEpsExtension ε F S` means $S \in \Xi_\varepsilon(\mathcal{F})$ for $\mathcal{F} \subseteq
[-1/2, 1/2]$. -/
def IsEpsExtension (ε : ℝ) (F S : Set ℝ) : Prop :=
  S ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) \ F ∧
    (∀ s ∈ S, ∃ a ∈ F, |s - a| ≤ ε) ∧
    volume S = ENNReal.ofReal (min ε (1 - (volume F).toReal))

/-- The $\varepsilon$-neighborhood halo of `F` inside `[-1/2, 1/2] \ F`. -/
def epsHalo (ε : ℝ) (F : Set ℝ) : Set ℝ :=
  {z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) \ F | ∃ a ∈ F, |z - a| ≤ ε}

/-- Cumulative Lebesgue measure of `epsHalo ε F ∩ (-∞, t]`. -/
noncomputable def epsHaloCumul (ε : ℝ) (F : Set ℝ) (t : ℝ) : ℝ :=
  (volume (epsHalo ε F ∩ Set.Iic t)).toReal

/-- Canonical threshold time $t^\star \in [-1/2, 1/2]$ truncating `epsHalo ε F` to target
Lebesgue measure $\min\{\varepsilon, 1 - \mu(F)\}$. -/
noncomputable def epsExtensionCutoff (ε : ℝ) (F : Set ℝ) : ℝ :=
  sInf {t : ℝ | t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧
    min ε (1 - (volume F).toReal) ≤ epsHaloCumul ε F t}

/-- Explicit Borel-measurable $\varepsilon$-extension of `F` obtained by truncating `epsHalo ε F`
at `epsExtensionCutoff ε F`. -/
noncomputable def canonicalEpsExtension (ε : ℝ) (F : Set ℝ) : Set ℝ :=
  epsHalo ε F ∩ Set.Iic (epsExtensionCutoff ε F)

theorem epsHalo_def (ε : ℝ) (F : Set ℝ) :
    epsHalo ε F = {z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) \ F | ∃ a ∈ F, |z - a| ≤ ε} := rfl

theorem epsHaloCumul_def (ε : ℝ) (F : Set ℝ) (t : ℝ) :
    epsHaloCumul ε F t = (volume (epsHalo ε F ∩ Set.Iic t)).toReal := rfl

theorem epsExtensionCutoff_def (ε : ℝ) (F : Set ℝ) :
    epsExtensionCutoff ε F =
      sInf {t : ℝ | t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧
        min ε (1 - (volume F).toReal) ≤ epsHaloCumul ε F t} := rfl

theorem canonicalEpsExtension_def (ε : ℝ) (F : Set ℝ) :
    canonicalEpsExtension ε F = epsHalo ε F ∩ Set.Iic (epsExtensionCutoff ε F) := rfl

theorem feasibleSet_eq_iUnion {k : ℕ} (x : Fin k → ℝ) (η : ℝ) :
    feasibleSet x η =
      ⋃ s : Fin k → Bool,
        Set.Icc (-1 / 2 : ℝ) (1 / 2) ∩ Set.Icc (subsetSum x s - η) (subsetSum x s + η) := by
  ext z
  simp only [feasibleSet, HasSubsetApprox, mem_iUnion, mem_inter_iff, mem_Icc]
  constructor
  · rintro ⟨hz, s, hs⟩
    rw [abs_sub_comm, abs_le] at hs
    exact ⟨s, hz, by linarith, by linarith⟩
  · rintro ⟨s, hz, h1, h2⟩
    refine ⟨hz, s, ?_⟩
    rw [abs_sub_comm, abs_le]
    exact ⟨by linarith, by linarith⟩

theorem measurableSet_feasibleSet {k : ℕ} (x : Fin k → ℝ) (η : ℝ) :
    MeasurableSet (feasibleSet x η) := by
  rw [feasibleSet_eq_iUnion]
  exact MeasurableSet.iUnion fun _ => measurableSet_Icc.inter measurableSet_Icc

theorem isCompact_feasibleSet {k : ℕ} (x : Fin k → ℝ) (η : ℝ) :
    IsCompact (feasibleSet x η) := by
  rw [feasibleSet_eq_iUnion]
  exact isCompact_iUnion fun _ => isCompact_Icc.inter isCompact_Icc

theorem zero_mem_feasibleSet {k : ℕ} (x : Fin k → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    (0 : ℝ) ∈ feasibleSet x η := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun _ => false, ?_⟩
  simpa [subsetSum] using hη

theorem feasibleSet_subset_Icc {k : ℕ} (x : Fin k → ℝ) (η : ℝ) :
    feasibleSet x η ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
  fun _ hz => hz.1

theorem volume_feasibleSet_le_one {k : ℕ} (x : Fin k → ℝ) (η : ℝ) :
    volume (feasibleSet x η) ≤ 1 := by
  calc
    volume (feasibleSet x η) ≤ volume (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
      measure_mono (feasibleSet_subset_Icc x η)
    _ = 1 := by rw [Real.volume_Icc]; norm_num

theorem volume_feasibleSet_toReal_le_one {k : ℕ} (x : Fin k → ℝ) (η : ℝ) :
    (volume (feasibleSet x η)).toReal ≤ 1 := by
  have h1 := ENNReal.toReal_mono ENNReal.one_ne_top (volume_feasibleSet_le_one x η)
  simpa using h1

private theorem volume_Icc_neg_half_half :
    volume (Set.Icc (-1 / 2 : ℝ) (1 / 2)) = 1 := by
  rw [Real.volume_Icc]
  norm_num

theorem measurableSet_epsHalo (ε : ℝ) {F : Set ℝ} (hFc : IsCompact F) :
    MeasurableSet (epsHalo ε F) := by
  have heq : {z : ℝ | ∃ a ∈ F, |z - a| ≤ ε} =
      (fun p : ℝ × ℝ => p.1 + p.2) '' (F ×ˢ Set.Icc (-ε) ε) := by
    ext z
    simp only [mem_ofPred_eq, mem_image, mem_prod, mem_Icc, Prod.exists]
    constructor
    · rintro ⟨a, ha, hza⟩
      rw [abs_le] at hza
      exact ⟨a, z - a, ⟨ha, hza.1, hza.2⟩, add_sub_cancel a z⟩
    · rintro ⟨a, d, ⟨ha, h1, h2⟩, rfl⟩
      exact ⟨a, ha, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hcomp : IsCompact {z : ℝ | ∃ a ∈ F, |z - a| ≤ ε} := by
    rw [heq]
    exact (hFc.prod isCompact_Icc).image continuous_add
  exact (measurableSet_Icc.diff hFc.measurableSet).inter hcomp.measurableSet

private theorem epsHalo_subset_Icc_diff (ε : ℝ) (F : Set ℝ) :
    epsHalo ε F ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) \ F :=
  fun _ hz => hz.1

private theorem epsHalo_subset_Icc (ε : ℝ) (F : Set ℝ) :
    epsHalo ε F ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
  fun _ hz => hz.1.1

private theorem volume_epsHalo_ne_top (ε : ℝ) (F : Set ℝ) :
    volume (epsHalo ε F) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (epsHalo_subset_Icc ε F))
  rw [volume_Icc_neg_half_half]
  exact ENNReal.one_ne_top

theorem target_le_volume_epsHalo {ε : ℝ} (hε : 0 ≤ ε) {F : Set ℝ}
    (hF_sub : F ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (hFc : IsCompact F) (hF_ne : F.Nonempty) :
    min ε (1 - (volume F).toReal) ≤ (volume (epsHalo ε F)).toReal := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · exact (min_le_left _ _).trans ENNReal.toReal_nonneg
  by_cases hcov : Set.Icc (-1 / 2 : ℝ) (1 / 2) \ F ⊆ epsHalo ε F
  · have heq : epsHalo ε F = Set.Icc (-1 / 2 : ℝ) (1 / 2) \ F :=
      Subset.antisymm (epsHalo_subset_Icc_diff ε F) hcov
    have hF_ne_top : volume F ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono hF_sub)
      rw [volume_Icc_neg_half_half]
      exact ENNReal.one_ne_top
    have hvol : volume (epsHalo ε F) = 1 - volume F := by
      rw [heq, measure_sdiff hF_sub hFc.measurableSet.nullMeasurableSet hF_ne_top,
        volume_Icc_neg_half_half]
    have htoReal : (volume (epsHalo ε F)).toReal = 1 - (volume F).toReal := by
      have hle1 : volume F ≤ 1 := by
        rw [← volume_Icc_neg_half_half]
        exact measure_mono hF_sub
      rw [hvol, ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one]
    rw [htoReal]
    exact min_le_right _ _
  · rw [not_subset] at hcov
    rcases hcov with ⟨x₀, hx₀_diff, hx₀_not⟩
    have hx₀_far : ∀ a ∈ F, ε < |x₀ - a| := by
      intro a ha
      by_contra hle
      exact hx₀_not ⟨hx₀_diff, a, ha, not_lt.mp hle⟩
    have hcont : ContinuousOn (fun a : ℝ => |x₀ - a|) F :=
      (continuous_const.sub continuous_id).abs.continuousOn
    obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := hFc.exists_isMinOn hF_ne hcont
    have ha₀_sub : a₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := hF_sub ha₀_mem
    have hdist_pos : ε < |x₀ - a₀| := hx₀_far a₀ ha₀_mem
    have hsub_eps : ε ≤ (volume (epsHalo ε F)).toReal := by
      have hne : x₀ ≠ a₀ := fun h => (h ▸ hx₀_diff.2) ha₀_mem
      rcases lt_or_gt_of_ne hne with hx_lt | hx_gt
      · have hx_le : x₀ ≤ a₀ - ε := by
          rw [abs_of_neg (sub_neg.mpr hx_lt)] at hdist_pos
          linarith
        have hIco_sub : Set.Ico (a₀ - ε) a₀ ⊆ epsHalo ε F := by
          intro z hz
          refine ⟨⟨⟨by linarith [hx₀_diff.1.1, hz.1], by linarith [ha₀_sub.2, hz.2]⟩, ?_⟩,
            a₀, ha₀_mem, abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
          intro hzF
          have hmin_z : |x₀ - a₀| ≤ |x₀ - z| := ha₀_min hzF
          have h1 : |x₀ - a₀| = -(x₀ - a₀) := abs_of_neg (sub_neg.mpr hx_lt)
          have h2 : |x₀ - z| = -(x₀ - z) := abs_of_neg (sub_neg.mpr (by linarith [hx_le, hz.1]))
          rw [h1, h2] at hmin_z
          linarith [hz.2]
        have hvol_le : ENNReal.ofReal ε ≤ volume (epsHalo ε F) := by
          calc
            ENNReal.ofReal ε = volume (Set.Ico (a₀ - ε) a₀) := by
              rw [Real.volume_Ico]; ring_nf
            _ ≤ volume (epsHalo ε F) := measure_mono hIco_sub
        calc
          ε = (ENNReal.ofReal ε).toReal := (ENNReal.toReal_ofReal hε_pos.le).symm
          _ ≤ (volume (epsHalo ε F)).toReal :=
            ENNReal.toReal_mono (volume_epsHalo_ne_top ε F) hvol_le
      · have hx_ge : a₀ + ε ≤ x₀ := by
          rw [abs_of_pos (sub_pos.mpr hx_gt)] at hdist_pos
          linarith
        have hIoc_sub : Set.Ioc a₀ (a₀ + ε) ⊆ epsHalo ε F := by
          intro z hz
          refine ⟨⟨⟨by linarith [ha₀_sub.1, hz.1], by linarith [hx₀_diff.1.2, hz.2]⟩, ?_⟩,
            a₀, ha₀_mem, abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
          intro hzF
          have hmin_z : |x₀ - a₀| ≤ |x₀ - z| := ha₀_min hzF
          have h1 : |x₀ - a₀| = x₀ - a₀ := abs_of_pos (sub_pos.mpr hx_gt)
          have h2 : |x₀ - z| = x₀ - z := abs_of_pos (sub_pos.mpr (by linarith [hz.2, hx_ge]))
          rw [h1, h2] at hmin_z
          linarith [hz.1]
        have hvol_le : ENNReal.ofReal ε ≤ volume (epsHalo ε F) := by
          calc
            ENNReal.ofReal ε = volume (Set.Ioc a₀ (a₀ + ε)) := by
              rw [Real.volume_Ioc]; ring_nf
            _ ≤ volume (epsHalo ε F) := measure_mono hIoc_sub
        calc
          ε = (ENNReal.ofReal ε).toReal := (ENNReal.toReal_ofReal hε_pos.le).symm
          _ ≤ (volume (epsHalo ε F)).toReal :=
            ENNReal.toReal_mono (volume_epsHalo_ne_top ε F) hvol_le
    exact (min_le_left _ _).trans hsub_eps

private theorem volume_epsHalo_inter_Iic_ne_top (ε : ℝ) (F : Set ℝ) (t : ℝ) :
    volume (epsHalo ε F ∩ Set.Iic t) ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_epsHalo_ne_top ε F) (measure_mono inter_subset_left)

theorem epsHaloCumul_mono (ε : ℝ) (F : Set ℝ) : Monotone (epsHaloCumul ε F) := by
  intro s t hst
  exact ENNReal.toReal_mono (volume_epsHalo_inter_Iic_ne_top ε F t)
    (measure_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr hst)))

theorem epsHaloCumul_continuous (ε : ℝ) (F : Set ℝ) : Continuous (epsHaloCumul ε F) := by
  refine Metric.continuous_iff.mpr fun t δ hδ => ⟨δ, hδ, fun s hst => ?_⟩
  rw [Real.dist_eq] at hst ⊢
  have hle : ∀ a b : ℝ, a ≤ b → epsHaloCumul ε F b - epsHaloCumul ε F a ≤ b - a := by
    intro a b hab
    have hdiff : (epsHalo ε F ∩ Set.Iic b) \ (epsHalo ε F ∩ Set.Iic a) ⊆ Set.Ioc a b := by
      intro z ⟨⟨_, hzb⟩, hnot⟩
      refine ⟨lt_of_not_ge fun hza => hnot ⟨‹_›, hza⟩, hzb⟩
    have hsub_union : epsHalo ε F ∩ Set.Iic b ⊆
        (epsHalo ε F ∩ Set.Iic a) ∪ ((epsHalo ε F ∩ Set.Iic b) \ (epsHalo ε F ∩ Set.Iic a)) :=
      fun z hz => by by_cases hza : z ∈ epsHalo ε F ∩ Set.Iic a <;> simp [hz, hza]
    have hvol : volume (epsHalo ε F ∩ Set.Iic b) ≤
        volume (epsHalo ε F ∩ Set.Iic a) + ENNReal.ofReal (b - a) := by
      calc
        volume (epsHalo ε F ∩ Set.Iic b)
            ≤ volume ((epsHalo ε F ∩ Set.Iic a) ∪
                ((epsHalo ε F ∩ Set.Iic b) \ (epsHalo ε F ∩ Set.Iic a))) :=
          measure_mono hsub_union
        _ ≤ volume (epsHalo ε F ∩ Set.Iic a) +
            volume ((epsHalo ε F ∩ Set.Iic b) \ (epsHalo ε F ∩ Set.Iic a)) :=
          measure_union_le _ _
        _ ≤ volume (epsHalo ε F ∩ Set.Iic a) + volume (Set.Ioc a b) :=
          add_le_add le_rfl (measure_mono hdiff)
        _ = volume (epsHalo ε F ∩ Set.Iic a) + ENNReal.ofReal (b - a) := by
          rw [Real.volume_Ioc]
    have htoReal : epsHaloCumul ε F b ≤ epsHaloCumul ε F a + (b - a) := by
      calc
        epsHaloCumul ε F b
            ≤ (volume (epsHalo ε F ∩ Set.Iic a) + ENNReal.ofReal (b - a)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
            ⟨volume_epsHalo_inter_Iic_ne_top ε F a, ENNReal.ofReal_ne_top⟩) hvol
        _ = epsHaloCumul ε F a + (b - a) := by
          rw [ENNReal.toReal_add (volume_epsHalo_inter_Iic_ne_top ε F a) ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
          rfl
    linarith
  rcases le_total s t with hle_st | hle_ts
  · have h1 := hle s t hle_st
    have h2 := epsHaloCumul_mono ε F hle_st
    rw [abs_of_nonpos (sub_nonpos.mpr hle_st)] at hst
    rw [abs_of_nonpos (sub_nonpos.mpr h2)]
    linarith
  · have h1 := hle t s hle_ts
    have h2 := epsHaloCumul_mono ε F hle_ts
    rw [abs_of_nonneg (sub_nonneg.mpr hle_ts)] at hst
    rw [abs_of_nonneg (sub_nonneg.mpr h2)]
    linarith

theorem epsHaloCumul_neg_half (ε : ℝ) (F : Set ℝ) :
    epsHaloCumul ε F (-1 / 2) = 0 := by
  have hsub : epsHalo ε F ∩ Set.Iic (-1 / 2 : ℝ) ⊆ {-1 / 2} := by
    intro z ⟨hz1, hz2⟩
    exact mem_singleton_iff.mpr (le_antisymm hz2 hz1.1.1.1)
  have hvol : volume (epsHalo ε F ∩ Set.Iic (-1 / 2 : ℝ)) = 0 :=
    measure_mono_null hsub Real.volume_singleton
  simp [epsHaloCumul, hvol]

theorem epsHaloCumul_half (ε : ℝ) (F : Set ℝ) :
    epsHaloCumul ε F (1 / 2) = (volume (epsHalo ε F)).toReal := by
  have heq : epsHalo ε F ∩ Set.Iic (1 / 2 : ℝ) = epsHalo ε F :=
    inter_eq_left.mpr fun _ hz => hz.1.1.2
  rw [epsHaloCumul, heq]

theorem epsHaloCumul_cutoff_eq {ε : ℝ} (hε : 0 ≤ ε) {F : Set ℝ}
    (hF_sub : F ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (hFc : IsCompact F) (hF_ne : F.Nonempty) :
    epsHaloCumul ε F (epsExtensionCutoff ε F) = min ε (1 - (volume F).toReal) := by
  set m : ℝ := min ε (1 - (volume F).toReal)
  have hm_nonneg : 0 ≤ m := by
    refine le_min hε (sub_nonneg.mpr ?_)
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono hF_sub).trans volume_Icc_neg_half_half.le)
    simpa using h1
  have hm_le : m ≤ epsHaloCumul ε F (1 / 2) := by
    rw [epsHaloCumul_half]
    exact target_le_volume_epsHalo hε hF_sub hFc hF_ne
  let S : Set ℝ := {t : ℝ | t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ m ≤ epsHaloCumul ε F t}
  have hS_ne : S.Nonempty := ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hm_le⟩
  have hS_bdd : BddBelow S := ⟨-1 / 2, fun _ ht => ht.1.1⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le continuous_const (epsHaloCumul_continuous ε F))
  have hcut_mem : epsExtensionCutoff ε F ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  refine le_antisymm ?_ hcut_mem.2
  rcases hm_nonneg.eq_or_lt with hm0 | hm_pos
  · have hmem0 : (-1 / 2 : ℝ) ∈ S := by
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      rw [← hm0, epsHaloCumul_neg_half]
    have hle0 : epsExtensionCutoff ε F ≤ -1 / 2 := csInf_le hS_bdd hmem0
    have heq0 : epsExtensionCutoff ε F = -1 / 2 := le_antisymm hle0 hcut_mem.1.1
    rw [heq0, epsHaloCumul_neg_half, ← hm0]
  · have hgt : -1 / 2 < epsExtensionCutoff ε F := by
      refine lt_of_le_of_ne hcut_mem.1.1 fun heq => ?_
      have h2 := hcut_mem.2
      rw [← heq, epsHaloCumul_neg_half] at h2
      linarith
    have hlt_seq : ∀ n : ℕ,
        epsHaloCumul ε F (max (-1 / 2) (epsExtensionCutoff ε F - 1 / ((n : ℝ) + 1))) ≤ m := by
      intro n
      set u := max (-1 / 2) (epsExtensionCutoff ε F - 1 / ((n : ℝ) + 1))
      have hu_lt : u < epsExtensionCutoff ε F :=
        max_lt hgt (sub_lt_self _ (by positivity))
      have hu_not : u ∉ S := notMem_of_lt_csInf hu_lt hS_bdd
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hu_Icc : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
        ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hcut_mem.1.2, hpos])⟩
      exact le_of_not_ge fun hge => hu_not ⟨hu_Icc, hge⟩
    have htend : Filter.Tendsto
        (fun n : ℕ => epsHaloCumul ε F (max (-1 / 2) (epsExtensionCutoff ε F - 1 / ((n : ℝ) + 1))))
        Filter.atTop (nhds (epsHaloCumul ε F (epsExtensionCutoff ε F))) := by
      refine (epsHaloCumul_continuous ε F).continuousAt.tendsto.comp ?_
      have hsub : Filter.Tendsto (fun n : ℕ => epsExtensionCutoff ε F - 1 / ((n : ℝ) + 1))
          Filter.atTop (nhds (epsExtensionCutoff ε F - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at hsub
      exact (tendsto_const_nhds.max hsub).trans_eq (congrArg nhds (max_eq_right hgt.le))
    exact le_of_tendsto htend (Filter.Eventually.of_forall hlt_seq)

/-- `canonicalEpsExtension ε F` is a valid `ε`-extension of `F`. -/
theorem canonicalEpsExtension_isEpsExtension {ε : ℝ} (hε : 0 ≤ ε) {F : Set ℝ}
    (hF_sub : F ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (hFc : IsCompact F) (hF_ne : F.Nonempty) :
    IsEpsExtension ε F (canonicalEpsExtension ε F) := by
  refine ⟨fun _ hz => hz.1.1, fun s hs => hs.1.2, ?_⟩
  have hcum := epsHaloCumul_cutoff_eq hε hF_sub hFc hF_ne
  dsimp only [epsHaloCumul] at hcum
  have hne_top : volume (epsHalo ε F ∩ Set.Iic (epsExtensionCutoff ε F)) ≠ ⊤ :=
    volume_epsHalo_inter_Iic_ne_top ε F (epsExtensionCutoff ε F)
  have hm_nonneg : 0 ≤ min ε (1 - (volume F).toReal) := by
    refine le_min hε (sub_nonneg.mpr ?_)
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono hF_sub).trans volume_Icc_neg_half_half.le)
    simpa using h1
  dsimp only [canonicalEpsExtension]
  rw [← hcum, ENNReal.ofReal_toReal hne_top]

/-- Existence of a measurable $\varepsilon$-extension for any nonempty compact subset
$\mathcal{F} \subseteq [-1/2, 1/2]$. -/
theorem exists_isEpsExtension {ε : ℝ} (hε : 0 ≤ ε) {F : Set ℝ}
    (hF_sub : F ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (hFc : IsCompact F) (hF_ne : F.Nonempty) :
    ∃ S : Set ℝ, MeasurableSet S ∧ IsEpsExtension ε F S :=
  ⟨canonicalEpsExtension ε F,
    (measurableSet_epsHalo ε hFc).inter measurableSet_Iic,
    canonicalEpsExtension_isEpsExtension hε hF_sub hFc hF_ne⟩

end EpsExtensions

/-! ### Constructive interval-list $\varepsilon$-extension and lower-bound recurrence -/

section LowerBoundRecurrence

/-- Explicit closed-interval cover of `epsHalo ε (evalIntervals L) ∩ (-∞, t]`. -/
noncomputable def canonicalExtIntervals (ε : ℝ) (L : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  truncateIntervals
    (interIntervals (complOpenIntervals L) (fattenIntervals L ε))
    (epsExtensionCutoff ε (evalIntervals L))

/-- Explicit measurable $\varepsilon$-extension associated with interval list `L`. -/
noncomputable def intervalListExtension (ε : ℝ) (L : List (ℝ × ℝ)) : Set ℝ :=
  evalIntervals (canonicalExtIntervals ε L) \ evalIntervals L

/-- Recursive interval list $\hat{\mathcal{F}}_k(x)$ for the lower-bound indicator $\hat{f}_k$. -/
noncomputable def lowerFeasibleIntervals (ε η : ℝ) : (k : ℕ) → (Fin k → ℝ) → List (ℝ × ℝ)
  | 0, _ => [(-min (1 / 2) η, min (1 / 2) η)]
  | k + 1, x =>
      let prev := lowerFeasibleIntervals ε η k (Fin.init x)
      let ext := canonicalExtIntervals ε prev
      prev ++ interIntervals [(-1 / 2, 1 / 2)] (shiftIntervals (prev ++ ext) (x (Fin.last k)))

/-- Lower-bound indicator function $\hat{f}_k(z) \in \{0, 1\}$. -/
noncomputable def lowerInd {k : ℕ} (x : Fin k → ℝ) (ε η z : ℝ) : ℝ :=
  by classical exact if z ∈ evalIntervals (lowerFeasibleIntervals ε η k x) then 1 else 0

/-- Extension indicator function $g_k(z) = \mathbb{I}\{z \in S_k\}$. -/
noncomputable def extInd {k : ℕ} (x : Fin k → ℝ) (ε η z : ℝ) : ℝ :=
  by classical exact
    if z ∈ intervalListExtension ε (lowerFeasibleIntervals ε η k x) then 1 else 0

/-- Covered Lebesgue fraction $\tilde{p}_k = \int_{-1/2}^{1/2} \hat{f}_k(z) \, dz$. -/
noncomputable def coveredFraction {k : ℕ} (x : Fin k → ℝ) (ε η : ℝ) : ℝ :=
  (volume (evalIntervals (lowerFeasibleIntervals ε η k x))).toReal

theorem intervalListExtension_def (ε : ℝ) (L : List (ℝ × ℝ)) :
    intervalListExtension ε L = evalIntervals (canonicalExtIntervals ε L) \ evalIntervals L := rfl

theorem coveredFraction_def {k : ℕ} (x : Fin k → ℝ) (ε η : ℝ) :
    coveredFraction x ε η = (volume (evalIntervals (lowerFeasibleIntervals ε η k x))).toReal := rfl

theorem evalIntervals_canonicalExtIntervals {ε : ℝ} (hε : 0 ≤ ε) (L : List (ℝ × ℝ)) :
    evalIntervals (canonicalExtIntervals ε L) \ evalIntervals L =
      canonicalEpsExtension ε (evalIntervals L) := by
  rw [canonicalExtIntervals, evalIntervals_truncateIntervals, evalIntervals_interIntervals,
    evalIntervals_complOpenIntervals, evalIntervals_fattenIntervals L hε]
  ext z
  simp only [canonicalEpsExtension, epsHalo, mem_sdiff, mem_inter_iff, mem_Iic, mem_ofPred_eq,
    mem_iUnion, mem_Ioo, evalIntervals]
  constructor
  · rintro ⟨⟨⟨⟨hz1, _⟩, ⟨_, hz2⟩⟩, hle⟩, hznot⟩
    exact ⟨⟨⟨hz1, hznot⟩, hz2⟩, hle⟩
  · rintro ⟨⟨⟨hz1, hznot⟩, hz2⟩, hle⟩
    refine ⟨⟨⟨⟨hz1, ?_⟩, ⟨hz1, hz2⟩⟩, hle⟩, hznot⟩
    rintro ⟨p, hp, h1, h2⟩
    exact hznot ⟨p, hp, h1.le, h2.le⟩

theorem evalIntervals_canonicalExtIntervals_union {ε : ℝ} (hε : 0 ≤ ε) (L : List (ℝ × ℝ)) :
    evalIntervals (L ++ canonicalExtIntervals ε L) =
      evalIntervals L ∪ canonicalEpsExtension ε (evalIntervals L) := by
  rw [evalIntervals_append, ← evalIntervals_canonicalExtIntervals hε L]
  exact union_sdiff_self.symm

theorem measurableSet_intervalListExtension (ε : ℝ) (L : List (ℝ × ℝ)) :
    MeasurableSet (intervalListExtension ε L) :=
  (measurableSet_evalIntervals _).diff (measurableSet_evalIntervals _)

theorem disjoint_evalIntervals_intervalListExtension (ε : ℝ) (L : List (ℝ × ℝ)) :
    Disjoint (evalIntervals L) (intervalListExtension ε L) :=
  disjoint_sdiff_self_right

theorem evalIntervals_lowerFeasibleIntervals_zero (x : Fin 0 → ℝ) (ε η : ℝ) :
    evalIntervals (lowerFeasibleIntervals ε η 0 x) =
      Set.Icc (-1 / 2 : ℝ) (1 / 2) ∩ Set.Icc (-η) η := by
  simp only [lowerFeasibleIntervals, evalIntervals_cons, evalIntervals_nil, union_empty]
  ext z
  simp only [mem_Icc, mem_inter_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hm1 : -(1 / 2 : ℝ) ≤ -min (1 / 2) η := neg_le_neg (min_le_left _ _)
    have hm2 : -η ≤ -min (1 / 2) η := neg_le_neg (min_le_right _ _)
    exact ⟨⟨by linarith, h2.trans (min_le_left _ _)⟩, ⟨by linarith, h2.trans (min_le_right _ _)⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨neg_le.mpr (le_min (by linarith) (by linarith)), le_min h2 h4⟩

theorem evalIntervals_lowerFeasibleIntervals_snoc {k : ℕ} (x : Fin (k + 1) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (η : ℝ) :
    evalIntervals (lowerFeasibleIntervals ε η (k + 1) x) =
      evalIntervals (lowerFeasibleIntervals ε η k (Fin.init x)) ∪
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) ∩
          (· + x (Fin.last k)) ''
            (evalIntervals (lowerFeasibleIntervals ε η k (Fin.init x)) ∪
              intervalListExtension ε (lowerFeasibleIntervals ε η k (Fin.init x)))) := by
  rw [lowerFeasibleIntervals, evalIntervals_append, evalIntervals_interIntervals,
    evalIntervals_shiftIntervals, evalIntervals_canonicalExtIntervals_union hε,
    intervalListExtension, evalIntervals_canonicalExtIntervals hε]
  simp only [evalIntervals_cons, evalIntervals_nil, union_empty]

theorem evalIntervals_lowerFeasibleIntervals_subset_Icc {k : ℕ} (x : Fin k → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (η : ℝ) :
    evalIntervals (lowerFeasibleIntervals ε η k x) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  induction k with
  | zero =>
    intro z hz
    simp only [lowerFeasibleIntervals, evalIntervals_cons, evalIntervals_nil, union_empty,
      mem_Icc] at hz
    have hm : min (1 / 2 : ℝ) η ≤ 1 / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  | succ k ih =>
    rw [evalIntervals_lowerFeasibleIntervals_snoc x hε]
    exact union_subset (ih (Fin.init x)) inter_subset_left

theorem zero_mem_evalIntervals_lowerFeasibleIntervals {k : ℕ} (x : Fin k → ℝ)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    (0 : ℝ) ∈ evalIntervals (lowerFeasibleIntervals ε η k x) := by
  induction k with
  | zero =>
    rw [evalIntervals_lowerFeasibleIntervals_zero x ε η]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨neg_nonpos.mpr hη, hη⟩⟩
  | succ k ih =>
    rw [evalIntervals_lowerFeasibleIntervals_snoc x hε]
    exact Or.inl (ih (Fin.init x))

theorem intervalListExtension_isEpsExtension {k : ℕ} (x : Fin k → ℝ)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    IsEpsExtension ε (evalIntervals (lowerFeasibleIntervals ε η k x))
      (intervalListExtension ε (lowerFeasibleIntervals ε η k x)) := by
  rw [intervalListExtension, evalIntervals_canonicalExtIntervals hε]
  exact canonicalEpsExtension_isEpsExtension hε
    (evalIntervals_lowerFeasibleIntervals_subset_Icc x hε η)
    (isCompact_evalIntervals _)
    ⟨0, zero_mem_evalIntervals_lowerFeasibleIntervals x hε hη⟩

/-- Pointwise lower bound $\hat{f}_k(z) \le f_{k,\eta}(z)$ for the tracked lower-bound indicator. -/
theorem lowerInd_le_approxInd {k : ℕ} (x : Fin k → ℝ) {ε η : ℝ}
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (z : ℝ) :
    lowerInd x ε η z ≤ approxInd x ε η z := by
  classical
  have hmem : ∀ (m : ℕ) (u : Fin m → ℝ) (w : ℝ),
      w ∈ evalIntervals (lowerFeasibleIntervals ε η m u) →
        HasPerturbedSubsetApprox u ε η w := by
    intro m
    induction m with
    | zero =>
      intro u w hw
      rw [evalIntervals_lowerFeasibleIntervals_zero u ε η] at hw
      exact (hasPerturbedSubsetApprox_zero_iff u ε η w).mpr (abs_le.mpr hw.2)
    | succ m ih =>
      intro u w hw
      rw [evalIntervals_lowerFeasibleIntervals_snoc u hε] at hw
      rw [hasPerturbedSubsetApprox_snoc_iff u hε hη]
      rcases hw with hw_prev | ⟨_, ⟨z', hz', rfl⟩⟩
      · exact Or.inl (ih (Fin.init u) w hw_prev)
      · right
        have hsub : z' + u (Fin.last m) - u (Fin.last m) = z' := add_sub_cancel_right _ _
        rw [hsub]
        rcases hz' with hz'_prev | hz'_ext
        · exact hasPerturbedSubsetApprox_mono_eta (le_add_of_nonneg_right hε)
            (ih (Fin.init u) z' hz'_prev)
        · have hext := (intervalListExtension_isEpsExtension (Fin.init u) hε hη).2.1 z' hz'_ext
          rcases hext with ⟨a, ha_prev, hza⟩
          rcases ih (Fin.init u) a ha_prev with ⟨s', y', hy', hsa⟩
          refine ⟨s', y', hy', ?_⟩
          have hid : perturbedSubsetSum (Fin.init u) y' s' - z' =
              (perturbedSubsetSum (Fin.init u) y' s' - a) + (a - z') := by ring
          calc
            |perturbedSubsetSum (Fin.init u) y' s' - z'|
                ≤ |perturbedSubsetSum (Fin.init u) y' s' - a| + |a - z'| := by
              rw [hid]; exact abs_add_le _ _
            _ ≤ η + ε := add_le_add hsa (by rwa [abs_sub_comm])
  unfold lowerInd approxInd
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (hmem k x z h1) h2
  · exact zero_le_one
  · exact le_rfl

theorem lowerInd_eq_zero_of_notMem_Icc {k : ℕ} (x : Fin k → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (η : ℝ) {z : ℝ} (hz : z ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    lowerInd x ε η z = 0 := by
  classical
  have hnot : z ∉ evalIntervals (lowerFeasibleIntervals ε η k x) :=
    fun h => hz (evalIntervals_lowerFeasibleIntervals_subset_Icc x hε η h)
  simp [lowerInd, hnot]

theorem extInd_eq_zero_of_notMem_Icc {k : ℕ} (x : Fin k → ℝ) {ε η z : ℝ}
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hz : z ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    extInd x ε η z = 0 := by
  classical
  have hnot : z ∉ intervalListExtension ε (lowerFeasibleIntervals ε η k x) :=
    fun h => hz ((intervalListExtension_isEpsExtension x hε hη).1 h).1
  simp [extInd, hnot]

theorem lowerInd_nonneg {k : ℕ} (x : Fin k → ℝ) (ε η z : ℝ) : 0 ≤ lowerInd x ε η z := by
  classical
  unfold lowerInd
  split_ifs <;> norm_num

theorem lowerInd_le_one {k : ℕ} (x : Fin k → ℝ) (ε η z : ℝ) : lowerInd x ε η z ≤ 1 := by
  classical
  unfold lowerInd
  split_ifs <;> norm_num

theorem extInd_nonneg {k : ℕ} (x : Fin k → ℝ) (ε η z : ℝ) : 0 ≤ extInd x ε η z := by
  classical
  unfold extInd
  split_ifs <;> norm_num

theorem lowerInd_snoc_eq {k : ℕ} (x : Fin (k + 1) → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (η z : ℝ) :
    lowerInd x ε η z =
      if z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) then
        lowerInd (Fin.init x) ε η z +
          (1 - lowerInd (Fin.init x) ε η z) *
            (lowerInd (Fin.init x) ε η (z - x (Fin.last k)) +
              extInd (Fin.init x) ε η (z - x (Fin.last k)))
      else 0 := by
  classical
  set prev := evalIntervals (lowerFeasibleIntervals ε η k (Fin.init x))
  set ext := intervalListExtension ε (lowerFeasibleIntervals ε η k (Fin.init x))
  have hdisj : Disjoint prev ext := disjoint_evalIntervals_intervalListExtension ε _
  by_cases hzIcc : z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  · simp only [hzIcc, ↓reduceIte, lowerInd, extInd]
    by_cases hp : z ∈ prev
    · have hp' : z ∈ evalIntervals (lowerFeasibleIntervals ε η k (Fin.init x)) := hp
      have hp_snoc : z ∈ evalIntervals (lowerFeasibleIntervals ε η (k + 1) x) := by
        rw [evalIntervals_lowerFeasibleIntervals_snoc x hε]
        exact Or.inl hp
      simp only [hp', hp_snoc, ↓reduceIte, sub_self, zero_mul, add_zero]
    · rw [evalIntervals_lowerFeasibleIntervals_snoc x hε]
      have hp' : z ∉ evalIntervals (lowerFeasibleIntervals ε η k (Fin.init x)) := hp
      have h1' : z + -x (Fin.last k) ∈ evalIntervals (lowerFeasibleIntervals ε η k (Fin.init x)) ↔
          z - x (Fin.last k) ∈ prev := by rw [← sub_eq_add_neg]
      have h2' : z + -x (Fin.last k) ∈
          intervalListExtension ε (lowerFeasibleIntervals ε η k (Fin.init x)) ↔
          z - x (Fin.last k) ∈ ext := by rw [← sub_eq_add_neg]
      have hz1 : -1 / 2 ≤ z := hzIcc.1
      have hz2 : z ≤ 2⁻¹ := by simpa using hzIcc.2
      by_cases h1 : z - x (Fin.last k) ∈ prev <;> by_cases h2 : z - x (Fin.last k) ∈ ext
      · exact absurd h2 (disjoint_left.mp hdisj h1)
      · simp [prev, ext, hp', hz1, hz2, h1', h2', h1, h2]
      · simp [prev, ext, hp', hz1, hz2, h1', h2', h1, h2]
      · simp [prev, ext, hp', hz1, hz2, h1', h2', h1, h2]
  · simp only [hzIcc, ↓reduceIte, lowerInd]
    have hnot : z ∉ evalIntervals (lowerFeasibleIntervals ε η (k + 1) x) := by
      rw [evalIntervals_lowerFeasibleIntervals_snoc x hε]
      rintro (hp | ⟨hz, _⟩)
      · exact hzIcc (evalIntervals_lowerFeasibleIntervals_subset_Icc (Fin.init x) hε η hp)
      · exact hzIcc hz
    simp [hnot]

theorem lowerInd_add_extInd_le_one {k : ℕ} (x : Fin k → ℝ) (ε η z : ℝ) :
    lowerInd x ε η z + extInd x ε η z ≤ 1 := by
  classical
  have hdisj := disjoint_evalIntervals_intervalListExtension ε (lowerFeasibleIntervals ε η k x)
  unfold lowerInd extInd
  split_ifs with h1 h2 h2
  · exact absurd h2 (disjoint_left.mp hdisj h1)
  · norm_num
  · norm_num
  · norm_num

theorem coveredFraction_nonneg {k : ℕ} (x : Fin k → ℝ) (ε η : ℝ) :
    0 ≤ coveredFraction x ε η :=
  ENNReal.toReal_nonneg

theorem volume_lowerFeasibleIntervals_le_one {k : ℕ} (x : Fin k → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (η : ℝ) :
    volume (evalIntervals (lowerFeasibleIntervals ε η k x)) ≤ 1 := by
  calc
    volume (evalIntervals (lowerFeasibleIntervals ε η k x))
        ≤ volume (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
      measure_mono (evalIntervals_lowerFeasibleIntervals_subset_Icc x hε η)
    _ = 1 := volume_Icc_neg_half_half

theorem coveredFraction_le_one {k : ℕ} (x : Fin k → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (η : ℝ) :
    coveredFraction x ε η ≤ 1 := by
  have h1 := ENNReal.toReal_mono ENNReal.one_ne_top
    (volume_lowerFeasibleIntervals_le_one x hε η)
  simpa [coveredFraction] using h1

theorem coveredFraction_mono {k : ℕ} (x : Fin (k + 1) → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (η : ℝ) :
    coveredFraction (Fin.init x) ε η ≤ coveredFraction x ε η := by
  have hsub : evalIntervals (lowerFeasibleIntervals ε η k (Fin.init x)) ⊆
      evalIntervals (lowerFeasibleIntervals ε η (k + 1) x) := by
    rw [evalIntervals_lowerFeasibleIntervals_snoc x hε]
    exact subset_union_left
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top (volume_lowerFeasibleIntervals_le_one x hε η))
    (measure_mono hsub)

theorem coveredFraction_zero_eq (x : Fin 0 → ℝ) (ε : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    coveredFraction x ε η = min 1 (2 * η) := by
  rw [coveredFraction, evalIntervals_lowerFeasibleIntervals_zero x ε η]
  have heq : Set.Icc (-1 / 2 : ℝ) (1 / 2) ∩ Set.Icc (-η) η =
      Set.Icc (-min (1 / 2) η) (min (1 / 2) η) := by
    ext z
    simp only [mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨neg_le.mpr (le_min (by linarith) (by linarith)), le_min h2 h4⟩
    · rintro ⟨h1, h2⟩
      have hm : min (1 / 2 : ℝ) η ≤ 1 / 2 := min_le_left _ _
      have hm2 : min (1 / 2 : ℝ) η ≤ η := min_le_right _ _
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [heq, Real.volume_Icc]
  have hsub : min (1 / 2 : ℝ) η - -min (1 / 2 : ℝ) η = min 1 (2 * η) := by
    rcases le_total (1 / 2 : ℝ) η with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, min_eq_right (by linarith)]
      ring
  rw [hsub, ENNReal.toReal_ofReal (le_min zero_le_one (by linarith))]

theorem coveredFraction_eq_integral {k : ℕ} (x : Fin k → ℝ) (ε η : ℝ) :
    coveredFraction x ε η = ∫ z, lowerInd x ε η z := by
  classical
  have hind : (fun z => lowerInd x ε η z) =
      (evalIntervals (lowerFeasibleIntervals ε η k x)).indicator (fun _ => (1 : ℝ)) := by
    ext z
    simp [lowerInd, indicator]
  rw [hind, integral_indicator (measurableSet_evalIntervals _)]
  simp [coveredFraction, Measure.real]

theorem coveredFraction_succ_le {k : ℕ} (x : Fin (k + 1) → ℝ) {ε η : ℝ}
    (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    coveredFraction x ε η ≤ min 1 (2 * coveredFraction (Fin.init x) ε η + ε) := by
  refine le_min (coveredFraction_le_one x hε η) ?_
  set prev := evalIntervals (lowerFeasibleIntervals ε η k (Fin.init x))
  set ext := intervalListExtension ε (lowerFeasibleIntervals ε η k (Fin.init x))
  set v := x (Fin.last k)
  have hsub : evalIntervals (lowerFeasibleIntervals ε η (k + 1) x) ⊆
      prev ∪ (· + v) '' (prev ∪ ext) := by
    rw [evalIntervals_lowerFeasibleIntervals_snoc x hε]
    exact union_subset_union_right _ inter_subset_right
  have hne_top1 : volume prev ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (volume_lowerFeasibleIntervals_le_one (Fin.init x) hε η)
  have hext := intervalListExtension_isEpsExtension (Fin.init x) hε hη
  have hne_top2 : volume ext ≠ ⊤ := by
    rw [hext.2.2]
    exact ENNReal.ofReal_ne_top
  have him : volume ((· + v) '' (prev ∪ ext)) = volume (prev ∪ ext) := by
    have hpre : (· + v) '' (prev ∪ ext) = (fun z => z + -v) ⁻¹' (prev ∪ ext) := by
      ext z
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa [add_assoc] using hw
      · intro hw
        exact ⟨z + -v, hw, by simp [add_assoc]⟩
    rw [hpre, MeasureTheory.measure_preimage_add_right]
  have hvol : volume (evalIntervals (lowerFeasibleIntervals ε η (k + 1) x)) ≤
      volume prev + (volume prev + volume ext) := by
    calc
      volume (evalIntervals (lowerFeasibleIntervals ε η (k + 1) x))
          ≤ volume (prev ∪ (· + v) '' (prev ∪ ext)) := measure_mono hsub
      _ ≤ volume prev + volume ((· + v) '' (prev ∪ ext)) := measure_union_le _ _
      _ = volume prev + volume (prev ∪ ext) := by rw [him]
      _ ≤ volume prev + (volume prev + volume ext) :=
        add_le_add le_rfl (measure_union_le _ _)
  have htoReal : coveredFraction x ε η ≤
      coveredFraction (Fin.init x) ε η +
        (coveredFraction (Fin.init x) ε η + (volume ext).toReal) := by
    rw [coveredFraction]
    have hnt : volume prev + (volume prev + volume ext) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hne_top1, ENNReal.add_ne_top.mpr ⟨hne_top1, hne_top2⟩⟩
    calc
      (volume (evalIntervals (lowerFeasibleIntervals ε η (k + 1) x))).toReal
          ≤ (volume prev + (volume prev + volume ext)).toReal := ENNReal.toReal_mono hnt hvol
      _ = (volume prev).toReal + ((volume prev).toReal + (volume ext).toReal) := by
        rw [ENNReal.toReal_add hne_top1 (ENNReal.add_ne_top.mpr ⟨hne_top1, hne_top2⟩),
          ENNReal.toReal_add hne_top1 hne_top2]
  have hext_le : (volume ext).toReal ≤ ε := by
    rw [hext.2.2]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (ENNReal.ofReal_le_ofReal (min_le_left _ _))).trans_eq (ENNReal.toReal_ofReal hε)
  linarith

/-- If the covered fraction $\tilde{p}_m$ reaches at least $1 - \eta$ (with $0 \le \eta < 1$),
every point $z \in [-1/2, 1/2]$ admits a $2\eta$-approximation with $\varepsilon$-perturbation. -/
theorem forall_hasPerturbedSubsetApprox_two_mul_of_coveredFraction {m : ℕ} (x : Fin m → ℝ)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hcov : 1 - η ≤ coveredFraction x ε η) :
    ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasPerturbedSubsetApprox x ε (2 * η) z := by
  intro z hzIcc
  set F := evalIntervals (lowerFeasibleIntervals ε η m x)
  have hF_sub : F ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    evalIntervals_lowerFeasibleIntervals_subset_Icc x hε η
  have hF_ne : F.Nonempty := ⟨0, zero_mem_evalIntervals_lowerFeasibleIntervals x hε hη0⟩
  have hF_comp : IsCompact F := isCompact_evalIntervals _
  obtain ⟨a, haF, hamin⟩ := hF_comp.exists_isMinOn hF_ne
    (continuous_const.sub continuous_id).abs.continuousOn
  have hdist : |z - a| ≤ η := by
    by_contra hlt
    rw [not_le] at hlt
    set r : ℝ := |z - a|
    have hr_gt : η < r := hlt
    have hdisj : ∀ w ∈ F, ¬(|z - w| < r) := by
      intro w hw hwr
      exact absurd hwr (not_lt.mpr (hamin hw))
    have hinter_sub : Set.Icc (-1 / 2 : ℝ) (1 / 2) ∩ Set.Ioo (z - r) (z + r) ⊆
        Set.Icc (-1 / 2 : ℝ) (1 / 2) \ F := by
      intro w ⟨hwIcc, hwIoo⟩
      refine ⟨hwIcc, fun hwF => hdisj w hwF ?_⟩
      rw [abs_sub_comm, abs_lt]
      exact ⟨by linarith [hwIoo.1], by linarith [hwIoo.2]⟩
    have hlen : min 1 r ≤
        (volume (Set.Icc (-1 / 2 : ℝ) (1 / 2) ∩ Set.Ioo (z - r) (z + r))).toReal := by
      have hsub_oo : Set.Ioo (max (-1 / 2) (z - r)) (min (1 / 2) (z + r)) ⊆
          Set.Icc (-1 / 2 : ℝ) (1 / 2) ∩ Set.Ioo (z - r) (z + r) := by
        intro w ⟨h1, h2⟩
        exact ⟨⟨(le_max_left _ _).trans h1.le, h2.le.trans (min_le_left _ _)⟩,
          ⟨(le_max_right _ _).trans_lt h1, h2.trans_le (min_le_right _ _)⟩⟩
      have hvol_oo : volume (Set.Ioo (max (-1 / 2) (z - r)) (min (1 / 2) (z + r))) =
          ENNReal.ofReal (min (1 / 2) (z + r) - max (-1 / 2) (z - r)) := Real.volume_Ioo
      have hne_top : volume (Set.Icc (-1 / 2 : ℝ) (1 / 2) ∩ Set.Ioo (z - r) (z + r)) ≠ ⊤ := by
        refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_left)
        rw [volume_Icc_neg_half_half]
        exact ENNReal.one_ne_top
      have hdiff_ge : min 1 r ≤ min (1 / 2) (z + r) - max (-1 / 2) (z - r) := by
        rcases le_total (z - r) (-1 / 2) with hL | hL <;>
          rcases le_total (1 / 2) (z + r) with hR | hR
        · rw [max_eq_left hL, min_eq_left hR]
          linarith [min_le_left (1 : ℝ) r]
        · rw [max_eq_left hL, min_eq_right hR]
          have : min (1 : ℝ) r ≤ z + r - (-1 / 2) := by
            linarith [min_le_right (1 : ℝ) r, hzIcc.1]
          exact this
        · rw [max_eq_right hL, min_eq_left hR]
          have : min (1 : ℝ) r ≤ 1 / 2 - (z - r) := by
            linarith [min_le_right (1 : ℝ) r, hzIcc.2]
          exact this
        · rw [max_eq_right hL, min_eq_right hR]
          have : min (1 : ℝ) r ≤ z + r - (z - r) := by
            linarith [min_le_right (1 : ℝ) r, hη0.trans hr_gt.le]
          exact this
      have hmin_nonneg : 0 ≤ min (1 : ℝ) r := le_min zero_le_one (hη0.trans hr_gt.le)
      calc
        min (1 : ℝ) r
            = (ENNReal.ofReal (min (1 : ℝ) r)).toReal := (ENNReal.toReal_ofReal hmin_nonneg).symm
        _ ≤ (ENNReal.ofReal (min (1 / 2) (z + r) - max (-1 / 2) (z - r))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal hdiff_ge)
        _ = (volume (Set.Ioo (max (-1 / 2) (z - r)) (min (1 / 2) (z + r)))).toReal := by
          rw [hvol_oo]
        _ ≤ (volume (Set.Icc (-1 / 2 : ℝ) (1 / 2) ∩ Set.Ioo (z - r) (z + r))).toReal :=
          ENNReal.toReal_mono hne_top (measure_mono hsub_oo)
    have hF_ne_top : volume F ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (volume_lowerFeasibleIntervals_le_one x hε η)
    have hdiff_vol : (volume (Set.Icc (-1 / 2 : ℝ) (1 / 2) \ F)).toReal =
        1 - coveredFraction x ε η := by
      rw [measure_sdiff hF_sub (measurableSet_evalIntervals _).nullMeasurableSet hF_ne_top,
        volume_Icc_neg_half_half,
        ENNReal.toReal_sub_of_le (volume_lowerFeasibleIntervals_le_one x hε η) ENNReal.one_ne_top,
        ENNReal.toReal_one, coveredFraction]
    have hdiff_ne_top : volume (Set.Icc (-1 / 2 : ℝ) (1 / 2) \ F) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono sdiff_subset)
      rw [volume_Icc_neg_half_half]
      exact ENNReal.one_ne_top
    have hle_diff : (volume (Set.Icc (-1 / 2 : ℝ) (1 / 2) ∩ Set.Ioo (z - r) (z + r))).toReal ≤
        1 - coveredFraction x ε η := by
      rw [← hdiff_vol]
      exact ENNReal.toReal_mono hdiff_ne_top (measure_mono hinter_sub)
    have hlt_min : η < min (1 : ℝ) r := lt_min hη1 hr_gt
    linarith
  have ha_approx : HasPerturbedSubsetApprox x ε η a := by
    have h1 := lowerInd_le_approxInd x hε hη0 a
    have haF' : a ∈ evalIntervals (lowerFeasibleIntervals ε η m x) := haF
    have h1' : (1 : ℝ) ≤ approxInd x ε η a := by
      classical
      simpa [lowerInd, haF'] using h1
    have h2 : approxInd x ε η a = 1 := le_antisymm (approxInd_le_one x ε η a) h1'
    exact (approxInd_eq_one_iff x ε η a).mp h2
  rcases ha_approx with ⟨s, y, hy, hsa⟩
  refine ⟨s, y, hy, ?_⟩
  have hid : perturbedSubsetSum x y s - z = (perturbedSubsetSum x y s - a) + (a - z) := by ring
  calc
    |perturbedSubsetSum x y s - z|
        ≤ |perturbedSubsetSum x y s - a| + |a - z| := by rw [hid]; exact abs_add_le _ _
    _ ≤ η + η := add_le_add hsa (by rwa [abs_sub_comm])
    _ = 2 * η := by ring

end LowerBoundRecurrence

end Papers.arxiv_2210_16589

end
