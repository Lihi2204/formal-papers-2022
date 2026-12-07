module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00336.PwlRate

import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2205_00336.ConcentrationAndRademacher
import Papers.arxiv_2205_00336.PwlImplementation
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Measurable ε-SURE Minimizer Existence and Joint Non-Vacuity for `thrm-pwl-rate`

Constructs a Borel-measurable $\varepsilon$-SURE empirical risk minimizer over $\mathcal{D}_{1,n}$
(`exists_measurable_isSUREMinimizer`) for every $\sigma > 0$, $n > 0$, $b \ge 0$, and
$\varepsilon > 0$ using countable rational parameterizations of the two-piece gap hinge family
`gapFun` from `PwlImplementation.lean`, and instantiates `pwl_sure_excess_risk_isBigO`
unconditionally on a non-degenerate Gaussian sequence family under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_00336.exists_measurable_isSUREMinimizer`: measurable $\varepsilon$-ERM
  existence on `classD1` for every $\varepsilon > 0$.
- `Papers.arxiv_2205_00336.exists_pwl_sure_excess_risk_isBigO`: unconditional Theorem 2
  existence of a measurable $\varepsilon_n$-SURE minimizer achieving the
  $n^{-1/2}(C_n + \sqrt{\log n})^2$ excess-risk rate whenever $\varepsilon_n > 0$ decays at that
  rate.
- `Papers.arxiv_2205_00336.exists_pwl_sure_rate_joint_witness`: concrete non-degenerate
  intended-domain joint non-vacuity witness for Theorem 2.
- `Papers.arxiv_2205_00336.not_exists_isSUREMinimizer_zero`: explicit counterexample showing
  exact $\varepsilon = 0$ SURE minimizers over `classD1` need not exist when `rightDeriv` jumps
  discontinuously at flat plateaus.

## Source correspondence

Supports Eq. (9) and Theorem 2 in
`paper.tex` (lines 176–209).

## Formalization Notes

None. (Note: because `rightDeriv` jumps discontinuously to zero at flat plateaus, an exact
$\varepsilon = 0$ minimizer in `classD1` need not exist when the total-variation constraint
saturates; arbitrarily tight $\varepsilon > 0$ measurable $\varepsilon$-ERM solutions exist and
preserve the $n^{-1/2}(C_n + \sqrt{\log n})^2$ rate.)
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_00336

/-! ### 1. Measurability of Sorting Permutations and Rational Gap-Spline Candidates -/

section MeasurableSUREMinimizer

private lemma measurableSet_tuple_sort_eq {n : ℕ} (perm : Equiv.Perm (Fin n)) :
    MeasurableSet {x : Fin n → ℝ | Tuple.sort x = perm} := by
  have heq : {x : Fin n → ℝ | Tuple.sort x = perm} =
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {x : Fin n → ℝ | x (perm i) ≤ x (perm j)}) ∩
        (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), ⋂ (_ : ¬ perm i ≤ perm j),
          {x : Fin n → ℝ | x (perm i) < x (perm j)} ∪
            {x : Fin n → ℝ | x (perm j) < x (perm i)}) := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
    rw [eq_comm, Tuple.eq_sort_iff]
    constructor
    · rintro ⟨hmono, hstab⟩
      refine ⟨fun i j hij ↦ hmono hij, fun i j hij hnot ↦ ?_⟩
      exact lt_or_gt_of_ne fun heq_x ↦ hnot (hstab hij heq_x)
    · rintro ⟨h1, h2⟩
      refine ⟨fun i j hij ↦ h1 i j hij, fun i j hij heq_x ↦ ?_⟩
      by_contra hnot
      rcases h2 i j hij hnot with hlt | hlt <;> linarith
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦
        measurableSet_le (measurable_pi_apply (perm i)) (measurable_pi_apply (perm j))
  · exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_lt (measurable_pi_apply (perm i)) (measurable_pi_apply (perm j))).union
          (measurableSet_lt (measurable_pi_apply (perm j)) (measurable_pi_apply (perm i)))

private lemma measurable_comp_tuple_sort {n : ℕ}
    (F : Equiv.Perm (Fin n) → (Fin n → ℝ) → ℝ) (hF : ∀ perm, Measurable (F perm)) :
    Measurable (fun x : Fin n → ℝ ↦ F (Tuple.sort x) x) := by
  have heq : (fun x : Fin n → ℝ ↦ F (Tuple.sort x) x) =
      fun x ↦ ∑ perm : Equiv.Perm (Fin n),
        {y : Fin n → ℝ | Tuple.sort y = perm}.indicator (F perm) x := by
    ext x
    rw [Finset.sum_eq_single (Tuple.sort x)]
    · rw [Set.indicator_of_mem rfl]
    · intro perm _ hne
      exact Set.indicator_of_notMem (s := {y : Fin n → ℝ | Tuple.sort y = perm})
        (fun hx ↦ hne hx.symm) _
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun perm _ ↦
    (hF perm).indicator (measurableSet_tuple_sort_eq perm)

private lemma measurable_select_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : α → ℕ → Prop} [∀ x k, Decidable (P x k)] (hex : ∀ x, ∃ k, P x k)
    (hP : ∀ k, MeasurableSet {x | P x k}) {f : ℕ → α → β} (hf : ∀ k, Measurable (f k)) :
    Measurable (fun x ↦ f (Nat.find (hex x)) x) := by
  have hidx : ∀ k : ℕ, MeasurableSet {x | Nat.find (hex x) = k} := fun k ↦ by
    have heq : {x | Nat.find (hex x) = k} =
        {x | P x k} ∩ ⋂ j : Fin k, {x | P x j.1}ᶜ := by
      ext x
      simp only [Set.mem_ofPred, Nat.find_eq_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ h2 j.1 j.isLt⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 ⟨j, hj⟩⟩⟩
    rw [heq]
    exact (hP k).inter (MeasurableSet.iInter fun j ↦ (hP j.1).compl)
  intro s hs
  have hpre : (fun x ↦ f (Nat.find (hex x)) x) ⁻¹' s =
      ⋃ k : ℕ, {x | Nat.find (hex x) = k} ∩ (f k ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred]
    exact ⟨fun hx ↦ ⟨Nat.find (hex x), rfl, hx⟩, fun ⟨k, hk, hx⟩ ↦ hk ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦ (hidx k).inter (hf k hs)

private abbrev PwlParam (n : ℕ) :=
  ℚ × (Fin (n - 1) → ℚ) × (Fin (n - 1) → ℚ) × (Fin (n - 1) → ℚ)

private def enumPwlParam (n : ℕ) : ℕ → PwlParam n :=
  have : Nonempty (PwlParam n) := ⟨(0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1 / 2)⟩
  (exists_surjective_nat (PwlParam n)).choose

private lemma surjective_enumPwlParam (n : ℕ) : Function.Surjective (enumPwlParam n) := by
  have : Nonempty (PwlParam n) := ⟨(0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1 / 2)⟩
  exact (exists_surjective_nat (PwlParam n)).choose_spec

private def pQ0 {n : ℕ} (p : PwlParam n) : ℝ := max 0 (min 1 (p.1 : ℝ))

private def pL {n : ℕ} (p : PwlParam n) (m : Fin (n - 1)) : ℝ := max 0 (p.2.1 m : ℝ)

private def ps {n : ℕ} (p : PwlParam n) (m : Fin (n - 1)) : ℝ := max 0 (p.2.2.1 m : ℝ)

private def pr {n : ℕ} (p : PwlParam n) (m : Fin (n - 1)) : ℝ :=
  if 0 < p.2.2.2 m ∧ p.2.2.2 m < 1 then (p.2.2.2 m : ℝ) else 1 / 2

private lemma pQ0_mem {n : ℕ} (p : PwlParam n) : pQ0 p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma pL_nonneg {n : ℕ} (p : PwlParam n) (m : Fin (n - 1)) : 0 ≤ pL p m :=
  le_max_left _ _

private lemma ps_nonneg {n : ℕ} (p : PwlParam n) (m : Fin (n - 1)) : 0 ≤ ps p m :=
  le_max_left _ _

private lemma pr_mem_Ioo {n : ℕ} (p : PwlParam n) (m : Fin (n - 1)) :
    0 < pr p m ∧ pr p m < 1 := by
  dsimp only [pr]
  split_ifs with h
  · exact ⟨Rat.cast_pos.mpr h.1, by simpa using (Rat.cast_lt (K := ℝ)).mpr h.2⟩
  · norm_num

private def pwlCand (σ : ℝ) {n : ℕ} (hn : 0 < n) (b : ℝ) (p : PwlParam n)
    (x : Fin n → ℝ) : ℝ → ℝ :=
  let y := x ∘ Tuple.sort x
  let β₀ := (sampleMin hn x - b) + pQ0 p * lambdaBound hn b x
  let L : Fin (n - 1) → ℝ := fun m ↦ pL p m * tauBound σ hn b x
  let s : Fin (n - 1) → ℝ := fun m ↦ ps p m * tauBound σ hn b x
  if gapEnd y β₀ L s (pr p) ≤ sampleMax hn x + b ∧
      gapTV y L s ≤ tauBound σ hn b x then
    gapFun hn y β₀ L s (pr p)
  else fun _ ↦ sampleMean x

private lemma pwlCand_mem_classD1 (σ : ℝ) {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    (p : PwlParam n) (x : Fin n → ℝ) :
    pwlCand σ hn b p x ∈ classD1 σ hn b x := by
  dsimp only [pwlCand]
  split_ifs with hadm
  · refine gapFun_mem_classD1 hn x _ _ _ (pr p)
      (fun m ↦ mul_nonneg (pL_nonneg p m) (tauBound_nonneg σ hn b x))
      (fun m ↦ mul_nonneg (ps_nonneg p m) (tauBound_nonneg σ hn b x))
      (pr_mem_Ioo p) ?_ hadm.1 hadm.2
    have hL : 0 ≤ lambdaBound hn b x := by
      rw [lambdaBound_def]; linarith [sampleMin_le_sampleMax hn x]
    have hq := (pQ0_mem p).1
    nlinarith
  · exact const_sampleMean_mem_classD1 σ hn hb x

private lemma measurable_prevSlope {n : ℕ} (perm : Equiv.Perm (Fin n))
    (s : (Fin n → ℝ) → Fin (n - 1) → ℝ) (hs : ∀ m, Measurable (fun x ↦ s x m)) (k : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ prevSlope (x ∘ perm) (s x) k) := by
  induction k with
  | zero => simp only [prevSlope_zero]; exact measurable_const
  | succ k ih =>
    simp only [prevSlope_succ]
    split_ifs with hk
    · have hA : Measurable (fun x : Fin n → ℝ ↦ gapA (x ∘ perm) ⟨k, hk⟩) :=
        measurable_pi_apply (perm ⟨k, by omega⟩)
      have hB : Measurable (fun x : Fin n → ℝ ↦ gapB (x ∘ perm) ⟨k, hk⟩) :=
        measurable_pi_apply (perm ⟨k + 1, by omega⟩)
      exact Measurable.ite (measurableSet_lt hA hB) (hs ⟨k, hk⟩) ih
    · exact ih

private lemma measurable_pwlCand_eval_and_sureLoss (σ : ℝ) {n : ℕ} (hn : 0 < n) (b : ℝ)
    (p : PwlParam n) :
    (∀ i : Fin n, Measurable (fun x : Fin n → ℝ ↦ pwlCand σ hn b p x (x i))) ∧
      Measurable (fun x : Fin n → ℝ ↦ sureLossRight σ (pwlCand σ hn b p x) x) := by
  have hmin : Measurable (sampleMin hn : (Fin n → ℝ) → ℝ) := measurable_sampleMin hn
  have hmax : Measurable (sampleMax hn : (Fin n → ℝ) → ℝ) := measurable_sampleMax hn
  have hmean : Measurable (sampleMean : (Fin n → ℝ) → ℝ) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).const_mul _
  have hlam : Measurable (lambdaBound hn b : (Fin n → ℝ) → ℝ) := by
    rw [show (lambdaBound hn b : (Fin n → ℝ) → ℝ) =
        fun x ↦ sampleMax hn x - sampleMin hn x + 2 * b from funext (lambdaBound_def hn b)]
    exact (hmax.sub hmin).add_const _
  have htau : Measurable (tauBound σ hn b : (Fin n → ℝ) → ℝ) := by
    rw [show (tauBound σ hn b : (Fin n → ℝ) → ℝ) =
        fun x ↦ σ⁻¹ ^ 2 * (sampleMax hn x - sampleMin hn x + 2 * b) ^ 2 from
      funext (tauBound_def σ hn b)]
    exact (((hmax.sub hmin).add_const (2 * b)).pow_const 2).const_mul _
  let β₀ : (Fin n → ℝ) → ℝ := fun x ↦ (sampleMin hn x - b) + pQ0 p * lambdaBound hn b x
  let L : (Fin n → ℝ) → Fin (n - 1) → ℝ := fun x m ↦ pL p m * tauBound σ hn b x
  let s : (Fin n → ℝ) → Fin (n - 1) → ℝ := fun x m ↦ ps p m * tauBound σ hn b x
  have hβ₀ : Measurable β₀ := (hmin.sub_const b).add (hlam.const_mul (pQ0 p))
  have hL : ∀ m, Measurable (fun x ↦ L x m) := fun m ↦ htau.const_mul (pL p m)
  have hs : ∀ m, Measurable (fun x ↦ s x m) := fun m ↦ htau.const_mul (ps p m)
  have hgapEnd_pi : ∀ perm : Equiv.Perm (Fin n),
      Measurable (fun x ↦ gapEnd (x ∘ perm) (β₀ x) (L x) (s x) (pr p)) := fun perm ↦ by
    simp_rw [gapEnd_def]
    refine hβ₀.add (Finset.measurable_sum Finset.univ fun m _ ↦ ?_)
    have hA : Measurable (fun x : Fin n → ℝ ↦ gapA (x ∘ perm) m) :=
      measurable_pi_apply (perm ⟨m.1, by omega⟩)
    have hB : Measurable (fun x : Fin n → ℝ ↦ gapB (x ∘ perm) m) :=
      measurable_pi_apply (perm ⟨m.1 + 1, by omega⟩)
    exact Measurable.ite (measurableSet_lt hA hB)
      ((((hL m).mul_const (pr p m)).add ((hs m).mul_const (1 - pr p m))).mul (hB.sub hA))
      measurable_const
  have hgapTV_pi : ∀ perm : Equiv.Perm (Fin n),
      Measurable (fun x ↦ gapTV (x ∘ perm) (L x) (s x)) := fun perm ↦ by
    simp_rw [gapTV_eq]
    have hpsl := measurable_prevSlope perm s hs
    have h1 : Measurable (fun x ↦ ∑ m : Fin (n - 1),
        |if gapA (x ∘ perm) m < gapB (x ∘ perm) m then
          L x m - prevSlope (x ∘ perm) (s x) m.1 else 0|) :=
      Finset.measurable_sum Finset.univ fun m _ ↦ continuous_abs.measurable.comp
        (Measurable.ite (measurableSet_lt (measurable_pi_apply (perm ⟨m.1, by omega⟩))
            (measurable_pi_apply (perm ⟨m.1 + 1, by omega⟩)))
          ((hL m).sub (hpsl m.1)) measurable_const)
    have h2 : Measurable (fun x ↦ ∑ m : Fin (n - 1),
        |if gapA (x ∘ perm) m < gapB (x ∘ perm) m then s x m - L x m else 0|) :=
      Finset.measurable_sum Finset.univ fun m _ ↦ continuous_abs.measurable.comp
        (Measurable.ite (measurableSet_lt (measurable_pi_apply (perm ⟨m.1, by omega⟩))
            (measurable_pi_apply (perm ⟨m.1 + 1, by omega⟩)))
          ((hs m).sub (hL m)) measurable_const)
    exact (h1.add h2).add (continuous_abs.measurable.comp (hpsl (n - 1)))
  have hgapEnd_meas : Measurable (fun x ↦ gapEnd (x ∘ Tuple.sort x) (β₀ x) (L x) (s x) (pr p)) :=
    measurable_comp_tuple_sort (fun perm x ↦ gapEnd (x ∘ perm) (β₀ x) (L x) (s x) (pr p))
      hgapEnd_pi
  have hgapTV_meas : Measurable (fun x ↦ gapTV (x ∘ Tuple.sort x) (L x) (s x)) :=
    measurable_comp_tuple_sort (fun perm x ↦ gapTV (x ∘ perm) (L x) (s x)) hgapTV_pi
  let Adm : Set (Fin n → ℝ) := {x | gapEnd (x ∘ Tuple.sort x) (β₀ x) (L x) (s x) (pr p) ≤
      sampleMax hn x + b ∧ gapTV (x ∘ Tuple.sort x) (L x) (s x) ≤ tauBound σ hn b x}
  have hAdm_meas : MeasurableSet Adm :=
    (measurableSet_le hgapEnd_meas (hmax.add_const b)).inter (measurableSet_le hgapTV_meas htau)
  have hgapFun_meas : ∀ i : Fin n,
      Measurable (fun x ↦ gapFun hn (x ∘ Tuple.sort x) (β₀ x) (L x) (s x) (pr p) (x i)) :=
    fun i ↦ measurable_comp_tuple_sort
      (fun perm x ↦ gapFun hn (x ∘ perm) (β₀ x) (L x) (s x) (pr p) (x i)) fun perm ↦ by
        have hpsl := measurable_prevSlope perm s hs
        simp_rw [gapFun_def, Fin.sum_univ_add, gapW_def, gapUAll_def,
          Fin.append_left, Fin.append_right, Fin.sum_univ_one]
        refine hβ₀.add (((Finset.measurable_sum Finset.univ fun m _ ↦ ?_).add
          (Finset.measurable_sum Finset.univ fun m _ ↦ ?_)).add ?_)
        · have hA : Measurable (fun x : Fin n → ℝ ↦ gapA (x ∘ perm) m) :=
            measurable_pi_apply (perm ⟨m.1, by omega⟩)
          have hB : Measurable (fun x : Fin n → ℝ ↦ gapB (x ∘ perm) m) :=
            measurable_pi_apply (perm ⟨m.1 + 1, by omega⟩)
          exact (Measurable.ite (measurableSet_lt hA hB)
              ((hL m).sub (hpsl m.1)) measurable_const).mul
            (((measurable_pi_apply i).sub hA).max measurable_const)
        · have hA : Measurable (fun x : Fin n → ℝ ↦ gapA (x ∘ perm) m) :=
            measurable_pi_apply (perm ⟨m.1, by omega⟩)
          have hB : Measurable (fun x : Fin n → ℝ ↦ gapB (x ∘ perm) m) :=
            measurable_pi_apply (perm ⟨m.1 + 1, by omega⟩)
          have hU : Measurable (fun x : Fin n → ℝ ↦ gapU (x ∘ perm) (pr p) m) :=
            hA.add ((hB.sub hA).const_mul (pr p m))
          exact (Measurable.ite (measurableSet_lt hA hB)
              ((hs m).sub (hL m)) measurable_const).mul
            (((measurable_pi_apply i).sub hU).max measurable_const)
        · exact (hpsl (n - 1)).neg.mul
            (((measurable_pi_apply i).sub
              (measurable_pi_apply (perm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))).max
              measurable_const)
  have hval_meas : ∀ i : Fin n, Measurable (fun x : Fin n → ℝ ↦ pwlCand σ hn b p x (x i)) :=
    fun i ↦ by
      have heq : (fun x : Fin n → ℝ ↦ pwlCand σ hn b p x (x i)) =
          fun x ↦ if x ∈ Adm then
            gapFun hn (x ∘ Tuple.sort x) (β₀ x) (L x) (s x) (pr p) (x i)
          else sampleMean x := funext fun x ↦ by
        by_cases hx : x ∈ Adm
        · have hx' := hx
          simp only [Adm, Set.mem_ofPred_eq, β₀, L, s] at hx'
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
            pwlCand, ite_eq_left_iff.mpr (fun h ↦ absurd hx' h)]
        · have hx' := hx
          simp only [Adm, Set.mem_ofPred_eq, β₀, L, s] at hx'
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
            pwlCand, ite_eq_right_iff.mpr (fun h ↦ absurd h hx')]
      rw [heq]
      exact Measurable.ite hAdm_meas (hgapFun_meas i) hmean
  have hrd_gapFun_meas : ∀ i : Fin n, Measurable (fun x : Fin n → ℝ ↦
      rightDeriv (gapFun hn (x ∘ Tuple.sort x) (β₀ x) (L x) (s x) (pr p)) (x i)) := fun i ↦ by
    have heq : (fun x : Fin n → ℝ ↦
          rightDeriv (gapFun hn (x ∘ Tuple.sort x) (β₀ x) (L x) (s x) (pr p)) (x i)) =
        fun x ↦ ∑ m : Fin (n - 1),
          if gapA (x ∘ Tuple.sort x) m < gapB (x ∘ Tuple.sort x) m ∧
              gapA (x ∘ Tuple.sort x) m ≤ x i ∧ x i < gapB (x ∘ Tuple.sort x) m then L x m
          else 0 := funext fun x ↦
      rightDeriv_gapFun_sample hn x (β₀ x) (L x) (s x) (pr p) (pr_mem_Ioo p) i
    rw [heq]
    refine measurable_comp_tuple_sort (fun perm x ↦ ∑ m : Fin (n - 1),
      if gapA (x ∘ perm) m < gapB (x ∘ perm) m ∧ gapA (x ∘ perm) m ≤ x i ∧ x i < gapB (x ∘ perm) m
      then L x m else 0) fun perm ↦ Finset.measurable_sum Finset.univ fun m _ ↦ ?_
    have hA : Measurable (fun x : Fin n → ℝ ↦ gapA (x ∘ perm) m) :=
      measurable_pi_apply (perm ⟨m.1, by omega⟩)
    have hB : Measurable (fun x : Fin n → ℝ ↦ gapB (x ∘ perm) m) :=
      measurable_pi_apply (perm ⟨m.1 + 1, by omega⟩)
    have hcond : MeasurableSet {x : Fin n → ℝ | gapA (x ∘ perm) m < gapB (x ∘ perm) m ∧
        gapA (x ∘ perm) m ≤ x i ∧ x i < gapB (x ∘ perm) m} :=
      (measurableSet_lt hA hB).inter
        ((measurableSet_le hA (measurable_pi_apply i)).inter
          (measurableSet_lt (measurable_pi_apply i) hB))
    exact Measurable.ite hcond (hL m) measurable_const
  have hrd_cand_meas : ∀ i : Fin n,
      Measurable (fun x : Fin n → ℝ ↦ rightDeriv (pwlCand σ hn b p x) (x i)) := fun i ↦ by
    have heq : (fun x : Fin n → ℝ ↦ rightDeriv (pwlCand σ hn b p x) (x i)) =
        fun x ↦ if x ∈ Adm then
          rightDeriv (gapFun hn (x ∘ Tuple.sort x) (β₀ x) (L x) (s x) (pr p)) (x i)
        else 0 := funext fun x ↦ by
      by_cases hx : x ∈ Adm
      · have hx' := hx
        simp only [Adm, Set.mem_ofPred_eq, β₀, L, s] at hx'
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
          pwlCand, ite_eq_left_iff.mpr (fun h ↦ absurd hx' h)]
      · have hx' := hx
        simp only [Adm, Set.mem_ofPred_eq, β₀, L, s] at hx'
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
          pwlCand, ite_eq_right_iff.mpr (fun h ↦ absurd h hx'), rightDeriv_const_eq_zero]
    rw [heq]
    exact Measurable.ite hAdm_meas (hrd_gapFun_meas i) measurable_const
  refine ⟨hval_meas, ?_⟩
  simp_rw [sureLossRight_def]
  exact (((Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).sub (hval_meas i)).pow_const 2).const_mul _).add
    ((Finset.measurable_sum Finset.univ fun i _ ↦ hrd_cand_meas i).const_mul _)).sub_const _

private lemma prevSlope_smul {n : ℕ} (y : Fin n → ℝ) (α : ℝ) (s : Fin (n - 1) → ℝ) (k : ℕ) :
    prevSlope y (fun m ↦ α * s m) k = α * prevSlope y s k := by
  induction k with
  | zero => simp [prevSlope_zero]
  | succ k ih =>
    simp only [prevSlope_succ]
    split_ifs with hk hgap
    · rfl
    · exact ih
    · exact ih

private lemma prevSlope_sub_abs_le {n : ℕ} (y : Fin n → ℝ) (s₁ s₂ : Fin (n - 1) → ℝ)
    {δ₁ : ℝ} (hδ₁ : 0 ≤ δ₁) (hs : ∀ m, |s₁ m - s₂ m| ≤ δ₁) (k : ℕ) :
    |prevSlope y s₁ k - prevSlope y s₂ k| ≤ δ₁ := by
  induction k with
  | zero => simpa [prevSlope_zero] using hδ₁
  | succ k ih =>
    simp only [prevSlope_succ]
    split_ifs with hk hgap
    · exact hs ⟨k, hk⟩
    · exact ih
    · exact ih

private lemma gapW_smul {n : ℕ} (y : Fin n → ℝ) (α : ℝ) (L s : Fin (n - 1) → ℝ)
    (k : Fin ((n - 1) + (n - 1) + 1)) :
    gapW y (fun m ↦ α * L m) (fun m ↦ α * s m) k = α * gapW y L s k := by
  induction k using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left m =>
      simp only [gapW_def, Fin.append_left]
      split_ifs <;> [rw [prevSlope_smul]; skip] <;> ring
    | right m =>
      simp only [gapW_def, Fin.append_left, Fin.append_right]
      split_ifs <;> ring
  | right _ =>
    simp only [gapW_def, Fin.append_right, prevSlope_smul]; ring

private lemma gapFun_convex_shift {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (mid α β₀ : ℝ)
    (L s r : Fin (n - 1) → ℝ) (t : ℝ) :
    gapFun hn y ((1 - α) * mid + α * β₀) (fun m ↦ α * L m) (fun m ↦ α * s m) r t =
      (1 - α) * mid + α * gapFun hn y β₀ L s r t := by
  simp_rw [gapFun_def, gapW_smul, mul_assoc, ← Finset.mul_sum]; ring

private lemma gapEnd_convex_shift {n : ℕ} (y : Fin n → ℝ) (mid α β₀ : ℝ)
    (L s r : Fin (n - 1) → ℝ) :
    gapEnd y ((1 - α) * mid + α * β₀) (fun m ↦ α * L m) (fun m ↦ α * s m) r =
      (1 - α) * mid + α * gapEnd y β₀ L s r := by
  simp_rw [gapEnd_def]
  have hsum : ∑ m : Fin (n - 1),
        (if gapA y m < gapB y m then (α * L m * r m + α * s m * (1 - r m)) *
          (gapB y m - gapA y m) else 0) =
      α * ∑ m : Fin (n - 1),
        (if gapA y m < gapB y m then (L m * r m + s m * (1 - r m)) *
          (gapB y m - gapA y m) else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
  rw [hsum]; ring

private lemma gapTV_smul {n : ℕ} (y : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) (L s : Fin (n - 1) → ℝ) :
    gapTV y (fun m ↦ α * L m) (fun m ↦ α * s m) = α * gapTV y L s := by
  simp_rw [gapTV_def, gapW_smul, abs_mul, abs_of_nonneg hα, ← Finset.mul_sum]

private lemma gapTV_sub_abs_le {n : ℕ} (y : Fin n → ℝ) (L₁ s₁ L₂ s₂ : Fin (n - 1) → ℝ)
    {δ₁ : ℝ} (hδ₁ : 0 ≤ δ₁) (hL : ∀ m, |L₁ m - L₂ m| ≤ δ₁) (hs : ∀ m, |s₁ m - s₂ m| ≤ δ₁) :
    |gapTV y L₁ s₁ - gapTV y L₂ s₂| ≤ (4 * (n : ℝ) + 1) * δ₁ := by
  rw [gapTV_eq, gapTV_eq]
  set A₁ := ∑ m : Fin (n - 1), |if gapA y m < gapB y m then L₁ m - prevSlope y s₁ m.1 else 0|
  set A₂ := ∑ m : Fin (n - 1), |if gapA y m < gapB y m then s₁ m - L₁ m else 0|
  set A₃ := |prevSlope y s₁ (n - 1)|
  set B₁ := ∑ m : Fin (n - 1), |if gapA y m < gapB y m then L₂ m - prevSlope y s₂ m.1 else 0|
  set B₂ := ∑ m : Fin (n - 1), |if gapA y m < gapB y m then s₂ m - L₂ m else 0|
  set B₃ := |prevSlope y s₂ (n - 1)|
  have h1 : |A₁ - B₁| ≤ 2 * (n : ℝ) * δ₁ := by
    dsimp only [A₁, B₁]
    rw [← Finset.sum_sub_distrib]
    calc |∑ m : Fin (n - 1),
            (|if gapA y m < gapB y m then L₁ m - prevSlope y s₁ m.1 else 0| -
              |if gapA y m < gapB y m then L₂ m - prevSlope y s₂ m.1 else 0|)|
        ≤ ∑ m : Fin (n - 1),
            |(|if gapA y m < gapB y m then L₁ m - prevSlope y s₁ m.1 else 0| -
              |if gapA y m < gapB y m then L₂ m - prevSlope y s₂ m.1 else 0|)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin (n - 1), (2 * δ₁) := Finset.sum_le_sum fun m _ ↦ by
          refine (abs_abs_sub_abs_le _ _).trans ?_
          by_cases hgap : gapA y m < gapB y m
          · simp only [hgap, ↓reduceIte]
            rw [show (L₁ m - prevSlope y s₁ m.1) - (L₂ m - prevSlope y s₂ m.1) =
              (L₁ m - L₂ m) - (prevSlope y s₁ m.1 - prevSlope y s₂ m.1) by ring]
            exact (abs_sub _ _).trans (by linarith [hL m, prevSlope_sub_abs_le y s₁ s₂ hδ₁ hs m.1])
          · simp [hgap]; linarith
      _ = ((n - 1 : ℕ) : ℝ) * (2 * δ₁) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 * δ₁) := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.sub_le n 1)) (by positivity)
      _ = 2 * (n : ℝ) * δ₁ := by ring
  have h2 : |A₂ - B₂| ≤ 2 * (n : ℝ) * δ₁ := by
    dsimp only [A₂, B₂]
    rw [← Finset.sum_sub_distrib]
    calc |∑ m : Fin (n - 1),
            (|if gapA y m < gapB y m then s₁ m - L₁ m else 0| -
              |if gapA y m < gapB y m then s₂ m - L₂ m else 0|)|
        ≤ ∑ m : Fin (n - 1),
            |(|if gapA y m < gapB y m then s₁ m - L₁ m else 0| -
              |if gapA y m < gapB y m then s₂ m - L₂ m else 0|)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin (n - 1), (2 * δ₁) := Finset.sum_le_sum fun m _ ↦ by
          refine (abs_abs_sub_abs_le _ _).trans ?_
          by_cases hgap : gapA y m < gapB y m
          · simp only [hgap, ↓reduceIte]
            rw [show (s₁ m - L₁ m) - (s₂ m - L₂ m) = (s₁ m - s₂ m) - (L₁ m - L₂ m) by ring]
            exact (abs_sub _ _).trans (by linarith [hL m, hs m])
          · simp [hgap]; linarith
      _ = ((n - 1 : ℕ) : ℝ) * (2 * δ₁) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (2 * δ₁) := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.sub_le n 1)) (by positivity)
      _ = 2 * (n : ℝ) * δ₁ := by ring
  have h3 : |A₃ - B₃| ≤ δ₁ :=
    (abs_abs_sub_abs_le _ _).trans (prevSlope_sub_abs_le y s₁ s₂ hδ₁ hs (n - 1))
  rw [show (A₁ + A₂ + A₃) - (B₁ + B₂ + B₃) = (A₁ - B₁) + (A₂ - B₂) + (A₃ - B₃) by ring]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)

private lemma gapEnd_sub_abs_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (β₀₁ β₀₂ : ℝ) (L₁ s₁ r₁ L₂ s₂ r₂ : Fin (n - 1) → ℝ)
    (hr₁ : ∀ m, 0 ≤ r₁ m ∧ r₁ m ≤ 1)
    {δ₀ δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hβ₀ : |β₀₁ - β₀₂| ≤ δ₀) (hL : ∀ m, |L₁ m - L₂ m| ≤ δ₁)
    (hs : ∀ m, |s₁ m - s₂ m| ≤ δ₁) (hr : ∀ m, |r₁ m - r₂ m| ≤ δ₂) :
    let y := x ∘ Tuple.sort x
    let Δ := sampleMax hn x - sampleMin hn x
    |gapEnd y β₀₁ L₁ s₁ r₁ - gapEnd y β₀₂ L₂ s₂ r₂| ≤
      δ₀ + (∑ m : Fin (n - 1), (2 * δ₁ + (|L₂ m| + |s₂ m|) * δ₂)) * Δ := by
  intro y Δ
  have hy_mono : Monotone y := Tuple.monotone_sort x
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (sampleMin_le_sampleMax hn x)
  have hgap_bd : ∀ m : Fin (n - 1), |gapB y m - gapA y m| ≤ Δ := fun m ↦ by
    have h1 : sampleMin hn x ≤ gapA y m :=
      (sorted_eq_sampleMin hn x).symm.trans_le (hy_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    have h2 : gapA y m ≤ gapB y m := hy_mono (Fin.mk_le_mk.mpr (Nat.le_succ m.1))
    have h3 : gapB y m ≤ sampleMax hn x :=
      (hy_mono (Fin.mk_le_mk.mpr (by omega))).trans (sorted_eq_sampleMax hn x).le
    rw [abs_of_nonneg (sub_nonneg.mpr h2)]
    dsimp [Δ]; linarith
  have hterm : ∀ m : Fin (n - 1),
      |(if gapA y m < gapB y m then
          (L₁ m * r₁ m + s₁ m * (1 - r₁ m)) * (gapB y m - gapA y m) else 0) -
        (if gapA y m < gapB y m then
          (L₂ m * r₂ m + s₂ m * (1 - r₂ m)) * (gapB y m - gapA y m) else 0)| ≤
        (2 * δ₁ + (|L₂ m| + |s₂ m|) * δ₂) * Δ := fun m ↦ by
    by_cases hgap : gapA y m < gapB y m
    · simp only [hgap, ↓reduceIte]
      have hLr : |L₁ m * r₁ m - L₂ m * r₂ m| ≤ δ₁ + |L₂ m| * δ₂ := by
        rw [show L₁ m * r₁ m - L₂ m * r₂ m =
          (L₁ m - L₂ m) * r₁ m + L₂ m * (r₁ m - r₂ m) by ring]
        have hr1 : |r₁ m| ≤ 1 := abs_le.mpr ⟨by linarith [(hr₁ m).1], (hr₁ m).2⟩
        exact (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul]
          have hA : |L₁ m - L₂ m| * |r₁ m| ≤ δ₁ :=
            (mul_le_mul_of_nonneg_right (hL m) (abs_nonneg _)).trans
              (mul_le_of_le_one_right hδ₁ hr1)
          have hB : |L₂ m| * |r₁ m - r₂ m| ≤ |L₂ m| * δ₂ :=
            mul_le_mul_of_nonneg_left (hr m) (abs_nonneg _)
          linarith)
      have hsr : |s₁ m * (1 - r₁ m) - s₂ m * (1 - r₂ m)| ≤ δ₁ + |s₂ m| * δ₂ := by
        rw [show s₁ m * (1 - r₁ m) - s₂ m * (1 - r₂ m) =
          (s₁ m - s₂ m) * (1 - r₁ m) - s₂ m * (r₁ m - r₂ m) by ring]
        have hr1' : |1 - r₁ m| ≤ 1 := abs_le.mpr ⟨by linarith [(hr₁ m).2], by linarith [(hr₁ m).1]⟩
        exact (abs_sub _ _).trans (by
          rw [abs_mul, abs_mul]
          have hA : |s₁ m - s₂ m| * |1 - r₁ m| ≤ δ₁ :=
            (mul_le_mul_of_nonneg_right (hs m) (abs_nonneg _)).trans
              (mul_le_of_le_one_right hδ₁ hr1')
          have hB : |s₂ m| * |r₁ m - r₂ m| ≤ |s₂ m| * δ₂ :=
            mul_le_mul_of_nonneg_left (hr m) (abs_nonneg _)
          linarith)
      rw [← sub_mul, abs_mul]
      refine mul_le_mul ?_ (hgap_bd m) (abs_nonneg _) (by positivity)
      rw [show (L₁ m * r₁ m + s₁ m * (1 - r₁ m)) - (L₂ m * r₂ m + s₂ m * (1 - r₂ m)) =
        (L₁ m * r₁ m - L₂ m * r₂ m) + (s₁ m * (1 - r₁ m) - s₂ m * (1 - r₂ m)) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    · simp only [hgap, ↓reduceIte, sub_self, abs_zero]
      exact mul_nonneg (by positivity) hΔ_nn
  rw [gapEnd_def, gapEnd_def, show (β₀₁ + ∑ m : Fin (n - 1),
        if gapA y m < gapB y m then (L₁ m * r₁ m + s₁ m * (1 - r₁ m)) * (gapB y m - gapA y m)
        else 0) -
      (β₀₂ + ∑ m : Fin (n - 1),
        if gapA y m < gapB y m then (L₂ m * r₂ m + s₂ m * (1 - r₂ m)) * (gapB y m - gapA y m)
        else 0) =
      (β₀₁ - β₀₂) + ∑ m : Fin (n - 1),
        ((if gapA y m < gapB y m then (L₁ m * r₁ m + s₁ m * (1 - r₁ m)) * (gapB y m - gapA y m)
          else 0) -
        (if gapA y m < gapB y m then (L₂ m * r₂ m + s₂ m * (1 - r₂ m)) * (gapB y m - gapA y m)
          else 0)) from by rw [Finset.sum_sub_distrib]; ring]
  refine (abs_add_le _ _).trans (add_le_add hβ₀ ?_)
  calc |∑ m : Fin (n - 1), _| ≤ ∑ m : Fin (n - 1), _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin (n - 1), (2 * δ₁ + (|L₂ m| + |s₂ m|) * δ₂) * Δ :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = (∑ m : Fin (n - 1), (2 * δ₁ + (|L₂ m| + |s₂ m|) * δ₂)) * Δ :=
        (Finset.sum_mul _ _ _).symm

private lemma sum_range_dite_fin' {M : ℕ} (f : Fin M → ℝ) :
    (∑ m ∈ Finset.range M, if hm : m < M then f ⟨m, hm⟩ else 0) = ∑ m : Fin M, f m := by
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ if hm : m < M then f ⟨m, hm⟩ else 0)]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [m.isLt]

private lemma gapHinge_sum_eq' {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : Monotone y)
    (L s r : Fin (n - 1) → ℝ) (φ : ℝ → ℝ) :
    ∑ k : Fin ((n - 1) + (n - 1) + 1), gapW y L s k * φ (gapUAll hn y r k) =
      ∑ m : Fin (n - 1), if gapA y m < gapB y m then
        L m * φ (gapA y m) + (s m - L m) * φ (gapU y r m) - s m * φ (gapB y m) else 0 := by
  let tL (m : ℕ) : ℝ := if hm : m < n - 1 then
    if gapA y ⟨m, hm⟩ < gapB y ⟨m, hm⟩ then
      (L ⟨m, hm⟩ - prevSlope y s m) * φ (gapA y ⟨m, hm⟩) +
        (s ⟨m, hm⟩ - L ⟨m, hm⟩) * φ (gapU y r ⟨m, hm⟩) else 0 else 0
  let tR (m : ℕ) : ℝ := if hm : m < n - 1 then
    if gapA y ⟨m, hm⟩ < gapB y ⟨m, hm⟩ then
      L ⟨m, hm⟩ * φ (gapA y ⟨m, hm⟩) + (s ⟨m, hm⟩ - L ⟨m, hm⟩) * φ (gapU y r ⟨m, hm⟩) -
        s ⟨m, hm⟩ * φ (gapB y ⟨m, hm⟩) else 0 else 0
  have hprefix : ∀ (k : ℕ) (hk : k ≤ n - 1), (-prevSlope y s k) * φ (y ⟨k, by omega⟩) +
      ∑ m ∈ Finset.range k, tL m = ∑ m ∈ Finset.range k, tR m := fun k hk ↦ by
    induction k with
    | zero => simp [prevSlope_zero]
    | succ k ih =>
      have hk_lt : k < n - 1 := by omega
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hIH := ih (by omega)
      rw [prevSlope_succ]; simp only [hk_lt, ↓reduceDIte]
      dsimp only [tL, tR] at hIH ⊢
      simp only [gapA_def, gapB_def] at hIH ⊢
      simp only [hk_lt, ↓reduceDIte]
      by_cases hgap : y ⟨k, by omega⟩ < y ⟨k + 1, by omega⟩
      · simp only [hgap, ↓reduceIte]; linarith
      · have heq : y ⟨k, by omega⟩ = y ⟨k + 1, by omega⟩ :=
          le_antisymm (hy (Fin.mk_le_mk.mpr (Nat.le_succ k))) (not_lt.mp hgap)
        simp only [hgap, ↓reduceIte, add_zero]; rw [← heq]; linarith
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [gapW_def, gapUAll_def, Fin.append_left, Fin.append_right, Fin.sum_univ_one]
  rw [← Finset.sum_add_distrib, ← sum_range_dite_fin', ← sum_range_dite_fin', add_comm]
  refine Eq.trans ?_ (hprefix (n - 1) le_rfl)
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [tL]; split_ifs <;> simp

private lemma gapFun_hinge_sub_abs_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (β₀₁ β₀₂ : ℝ) (L₁ s₁ r₁ L₂ s₂ r₂ : Fin (n - 1) → ℝ)
    (hr₁ : ∀ m, 0 ≤ r₁ m ∧ r₁ m ≤ 1) (_hr₂ : ∀ m, 0 ≤ r₂ m ∧ r₂ m ≤ 1)
    {δ₀ δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hβ₀ : |β₀₁ - β₀₂| ≤ δ₀) (hL : ∀ m, |L₁ m - L₂ m| ≤ δ₁)
    (hs : ∀ m, |s₁ m - s₂ m| ≤ δ₁) (hr : ∀ m, |r₁ m - r₂ m| ≤ δ₂) (t : ℝ) :
    let y := x ∘ Tuple.sort x
    let Δ := sampleMax hn x - sampleMin hn x
    |gapFun hn y β₀₁ L₁ s₁ r₁ t - gapFun hn y β₀₂ L₂ s₂ r₂ t| ≤
      δ₀ + (∑ m : Fin (n - 1), (2 * δ₁ + 2 * (|L₂ m| + |s₂ m|) * δ₂)) * Δ := by
  intro y Δ
  have hy_mono : Monotone y := Tuple.monotone_sort x
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (sampleMin_le_sampleMax hn x)
  have hgap_bd : ∀ m : Fin (n - 1), |gapB y m - gapA y m| ≤ Δ := fun m ↦ by
    have h1 : sampleMin hn x ≤ gapA y m :=
      (sorted_eq_sampleMin hn x).symm.trans_le (hy_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    have h2 : gapA y m ≤ gapB y m := hy_mono (Fin.mk_le_mk.mpr (Nat.le_succ m.1))
    have h3 : gapB y m ≤ sampleMax hn x :=
      (hy_mono (Fin.mk_le_mk.mpr (by omega))).trans (sorted_eq_sampleMax hn x).le
    rw [abs_of_nonneg (sub_nonneg.mpr h2)]
    dsimp [Δ]; linarith
  have hpiece_eq : ∀ (β₀ : ℝ) (L s r : Fin (n - 1) → ℝ),
      gapFun hn y β₀ L s r t = β₀ + ∑ m : Fin (n - 1), if gapA y m < gapB y m then
        L m * (max (t - gapA y m) 0 - max (t - gapU y r m) 0) +
          s m * (max (t - gapU y r m) 0 - max (t - gapB y m) 0) else 0 := fun β₀ L s r ↦ by
    rw [gapFun_def, gapHinge_sum_eq' hn hy_mono L s r (fun z ↦ max (t - z) 0)]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
  have hmax_diff_le : ∀ a b : ℝ, |max (t - a) 0 - max (t - b) 0| ≤ |b - a| := fun a b ↦ by
    rw [abs_le, max_def, max_def]
    split_ifs <;> constructor <;>
      linarith [neg_abs_le (b - a), le_abs_self (b - a), abs_nonneg (b - a)]
  have hA_U : ∀ (r : Fin (n - 1) → ℝ) (hr_mem : ∀ m, 0 ≤ r m ∧ r m ≤ 1) (m : Fin (n - 1)),
      |max (t - gapA y m) 0 - max (t - gapU y r m) 0| ≤ Δ := fun r hr_mem m ↦ by
    refine (hmax_diff_le _ _).trans ?_
    have h2 : gapA y m ≤ gapB y m := hy_mono (Fin.mk_le_mk.mpr (Nat.le_succ m.1))
    have hU : gapU y r m - gapA y m = r m * (gapB y m - gapA y m) := by rw [gapU_def]; ring
    rw [hU, abs_mul, abs_of_nonneg (hr_mem m).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hr_mem m).2).trans (hgap_bd m)
  have hU_B : ∀ (r : Fin (n - 1) → ℝ) (hr_mem : ∀ m, 0 ≤ r m ∧ r m ≤ 1) (m : Fin (n - 1)),
      |max (t - gapU y r m) 0 - max (t - gapB y m) 0| ≤ Δ := fun r hr_mem m ↦ by
    refine (hmax_diff_le _ _).trans ?_
    have h2 : gapA y m ≤ gapB y m := hy_mono (Fin.mk_le_mk.mpr (Nat.le_succ m.1))
    have hU : gapB y m - gapU y r m = (1 - r m) * (gapB y m - gapA y m) := by
      rw [gapU_def]; ring
    rw [hU, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hr_mem m).2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hr_mem m).1])).trans (hgap_bd m)
  have hU_diff : ∀ m : Fin (n - 1), |gapU y r₁ m - gapU y r₂ m| ≤ δ₂ * Δ := fun m ↦ by
    have hU : gapU y r₁ m - gapU y r₂ m = (r₁ m - r₂ m) * (gapB y m - gapA y m) := by
      rw [gapU_def, gapU_def]; ring
    rw [hU, abs_mul]
    exact mul_le_mul (hr m) (hgap_bd m) (abs_nonneg _) hδ₂
  rw [hpiece_eq β₀₁ L₁ s₁ r₁, hpiece_eq β₀₂ L₂ s₂ r₂,
    show (β₀₁ + ∑ m : Fin (n - 1), if gapA y m < gapB y m then
        L₁ m * (max (t - gapA y m) 0 - max (t - gapU y r₁ m) 0) +
          s₁ m * (max (t - gapU y r₁ m) 0 - max (t - gapB y m) 0) else 0) -
      (β₀₂ + ∑ m : Fin (n - 1), if gapA y m < gapB y m then
        L₂ m * (max (t - gapA y m) 0 - max (t - gapU y r₂ m) 0) +
          s₂ m * (max (t - gapU y r₂ m) 0 - max (t - gapB y m) 0) else 0) =
      (β₀₁ - β₀₂) + ∑ m : Fin (n - 1),
        ((if gapA y m < gapB y m then
            L₁ m * (max (t - gapA y m) 0 - max (t - gapU y r₁ m) 0) +
              s₁ m * (max (t - gapU y r₁ m) 0 - max (t - gapB y m) 0) else 0) -
          (if gapA y m < gapB y m then
            L₂ m * (max (t - gapA y m) 0 - max (t - gapU y r₂ m) 0) +
              s₂ m * (max (t - gapU y r₂ m) 0 - max (t - gapB y m) 0) else 0)) from by
      rw [Finset.sum_sub_distrib]; ring]
  refine (abs_add_le _ _).trans (add_le_add hβ₀ ?_)
  calc |∑ m : Fin (n - 1), _| ≤ ∑ m : Fin (n - 1), _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin (n - 1), (2 * δ₁ + 2 * (|L₂ m| + |s₂ m|) * δ₂) * Δ := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        by_cases hgap : gapA y m < gapB y m
        · simp only [hgap, ↓reduceIte]
          let D₁ := max (t - gapA y m) 0 - max (t - gapU y r₁ m) 0
          let D₂ := max (t - gapA y m) 0 - max (t - gapU y r₂ m) 0
          let E₁ := max (t - gapU y r₁ m) 0 - max (t - gapB y m) 0
          let E₂ := max (t - gapU y r₂ m) 0 - max (t - gapB y m) 0
          have hD1 : |D₁| ≤ Δ := hA_U r₁ hr₁ m
          have hE1 : |E₁| ≤ Δ := hU_B r₁ hr₁ m
          have hD12 : |D₁ - D₂| ≤ δ₂ * Δ := by
            dsimp only [D₁, D₂]
            rw [show (max (t - gapA y m) 0 - max (t - gapU y r₁ m) 0) -
                (max (t - gapA y m) 0 - max (t - gapU y r₂ m) 0) =
              max (t - gapU y r₂ m) 0 - max (t - gapU y r₁ m) 0 by ring]
            exact (hmax_diff_le _ _).trans (hU_diff m)
          have hE12 : |E₁ - E₂| ≤ δ₂ * Δ := by
            dsimp only [E₁, E₂]
            rw [show (max (t - gapU y r₁ m) 0 - max (t - gapB y m) 0) -
                (max (t - gapU y r₂ m) 0 - max (t - gapB y m) 0) =
              max (t - gapU y r₁ m) 0 - max (t - gapU y r₂ m) 0 by ring]
            exact (hmax_diff_le _ _).trans (by rw [abs_sub_comm]; exact hU_diff m)
          have hLterm : |L₁ m * D₁ - L₂ m * D₂| ≤ δ₁ * Δ + |L₂ m| * (δ₂ * Δ) := by
            rw [show L₁ m * D₁ - L₂ m * D₂ = (L₁ m - L₂ m) * D₁ + L₂ m * (D₁ - D₂) by ring]
            exact (abs_add_le _ _).trans (by
              rw [abs_mul, abs_mul]
              exact add_le_add (mul_le_mul (hL m) hD1 (abs_nonneg _) hδ₁)
                (mul_le_mul_of_nonneg_left hD12 (abs_nonneg _)))
          have hsterm : |s₁ m * E₁ - s₂ m * E₂| ≤ δ₁ * Δ + |s₂ m| * (δ₂ * Δ) := by
            rw [show s₁ m * E₁ - s₂ m * E₂ = (s₁ m - s₂ m) * E₁ + s₂ m * (E₁ - E₂) by ring]
            exact (abs_add_le _ _).trans (by
              rw [abs_mul, abs_mul]
              exact add_le_add (mul_le_mul (hs m) hE1 (abs_nonneg _) hδ₁)
                (mul_le_mul_of_nonneg_left hE12 (abs_nonneg _)))
          rw [show (L₁ m * D₁ + s₁ m * E₁) - (L₂ m * D₂ + s₂ m * E₂) =
            (L₁ m * D₁ - L₂ m * D₂) + (s₁ m * E₁ - s₂ m * E₂) by ring]
          have hnn : 0 ≤ (|L₂ m| + |s₂ m|) * δ₂ * Δ := by positivity
          exact (abs_add_le _ _).trans (by linarith)
        · simp only [hgap, ↓reduceIte, sub_self, abs_zero]
          exact mul_nonneg (by positivity) hΔ_nn
    _ = (∑ m : Fin (n - 1), (2 * δ₁ + 2 * (|L₂ m| + |s₂ m|) * δ₂)) * Δ :=
        (Finset.sum_mul _ _ _).symm

private lemma pwlCand_rat_approx {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    (x : Fin n → ℝ) (hΛ_pos : 0 < lambdaBound hn b x) (β₀' : ℝ)
    (L' s' r₀ : Fin (n - 1) → ℝ)
    (hcond : ∀ m, 0 ≤ L' m ∧ 0 ≤ s' m ∧ 0 < r₀ m ∧ r₀ m < 1)
    {δ_sh η : ℝ} (hδ_sh_pos : 0 < δ_sh) (hη : 0 < η)
    (hq₀_lo : δ_sh / 2 ≤ (β₀' - (sampleMin hn x - b)) / lambdaBound hn b x)
    (hq₀_hi : (β₀' - (sampleMin hn x - b)) / lambdaBound hn b x ≤ 1 - δ_sh / 2)
    (hend_margin : gapEnd (x ∘ Tuple.sort x) β₀' L' s' r₀ ≤
      sampleMax hn x + b - δ_sh * lambdaBound hn b x / 2)
    (htv_margin : gapTV (x ∘ Tuple.sort x) L' s' ≤
      tauBound σ hn b x - δ_sh * tauBound σ hn b x) :
    ∃ k : ℕ, sureLossRight σ (pwlCand σ hn b (enumPwlParam n k) x) x ≤
      sureLossRight σ (gapFun hn (x ∘ Tuple.sort x) β₀' L' s' r₀) x + η / 2 := by
  let y := x ∘ Tuple.sort x
  let Λ : ℝ := lambdaBound hn b x
  let T : ℝ := tauBound σ hn b x
  let g_sh : ℝ → ℝ := gapFun hn y β₀' L' s' r₀
  have hΛ_nn : 0 ≤ Λ := hΛ_pos.le
  have hT_pos : 0 < T := by
    dsimp [T]; rw [tauBound_def, ← lambdaBound_def hn b x]
    exact mul_pos (pow_pos (inv_pos.mpr hσ) 2) (pow_pos hΛ_pos 2)
  let q₀_star : ℝ := (β₀' - (sampleMin hn x - b)) / Λ
  let Δ : ℝ := sampleMax hn x - sampleMin hn x
  have hΔ_le : Δ ≤ Λ := by dsimp [Δ, Λ]; rw [lambdaBound_def]; linarith
  let S_ls : ℝ := ∑ m : Fin (n - 1), (|L' m| + |s' m|)
  have hS_nn : 0 ≤ S_ls := Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  let K_tot : ℝ := 1 + (4 * (n : ℝ) + 1) * T +
    (Λ + (2 * (n : ℝ) * T + 2 * S_ls) * Λ) +
    (2 * Λ + 2 * σ ^ 2 * (n : ℝ) * T) * (1 + Λ + (2 * (n : ℝ) * T + 2 * S_ls) * Λ)
  have hK_pos : 0 < K_tot := by positivity
  have hK_ge1 : 1 ≤ K_tot := by
    dsimp [K_tot]
    have hrest : 0 ≤ (4 * (n : ℝ) + 1) * T + (Λ + (2 * (n : ℝ) * T + 2 * S_ls) * Λ) +
        (2 * Λ + 2 * σ ^ 2 * (n : ℝ) * T) * (1 + Λ + (2 * (n : ℝ) * T + 2 * S_ls) * Λ) := by
      positivity
    linarith
  let margin : ℝ := min (δ_sh / 2) (min (δ_sh * Λ / 2) (min (δ_sh * T) (η / 2)))
  have hmargin_pos : 0 < margin :=
    lt_min (half_pos hδ_sh_pos)
      (lt_min (by positivity) (lt_min (mul_pos hδ_sh_pos hT_pos) (half_pos hη)))
  let δ : ℝ := margin / K_tot
  have hδ_pos : 0 < δ := div_pos hmargin_pos hK_pos
  have hδ_q₀ : δ ≤ δ_sh / 2 := (div_le_self hmargin_pos.le hK_ge1).trans (min_le_left _ _)
  have hq₀_btwn : max (0 : ℝ) (q₀_star - δ) < min (1 : ℝ) (q₀_star + δ) :=
    lt_min (max_lt zero_lt_one (by linarith)) (max_lt (by linarith) (by linarith))
  obtain ⟨q₀, hq₀_mem⟩ := exists_rat_btwn hq₀_btwn
  have hq₀_01 : (0 : ℝ) ≤ q₀ ∧ (q₀ : ℝ) ≤ 1 :=
    ⟨(le_max_left (0 : ℝ) (q₀_star - δ)).trans hq₀_mem.1.le,
      hq₀_mem.2.le.trans (min_le_left (1 : ℝ) (q₀_star + δ))⟩
  have hq₀_dist : |(q₀ : ℝ) - q₀_star| < δ :=
    abs_lt.mpr ⟨by linarith [(le_max_right (0 : ℝ) (q₀_star - δ)).trans_lt hq₀_mem.1],
      by linarith [hq₀_mem.2.trans_le (min_le_right (1 : ℝ) (q₀_star + δ))]⟩
  have hL_ex : ∀ m : Fin (n - 1), ∃ q : ℚ, 0 ≤ q ∧ |(q : ℝ) - L' m / T| < δ := fun m ↦ by
    obtain ⟨q, hql, hqr⟩ := exists_rat_btwn (lt_add_of_pos_right (L' m / T) hδ_pos)
    have hnn : 0 ≤ L' m / T := div_nonneg (hcond m).1 hT_pos.le
    exact ⟨q, Rat.cast_nonneg.mp (hnn.trans hql.le), abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hs_ex : ∀ m : Fin (n - 1), ∃ q : ℚ, 0 ≤ q ∧ |(q : ℝ) - s' m / T| < δ := fun m ↦ by
    obtain ⟨q, hql, hqr⟩ := exists_rat_btwn (lt_add_of_pos_right (s' m / T) hδ_pos)
    have hnn : 0 ≤ s' m / T := div_nonneg (hcond m).2.1 hT_pos.le
    exact ⟨q, Rat.cast_nonneg.mp (hnn.trans hql.le), abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hr_ex : ∀ m : Fin (n - 1), ∃ q : ℚ, 0 < q ∧ q < 1 ∧ |(q : ℝ) - r₀ m| < δ := fun m ↦ by
    have hlt : max (0 : ℝ) (r₀ m - δ) < min (1 : ℝ) (r₀ m + δ) :=
      lt_min (max_lt zero_lt_one (by linarith [(hcond m).2.2.2]))
        (max_lt (by linarith [(hcond m).2.2.1]) (by linarith))
    obtain ⟨q, hql, hqr⟩ := exists_rat_btwn hlt
    exact ⟨q, Rat.cast_pos.mp ((le_max_left (0 : ℝ) (r₀ m - δ)).trans_lt hql),
      (Rat.cast_lt (K := ℝ)).mp (by simpa using hqr.trans_le (min_le_left (1 : ℝ) (r₀ m + δ))),
      abs_lt.mpr ⟨by linarith [(le_max_right (0 : ℝ) (r₀ m - δ)).trans_lt hql],
        by linarith [hqr.trans_le (min_le_right (1 : ℝ) (r₀ m + δ))]⟩⟩
  choose qL hqL_nn hqL_dist using hL_ex
  choose qs hqs_nn hqs_dist using hs_ex
  choose qr hqr_pos hqr_lt hqr_dist using hr_ex
  let p : PwlParam n := (q₀, qL, qs, qr)
  obtain ⟨k, hk⟩ := surjective_enumPwlParam n p
  have hpQ0 : pQ0 p = q₀ := by
    dsimp [pQ0, p]; rw [min_eq_right hq₀_01.2, max_eq_right hq₀_01.1]
  have hpL : ∀ m, pL p m = qL m := fun m ↦ max_eq_right (Rat.cast_nonneg.mpr (hqL_nn m))
  have hps : ∀ m, ps p m = qs m := fun m ↦ max_eq_right (Rat.cast_nonneg.mpr (hqs_nn m))
  have hpr : ∀ m, pr p m = qr m := fun m ↦
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hqr_pos m, hqr_lt m⟩ h
  let β₁ : ℝ := (sampleMin hn x - b) + pQ0 p * Λ
  let L₁ : Fin (n - 1) → ℝ := fun m ↦ pL p m * T
  let s₁ : Fin (n - 1) → ℝ := fun m ↦ ps p m * T
  let r₁ : Fin (n - 1) → ℝ := pr p
  have hβ₁_diff : |β₁ - β₀'| ≤ Λ * δ := by
    have hq₀_mul : q₀_star * Λ = β₀' - (sampleMin hn x - b) := div_mul_cancel₀ _ hΛ_pos.ne'
    rw [show β₁ - β₀' = ((q₀ : ℝ) - q₀_star) * Λ by
        dsimp [β₁]; rw [hpQ0, sub_mul, hq₀_mul]; ring,
      abs_mul, abs_of_pos hΛ_pos]
    exact (mul_le_mul_of_nonneg_right hq₀_dist.le hΛ_pos.le).trans_eq (mul_comm _ _)
  have hL₁_diff : ∀ m, |L₁ m - L' m| ≤ T * δ := fun m ↦ by
    rw [show L₁ m - L' m = ((qL m : ℝ) - L' m / T) * T by
      dsimp [L₁]; rw [hpL]; field_simp [hT_pos.ne'], abs_mul, abs_of_pos hT_pos]
    exact (mul_le_mul_of_nonneg_right (hqL_dist m).le hT_pos.le).trans_eq (mul_comm _ _)
  have hs₁_diff : ∀ m, |s₁ m - s' m| ≤ T * δ := fun m ↦ by
    rw [show s₁ m - s' m = ((qs m : ℝ) - s' m / T) * T by
      dsimp [s₁]; rw [hps]; field_simp [hT_pos.ne'], abs_mul, abs_of_pos hT_pos]
    exact (mul_le_mul_of_nonneg_right (hqs_dist m).le hT_pos.le).trans_eq (mul_comm _ _)
  have hr₁_diff : ∀ m, |r₁ m - r₀ m| ≤ δ := fun m ↦ by
    dsimp [r₁]; rw [hpr]; exact (hqr_dist m).le
  have htv_adm : gapTV y L₁ s₁ ≤ T := by
    have h1 := gapTV_sub_abs_le y L₁ s₁ L' s' (by positivity) hL₁_diff hs₁_diff
    have h2 : (4 * (n : ℝ) + 1) * (T * δ) ≤ δ_sh * T := by
      have hm : margin ≤ δ_sh * T :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hcoef : (4 * (n : ℝ) + 1) * T ≤ K_tot := by
        dsimp [K_tot]
        have hrest : 0 ≤ 1 + (Λ + (2 * (n : ℝ) * T + 2 * S_ls) * Λ) +
            (2 * Λ + 2 * σ ^ 2 * (n : ℝ) * T) * (1 + Λ + (2 * (n : ℝ) * T + 2 * S_ls) * Λ) := by
          positivity
        linarith
      calc (4 * (n : ℝ) + 1) * (T * δ)
          = ((4 * (n : ℝ) + 1) * T / K_tot) * margin := by dsimp [δ]; ring
        _ ≤ 1 * margin := mul_le_mul_of_nonneg_right ((div_le_one hK_pos).mpr hcoef)
            hmargin_pos.le
        _ ≤ δ_sh * T := by linarith
    linarith [(abs_le.mp h1).2, htv_margin]
  have hsum_le_coef :
      ∑ m : Fin (n - 1), (2 * (T * δ) + (|L' m| + |s' m|) * δ) ≤
        (2 * (n : ℝ) * T + S_ls) * δ := by
    have hsplit : ∑ m : Fin (n - 1), (2 * (T * δ) + (|L' m| + |s' m|) * δ) =
        ((n - 1 : ℕ) : ℝ) * (2 * T * δ) + S_ls * δ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul]
      dsimp [S_ls]; ring
    rw [hsplit]
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
    have hmul : ((n - 1 : ℕ) : ℝ) * (2 * T * δ) ≤ (n : ℝ) * (2 * T * δ) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    linarith
  have hend_adm : gapEnd y β₁ L₁ s₁ r₁ ≤ sampleMax hn x + b := by
    have hr1_mem : ∀ m, 0 ≤ r₁ m ∧ r₁ m ≤ 1 := fun m ↦
      ⟨(pr_mem_Ioo p m).1.le, (pr_mem_Ioo p m).2.le⟩
    have h1 := gapEnd_sub_abs_le hn x β₁ β₀' L₁ s₁ r₁ L' s' r₀ hr1_mem
      (by positivity) hδ_pos.le hβ₁_diff hL₁_diff hs₁_diff hr₁_diff
    have hbound : Λ * δ + (2 * (n : ℝ) * T + S_ls) * δ * Λ ≤ δ_sh * Λ / 2 := by
      have hm : margin ≤ δ_sh * Λ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hcoef : Λ + (2 * (n : ℝ) * T + S_ls) * Λ ≤ K_tot := by
        dsimp [K_tot]
        have hS1 : (2 * (n : ℝ) * T + S_ls) * Λ ≤ (2 * (n : ℝ) * T + 2 * S_ls) * Λ :=
          mul_le_mul_of_nonneg_right (by linarith) hΛ_pos.le
        have hrest : 0 ≤ 1 + (4 * (n : ℝ) + 1) * T +
            (2 * Λ + 2 * σ ^ 2 * (n : ℝ) * T) * (1 + Λ + (2 * (n : ℝ) * T + 2 * S_ls) * Λ) := by
          positivity
        linarith
      calc Λ * δ + (2 * (n : ℝ) * T + S_ls) * δ * Λ
          = (Λ + (2 * (n : ℝ) * T + S_ls) * Λ) / K_tot * margin := by dsimp [δ]; ring
        _ ≤ 1 * margin := mul_le_mul_of_nonneg_right ((div_le_one hK_pos).mpr hcoef)
            hmargin_pos.le
        _ ≤ δ_sh * Λ / 2 := by linarith
    have hΔ_bd : (∑ m : Fin (n - 1), (2 * (T * δ) + (|L' m| + |s' m|) * δ)) * Δ ≤
        (2 * (n : ℝ) * T + S_ls) * δ * Λ :=
      mul_le_mul hsum_le_coef hΔ_le (sub_nonneg.mpr (sampleMin_le_sampleMax hn x)) (by positivity)
    linarith [(abs_le.mp h1).2, hend_margin]
  have hcand_eq : pwlCand σ hn b p x = gapFun hn y β₁ L₁ s₁ r₁ := by
    dsimp only [pwlCand]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hend_adm, htv_adm⟩ h
  have hval_diff : ∀ i : Fin n,
      |gapFun hn y β₁ L₁ s₁ r₁ (x i) - g_sh (x i)| ≤
        (Λ + (2 * (n : ℝ) * T + 2 * S_ls) * Λ) * δ := fun i ↦ by
    have hr1_mem : ∀ m, 0 ≤ r₁ m ∧ r₁ m ≤ 1 := fun m ↦
      ⟨(pr_mem_Ioo p m).1.le, (pr_mem_Ioo p m).2.le⟩
    have hr0_mem : ∀ m, 0 ≤ r₀ m ∧ r₀ m ≤ 1 := fun m ↦
      ⟨(hcond m).2.2.1.le, (hcond m).2.2.2.le⟩
    have h1 := gapFun_hinge_sub_abs_le hn x β₁ β₀' L₁ s₁ r₁ L' s' r₀ hr1_mem hr0_mem
      (by positivity) hδ_pos.le hβ₁_diff hL₁_diff hs₁_diff hr₁_diff (x i)
    have hsum2 : ∑ m : Fin (n - 1), (2 * (T * δ) + 2 * (|L' m| + |s' m|) * δ) ≤
        (2 * (n : ℝ) * T + 2 * S_ls) * δ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, show ∑ m : Fin (n - 1), 2 * (|L' m| + |s' m|) * δ = 2 * S_ls * δ by
          rw [← Finset.sum_mul, ← Finset.mul_sum]]
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
      have hmul : ((n - 1 : ℕ) : ℝ) * (2 * T * δ) ≤ (n : ℝ) * (2 * T * δ) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      linarith
    have hΔ_bd := mul_le_mul hsum2 hΔ_le (sub_nonneg.mpr (sampleMin_le_sampleMax hn x))
      (by positivity)
    linarith
  have hrd_diff : ∀ i : Fin n,
      |rightDeriv (gapFun hn y β₁ L₁ s₁ r₁) (x i) - rightDeriv g_sh (x i)| ≤
        (n : ℝ) * T * δ := fun i ↦ by
    rw [rightDeriv_gapFun_sample hn x β₁ L₁ s₁ r₁ (pr_mem_Ioo p) i,
      rightDeriv_gapFun_sample hn x β₀' L' s' r₀ (fun m ↦ (hcond m).2.2) i,
      ← Finset.sum_sub_distrib]
    calc |∑ m : Fin (n - 1), _| ≤ ∑ m : Fin (n - 1), _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin (n - 1), (T * δ) := Finset.sum_le_sum fun m _ ↦ by
          split_ifs
          · exact hL₁_diff m
          · rw [sub_self, abs_zero]; exact mul_nonneg hT_pos.le hδ_pos.le
      _ = ((n - 1 : ℕ) : ℝ) * (T * δ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (n : ℝ) * T * δ := by
          have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
          exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (mul_assoc _ _ _).symm
  have hloss_rat : sureLossRight σ (pwlCand σ hn b p x) x ≤ sureLossRight σ g_sh x + η / 2 := by
    rw [hcand_eq]
    have hg₁_mem := gapFun_mem_classD1 hn x β₁ L₁ s₁ r₁
      (fun m ↦ mul_nonneg (pL_nonneg p m) hT_pos.le)
      (fun m ↦ mul_nonneg (ps_nonneg p m) hT_pos.le)
      (pr_mem_Ioo p) (le_add_of_nonneg_right (mul_nonneg (pQ0_mem p).1 hΛ_nn)) hend_adm htv_adm
    have hβ₀'_lo : sampleMin hn x - b ≤ β₀' := by
      have hq := (le_div_iff₀ hΛ_pos).mp hq₀_lo
      have hnn : 0 ≤ δ_sh / 2 * Λ := by positivity
      linarith
    have hβ₀'_end : gapEnd y β₀' L' s' r₀ ≤ sampleMax hn x + b :=
      hend_margin.trans (sub_le_self _ (by positivity))
    have htv_sh : gapTV y L' s' ≤ T := htv_margin.trans (sub_le_self _ (by positivity))
    have hg_sh_mem := gapFun_mem_classD1 hn x β₀' L' s' r₀
      (fun m ↦ (hcond m).1) (fun m ↦ (hcond m).2.1) (fun m ↦ (hcond m).2.2)
      hβ₀'_lo hβ₀'_end htv_sh
    let D_rat := (Λ + (2 * (n : ℝ) * T + 2 * S_ls) * Λ) * δ
    have hsq_i : ∀ i : Fin n,
        (x i - gapFun hn y β₁ L₁ s₁ r₁ (x i)) ^ 2 - (x i - g_sh (x i)) ^ 2 ≤
          2 * Λ * D_rat := fun i ↦ by
      have hx_bd : |x i - g_sh (x i)| ≤ Λ := abs_le.mpr ⟨by
        dsimp [Λ]; rw [lambdaBound_def]
        linarith [sampleMin_le hn x i, (hg_sh_mem.1 (x i)).2, hb], by
        dsimp [Λ]; rw [lambdaBound_def]
        linarith [le_sampleMax hn x i, (hg_sh_mem.1 (x i)).1, hb]⟩
      have hx_rat : |x i - gapFun hn y β₁ L₁ s₁ r₁ (x i)| ≤ Λ := abs_le.mpr ⟨by
        dsimp [Λ]; rw [lambdaBound_def]
        linarith [sampleMin_le hn x i, (hg₁_mem.1 (x i)).2, hb], by
        dsimp [Λ]; rw [lambdaBound_def]
        linarith [le_sampleMax hn x i, (hg₁_mem.1 (x i)).1, hb]⟩
      have hsum : |(x i - gapFun hn y β₁ L₁ s₁ r₁ (x i)) + (x i - g_sh (x i))| ≤ 2 * Λ :=
        (abs_add_le _ _).trans (by linarith)
      calc (x i - gapFun hn y β₁ L₁ s₁ r₁ (x i)) ^ 2 - (x i - g_sh (x i)) ^ 2
          = ((x i - gapFun hn y β₁ L₁ s₁ r₁ (x i)) + (x i - g_sh (x i))) *
              (g_sh (x i) - gapFun hn y β₁ L₁ s₁ r₁ (x i)) := by ring
        _ ≤ |((x i - gapFun hn y β₁ L₁ s₁ r₁ (x i)) + (x i - g_sh (x i))) *
              (g_sh (x i) - gapFun hn y β₁ L₁ s₁ r₁ (x i))| := le_abs_self _
        _ = |(x i - gapFun hn y β₁ L₁ s₁ r₁ (x i)) + (x i - g_sh (x i))| *
              |g_sh (x i) - gapFun hn y β₁ L₁ s₁ r₁ (x i)| := abs_mul _ _
        _ ≤ (2 * Λ) * D_rat :=
            mul_le_mul hsum (by rw [abs_sub_comm]; exact hval_diff i) (abs_nonneg _) (by positivity)
        _ = 2 * Λ * D_rat := by ring
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hemp_diff : (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - gapFun hn y β₁ L₁ s₁ r₁ (x i)) ^ 2 -
        (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - g_sh (x i)) ^ 2 ≤ 2 * Λ * D_rat := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n,
              ((x i - gapFun hn y β₁ L₁ s₁ r₁ (x i)) ^ 2 - (x i - g_sh (x i)) ^ 2)
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (2 * Λ * D_rat) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsq_i i) (by positivity)
        _ = 2 * Λ * D_rat := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hn_pos.ne']
    have hrd_diff_avg :
        2 * σ ^ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, rightDeriv (gapFun hn y β₁ L₁ s₁ r₁) (x i) -
          2 * σ ^ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, rightDeriv g_sh (x i) ≤
          2 * σ ^ 2 * (n : ℝ) * T * δ := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      calc 2 * σ ^ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
              (rightDeriv (gapFun hn y β₁ L₁ s₁ r₁) (x i) - rightDeriv g_sh (x i))
          ≤ 2 * σ ^ 2 * (n : ℝ)⁻¹ * ∑ _i : Fin n, ((n : ℝ) * T * δ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              (le_abs_self _).trans (hrd_diff i)) (by positivity)
        _ = 2 * σ ^ 2 * (n : ℝ) * T * δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
    have htot_le : 2 * Λ * D_rat + 2 * σ ^ 2 * (n : ℝ) * T * δ ≤ η / 2 := by
      have hm : margin ≤ η / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hle_K : (2 * Λ * (Λ + (2 * (n : ℝ) * T + 2 * S_ls) * Λ) +
          2 * σ ^ 2 * (n : ℝ) * T) ≤ K_tot := by
        dsimp [K_tot]
        have h1 : 2 * Λ * (Λ + (2 * (n : ℝ) * T + 2 * S_ls) * Λ) ≤
            (2 * Λ + 2 * σ ^ 2 * (n : ℝ) * T) * (Λ + (2 * (n : ℝ) * T + 2 * S_ls) * Λ) :=
          mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 2 * σ ^ 2 * (n : ℝ) * T by positivity])
            (by positivity)
        have h2 : 2 * σ ^ 2 * (n : ℝ) * T ≤ 2 * Λ + 2 * σ ^ 2 * (n : ℝ) * T := by linarith
        have h3 : (2 * Λ + 2 * σ ^ 2 * (n : ℝ) * T) * 1 +
            (2 * Λ + 2 * σ ^ 2 * (n : ℝ) * T) * (Λ + (2 * (n : ℝ) * T + 2 * S_ls) * Λ) =
            (2 * Λ + 2 * σ ^ 2 * (n : ℝ) * T) * (1 + Λ + (2 * (n : ℝ) * T + 2 * S_ls) * Λ) := by
          ring
        have h4 : 0 ≤ 1 + (4 * (n : ℝ) + 1) * T + (Λ + (2 * (n : ℝ) * T + 2 * S_ls) * Λ) := by
          positivity
        linarith
      calc 2 * Λ * D_rat + 2 * σ ^ 2 * (n : ℝ) * T * δ
          = ((2 * Λ * (Λ + (2 * (n : ℝ) * T + 2 * S_ls) * Λ) +
              2 * σ ^ 2 * (n : ℝ) * T) / K_tot) * margin := by
            dsimp [D_rat, δ]; ring
        _ ≤ 1 * margin := mul_le_mul_of_nonneg_right ((div_le_one hK_pos).mpr hle_K)
            hmargin_pos.le
        _ ≤ η / 2 := by linarith
    rw [sureLossRight_def, sureLossRight_def]
    linarith
  exact ⟨k, hk.symm ▸ hloss_rat⟩

private lemma pwlCand_dense {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    (x : Fin n → ℝ) {g : ℝ → ℝ} (hg : g ∈ classD1 σ hn b x) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, sureLossRight σ (pwlCand σ hn b (enumPwlParam n k) x) x <
      sureLossRight σ g x + η := by
  let y := x ∘ Tuple.sort x
  let Λ := lambdaBound hn b x
  have hΛ_nn : 0 ≤ Λ := by dsimp [Λ]; rw [lambdaBound_def]; linarith [sampleMin_le_sampleMax hn x]
  rcases eq_or_lt_of_le hΛ_nn with hΛ0 | hΛ_pos
  · have hg_eq : ∀ t, g t = sampleMean x := fun t ↦ by
      have hmin_ge : sampleMax hn x + b ≤ sampleMin hn x - b := by
        dsimp [Λ] at hΛ0; rw [lambdaBound_def] at hΛ0; linarith
      have hmean_mem := (const_sampleMean_mem_classD1 σ hn hb x).1 t
      have hg_mem := hg.1 t
      linarith [hmean_mem.1, hmean_mem.2, hg_mem.1, hg_mem.2]
    have hrd0 : ∀ i, rightDeriv g (x i) = 0 := fun i ↦ by
      rw [show g = fun _ ↦ sampleMean x from funext hg_eq, rightDeriv_const_eq_zero]
    let p₀ : PwlParam n := (0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1 / 2)
    obtain ⟨k, hk⟩ := surjective_enumPwlParam n p₀
    refine ⟨k, ?_⟩
    rw [hk]
    have hcand_eq : pwlCand σ hn b p₀ x = fun _ ↦ sampleMean x := by
      dsimp only [pwlCand, p₀]
      split_ifs with hadm
      · have hmem := gapFun_mem_classD1 hn x _ _ _ (pr p₀)
          (fun m ↦ mul_nonneg (pL_nonneg p₀ m) (tauBound_nonneg σ hn b x))
          (fun m ↦ mul_nonneg (ps_nonneg p₀ m) (tauBound_nonneg σ hn b x))
          (pr_mem_Ioo p₀) (le_add_of_nonneg_right (mul_nonneg (pQ0_mem p₀).1 hΛ_nn))
          hadm.1 hadm.2
        ext t
        have h1 := (hmem.1 t).1; have h2 := (hmem.1 t).2
        have hmean := (const_sampleMean_mem_classD1 σ hn hb x).1 t
        have hmin_ge : sampleMax hn x + b ≤ sampleMin hn x - b := by
          dsimp [Λ] at hΛ0; rw [lambdaBound_def] at hΛ0; linarith
        linarith [h1, h2, hmean.1, hmean.2]
      · rfl
    rw [hcand_eq, sureLossRight_def, sureLossRight_def]
    simp_rw [hg_eq, hrd0, rightDeriv_const_eq_zero]
    linarith
  obtain ⟨L₀, s₀, r₀, hcond, htv₀, _, hev₀, hrd₀_le, _, _, hright₀⟩ :=
    exists_hinge_pwl_of_mem_classD1 hn hb x hg
  let β₀ := g (sampleMin hn x)
  let g₀ := gapFun hn y β₀ L₀ s₀ r₀
  have hβ₀_mem : β₀ ∈ Set.Icc (sampleMin hn x - b) (sampleMax hn x + b) := hg.1 (sampleMin hn x)
  have hend₀_eq : gapEnd y β₀ L₀ s₀ r₀ = g (sampleMax hn x) := by
    have hr' : ∀ m, 0 ≤ r₀ m ∧ r₀ m ≤ 1 := fun m ↦ ⟨(hcond m).2.2.1.le, (hcond m).2.2.2.le⟩
    rw [← gapFun_right_eq hn (Tuple.monotone_sort x) β₀ L₀ s₀ r₀ hr'
      (sorted_eq_sampleMax hn x).le]
    exact hright₀ (sampleMax hn x) le_rfl
  have hend₀_mem : gapEnd y β₀ L₀ s₀ r₀ ∈ Set.Icc (sampleMin hn x - b) (sampleMax hn x + b) := by
    rw [hend₀_eq]; exact hg.1 (sampleMax hn x)
  have hg_loss : sureLossRight σ g₀ x ≤ sureLossRight σ g x := by
    rw [sureLossRight_def, sureLossRight_def]
    dsimp only [g₀, y, β₀]
    simp_rw [hev₀]
    linarith [mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hrd₀_le i)
      (show 0 ≤ 2 * σ ^ 2 * (n : ℝ)⁻¹ by positivity)]
  let mid : ℝ := (sampleMin hn x + sampleMax hn x) / 2
  have hmid_eq : mid = (sampleMin hn x - b) + (1 / 2 : ℝ) * Λ := by
    dsimp [mid, Λ]; rw [lambdaBound_def]; ring
  have hmid_eq_hi : mid = (sampleMax hn x + b) - (1 / 2 : ℝ) * Λ := by
    dsimp [mid, Λ]; rw [lambdaBound_def]; ring
  let δ_sh : ℝ := min (1 / 2 : ℝ) (η / (8 * Λ ^ 2 + 1))
  have hδ_sh_pos : 0 < δ_sh := lt_min (by norm_num) (div_pos hη (by positivity))
  have hδ_sh_lt : δ_sh < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let α : ℝ := 1 - δ_sh
  have hα_pos : 0 < α := sub_pos.mpr hδ_sh_lt
  have hα_lt : α < 1 := by dsimp [α]; linarith
  let β₀' : ℝ := (1 - α) * mid + α * β₀
  let L' : Fin (n - 1) → ℝ := fun m ↦ α * L₀ m
  let s' : Fin (n - 1) → ℝ := fun m ↦ α * s₀ m
  let g_sh : ℝ → ℝ := gapFun hn y β₀' L' s' r₀
  have hg_sh_eq : ∀ t, g_sh t = (1 - α) * mid + α * g₀ t := fun t ↦
    gapFun_convex_shift hn y mid α β₀ L₀ s₀ r₀ t
  have hloss_sh : sureLossRight σ g_sh x < sureLossRight σ g₀ x + η / 2 := by
    have hdiff_i : ∀ i : Fin n, (x i - g_sh (x i)) ^ 2 - (x i - g₀ (x i)) ^ 2 ≤
        3 * Λ ^ 2 * δ_sh := fun i ↦ by
      have hx_bd : |x i - g₀ (x i)| ≤ Λ := abs_le.mpr ⟨by
        dsimp [Λ]; rw [lambdaBound_def]
        linarith [sampleMin_le hn x i, (hg.1 (x i)).2, hev₀ i, hb], by
        dsimp [Λ]; rw [lambdaBound_def]
        linarith [le_sampleMax hn x i, (hg.1 (x i)).1, hev₀ i, hb]⟩
      have hmid_bd : |mid - g₀ (x i)| ≤ Λ := abs_le.mpr ⟨by
        dsimp [mid, Λ]; rw [lambdaBound_def]
        linarith [sampleMin_le_sampleMax hn x, (hg.1 (x i)).2, hev₀ i, hb], by
        dsimp [mid, Λ]; rw [lambdaBound_def]
        linarith [sampleMin_le_sampleMax hn x, (hg.1 (x i)).1, hev₀ i, hb]⟩
      have hval_diff : |g₀ (x i) - g_sh (x i)| ≤ δ_sh * Λ := by
        rw [hg_sh_eq, show g₀ (x i) - ((1 - α) * mid + α * g₀ (x i)) = δ_sh * (g₀ (x i) - mid) by
          dsimp [α]; ring, abs_mul, abs_of_pos hδ_sh_pos, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left hmid_bd hδ_sh_pos.le
      have hsum_bd : |(x i - g_sh (x i)) + (x i - g₀ (x i))| ≤ 3 * Λ := by
        rw [show (x i - g_sh (x i)) + (x i - g₀ (x i)) =
          2 * (x i - g₀ (x i)) + (g₀ (x i) - g_sh (x i)) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos two_pos]
        have hδ_le_half : δ_sh ≤ 1 / 2 := min_le_left _ _
        have hval_half : δ_sh * Λ ≤ Λ := mul_le_of_le_one_left hΛ_nn (by linarith)
        linarith
      calc (x i - g_sh (x i)) ^ 2 - (x i - g₀ (x i)) ^ 2
          = ((x i - g_sh (x i)) + (x i - g₀ (x i))) * (g₀ (x i) - g_sh (x i)) := by ring
        _ ≤ |((x i - g_sh (x i)) + (x i - g₀ (x i))) * (g₀ (x i) - g_sh (x i))| := le_abs_self _
        _ = |(x i - g_sh (x i)) + (x i - g₀ (x i))| * |g₀ (x i) - g_sh (x i)| := abs_mul _ _
        _ ≤ (3 * Λ) * (δ_sh * Λ) :=
            mul_le_mul hsum_bd hval_diff (abs_nonneg _) (by positivity)
        _ = 3 * Λ ^ 2 * δ_sh := by ring
    have hrd_sh : ∀ i : Fin n, rightDeriv g_sh (x i) ≤ rightDeriv g₀ (x i) := fun i ↦ by
      rw [rightDeriv_gapFun_sample hn x β₀' L' s' r₀ (fun m ↦ (hcond m).2.2),
        rightDeriv_gapFun_sample hn x β₀ L₀ s₀ r₀ (fun m ↦ (hcond m).2.2)]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      split_ifs
      · dsimp [L']; exact mul_le_of_le_one_left (hcond m).1 hα_lt.le
      · exact le_rfl
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hemp_le : (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - g_sh (x i)) ^ 2 -
        (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - g₀ (x i)) ^ 2 ≤ 3 * Λ ^ 2 * δ_sh := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, ((x i - g_sh (x i)) ^ 2 - (x i - g₀ (x i)) ^ 2)
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (3 * Λ ^ 2 * δ_sh) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hdiff_i i) (by positivity)
        _ = 3 * Λ ^ 2 * δ_sh := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hn_pos.ne']
    have hsh_lt : 3 * Λ ^ 2 * δ_sh < η / 2 := by
      have h1 : δ_sh ≤ η / (8 * Λ ^ 2 + 1) := min_le_right _ _
      calc 3 * Λ ^ 2 * δ_sh ≤ 3 * Λ ^ 2 * (η / (8 * Λ ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (3 * Λ ^ 2 / (8 * Λ ^ 2 + 1)) * η := by ring
        _ < (1 / 2 : ℝ) * η := by
            refine mul_lt_mul_of_pos_right ?_ hη
            rw [div_lt_div_iff₀ (by positivity) two_pos]
            linarith [sq_nonneg Λ]
        _ = η / 2 := by ring
    rw [sureLossRight_def, sureLossRight_def]
    linarith [mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hrd_sh i)
      (show 0 ≤ 2 * σ ^ 2 * (n : ℝ)⁻¹ by positivity)]
  have hcond' : ∀ m, 0 ≤ L' m ∧ 0 ≤ s' m ∧ 0 < r₀ m ∧ r₀ m < 1 := fun m ↦
    ⟨mul_nonneg hα_pos.le (hcond m).1, mul_nonneg hα_pos.le (hcond m).2.1, (hcond m).2.2⟩
  have hq₀_lo : δ_sh / 2 ≤ (β₀' - (sampleMin hn x - b)) / Λ := by
    rw [le_div_iff₀ hΛ_pos]
    have h1 : 1 - α = δ_sh := by dsimp [α]; ring
    have hαβ : 0 ≤ α * (β₀ - (sampleMin hn x - b)) :=
      mul_nonneg hα_pos.le (sub_nonneg.mpr hβ₀_mem.1)
    have hid : β₀' - (sampleMin hn x - b) =
        δ_sh * Λ / 2 + α * (β₀ - (sampleMin hn x - b)) := by
      dsimp only [β₀']; rw [hmid_eq]; linear_combination Λ / 2 * h1
    linarith
  have hq₀_hi : (β₀' - (sampleMin hn x - b)) / Λ ≤ 1 - δ_sh / 2 := by
    rw [div_le_iff₀ hΛ_pos]
    have h1 : 1 - α = δ_sh := by dsimp [α]; ring
    have h2 : sampleMax hn x + b = (sampleMin hn x - b) + Λ := by
      dsimp [Λ]; rw [lambdaBound_def]; ring
    have hαβ : 0 ≤ α * ((sampleMax hn x + b) - β₀) :=
      mul_nonneg hα_pos.le (sub_nonneg.mpr hβ₀_mem.2)
    have hid : (sampleMax hn x + b) - β₀' =
        δ_sh * Λ / 2 + α * ((sampleMax hn x + b) - β₀) := by
      dsimp only [β₀']; rw [hmid_eq_hi]; linear_combination Λ / 2 * h1
    linarith
  have hend_margin : gapEnd y β₀' L' s' r₀ ≤ sampleMax hn x + b - δ_sh * Λ / 2 := by
    rw [gapEnd_convex_shift, hmid_eq_hi]
    have h1 : 1 - α = δ_sh := by dsimp [α]; ring
    have hα_end : α * gapEnd y β₀ L₀ s₀ r₀ ≤ α * (sampleMax hn x + b) :=
      mul_le_mul_of_nonneg_left hend₀_mem.2 hα_pos.le
    linarith
  have htv_margin : gapTV y L' s' ≤ tauBound σ hn b x - δ_sh * tauBound σ hn b x := by
    rw [gapTV_smul y hα_pos.le]
    have h1 : 1 - α = δ_sh := by dsimp [α]; ring
    have hα_tv : α * gapTV y L₀ s₀ ≤ α * tauBound σ hn b x :=
      mul_le_mul_of_nonneg_left htv₀ hα_pos.le
    linarith
  obtain ⟨k, hk⟩ := pwlCand_rat_approx hσ hn hb x hΛ_pos β₀' L' s' r₀ hcond'
    hδ_sh_pos hη hq₀_lo hq₀_hi hend_margin htv_margin
  exact ⟨k, hk.trans_lt (by linarith)⟩

/-- **Existence of a measurable $\varepsilon$-SURE minimizer over `classD1`**: for every
$\sigma > 0$, $n > 0$, $b \ge 0$, and $\varepsilon > 0$, there exists an estimator
`dhat : (Fin n → ℝ) → (ℝ → ℝ)` that is an $\varepsilon$-minimizer of `sureLossRight` over
`classD1` pointwise and makes all sample evaluations and `oracleLoss` Borel-measurable. -/
theorem exists_measurable_isSUREMinimizer {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    {b : ℝ} (hb : 0 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ dhat : (Fin n → ℝ) → (ℝ → ℝ),
      (∀ x : Fin n → ℝ, IsSUREMinimizer σ hn b x (dhat x) ε) ∧
      (∀ i : Fin n, Measurable (fun x : Fin n → ℝ ↦ dhat x (x i))) ∧
      (∀ θ : Fin n → ℝ, Measurable (fun x : Fin n → ℝ ↦ oracleLoss θ (dhat x) x)) := by
  classical
  let cand : ℕ → (Fin n → ℝ) → ℝ → ℝ := fun k x ↦ pwlCand σ hn b (enumPwlParam n k) x
  have hcand_mem : ∀ k x, cand k x ∈ classD1 σ hn b x := fun k x ↦
    pwlCand_mem_classD1 σ hn hb (enumPwlParam n k) x
  have hcand_meas : ∀ k, (∀ i, Measurable (fun x : Fin n → ℝ ↦ cand k x (x i))) ∧
      Measurable (fun x : Fin n → ℝ ↦ sureLossRight σ (cand k x) x) := fun k ↦
    measurable_pwlCand_eval_and_sureLoss σ hn b (enumPwlParam n k)
  let Q : (Fin n → ℝ) → ℕ → Prop := fun x k ↦
    ∀ m : ℕ, sureLossRight σ (cand k x) x ≤ sureLossRight σ (cand m x) x + ε / 2
  have hQ_ex : ∀ x : Fin n → ℝ, ∃ k : ℕ, Q x k := fun x ↦ by
    let S : Set ℝ := Set.range fun m : ℕ ↦ sureLossRight σ (cand m x) x
    have hS_ne : S.Nonempty := ⟨_, 0, rfl⟩
    have hS_bdd : BddBelow S := ⟨-(σ ^ 2), by
      rintro _ ⟨m, rfl⟩
      dsimp only
      rw [sureLossRight_def]
      have hsq : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - cand m x (x i)) ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hrd : 0 ≤ ∑ i : Fin n, rightDeriv (cand m x) (x i) :=
        Finset.sum_nonneg fun i _ ↦
          (rightDeriv_nonneg_and_le_tauBound_of_mem_classD1 hb (hcand_mem m x) (x i)).1
      linarith [mul_nonneg (show 0 ≤ 2 * σ ^ 2 * (n : ℝ)⁻¹ by positivity) hrd]⟩
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
      exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right (sInf S) (half_pos hε))
    exact ⟨k, fun m ↦ hk.le.trans (add_le_add (csInf_le hS_bdd ⟨m, rfl⟩) le_rfl)⟩
  have hQ_meas : ∀ k : ℕ, MeasurableSet {x : Fin n → ℝ | Q x k} := fun k ↦ by
    have heq : {x : Fin n → ℝ | Q x k} =
        ⋂ m : ℕ, {x : Fin n → ℝ | sureLossRight σ (cand k x) x ≤
          sureLossRight σ (cand m x) x + ε / 2} := by
      ext x; simp [Q]
    rw [heq]
    exact MeasurableSet.iInter fun m ↦
      measurableSet_le (hcand_meas k).2 ((hcand_meas m).2.add_const (ε / 2))
  let dhat : (Fin n → ℝ) → (ℝ → ℝ) := fun x ↦ cand (Nat.find (hQ_ex x)) x
  have hdhat_erm : ∀ x : Fin n → ℝ, IsSUREMinimizer σ hn b x (dhat x) ε := fun x ↦ by
    refine ⟨hcand_mem _ x, fun g hg ↦ ?_⟩
    obtain ⟨m, hm⟩ := pwlCand_dense hσ hn hb x hg (half_pos hε)
    have hQm := Nat.find_spec (hQ_ex x) m
    dsimp only [dhat, cand] at hQm ⊢
    linarith
  have hdhat_val : ∀ i : Fin n, Measurable (fun x : Fin n → ℝ ↦ dhat x (x i)) := fun i ↦
    measurable_select_nat hQ_ex hQ_meas (fun k ↦ (hcand_meas k).1 i)
  have hdhat_loss : ∀ θ : Fin n → ℝ, Measurable (fun x : Fin n → ℝ ↦ oracleLoss θ (dhat x) x) :=
    fun θ ↦ by
      simp_rw [oracleLoss_def]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_const.sub (hdhat_val i)).pow_const 2).const_mul _
  exact ⟨dhat, hdhat_erm, hdhat_val, hdhat_loss⟩

end MeasurableSUREMinimizer

/-! ### 2. Unconditional Theorem 2 Existence and Joint Non-Vacuity -/

section UnconditionalPwlRate

/-- **Unconditional Theorem 2 existence**: given any Gaussian sequence model
with $\sigma > 0$ and any positive tolerance schedule $\varepsilon_n > 0$ satisfying
$\varepsilon_n = \mathcal{O}(n^{-1/2}(C_n + \sqrt{\log n})^2)$, there exists a Borel-measurable
data-driven $\varepsilon_n$-SURE minimizer `dhat` whose oracle loss is automatically
a.e.-strongly measurable and satisfies the compound excess-risk bound of Theorem 2. -/
theorem exists_pwl_sure_excess_risk_isBigO {σ : ℝ} (hσ : 0 < σ)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (θ : ∀ n, Fin n → ℝ) (C : ℕ → ℝ) (hθ : ∀ n i, |θ n i| ≤ C n)
    (X : ∀ n, Fin n → Ω n → ℝ)
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (hlaw : ∀ n i, HasLaw (X n i) (gaussianReal (θ n i) (sigmaSq σ)) (P n))
    (ε : ℕ → ℝ) (hε_pos : ∀ n, 0 < ε n)
    (hε_bigO : ε =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2)) :
    ∃ dhat : ∀ n, Ω n → ℝ → ℝ,
      (∀ (n : ℕ) (hn : 0 < n) (ω : Ω n),
        IsSUREMinimizer σ hn (√(3 * σ ^ 2 * Real.log n)) (fun i ↦ X n i ω) (dhat n ω) (ε n)) ∧
      (∀ n, AEStronglyMeasurable (fun ω ↦ oracleLoss (θ n) (dhat n ω)
        (fun i ↦ X n i ω)) (P n)) ∧
      ((fun n : ℕ ↦ seqRisk (P n) (θ n) (X n) (dhat n) -
          seqRiskFixed (P n) (θ n) (X n) (oracleEst σ (θ n))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2)) := by
  have hex : ∀ n : ℕ, ∃ d_n : (Fin n → ℝ) → (ℝ → ℝ),
      (∀ (hn : 0 < n) (x : Fin n → ℝ),
        IsSUREMinimizer σ hn (√(3 * σ ^ 2 * Real.log n)) x (d_n x) (ε n)) ∧
      Measurable (fun x : Fin n → ℝ ↦ oracleLoss (θ n) (d_n x) x) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨fun _ _ ↦ 0, fun hn0 _ ↦ absurd hn0 (lt_irrefl 0), ?_⟩
      simp only [oracleLoss_apply, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
        measurable_const]
    · obtain ⟨d_n, hd_erm, _, hd_loss⟩ :=
        exists_measurable_isSUREMinimizer hσ hn (Real.sqrt_nonneg _) (hε_pos n)
      exact ⟨d_n, fun _ x ↦ hd_erm x, hd_loss (θ n)⟩
  choose d_seq hd_erm hd_loss using hex
  let dhat : ∀ n, Ω n → ℝ → ℝ := fun n ω ↦ d_seq n (fun i ↦ X n i ω)
  have hd_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ oracleLoss (θ n) (dhat n ω)
      (fun i ↦ X n i ω)) (P n) := fun n ↦ by
    have hX : AEMeasurable (fun ω (i : Fin n) ↦ X n i ω) (P n) :=
      aemeasurable_pi_iff.mpr fun i ↦ (hlaw n i).aemeasurable
    exact ((hd_loss n).comp_aemeasurable hX).aestronglyMeasurable
  exact ⟨dhat, fun n hn ω ↦ hd_erm n hn (fun i ↦ X n i ω), hd_meas,
    pwl_sure_excess_risk_isBigO hσ Ω P θ C hθ X hindep hlaw dhat ε
      (fun n ↦ (hε_pos n).le) hε_bigO (fun n hn ω ↦ hd_erm n hn (fun i ↦ X n i ω)) hd_meas⟩

/-- Concrete non-degenerate intended-domain joint non-vacuity witness for Theorem 2
(`pwl_sure_excess_risk_isBigO` and `exists_pwl_sure_excess_risk_isBigO`),
with non-constant means $\theta_n(i) = (-1)^i$, $\sigma = 1$, and
$\varepsilon_n = (n + 1)^{-1/2}$. -/
theorem exists_pwl_sure_rate_joint_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n)) (θ : ∀ n, Fin n → ℝ) (C : ℕ → ℝ)
      (X : ∀ n, Fin n → Ω n → ℝ) (dhat : ∀ n, Ω n → ℝ → ℝ) (ε : ℕ → ℝ),
      (∀ n i, |θ n i| ≤ C n) ∧
      (∀ n, iIndepFun (X n) (P n)) ∧
      (∀ n i, HasLaw (X n i) (gaussianReal (θ n i) (sigmaSq 1)) (P n)) ∧
      (∀ n, 0 < ε n) ∧
      (ε =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2) ∧
      (∀ (n : ℕ) (hn : 0 < n) (ω : Ω n),
        IsSUREMinimizer 1 hn (√(3 * (1 : ℝ) ^ 2 * Real.log n)) (fun i ↦ X n i ω)
          (dhat n ω) (ε n)) ∧
      (∀ n, AEStronglyMeasurable (fun ω ↦ oracleLoss (θ n) (dhat n ω)
        (fun i ↦ X n i ω)) (P n)) ∧
      (∃ i j : Fin 3, θ 3 i ≠ θ 3 j) ∧
      ((fun n : ℕ ↦ seqRisk (P n) (θ n) (X n) (dhat n) -
          seqRiskFixed (P n) (θ n) (X n) (oracleEst 1 (θ n))) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2) := by
  let Ω : ℕ → Type := fun n ↦ Fin n → ℝ
  let θ : ∀ n, Fin n → ℝ := fun _ i ↦ if i.1 % 2 = 0 then (1 : ℝ) else -1
  let C : ℕ → ℝ := fun _ ↦ 1
  let P : ∀ n, Measure (Ω n) := fun n ↦ Measure.pi fun i ↦ gaussianReal (θ n i) (sigmaSq 1)
  have hprob : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ Measure.pi.instIsProbabilityMeasure _
  let X : ∀ n, Fin n → Ω n → ℝ := fun _ i ω ↦ ω i
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
  have hθ : ∀ n i, |θ n i| ≤ C n := fun n i ↦ by
    dsimp [θ, C]; split_ifs <;> norm_num
  have hindep : ∀ n, iIndepFun (X n) (P n) := fun n ↦ iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ n i, HasLaw (X n i) (gaussianReal (θ n i) (sigmaSq 1)) (P n) := fun n i ↦
    (measurePreserving_eval (fun j ↦ gaussianReal (θ n j) (sigmaSq 1)) i).hasLaw
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ Real.rpow_pos_of_pos (by positivity) _
  have hε_bigO : ε =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hε_nn : 0 ≤ ε n := (hε_pos n).le
    have hr_nn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2 := by positivity
    rw [Real.norm_of_nonneg hε_nn, Real.norm_of_nonneg hr_nn, one_mul]
    have hpow_le : ε n ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp [ε]
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hn_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
        (Real.rpow_le_rpow hn_pos.le (by linarith) (by norm_num))
    have hsq_ge : (1 : ℝ) ≤ (C n + √(Real.log (n : ℝ))) ^ 2 := by
      have hC1 : (1 : ℝ) ≤ C n + √(Real.log (n : ℝ)) := by
        dsimp [C]; linarith [Real.sqrt_nonneg (Real.log (n : ℝ))]
      nlinarith
    calc ε n ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * 1 := by simpa using hpow_le
      _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (C n + √(Real.log (n : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (Real.rpow_nonneg hn_pos.le _)
  obtain ⟨dhat, hd_erm, hd_meas, hd_rate⟩ :=
    exists_pwl_sure_excess_risk_isBigO zero_lt_one Ω P θ C hθ X hindep hlaw ε hε_pos hε_bigO
  refine ⟨Ω, inferInstance, P, hprob, θ, C, X, dhat, ε, hθ, hindep, hlaw, hε_pos, hε_bigO,
    hd_erm, hd_meas, ⟨0, 1, by norm_num [θ]⟩, hd_rate⟩

/-- Explicit counterexample showing that an exact ($\varepsilon = 0$) minimizer of `sureLossRight`
over `classD1` need not exist: for `σ = 1`, `n = 2`, `b = 0`, and `x = ![0, 1]`, every
`d ∈ classD1 1 hn 0 x` satisfies `-(15 / 16 : ℝ) < sureLossRight 1 d x`, whereas piecewise-linear
`gapFun` approximations approach `-(15 / 16 : ℝ)`. -/
theorem not_exists_isSUREMinimizer_zero :
    ¬ ∃ dhat : ℝ → ℝ, IsSUREMinimizer 1 (by norm_num : 0 < 2) 0 ![0, 1] dhat 0 := by
  rintro ⟨dhat, hd_mem, hd_min⟩
  have hn : (0 : ℕ) < 2 := by norm_num
  let x : Fin 2 → ℝ := ![0, 1]
  let y : Fin 2 → ℝ := x ∘ Tuple.sort x
  have hy_mono : Monotone y := Tuple.monotone_sort x
  have hmin : sampleMin hn x = 0 := by
    refine le_antisymm (by simpa [x] using sampleMin_le hn x 0) (Finset.le_inf' _ _ fun i _ ↦ ?_)
    fin_cases i <;> norm_num [x]
  have hmax : sampleMax hn x = 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (by simpa [x] using le_sampleMax hn x 1)
    fin_cases i <;> norm_num [x]
  have hy0 : y ⟨0, hn⟩ = 0 := (sorted_eq_sampleMin hn x).trans hmin
  have hy1 : y ⟨1, by omega⟩ = 1 := (sorted_eq_sampleMax hn x).trans hmax
  have hgapA0 : gapA y 0 = 0 := by rw [gapA_def]; exact hy0
  have hgapB0 : gapB y 0 = 1 := by rw [gapB_def]; exact hy1
  have hgap0 : gapA y 0 < gapB y 0 := by rw [hgapA0, hgapB0]; exact zero_lt_one
  have htau : tauBound 1 hn 0 x = 1 := by rw [tauBound_def, hmin, hmax]; norm_num
  have hx0 : x 0 = 0 := rfl
  have hx1 : x 1 = 1 := rfl
  have eval_gapFun : ∀ (β₀ : ℝ) (L s r : Fin 1 → ℝ),
      (∀ m, 0 ≤ r m ∧ r m ≤ 1) →
      gapFun hn y β₀ L s r (x 0) = β₀ ∧
      gapFun hn y β₀ L s r (x 1) = β₀ + L 0 * r 0 + s 0 * (1 - r 0) := fun β₀ L s r hr ↦ by
    refine ⟨?_, ?_⟩
    · rw [gapFun_def, gapHinge_sum_eq' hn hy_mono L s r (fun z ↦ max (x 0 - z) 0), hx0,
        Fin.sum_univ_one, hgapA0, hgapB0, gapU_def, hgapA0, hgapB0]
      simp [show (0 : ℝ) < 1 from zero_lt_one, (hr 0).1]
    · rw [gapFun_right_eq hn hy_mono β₀ L s r hr (by rw [hy1, hx1]), gapEnd_def,
        Fin.sum_univ_one, hgapA0, hgapB0]
      simp only [show (0 : ℝ) < 1 from zero_lt_one, ↓reduceIte, sub_zero, mul_one]; ring
  have gapTV_eq_two : ∀ (L s : Fin 1 → ℝ),
      gapTV y L s = |L 0| + |s 0 - L 0| + |s 0| := fun L s ↦ by
    rw [gapTV_eq, Fin.sum_univ_one, Fin.sum_univ_one, Fin.val_zero, prevSlope_zero,
      show (2 - 1 : ℕ) = 1 from rfl, prevSlope_succ, dite_eq_left Nat.zero_lt_one,
      show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl, ite_eq_left hgap0, ite_eq_left hgap0,
      ite_eq_left hgap0, sub_zero]
  obtain ⟨L₀, s₀, r₀, hcond, htv_le, _, hev, _, heq, _, _⟩ :=
    exists_hinge_pwl_of_mem_classD1 hn le_rfl x hd_mem
  have hL0_nn : 0 ≤ L₀ 0 := (hcond 0).1
  have hs0_nn : 0 ≤ s₀ 0 := (hcond 0).2.1
  have hr0_pos : 0 < r₀ 0 := (hcond 0).2.2.1
  have hr0_lt : r₀ 0 < 1 := (hcond 0).2.2.2
  have htv1 : |L₀ 0| + |s₀ 0 - L₀ 0| + |s₀ 0| ≤ 1 := by
    rw [← gapTV_eq_two L₀ s₀]; exact htv_le.trans htau.le
  have hL0_le : L₀ 0 ≤ 1 / 2 := by
    linarith only [htv1, abs_of_nonneg hL0_nn, abs_of_nonneg hs0_nn,
      le_abs_self (L₀ 0 - s₀ 0), abs_sub_comm (s₀ 0) (L₀ 0)]
  have hs0_le : s₀ 0 ≤ 1 / 2 := by
    linarith only [htv1, abs_of_nonneg hL0_nn, abs_of_nonneg hs0_nn, le_abs_self (s₀ 0 - L₀ 0)]
  obtain ⟨hg0, hg1⟩ := eval_gapFun (dhat (sampleMin hn x)) L₀ s₀ r₀
    (fun m ↦ ⟨(hcond m).2.2.1.le, (hcond m).2.2.2.le⟩)
  have hd0_eq : dhat (sampleMin hn x) = dhat (x 0) := by rw [hmin, hx0]
  have hdiff : dhat (x 1) - dhat (x 0) = L₀ 0 * r₀ 0 + s₀ 0 * (1 - r₀ 0) := by
    have h0 := (hev 0).symm.trans (hg0.trans hd0_eq)
    have h1 := (hev 1).symm.trans (hg1.trans (by rw [hd0_eq]))
    linarith only [h0, h1]
  have hdiff_le : dhat (x 1) - dhat (x 0) ≤ 1 / 2 := by
    rw [hdiff]; nlinarith only [hL0_le, hs0_le, hr0_pos, hr0_lt]
  have hu_nn : 0 ≤ rightDeriv dhat (x 0) :=
    (rightDeriv_nonneg_and_le_tauBound_of_mem_classD1 le_rfl hd_mem (x 0)).1
  have hv_nn : 0 ≤ rightDeriv dhat (x 1) :=
    (rightDeriv_nonneg_and_le_tauBound_of_mem_classD1 le_rfl hd_mem (x 1)).1
  have hloss_gt : -(15 / 16 : ℝ) < sureLossRight 1 dhat x := by
    have hsure : sureLossRight 1 dhat x =
        4⁻¹ * (1 - (dhat (x 1) - dhat (x 0))) ^ 2 +
          4⁻¹ * (dhat (x 0) + dhat (x 1) - 1) ^ 2 +
          (rightDeriv dhat (x 0) + rightDeriv dhat (x 1)) - 1 := by
      rw [sureLossRight_def, Fin.sum_univ_two, Fin.sum_univ_two, hx0, hx1]; ring
    rw [hsure]
    have hsq2 : 0 ≤ 4⁻¹ * (dhat (x 0) + dhat (x 1) - 1) ^ 2 := by positivity
    rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · have hL0_zero : L₀ 0 = 0 := by
        have hrd := heq 0 (by rw [hmax, hx0]; norm_num : x 0 < sampleMax hn x)
        rw [rightDeriv_gapFun_sample hn x _ L₀ s₀ r₀ (fun m ↦ (hcond m).2.2) 0,
          Fin.sum_univ_one] at hrd
        change (if gapA y 0 < gapB y 0 ∧ gapA y 0 ≤ x 0 ∧ x 0 < gapB y 0 then L₀ 0 else 0) =
          rightDeriv dhat (x 0) at hrd
        rw [hgapA0, hgapB0, hx0, ite_eq_left (by norm_num)] at hrd
        rw [← hx0] at hrd
        linarith only [hrd, hu0]
      have hdiff_lt : dhat (x 1) - dhat (x 0) < 1 / 2 := by
        rw [hdiff, hL0_zero, zero_mul, zero_add]; nlinarith only [hs0_le, hr0_pos, hr0_lt]
      have hgap_gt : (1 / 2 : ℝ) < 1 - (dhat (x 1) - dhat (x 0)) := by linarith only [hdiff_lt]
      have hsq_gt : (1 / 16 : ℝ) < 4⁻¹ * (1 - (dhat (x 1) - dhat (x 0))) ^ 2 := by
        nlinarith only [hgap_gt]
      linarith only [hsq_gt, hsq2, hu_nn, hv_nn]
    · have hgap_ge : (1 / 2 : ℝ) ≤ 1 - (dhat (x 1) - dhat (x 0)) := by linarith only [hdiff_le]
      have hsq_ge : (1 / 16 : ℝ) ≤ 4⁻¹ * (1 - (dhat (x 1) - dhat (x 0))) ^ 2 := by
        nlinarith only [hgap_ge]
      linarith only [hsq_ge, hsq2, hu_pos, hv_nn]
  let η : ℝ := min (1 / 8) ((sureLossRight 1 dhat x + 15 / 16) / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith only [hloss_gt])
  have hη_le1 : η ≤ 1 / 8 := min_le_left _ _
  have hη_le2 : η ≤ (sureLossRight 1 dhat x + 15 / 16) / 2 := min_le_right _ _
  have hη1_pos : 0 < 1 - η := by linarith only [hη_le1]
  let β₀ : ℝ := 1 / 4 + η
  let L : Fin 1 → ℝ := fun _ ↦ 0
  let s : Fin 1 → ℝ := fun _ ↦ (1 / 2 - 2 * η) / (1 - η)
  let r : Fin 1 → ℝ := fun _ ↦ η
  let d_η : ℝ → ℝ := gapFun hn y β₀ L s r
  have hr_mem : ∀ m, 0 < r m ∧ r m < 1 := fun _ ↦ ⟨hη_pos, by linarith only [hη_le1]⟩
  have hs_nn : ∀ m, 0 ≤ s m := fun _ ↦ div_nonneg (by linarith only [hη_le1]) hη1_pos.le
  have hend_eq : gapEnd y β₀ L s r = 3 / 4 - η := by
    rw [gapEnd_def, Fin.sum_univ_one, hgapA0, hgapB0, ite_eq_left (by norm_num)]
    simp only [β₀, L, s, r, zero_mul, zero_add, sub_zero, mul_one]
    field_simp [hη1_pos.ne']; ring
  have htv_dη : gapTV y L s ≤ tauBound 1 hn 0 x := by
    rw [gapTV_eq_two, htau, show L 0 = 0 from rfl, abs_zero, zero_add, sub_zero,
      abs_of_nonneg (hs_nn 0), show s 0 = (1 / 2 - 2 * η) / (1 - η) from rfl, ← two_mul,
      show 2 * ((1 / 2 - 2 * η) / (1 - η)) = (1 - 4 * η) / (1 - η) by ring]
    exact (div_le_one hη1_pos).mpr (by linarith only [hη_pos])
  have hd_η_mem : d_η ∈ classD1 1 hn 0 x :=
    gapFun_mem_classD1 hn x β₀ L s r (fun _ ↦ le_rfl) hs_nn hr_mem
      (by rw [hmin]; dsimp [β₀]; linarith only [hη_pos])
      (by rw [hend_eq, hmax]; linarith only [hη_pos]) htv_dη
  obtain ⟨hdη0, hdη1⟩ := eval_gapFun β₀ L s r (fun m ↦ ⟨(hr_mem m).1.le, (hr_mem m).2.le⟩)
  have hdη1' : d_η (x 1) = 3 / 4 - η := by
    dsimp [d_η]; rw [hdη1]; dsimp [β₀, L, s, r]; field_simp [hη1_pos.ne']; ring
  have hrdη0 : rightDeriv d_η (x 0) = 0 := by
    dsimp [d_η]; rw [rightDeriv_gapFun_sample hn x β₀ L s r hr_mem 0, Fin.sum_univ_one]; simp [L]
  have hrdη1 : rightDeriv d_η (x 1) = 0 := by
    dsimp [d_η]; rw [rightDeriv_gapFun_sample hn x β₀ L s r hr_mem 1, Fin.sum_univ_one]
    change (if gapA y 0 < gapB y 0 ∧ gapA y 0 ≤ x 1 ∧ x 1 < gapB y 0 then L 0 else 0) = 0
    rw [hgapA0, hgapB0, hx1]; norm_num
  have hsure_η : sureLossRight 1 d_η x = -(15 / 16 : ℝ) + η * (1 / 2 + η) := by
    dsimp only [d_η]
    rw [sureLossRight_def, Fin.sum_univ_two, Fin.sum_univ_two, hdη0]
    change (↑2)⁻¹ * ((x 0 - β₀) ^ 2 + (x 1 - d_η (x 1)) ^ 2) +
        2 * 1 ^ 2 * (↑2)⁻¹ * (rightDeriv d_η (x 0) + rightDeriv d_η (x 1)) - 1 ^ 2 = _
    rw [hdη1', hrdη0, hrdη1, hx0, hx1]; dsimp [β₀]; ring
  have hlt : sureLossRight 1 d_η x < sureLossRight 1 dhat x := by
    rw [hsure_η]
    nlinarith only [hη_pos, hη_le1, hη_le2,
      mul_le_of_le_one_right hη_pos.le (by linarith only [hη_le1] : 1 / 2 + η ≤ 1)]
  linarith only [hlt, hd_min d_η hd_η_mem]

end UnconditionalPwlRate

end Papers.arxiv_2205_00336
