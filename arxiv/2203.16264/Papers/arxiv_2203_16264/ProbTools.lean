module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, David M. Mount, "Optimally
   Tracking Labels on an Evolving Tree", arXiv:2203.16264, https://arxiv.org/abs/2203.16264.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.BoundedDifferences
public import CslibFrontier.Probability.Chernoff
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Tools: Chernoff Bound and Poisson Approximation

This module formalizes Section 3 (`lem:ch`, `lem:poisson`) of Aditya Acharya and David M. Mount,
*Optimally Tracking Labels on an Evolving Tree* (`arXiv:2203.16264`), together with disjoint-block
independence and exact rectangle-probability formulas for product Poisson measures.

## Main definitions

* `binLoads`: load vector counting how many of `m` balls land in each bin `i : ι`.
* `poissonProd`: product measure of independent `Poisson(r)` random variables indexed by `ι`.

## Main results

* `chernoff_lower_half` and `chernoff_lower_half_indicator`: Lemma `lem:ch`
  (`Pr[X ≤ μ / 2] ≤ exp (-μ / 8)` for independent `[0, 1]` / indicator variables).
* `poisson_approximation`: Lemma `lem:poisson`
  (`Pr_exact[E] ≤ Pr_Poisson[E] * exp 1 * √m` for `m ≥ 1` balls into `|ι|` bins).
* `poissonProd_iIndepFun_disjoint_blocks`: functions of pairwise disjoint coordinate blocks are
  mutually independent under `poissonProd`.
* `poissonProd_real_ge_two_and_zero`: exact Poisson probability that a distinguished
  coordinate is at least `2` while all coordinates in a disjoint finset `N` are `0`.
-/

public section

namespace Papers.arxiv_2203_16264

open MeasureTheory ProbabilityTheory
open scoped NNReal Nat

section Chernoff

private theorem exp_mul_le_one_add_mul_of_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Real.exp (t * s) ≤ 1 + s * (Real.exp t - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm s t] at h
  linarith

/-- Lower-tail multiplicative Chernoff bound (`lem:ch`, `main.tex:148-150`) for independent
`[0, 1]`-valued random variables on any probability space: if `μ = ∑ i, E[X i]`, then
`P.real {ω | ∑ i, X i ω ≤ μ / 2} ≤ exp (-μ / 8)`. -/
theorem chernoff_lower_half {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (h01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    let μ := ∑ i, ∫ ω, X i ω ∂P
    P.real {ω | ∑ i, X i ω ≤ μ / 2} ≤ Real.exp (-μ / 8) := by
  intro μ
  have hX_int (i : ι) : Integrable (X i) P :=
    Integrable.of_bound (hmeas i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 i ω).1]
      exact (h01 i ω).2)
  have hμ_nonneg : 0 ≤ μ :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ (h01 i ω).1
  have hsum_eq : (fun ω ↦ ∑ i, X i ω) = ∑ i ∈ (Finset.univ : Finset ι), X i := by
    funext ω
    simp
  let t : ℝ := -(1 / 2 : ℝ)
  have ht_nonpos : t ≤ 0 := by norm_num [t]
  have hexp_int : Integrable (fun ω ↦ Real.exp (t * ∑ i, X i ω)) P := by
    have hsm : AEStronglyMeasurable (fun ω ↦ Real.exp (t * ∑ i, X i ω)) P :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hmeas i))).aestronglyMeasurable
    refine Integrable.of_bound hsm 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hsum_nn : 0 ≤ ∑ i, X i ω := Finset.sum_nonneg fun i _ ↦ (h01 i ω).1
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht_nonpos hsum_nn)
  have hmgf_coord (i : ι) :
      mgf (X i) P t ≤ Real.exp ((∫ ω, X i ω ∂P) * (Real.exp t - 1)) := by
    have h1_int : Integrable (fun ω ↦ Real.exp (t * X i ω)) P := by
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul (hmeas i))).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht_nonpos (h01 i ω).1)
    have h2_int : Integrable (fun ω ↦ 1 + X i ω * (Real.exp t - 1)) P :=
      (integrable_const (1 : ℝ)).add ((hX_int i).mul_const _)
    calc
      mgf (X i) P t = ∫ ω, Real.exp (t * X i ω) ∂P := rfl
      _ ≤ ∫ ω, (1 + X i ω * (Real.exp t - 1)) ∂P :=
          integral_mono h1_int h2_int fun ω ↦ exp_mul_le_one_add_mul_of_mem_Icc (h01 i ω) t
      _ = 1 + (∫ ω, X i ω ∂P) * (Real.exp t - 1) := by
          rw [integral_add (integrable_const _) ((hX_int i).mul_const _),
            integral_const, probReal_univ, one_smul, integral_mul_const]
      _ ≤ Real.exp ((∫ ω, X i ω ∂P) * (Real.exp t - 1)) := by
          linarith [Real.add_one_le_exp ((∫ ω, X i ω ∂P) * (Real.exp t - 1))]
  have hmgf_sum : mgf (fun ω ↦ ∑ i, X i ω) P t ≤ Real.exp (μ * (Real.exp t - 1)) := by
    rw [hsum_eq, hindep.mgf_sum hmeas Finset.univ]
    calc
      ∏ i : ι, mgf (X i) P t
          ≤ ∏ i : ι, Real.exp ((∫ ω, X i ω ∂P) * (Real.exp t - 1)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) (fun i _ ↦ hmgf_coord i)
      _ = Real.exp (∑ i : ι, (∫ ω, X i ω ∂P) * (Real.exp t - 1)) := by rw [Real.exp_sum]
      _ = Real.exp (μ * (Real.exp t - 1)) := by rw [← Finset.sum_mul]
  have hmarkov := ProbabilityTheory.measure_le_le_exp_mul_mgf (μ := P)
    (X := fun ω ↦ ∑ i, X i ω) (μ / 2) ht_nonpos hexp_int
  calc
    P.real {ω | ∑ i, X i ω ≤ μ / 2}
        ≤ Real.exp (-t * (μ / 2)) * mgf (fun ω ↦ ∑ i, X i ω) P t := hmarkov
    _ ≤ Real.exp (-t * (μ / 2)) * Real.exp (μ * (Real.exp t - 1)) :=
        mul_le_mul_of_nonneg_left hmgf_sum (Real.exp_pos _).le
    _ = Real.exp (-t * (μ / 2) + μ * (Real.exp t - 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-μ / 8) := by
        apply Real.exp_le_exp.mpr
        have hexp : Real.exp t ≤ 1 - (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2 / 2 :=
          Real.exp_neg_le_one_sub_add_sq_div_two (by norm_num)
        have hstep : μ * (Real.exp t - 1) ≤ μ * (-(3 / 8 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hμ_nonneg
          linarith
        dsimp [t]
        linarith

/-- Lemma `lem:ch` (`main.tex:148-150`) stated directly for independent `{0, 1}` indicator random
variables. -/
theorem chernoff_lower_half_indicator {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hind : ∀ i ω, X i ω = 0 ∨ X i ω = 1) :
    let μ := ∑ i, ∫ ω, X i ω ∂P
    P.real {ω | ∑ i, X i ω ≤ μ / 2} ≤ Real.exp (-μ / 8) :=
  chernoff_lower_half hmeas hindep fun i ω ↦ by
    rcases hind i ω with h | h <;> simp [h]

/-- Monotone lower-bound form of `lem:ch`: if `m ≤ ∑ i, E[X i]`, then
`P.real {ω | ∑ i, X i ω ≤ m / 2} ≤ exp (-m / 8)`. -/
theorem chernoff_lower_half_of_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (h01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m ≤ ∑ i, ∫ ω, X i ω ∂P) :
    P.real {ω | ∑ i, X i ω ≤ m / 2} ≤ Real.exp (-m / 8) := by
  let μ := ∑ i, ∫ ω, X i ω ∂P
  have hsub : {ω | ∑ i, X i ω ≤ m / 2} ⊆ {ω | ∑ i, X i ω ≤ μ / 2} := fun ω hω ↦ by
    change ∑ i, X i ω ≤ m / 2 at hω
    change ∑ i, X i ω ≤ μ / 2
    linarith
  calc
    P.real {ω | ∑ i, X i ω ≤ m / 2} ≤ P.real {ω | ∑ i, X i ω ≤ μ / 2} :=
      measureReal_mono hsub
    _ ≤ Real.exp (-μ / 8) := chernoff_lower_half hmeas hindep h01
    _ ≤ Real.exp (-m / 8) := Real.exp_le_exp.mpr (by linarith)

end Chernoff

section PoissonApproximation

/-- Load vector counting how many of `m` thrown balls land in each bin `i : ι`. -/
def binLoads {ι : Type*} [DecidableEq ι] {m : ℕ} (f : Fin m → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ f j = i).card

/-- Cardinality characterization of `binLoads`. -/
theorem binLoads_eq_card {ι : Type*} [DecidableEq ι] {m : ℕ} (f : Fin m → ι) (i : ι) :
    binLoads f i = (Finset.univ.filter fun j : Fin m ↦ f j = i).card := by rfl

/-- Express `binLoads f i` as a sum of indicators over `Fin m`. -/
private theorem binLoads_eq_sum {ι : Type*} [DecidableEq ι] {m : ℕ} (f : Fin m → ι) (i : ι) :
    binLoads f i = ∑ j : Fin m, if f j = i then 1 else 0 := by
  simp [binLoads]

/-- Recurrence splitting the last ball off `binLoads`. -/
private theorem binLoads_succ {ι : Type*} [DecidableEq ι] {m : ℕ} (f : Fin (m + 1) → ι) (i : ι) :
    binLoads f i = binLoads (Fin.init f) i + if f (Fin.last m) = i then 1 else 0 := by
  rw [binLoads_eq_sum, Fin.sum_univ_castSucc, ← binLoads_eq_sum]
  rfl

/-- The sum of all bin loads equals the total number of balls `m`. -/
theorem sum_binLoads {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (f : Fin m → ι) :
    ∑ i : ι, binLoads f i = m := by
  simp only [binLoads]
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset ι)) (fun _ _ ↦ Finset.mem_univ _)
  simpa using h.symm

/-- Each individual bin load is at most `m`. -/
theorem binLoads_le {ι : Type*} [DecidableEq ι] {m : ℕ} (f : Fin m → ι) (i : ι) :
    binLoads f i ≤ m := by
  simpa [binLoads] using Finset.card_le_univ (Finset.univ.filter fun j : Fin m ↦ f j = i)

/-- Product of independent `Poisson(r)` measures indexed by `ι`. -/
noncomputable def poissonProd (ι : Type*) [Fintype ι] (r : ℝ≥0) : Measure (ι → ℕ) :=
  Measure.pi fun _ : ι ↦ ProbabilityTheory.poissonMeasure r

instance instIsProbabilityMeasurePoissonProd (ι : Type*) [Fintype ι] (r : ℝ≥0) :
    IsProbabilityMeasure (poissonProd ι r) := by
  unfold poissonProd
  infer_instance

/-- Multinomial fiber count: the number of ball assignments `f : Fin m → ι` with exact load
vector `k` (where `∑ i, k i = m`) satisfies `#{f | binLoads f = k} * ∏ i, (k i)! = m!`. -/
theorem card_binLoads_mul_prod_factorial {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {m : ℕ} (k : ι → ℕ), ∑ i : ι, k i = m →
      ((Finset.univ : Finset (Fin m → ι)).filter fun f ↦ binLoads f = k).card *
        ∏ i : ι, (k i)! = m !
  | 0, k, hsum => by
    have hk0 : k = fun _ ↦ 0 := by
      funext i
      exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
    subst hk0
    have hflt : ((Finset.univ : Finset (Fin 0 → ι)).filter fun f ↦ binLoads f = fun _ ↦ 0) =
        Finset.univ := by
      ext f
      simp [funext_iff, binLoads]
    rw [hflt]
    simp
  | m + 1, k, hsum => by
    let S := (Finset.univ : Finset (Fin (m + 1) → ι)).filter fun f ↦ binLoads f = k
    have hpart : S.card = ∑ a : ι, (S.filter fun f ↦ f (Fin.last m) = a).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun f : Fin (m + 1) → ι ↦ f (Fin.last m))
        (s := S) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    have hstep (a : ι) :
        (S.filter fun f ↦ f (Fin.last m) = a).card * ∏ i : ι, (k i)! = k a * m ! := by
      by_cases hka : k a = 0
      · have hempty : S.filter (fun f ↦ f (Fin.last m) = a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro f hf hfa
          have hbf : binLoads f = k := (Finset.mem_filter.mp hf).2
          have hpos : 0 < binLoads f a := by
            unfold binLoads
            exact Finset.card_pos.mpr ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa⟩⟩
          rw [hbf, hka] at hpos
          exact Nat.lt_irrefl 0 hpos
        rw [hempty, hka]
        simp
      · let k' : ι → ℕ := Function.update k a (k a - 1)
        have hk'_sum : ∑ i : ι, k' i = m := by
          have h1 : ∑ i : ι, k i = k a + ∑ i ∈ Finset.univ.erase a, k i := by
            rw [Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          have h2 : ∑ i : ι, k' i = k' a + ∑ i ∈ Finset.univ.erase a, k' i := by
            rw [Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          have hrest : ∑ i ∈ Finset.univ.erase a, k' i = ∑ i ∈ Finset.univ.erase a, k i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          have hk'a : k' a = k a - 1 := by simp [k']
          rw [h2, hrest, hk'a]
          omega
        have hbij : (S.filter fun f ↦ f (Fin.last m) = a).card =
            ((Finset.univ : Finset (Fin m → ι)).filter fun g ↦ binLoads g = k').card := by
          refine Finset.card_bij (fun f _ ↦ Fin.init f) ?_ ?_ ?_
          · intro f hf
            have hfS : f ∈ S := (Finset.mem_filter.mp hf).1
            have hfa : f (Fin.last m) = a := (Finset.mem_filter.mp hf).2
            have hbf : binLoads f = k := (Finset.mem_filter.mp hfS).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            funext i
            have hcard_eq := binLoads_succ f i
            rw [hbf, hfa] at hcard_eq
            by_cases hia : i = a
            · subst hia
              simp only [k', Function.update_self]
              simp only [↓reduceIte] at hcard_eq
              omega
            · simp only [k', Function.update_of_ne hia]
              have hne : a ≠ i := Ne.symm hia
              simp only [hne, ↓reduceIte, add_zero] at hcard_eq
              exact hcard_eq.symm
          · intro f₁ hf₁ f₂ hf₂ heq
            have h1 : f₁ (Fin.last m) = a := (Finset.mem_filter.mp hf₁).2
            have h2 : f₂ (Fin.last m) = a := (Finset.mem_filter.mp hf₂).2
            funext j
            refine Fin.lastCases ?_ ?_ j
            · rw [h1, h2]
            · intro x
              exact congrFun heq x
          · intro g hg
            have hbg : binLoads g = k' := (Finset.mem_filter.mp hg).2
            let f : Fin (m + 1) → ι := Fin.snoc g a
            have hfa : f (Fin.last m) = a := by simp [f]
            have hinit : Fin.init f = g := by simp [f]
            refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              hfa⟩, hinit⟩
            funext i
            rw [binLoads_succ f i, hinit, hfa, hbg]
            by_cases hia : i = a
            · subst hia
              simp only [k', Function.update_self, ↓reduceIte]
              omega
            · have hne : a ≠ i := Ne.symm hia
              simp only [k', Function.update_of_ne hia, hne, ↓reduceIte, add_zero]
        have hih := card_binLoads_mul_prod_factorial k' hk'_sum
        have hprod : ∏ i : ι, (k i)! = k a * ∏ i : ι, (k' i)! := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
            ← Finset.mul_prod_erase _ (fun i ↦ (k' i)!) (Finset.mem_univ a)]
          have hrest :
              ∏ i ∈ Finset.univ.erase a, (k' i)! = ∏ i ∈ Finset.univ.erase a, (k i)! := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            rw [show k' i = k i from Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _]
          have hk'a : k' a = k a - 1 := by simp [k']
          rw [hrest, hk'a, ← mul_assoc]
          congr 1
          cases hka' : k a with
          | zero => exact absurd hka' hka
          | succ r => simp [Nat.factorial_succ]
        rw [hbij, hprod]
        calc
          ((Finset.univ : Finset (Fin m → ι)).filter fun g ↦ binLoads g = k').card *
              (k a * ∏ i : ι, (k' i)!)
              = k a * (((Finset.univ : Finset (Fin m → ι)).filter fun g ↦ binLoads g = k').card *
                  ∏ i : ι, (k' i)!) := by ring
          _ = k a * m ! := by rw [hih]
    calc
      S.card * ∏ i : ι, (k i)!
          = (∑ a : ι, (S.filter fun f ↦ f (Fin.last m) = a).card) * ∏ i : ι, (k i)! := by
              rw [hpart]
      _ = ∑ a : ι, (S.filter fun f ↦ f (Fin.last m) = a).card * ∏ i : ι, (k i)! := by
              rw [Finset.sum_mul]
      _ = ∑ a : ι, k a * m ! := Finset.sum_congr rfl fun a _ ↦ hstep a
      _ = (∑ a : ι, k a) * m ! := by rw [← Finset.sum_mul]
      _ = (m + 1) * m ! := by rw [hsum]
      _ = (m + 1)! := (Nat.factorial_succ m).symm

/-- Stirling upper bound for `m ≥ 1`: `m! ≤ exp 1 * √m * (m / exp 1) ^ m`. -/
theorem stirling_factorial_le {m : ℕ} (hm : 1 ≤ m) :
    (m ! : ℝ) ≤ Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := by
  cases m with
  | zero => omega
  | succ r =>
    have hanti : Stirling.stirlingSeq (r + 1) ≤ Stirling.stirlingSeq 1 :=
      Stirling.stirlingSeq'_antitone (Nat.zero_le r)
    rw [Stirling.stirlingSeq_one] at hanti
    unfold Stirling.stirlingSeq at hanti
    have hden_pos :
        0 < Real.sqrt (2 * (r + 1 : ℕ)) * (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1) := by
      positivity
    have hmul : ((r + 1)! : ℝ) ≤
        (Real.exp 1 / Real.sqrt 2) *
          (Real.sqrt (2 * (r + 1 : ℕ)) * (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1)) :=
      (div_le_iff₀ hden_pos).mp hanti
    have hsqrt : Real.sqrt (2 * ((r + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt (r + 1 : ℕ) :=
      Real.sqrt_mul (by norm_num) _
    rw [hsqrt] at hmul
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    calc
      ((r + 1)! : ℝ)
          ≤ (Real.exp 1 / Real.sqrt 2) *
              (Real.sqrt 2 * Real.sqrt (r + 1 : ℕ) *
                (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1)) := hmul
      _ = Real.exp 1 * Real.sqrt (r + 1 : ℕ) * (((r + 1 : ℕ) : ℝ) / Real.exp 1) ^ (r + 1) := by
            field_simp [hsq2]

/-- Exact point mass of `poissonProd ι r` at a vector `k : ι → ℕ` with `∑ i, k i = m`. -/
private theorem poissonProd_real_singleton {ι : Type*} [Fintype ι] [Nonempty ι]
    {m : ℕ} (k : ι → ℕ) (hsum : ∑ i : ι, k i = m) :
    let r : ℝ≥0 := (m : ℝ≥0) / (Fintype.card ι : ℝ≥0)
    (poissonProd ι r).real {k} =
      Real.exp (-(m : ℝ)) * ((m : ℝ) / Fintype.card ι) ^ m / ∏ i : ι, ((k i)! : ℝ) := by
  intro r
  have hsing : ({k} : Set (ι → ℕ)) = Set.pi Set.univ fun i ↦ ({k i} : Set ℕ) := by
    ext x
    simp [funext_iff]
  rw [measureReal_def, hsing, poissonProd, Measure.pi_pi]
  have hfac (i : ι) :
      ProbabilityTheory.poissonMeasure r {k i} =
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k i / ((k i)! : ℝ)) :=
    ProbabilityTheory.poissonMeasure_singleton r (k i)
  simp_rw [hfac]
  rw [ENNReal.toReal_prod]
  have htr (i : ι) :
      (ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k i / ((k i)! : ℝ))).toReal =
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ k i / ((k i)! : ℝ) :=
    ENNReal.toReal_ofReal (by positivity)
  simp_rw [htr]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_nat_mul, Finset.prod_pow_eq_pow_sum, hsum]
  have hn_pos : (0 : ℝ) < Fintype.card ι := by positivity
  have hr_val : (r : ℝ) = (m : ℝ) / Fintype.card ι := by
    simp [r]
  rw [hr_val]
  congr 2
  field_simp [hn_pos.ne']

/-- **Lemma `lem:poisson` (Poisson Approximation, `main.tex:158-160`)**:
For `m ≥ 1` balls thrown uniformly at random into `|ι|` bins, any event `E` on bin load vectors
that occurs with probability `p` under independent `Poisson(m / |ι|)` loads occurs with
probability at most `p * exp 1 * √m` in the exact balls-into-bins model. -/
theorem poisson_approximation {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {m : ℕ} (hm : 1 ≤ m) (E : Set (ι → ℕ)) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ι)).toOuterMeasure
        {f | binLoads f ∈ E}).toReal ≤
      (poissonProd ι ((m : ℝ≥0) / (Fintype.card ι : ℝ≥0))).real E *
        Real.exp 1 * Real.sqrt m := by
  classical
  let r : ℝ≥0 := (m : ℝ≥0) / (Fintype.card ι : ℝ≥0)
  let box : Finset (ι → ℕ) := Fintype.piFinset fun _ : ι ↦ Finset.range (m + 1)
  let S : Finset (ι → ℕ) := box.filter fun k ↦ ∑ i : ι, k i = m ∧ k ∈ E
  have hmem_S (f : Fin m → ι) (hf : binLoads f ∈ E) : binLoads f ∈ S := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (binLoads_le f i)), sum_binLoads f, hf⟩
  have hexact_eq :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ι)).toOuterMeasure
          {f | binLoads f ∈ E}).toReal =
        (∑ k ∈ S, ((Finset.univ : Finset (Fin m → ι)).filter fun f ↦ binLoads f = k).card : ℝ) /
          (Fintype.card ι : ℝ) ^ m := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hcard_univ : Fintype.card (Fin m → ι) = Fintype.card ι ^ m := by simp
    rw [hcard_univ]
    have hpart :
        (Finset.univ.filter fun f : Fin m → ι ↦ binLoads f ∈ E).card =
          ∑ k ∈ S, ((Finset.univ : Finset (Fin m → ι)).filter fun f ↦ binLoads f = k).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := binLoads) (s := Finset.univ.filter fun f : Fin m → ι ↦ binLoads f ∈ E) (t := S)
        (fun f hf ↦ hmem_S f (Finset.mem_filter.mp hf).2)
      rw [hfib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      congr 1
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h ↦ h.2
      · intro hfk
        exact ⟨hfk ▸ (Finset.mem_filter.mp hk).2.2, hfk⟩
    simp only [Set.mem_ofPred_eq]
    rw [hpart]
    simp [Nat.cast_sum]
  have hS_sub : (S : Set (ι → ℕ)) ⊆ E := fun k hk ↦ (Finset.mem_filter.mp hk).2.2
  have hpois_ge :
      ∑ k ∈ S, (poissonProd ι r).real {k} ≤ (poissonProd ι r).real E := by
    have hdisj : (S : Set (ι → ℕ)).PairwiseDisjoint fun k ↦ ({k} : Set (ι → ℕ)) := by
      intro a _ b _ hab
      exact Set.disjoint_singleton.mpr hab
    have hbi : (⋃ k ∈ S, ({k} : Set (ι → ℕ))) = (S : Set (ι → ℕ)) := by
      ext x
      simp
    have hsum_meas : (poissonProd ι r).real (S : Set (ι → ℕ)) =
        ∑ k ∈ S, (poissonProd ι r).real {k} := by
      rw [← hbi]
      exact measureReal_biUnion_finset hdisj (fun k _ ↦ MeasurableSet.singleton k)
    rw [← hsum_meas]
    exact measureReal_mono hS_sub
  have hterm (k : ι → ℕ) (hk : k ∈ S) :
      (poissonProd ι r).real {k} =
        (((Finset.univ : Finset (Fin m → ι)).filter fun f ↦ binLoads f = k).card : ℝ) /
          (Fintype.card ι : ℝ) ^ m * (Real.exp (-(m : ℝ)) * (m : ℝ) ^ m / (m ! : ℝ)) := by
    have hsum : ∑ i : ι, k i = m := (Finset.mem_filter.mp hk).2.1
    rw [poissonProd_real_singleton k hsum]
    have hmult := card_binLoads_mul_prod_factorial k hsum
    have hmultR :
        (((Finset.univ : Finset (Fin m → ι)).filter fun f ↦ binLoads f = k).card : ℝ) *
          ∏ i : ι, ((k i)! : ℝ) = (m ! : ℝ) := by
      exact_mod_cast hmult
    have hprod_pos : (0 : ℝ) < ∏ i : ι, ((k i)! : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmfac_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) ^ m := by positivity
    rw [div_pow]
    field_simp [hprod_pos.ne', hmfac_pos.ne', hn_pos.ne']
    nlinarith [hmultR]
  have hpois_eq :
      ∑ k ∈ S, (poissonProd ι r).real {k} =
        ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ι)).toOuterMeasure
            {f | binLoads f ∈ E}).toReal *
          (Real.exp (-(m : ℝ)) * (m : ℝ) ^ m / (m ! : ℝ)) := by
    rw [hexact_eq, Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div]
  have hfactor :
      1 ≤ (Real.exp (-(m : ℝ)) * (m : ℝ) ^ m / (m ! : ℝ)) * (Real.exp 1 * Real.sqrt m) := by
    have hst := stirling_factorial_le hm
    have hmfac_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hexp_pow : (Real.exp 1) ^ m = Real.exp (m : ℝ) := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [div_pow, hexp_pow] at hst
    have hst' : (m ! : ℝ) ≤
        Real.exp (-(m : ℝ)) * (m : ℝ) ^ m * (Real.exp 1 * Real.sqrt m) := by
      have hexp_inv : (Real.exp (m : ℝ))⁻¹ = Real.exp (-(m : ℝ)) := (Real.exp_neg _).symm
      rw [div_eq_mul_inv, hexp_inv] at hst
      linarith
    rw [div_mul_eq_mul_div, one_le_div hmfac_pos]
    exact hst'
  have hexact_nn : 0 ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ι)).toOuterMeasure
      {f | binLoads f ∈ E}).toReal := ENNReal.toReal_nonneg
  have hce_nn : 0 ≤ Real.exp 1 * Real.sqrt m := by positivity
  calc
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ι)).toOuterMeasure
        {f | binLoads f ∈ E}).toReal
        = ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ι)).toOuterMeasure
            {f | binLoads f ∈ E}).toReal * 1 := (mul_one _).symm
    _ ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ι)).toOuterMeasure
            {f | binLoads f ∈ E}).toReal *
          ((Real.exp (-(m : ℝ)) * (m : ℝ) ^ m / (m ! : ℝ)) * (Real.exp 1 * Real.sqrt m)) :=
          mul_le_mul_of_nonneg_left hfactor hexact_nn
    _ = (∑ k ∈ S, (poissonProd ι r).real {k}) * (Real.exp 1 * Real.sqrt m) := by
          rw [hpois_eq, mul_assoc]
    _ ≤ (poissonProd ι r).real E * (Real.exp 1 * Real.sqrt m) :=
          mul_le_mul_of_nonneg_right hpois_ge hce_nn
    _ = (poissonProd ι r).real E * Real.exp 1 * Real.sqrt m := by ring

/-- Functions depending on pairwise disjoint coordinate blocks `B : κ → Finset ι` are mutually
independent under the product Poisson measure `poissonProd ι r`. -/
theorem poissonProd_iIndepFun_disjoint_blocks {ι κ : Type*} [Fintype ι]
    (r : ℝ≥0) (B : κ → Finset ι) (hdisj : Pairwise fun a b ↦ Disjoint (B a) (B b))
    (g : κ → (ι → ℕ) → ℝ)
    (hlocal : ∀ a x y, (∀ i ∈ B a, x i = y i) → g a x = g a y) :
    iIndepFun g (poissonProd ι r) := by
  classical
  have hpi : iIndepFun (fun i (ω : ι → ℕ) ↦ ω i) (poissonProd ι r) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι ↦ ProbabilityTheory.poissonMeasure r)
      (X := fun _ (n : ℕ) ↦ n) (fun _ ↦ aemeasurable_id)
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a₀ S ha₀ ih =>
    have hins : (⋂ b ∈ insert a₀ S, g b ⁻¹' sets b) =
        g a₀ ⁻¹' sets a₀ ∩ ⋂ b ∈ S, g b ⁻¹' sets b := by
      ext ω
      simp
    have hih := ih (fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi))
    rw [hins, Finset.prod_insert ha₀, ← hih]
    let T : Finset ι := S.biUnion B
    have hBT : Disjoint (B a₀) T := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (fun h ↦ ha₀ (h ▸ hb))
    have hind := hpi.indepFun_finset (B a₀) T hBT (fun i ↦ measurable_pi_apply i)
    let liftA : (B a₀ → ℕ) → (ι → ℕ) := fun z i ↦ if h : i ∈ B a₀ then z ⟨i, h⟩ else 0
    let liftT : (T → ℕ) → (ι → ℕ) := fun z i ↦ if h : i ∈ T then z ⟨i, h⟩ else 0
    let sA : Set (B a₀ → ℕ) := {z | g a₀ (liftA z) ∈ sets a₀}
    let sT : Set (T → ℕ) := {z | ∀ b ∈ S, g b (liftT z) ∈ sets b}
    have hpreA : g a₀ ⁻¹' sets a₀ = (fun ω (i : B a₀) ↦ ω i) ⁻¹' sA := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, sA]
      have heq : g a₀ (liftA fun i : B a₀ ↦ ω i) = g a₀ ω :=
        hlocal a₀ _ _ fun i hi ↦ by simp [liftA, hi]
      rw [heq]
    have hpreT : (⋂ b ∈ S, g b ⁻¹' sets b) = (fun ω (i : T) ↦ ω i) ⁻¹' sT := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, sT]
      refine forall₂_congr fun b hb ↦ ?_
      have hsub : B b ⊆ T := Finset.subset_biUnion_of_mem B hb
      have heq : g b (liftT fun i : T ↦ ω i) = g b ω :=
        hlocal b _ _ fun i hi ↦ by simp [liftT, hsub hi]
      rw [heq]
    rw [hpreA, hpreT]
    exact hind.measure_inter_preimage_eq_mul sA sT
      (Set.to_countable sA).measurableSet (Set.to_countable sT).measurableSet

/-- Exact `poissonMeasure r` probability of `{k : ℕ | 2 ≤ k}`:
`1 - exp (-r) - r * exp (-r)`. -/
theorem poissonMeasure_real_ge_two (r : ℝ≥0) :
    (ProbabilityTheory.poissonMeasure r).real {k : ℕ | 2 ≤ k} =
      1 - Real.exp (-(r : ℝ)) - (r : ℝ) * Real.exp (-(r : ℝ)) := by
  have hcompl : {k : ℕ | 2 ≤ k} = ({0, 1} : Set ℕ)ᶜ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [hcompl, probReal_compl_eq_one_sub (Set.to_countable _).measurableSet]
  have hunion : ({0, 1} : Set ℕ) = {0} ∪ {1} := rfl
  rw [hunion, measureReal_union (Set.disjoint_singleton.mpr (by omega))
    (MeasurableSet.singleton 1)]
  rw [ProbabilityTheory.poissonMeasure_real_singleton r 0,
    ProbabilityTheory.poissonMeasure_real_singleton r 1]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one]
  ring

/-- Exact `poissonProd ι r` probability that coordinate `e` is at least `2` while every
coordinate in a disjoint finset `N` (with `e ∉ N`) is `0`. -/
theorem poissonProd_real_ge_two_and_zero {ι : Type*} [Fintype ι]
    (r : ℝ≥0) (e : ι) (N : Finset ι) (heN : e ∉ N) :
    (poissonProd ι r).real {ω : ι → ℕ | 2 ≤ ω e ∧ ∀ f ∈ N, ω f = 0} =
      (1 - Real.exp (-(r : ℝ)) - (r : ℝ) * Real.exp (-(r : ℝ))) *
        Real.exp (-(N.card : ℝ) * (r : ℝ)) := by
  classical
  let rect : ι → Set ℕ := fun i ↦
    if i = e then {k : ℕ | 2 ≤ k} else if i ∈ N then {0} else Set.univ
  have hset : {ω : ι → ℕ | 2 ≤ ω e ∧ ∀ f ∈ N, ω f = 0} = Set.pi Set.univ rect := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, rect]
    constructor
    · rintro ⟨he, hN⟩ i
      split_ifs with h1 h2
      · subst h1; exact he
      · exact hN i h2
      · trivial
    · intro h
      refine ⟨by simpa using h e, fun f hf ↦ ?_⟩
      have hne : f ≠ e := fun heq ↦ heN (heq ▸ hf)
      simpa [hne, hf] using h f
  rw [measureReal_def, hset, poissonProd, Measure.pi_pi, ENNReal.toReal_prod]
  have hprod :
      ∏ i : ι, (ProbabilityTheory.poissonMeasure r (rect i)).toReal =
        (ProbabilityTheory.poissonMeasure r).real {k : ℕ | 2 ≤ k} *
          ∏ i ∈ N, (ProbabilityTheory.poissonMeasure r).real {0} := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
    have hre : (ProbabilityTheory.poissonMeasure r (rect e)).toReal =
        (ProbabilityTheory.poissonMeasure r).real {k : ℕ | 2 ≤ k} := by
      simp [rect, measureReal_def]
    rw [hre]
    congr 1
    have hsub : N ⊆ Finset.univ.erase e := fun f hf ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ heN (heq ▸ hf), Finset.mem_univ f⟩
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun f hf ↦ ?_
      have hne : f ≠ e := fun heq ↦ heN (heq ▸ hf)
      simp [rect, hne, hf, measureReal_def]
    · intro f hf hfN
      have hne : f ≠ e := (Finset.mem_erase.mp hf).1
      simp [rect, hne, hfN]
  rw [hprod, poissonMeasure_real_ge_two r]
  simp only [ProbabilityTheory.poissonMeasure_real_singleton r 0, pow_zero, mul_one,
    Nat.factorial_zero, Nat.cast_one, div_one, Finset.prod_const, ← Real.exp_nat_mul]
  congr 1
  ring_nf

end PoissonApproximation

end Papers.arxiv_2203_16264

end
