module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ghaffari, "Local Computation of
   Maximal Independent Set", arXiv:2210.01104, https://arxiv.org/abs/2210.01104. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01104.Defs
public import CslibFrontier.Probability.Chernoff
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Expect
public import CslibFrontier.Probability.PMF.Union
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probability, Concentration, Harris/FKG, and Supermartingale Tools

Probabilistic toolkit over finite `PMF`s used throughout the analysis of Ghaffari's near-MIS
algorithm (`main.tex:410-565`):

* Elementary real inequalities: `(4 : ℝ) ^ (-x) ≤ 1 - x` for `x ∈ [0, 1 / 2]`,
  `x / 2 ≤ 1 - exp (-x)` for `x ∈ [0, 1]`, and `5 / 8 < Real.log 2`.
* **Lemma 2.5 (`lem:conditioning`, `main.tex:458-460`)**: `lemma_2_5_conditioning`,
  `Pr[E' | E_I] ≥ Pr[E'] - (1 - Pr[E_I])`, plus finite union bound and Markov's inequality.
* **Harris / FKG Inequality** on finite product `PMF`s (`harris_pi_expect_mul_ge`,
  `harris_pi_prob_inter_ge`, `harris_pi_prob_inter3_ge`).
* Uniform dyadic random tape distributions (`tapePMF`, `roundSlicePMF`, `tapeOnSubsetPMF`),
  exact dyadic threshold probability `prob_fin_lt_pow_sub`, Chernoff upper tail on
  `roundSlicePMF` via `Cslib.Probability.PMF.pi_sum_ge_le_exp`, disjoint-block factorization
  `expect_roundSlicePMF_prod_of_disjoint`, and round-by-round supermartingale / disjoint-block
  product supermartingale inequalities.
-/

public section

namespace Papers.arxiv_2210_01104

open Finset

/-! ### 1. Elementary Real Analysis Inequalities -/

/-- `5 / 8 < Real.log 2` (from `e < 3` and `3 ^ 5 = 243 < 256 = 2 ^ 8`). -/
theorem five_eighths_lt_log_two : (5 / 8 : ℝ) < Real.log 2 := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h5 : Real.exp 5 < 2 ^ 8 := by
    have hpow : Real.exp 5 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    calc (Real.exp 1) ^ 5 < (3 : ℝ) ^ 5 :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < (2 : ℝ) ^ 8 := by norm_num
  have hlog := Real.log_lt_log (Real.exp_pos 5) h5
  rw [Real.log_exp, Real.log_pow] at hlog
  norm_num at hlog
  linarith

/-- `Real.exp (-1) ≤ 1 / 2` (from `2 = 1 + 1 ≤ Real.exp 1`). -/
theorem exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_neg]
  calc (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
    _ = 1 / 2 := by norm_num

/-- For `x ∈ [0, 1 / 2]`, `4 ^ (-x) ≤ 1 - x` (`main.tex:516`). -/
theorem four_rpow_neg_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (4 : ℝ) ^ (-x) ≤ 1 - x := by
  have h4 : (4 : ℝ) ^ (-x) = Real.exp ((1 - 2 * x) * 0 + (2 * x) * (-Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h, Real.log_pow]; norm_num
    rw [hlog4]; congr 1; ring
  rw [h4]
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
    (show 0 ≤ 1 - 2 * x by linarith) (show 0 ≤ 2 * x by linarith) (by ring)
  simp only [smul_eq_mul, Real.exp_zero, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  linarith

/-- Product lower bound: if `p i ∈ [0, 1 / 2]` for all `i ∈ s`, then
`4 ^ (- ∑ i ∈ s, p i) ≤ ∏ i ∈ s, (1 - p i)`. -/
theorem prod_one_sub_ge_four_rpow_neg {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ p i) (h1 : ∀ i ∈ s, p i ≤ 1 / 2) :
    (4 : ℝ) ^ (-(∑ i ∈ s, p i)) ≤ ∏ i ∈ s, (1 - p i) := by
  rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (by norm_num) _)
    fun i hi => four_rpow_neg_le_one_sub (h0 i hi) (h1 i hi)

/-- For `x ∈ [0, 1]`, `x / 2 ≤ 1 - Real.exp (-x)`. -/
theorem half_mul_le_one_sub_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (show 0 ≤ 1 - x by linarith) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hconv
  have h2 : x * Real.exp (-1) ≤ x * (1 / 2) :=
    mul_le_mul_of_nonneg_left exp_neg_one_le_half hx0
  linarith

/-- Product upper bound: if `p i ≤ 1` for all `i ∈ s`, then
`∏ i ∈ s, (1 - p i) ≤ Real.exp (- ∑ i ∈ s, p i)`. -/
theorem prod_one_sub_le_exp_neg {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (h1 : ∀ i ∈ s, p i ≤ 1) :
    ∏ i ∈ s, (1 - p i) ≤ Real.exp (-(∑ i ∈ s, p i)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i hi => by linarith [h1 i hi]) fun i _ => by
    linarith [Real.add_one_le_exp (-p i)]

/-- Union-probability lower bound for independent events with total probability at most `1`:
`∑ p_i / 2 ≤ 1 - ∏ (1 - p_i)`. -/
theorem half_sum_le_one_sub_prod_one_sub {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ p i) (h1 : ∀ i ∈ s, p i ≤ 1) (hsum : ∑ i ∈ s, p i ≤ 1) :
    (∑ i ∈ s, p i) / 2 ≤ 1 - ∏ i ∈ s, (1 - p i) := by
  have hs0 : 0 ≤ ∑ i ∈ s, p i := Finset.sum_nonneg h0
  linarith [half_mul_le_one_sub_exp_neg hs0 hsum, prod_one_sub_le_exp_neg s p h1]

/-! ### 2. PMF Probabilities, Expectations, Union Bound, Markov, and Lemma 2.5 -/

/-- Real-valued probability of an event `E` under a discrete distribution `p : PMF α`. -/
noncomputable def prob {α : Type*} (p : PMF α) (E : Set α) : ℝ :=
  (p.toOuterMeasure E).toReal

/-- Real-valued expectation of `f : α → ℝ` under a finite discrete distribution `p : PMF α`. -/
noncomputable def expect {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a, (p a).toReal * f a

/-- Conditional probability `Pr[E | I] = Pr[E ∩ I] / Pr[I]`. -/
noncomputable def condProb {α : Type*} (p : PMF α) (E I : Set α) : ℝ :=
  prob p (E ∩ I) / prob p I

theorem prob_eq_toReal {α : Type*} (p : PMF α) (E : Set α) :
    prob p E = (p.toOuterMeasure E).toReal := by
  rfl

theorem expect_eq_sum {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    expect p f = ∑ a, (p a).toReal * f a := by
  rfl

theorem condProb_eq_div {α : Type*} (p : PMF α) (E I : Set α) :
    condProb p E I = prob p (E ∩ I) / prob p I := by
  rfl

theorem prob_nonneg {α : Type*} (p : PMF α) (E : Set α) : 0 ≤ prob p E :=
  ENNReal.toReal_nonneg

theorem prob_le_one {α : Type*} (p : PMF α) (E : Set α) : prob p E ≤ 1 := by
  unfold prob
  calc (p.toOuterMeasure E).toReal
      ≤ (1 : ENNReal).toReal :=
        ENNReal.toReal_mono ENNReal.one_ne_top (Cslib.Probability.PMF.toOuterMeasure_le_one p E)
    _ = 1 := ENNReal.toReal_one

theorem prob_mono {α : Type*} (p : PMF α) {A B : Set α} (h : A ⊆ B) :
    prob p A ≤ prob p B :=
  ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top p B)
    (MeasureTheory.measure_mono h)

theorem prob_compl {α : Type*} (p : PMF α) (E : Set α) :
    prob p Eᶜ = 1 - prob p E := by
  have h := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl p E
  unfold prob
  linarith

theorem prob_union_le {α : Type*} (p : PMF α) (A B : Set α) :
    prob p (A ∪ B) ≤ prob p A + prob p B := by
  unfold prob
  exact ENNReal.toReal_le_add (MeasureTheory.measure_union_le A B)
    (Cslib.Probability.PMF.toOuterMeasure_ne_top p A)
    (Cslib.Probability.PMF.toOuterMeasure_ne_top p B)

theorem prob_biUnion_finset_le {α ι : Type*} (p : PMF α) (J : Finset ι) (B : ι → Set α) :
    prob p (⋃ j ∈ J, B j) ≤ ∑ j ∈ J, prob p (B j) :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le p J B

theorem prob_eq_expect_ite {α : Type*} [Fintype α] (p : PMF α) (E : Set α)
    [DecidablePred (· ∈ E)] :
    prob p E = expect p (fun a => if a ∈ E then (1 : ℝ) else 0) :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite p E

theorem expect_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    expect p (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

theorem expect_add {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    expect p (fun a => f a + g a) = expect p f + expect p g := by
  unfold expect
  simp only [mul_add, Finset.sum_add_distrib]

theorem expect_const_mul {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) (f : α → ℝ) :
    expect p (fun a => c * f a) = c * expect p f := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

theorem expect_mono {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    expect p f ≤ expect p g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

theorem expect_nonneg {α : Type*} [Fintype α] (p : PMF α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ expect p f :=
  Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (h a)

theorem expect_sum {α ι : Type*} [Fintype α] (p : PMF α) (s : Finset ι) (f : ι → α → ℝ) :
    expect p (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, expect p (f i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_map {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (f : α → β) (g : β → ℝ) :
    expect (p.map f) g = expect p (fun a => g (f a)) :=
  Cslib.Probability.PMF.sum_map_mul p f g

theorem expect_bind {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (k : α → PMF β)
    (g : β → ℝ) :
    expect (p.bind k) g = expect p (fun a => expect (k a) g) :=
  Cslib.Probability.PMF.sum_bind_mul p k g

theorem prob_map {α β : Type*} [Finite α] [Finite β] (p : PMF α) (f : α → β) (E : Set β) :
    prob (p.map f) E = prob p (f ⁻¹' E) := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [prob_eq_expect_ite, prob_eq_expect_ite, expect_map]
  rfl

/-- Markov's inequality for nonnegative real-valued functions on finite PMFs. -/
theorem markov_le {α : Type*} [Fintype α] (p : PMF α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (t : ℝ) :
    t * prob p {a | t ≤ f a} ≤ expect p f := by
  classical
  rw [prob_eq_expect_ite, ← expect_const_mul]
  refine expect_mono p fun a => ?_
  by_cases ha : t ≤ f a
  · simp [ha]
  · simp [ha, hf a]

/-- **Lemma 2.5 (`lem:conditioning`, `main.tex:458-460`)**:
For any events `E'` and `E_I` with `0 < Pr[E_I]`,
`Pr[E' | E_I] ≥ Pr[E'] - (1 - Pr[E_I])`. -/
theorem lemma_2_5_conditioning {α : Type*} (p : PMF α) (E' E_I : Set α)
    (hI : 0 < prob p E_I) :
    prob p E' - (1 - prob p E_I) ≤ condProb p E' E_I := by
  have h1 : prob p (E' ∩ E_I) ≤ condProb p E' E_I := by
    unfold condProb
    rw [le_div_iff₀ hI]
    exact mul_le_of_le_one_right (prob_nonneg p _) (prob_le_one p E_I)
  have hsub : E' ⊆ (E' ∩ E_I) ∪ E_Iᶜ := fun x hx => by
    by_cases h : x ∈ E_I
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have h2 : prob p E' ≤ prob p (E' ∩ E_I) + prob p E_Iᶜ :=
    (prob_mono p hsub).trans (prob_union_le p _ _)
  rw [prob_compl] at h2
  linarith

/-! ### 3. Harris / FKG Inequality on Finite Product PMFs -/

/-- One-dimensional Chebyshev sum inequality for any PMF on a linear order:
for monotone `f, g : α → ℝ`, `𝔼[f] * 𝔼[g] ≤ 𝔼[f * g]`. -/
theorem chebyshev_pmf_mul_ge {α : Type*} [Fintype α] [LinearOrder α] (p : PMF α)
    {f g : α → ℝ} (hf : Monotone f) (hg : Monotone g) :
    expect p f * expect p g ≤ expect p (fun a => f a * g a) := by
  have hnonneg :
      0 ≤ ∑ a : α, ∑ b : α, (p a).toReal * (p b).toReal * (f a - f b) * (g a - g b) := by
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    have hp : 0 ≤ (p a).toReal * (p b).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hfg : 0 ≤ (f a - f b) * (g a - g b) := by
      rcases le_total a b with hab | hba
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hf hab)) (sub_nonpos.mpr (hg hab))
      · exact mul_nonneg (sub_nonneg.mpr (hf hba)) (sub_nonneg.mpr (hg hba))
    rw [mul_assoc]
    exact mul_nonneg hp hfg
  have hexpand :
      ∑ a : α, ∑ b : α, (p a).toReal * (p b).toReal * (f a - f b) * (g a - g b) =
      2 * (expect p (fun a => f a * g a) - expect p f * expect p g) := by
    have hpt : ∀ a b : α,
        (p a).toReal * (p b).toReal * (f a - f b) * (g a - g b) =
          (p b).toReal * ((p a).toReal * (f a * g a)) +
          (p a).toReal * ((p b).toReal * (f b * g b)) -
          ((p a).toReal * f a) * ((p b).toReal * g b) -
          ((p a).toReal * g a) * ((p b).toReal * f b) := fun a b => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ a : α, ∑ b : α, (p b).toReal * ((p a).toReal * (f a * g a)) =
        expect p (fun a => f a * g a) := by
      simp_rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      rfl
    have h2 : ∑ a : α, ∑ b : α, (p a).toReal * ((p b).toReal * (f b * g b)) =
        expect p (fun a => f a * g a) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      rfl
    have h3 : ∑ a : α, ∑ b : α, ((p a).toReal * f a) * ((p b).toReal * g b) =
        expect p f * expect p g := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    have h4 : ∑ a : α, ∑ b : α, ((p a).toReal * g a) * ((p b).toReal * f b) =
        expect p g * expect p f := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    rw [h1, h2, h3, h4]
    ring
  linarith

private theorem harris_pi_fin_expect_mul_ge :
    ∀ (n : ℕ) {β : Type*} [Fintype β] [LinearOrder β] (p : Fin n → PMF β)
      {f g : (Fin n → β) → ℝ},
      (∀ x y, (∀ i, x i ≤ y i) → f x ≤ f y) →
      (∀ x y, (∀ i, x i ≤ y i) → g x ≤ g y) →
      expect (Cslib.Probability.PMF.pi p) f * expect (Cslib.Probability.PMF.pi p) g ≤
        expect (Cslib.Probability.PMF.pi p) (fun x => f x * g x)
  | 0, β, _, _, p, f, g, _, _ => by
    have huniq : ∀ x : Fin 0 → β, x = Fin.elim0 := fun x => funext fun i => Fin.elim0 i
    have hconst : ∀ h : (Fin 0 → β) → ℝ,
        expect (Cslib.Probability.PMF.pi p) h = h Fin.elim0 := fun h => by
      have : h = fun _ => h Fin.elim0 := funext fun x => by rw [huniq x]
      rw [this, expect_const]
    rw [hconst f, hconst g, hconst (fun x => f x * g x)]
  | n + 1, β, _, _, p, f, g, hf, hg => by
    let pTail : Fin n → PMF β := fun i => p i.succ
    have hdecomp : ∀ h : (Fin (n + 1) → β) → ℝ,
        expect (Cslib.Probability.PMF.pi p) h =
          expect (p 0) (fun a => expect (Cslib.Probability.PMF.pi pTail)
            (fun y => h (Fin.cons a y))) := fun h => by
      rw [Cslib.Probability.PMF.pi_fin_succ_dep p, expect_bind]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [expect_map]
    let F : β → ℝ := fun a => expect (Cslib.Probability.PMF.pi pTail) (fun y => f (Fin.cons a y))
    let G : β → ℝ := fun a => expect (Cslib.Probability.PMF.pi pTail) (fun y => g (Fin.cons a y))
    have hF_mono : Monotone F := fun a₁ a₂ ha => expect_mono _ fun y =>
      hf _ _ fun i => Fin.cases ha (fun _ => le_rfl) i
    have hG_mono : Monotone G := fun a₁ a₂ ha => expect_mono _ fun y =>
      hg _ _ fun i => Fin.cases ha (fun _ => le_rfl) i
    have hstep : ∀ a : β,
        F a * G a ≤ expect (Cslib.Probability.PMF.pi pTail)
          (fun y => f (Fin.cons a y) * g (Fin.cons a y)) := fun a =>
      harris_pi_fin_expect_mul_ge n pTail
        (fun y₁ y₂ hy => hf _ _ fun i => Fin.cases le_rfl (fun j => hy j) i)
        (fun y₁ y₂ hy => hg _ _ fun i => Fin.cases le_rfl (fun j => hy j) i)
    rw [hdecomp f, hdecomp g, hdecomp (fun x => f x * g x)]
    calc expect (p 0) F * expect (p 0) G
        ≤ expect (p 0) (fun a => F a * G a) := chebyshev_pmf_mul_ge (p 0) hF_mono hG_mono
      _ ≤ expect (p 0) (fun a => expect (Cslib.Probability.PMF.pi pTail)
            (fun y => f (Fin.cons a y) * g (Fin.cons a y))) := expect_mono (p 0) hstep

/-- **Harris / FKG inequality** on any finite product `PMF.pi p`: coordinatewise monotone functions
are positively correlated. -/
theorem harris_pi_expect_mul_ge {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    [LinearOrder β] (p : ι → PMF β) {f g : (ι → β) → ℝ}
    (hf : ∀ x y, (∀ i, x i ≤ y i) → f x ≤ f y)
    (hg : ∀ x y, (∀ i, x i ≤ y i) → g x ≤ g y) :
    expect (Cslib.Probability.PMF.pi p) f * expect (Cslib.Probability.PMF.pi p) g ≤
      expect (Cslib.Probability.PMF.pi p) (fun x => f x * g x) := by
  let e := Fintype.equivFin ι
  let p' : Fin (Fintype.card ι) → PMF β := fun j => p (e.symm j)
  let eqPi : (Fin (Fintype.card ι) → β) ≃ (ι → β) :=
    { toFun := fun x i => x (e i)
      invFun := fun y j => y (e.symm j)
      left_inv := fun x => funext fun j => by simp
      right_inv := fun y => funext fun i => by simp }
  have hpi : (Cslib.Probability.PMF.pi p').map eqPi = Cslib.Probability.PMF.pi p := by
    ext y
    rw [PMF.map_apply, tsum_eq_single (eqPi.symm y)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, Cslib.Probability.PMF.pi_apply]
      exact Fintype.prod_equiv e.symm _ _ fun j => by simp [p', eqPi]
    · intro x hx
      refine ite_eq_right fun heq => ?_
      exact hx (eqPi.injective (heq.symm.trans (eqPi.apply_symm_apply y).symm))
  have hmain := harris_pi_fin_expect_mul_ge (Fintype.card ι) p'
    (f := fun x => f (eqPi x)) (g := fun x => g (eqPi x))
    (fun x y hxy => hf _ _ fun i => hxy (e i))
    (fun x y hxy => hg _ _ fun i => hxy (e i))
  rw [← hpi, expect_map, expect_map, expect_map]
  exact hmain

/-- Event form of Harris / FKG: upward-closed events on a product `PMF` are positively correlated.
-/
theorem harris_pi_prob_inter_ge {ι β : Type*} [Fintype ι] [Finite β] [LinearOrder β]
    (p : ι → PMF β) {A B : Set (ι → β)}
    (hA : ∀ x y, (∀ i, x i ≤ y i) → x ∈ A → y ∈ A)
    (hB : ∀ x y, (∀ i, x i ≤ y i) → x ∈ B → y ∈ B) :
    prob (Cslib.Probability.PMF.pi p) A * prob (Cslib.Probability.PMF.pi p) B ≤
      prob (Cslib.Probability.PMF.pi p) (A ∩ B) := by
  classical
  let _ := Fintype.ofFinite β
  rw [prob_eq_expect_ite, prob_eq_expect_ite, prob_eq_expect_ite]
  have hmul : (fun x => (if x ∈ A then (1 : ℝ) else 0) * (if x ∈ B then (1 : ℝ) else 0)) =
      (fun x => if x ∈ A ∩ B then (1 : ℝ) else 0) := by
    funext x
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  rw [← hmul]
  refine harris_pi_expect_mul_ge p ?_ ?_
  · intro x y hxy
    by_cases hx : x ∈ A
    · simp [hx, hA x y hxy hx]
    · by_cases hy : y ∈ A <;> simp [hx, hy]
  · intro x y hxy
    by_cases hx : x ∈ B
    · simp [hx, hB x y hxy hx]
    · by_cases hy : y ∈ B <;> simp [hx, hy]

/-- Three-event Harris / FKG inequality for upward-closed events on a product `PMF`. -/
theorem harris_pi_prob_inter3_ge {ι β : Type*} [Fintype ι] [Finite β] [LinearOrder β]
    (p : ι → PMF β) {A B C : Set (ι → β)}
    (hA : ∀ x y, (∀ i, x i ≤ y i) → x ∈ A → y ∈ A)
    (hB : ∀ x y, (∀ i, x i ≤ y i) → x ∈ B → y ∈ B)
    (hC : ∀ x y, (∀ i, x i ≤ y i) → x ∈ C → y ∈ C) :
    prob (Cslib.Probability.PMF.pi p) A * prob (Cslib.Probability.PMF.pi p) B *
      prob (Cslib.Probability.PMF.pi p) C ≤
      prob (Cslib.Probability.PMF.pi p) (A ∩ B ∩ C) := by
  have hAB : prob (Cslib.Probability.PMF.pi p) A * prob (Cslib.Probability.PMF.pi p) B ≤
      prob (Cslib.Probability.PMF.pi p) (A ∩ B) := harris_pi_prob_inter_ge p hA hB
  have hABC : prob (Cslib.Probability.PMF.pi p) (A ∩ B) * prob (Cslib.Probability.PMF.pi p) C ≤
      prob (Cslib.Probability.PMF.pi p) (A ∩ B ∩ C) :=
    harris_pi_prob_inter_ge p (fun x y hxy hx => ⟨hA x y hxy hx.1, hB x y hxy hx.2⟩) hC
  exact (mul_le_mul_of_nonneg_right hAB (prob_nonneg _ _)).trans hABC

/-! ### 4. Dyadic Random Tape Distributions, Splicing, and Disjoint Factorization -/

/-- A single round's random values `V → Fin (2 ^ cfg.precBits)`. -/
abbrev RoundSlice (V : Type*) (cfg : LocalConfig) : Type _ :=
  V → Fin (2 ^ cfg.precBits)

/-- Uniform distribution over a single round's random values `RoundSlice V cfg`. -/
noncomputable def roundSlicePMF (V : Type*) [Fintype V] [DecidableEq V] (cfg : LocalConfig) :
    PMF (RoundSlice V cfg) :=
  Cslib.Probability.PMF.uniformOfFintype (RoundSlice V cfg)

/-- Uniform distribution over full `T`-round random tapes `RandTape V cfg`. -/
noncomputable def tapePMF (V : Type*) [Fintype V] [DecidableEq V] (cfg : LocalConfig) :
    PMF (RandTape V cfg) :=
  Cslib.Probability.PMF.uniformOfFintype (RandTape V cfg)

theorem tapePMF_eq (V : Type*) [Fintype V] [DecidableEq V] (cfg : LocalConfig) :
    tapePMF V cfg = Cslib.Probability.PMF.uniformOfFintype (RandTape V cfg) := by rfl

/-- Distribution over `RandTape V cfg` drawing `ρ` uniformly on vertices `u ∈ S` and holding
`ρ₀` fixed on vertices `u ∉ S`. -/
noncomputable def tapeOnSubsetPMF (V : Type*) [DecidableEq V] (cfg : LocalConfig)
    (S : Finset V) (ρ₀ : RandTape V cfg) : PMF (RandTape V cfg) :=
  (Cslib.Probability.PMF.uniformOfFintype (S → Fin cfg.rounds → Fin (2 ^ cfg.precBits))).map
    (fun sub u s => if h : u ∈ S then sub ⟨u, h⟩ s else ρ₀ u s)

/-- Replace round `r` of tape `ρ` on vertices `u ∈ S` by `slice u`, leaving all other rounds and
vertices outside `S` unchanged. -/
def spliceRoundOn {V : Type*} [DecidableEq V] {cfg : LocalConfig} (ρ : RandTape V cfg)
    (S : Finset V) (r : Fin cfg.rounds) (slice : RoundSlice V cfg) : RandTape V cfg :=
  fun u s => if u ∈ S ∧ s = r then slice u else ρ u s

/-- Replace round `r` of tape `ρ` on all vertices by `slice`. -/
def spliceRound {V : Type*} {cfg : LocalConfig} (ρ : RandTape V cfg) (r : Fin cfg.rounds)
    (slice : RoundSlice V cfg) : RandTape V cfg :=
  fun u s => if s = r then slice u else ρ u s

theorem spliceRoundOn_univ {V : Type*} [Fintype V] [DecidableEq V] {cfg : LocalConfig}
    (ρ : RandTape V cfg) (r : Fin cfg.rounds) (slice : RoundSlice V cfg) :
    spliceRoundOn ρ Finset.univ r slice = spliceRound ρ r slice := by
  funext u s
  simp [spliceRoundOn, spliceRound]

theorem randVal_spliceRoundOn_ne {V : Type*} [DecidableEq V] {cfg : LocalConfig}
    (ρ : RandTape V cfg) (S : Finset V) (r : Fin cfg.rounds) (slice : RoundSlice V cfg)
    (u : V) {s : ℕ} (hs : s ≠ r.val + 1) :
    randVal (spliceRoundOn ρ S r slice) u s = randVal ρ u s := by
  by_cases hmem : 1 ≤ s ∧ s ≤ cfg.rounds
  · rw [randVal_eq_of_mem _ _ hmem.1 hmem.2, randVal_eq_of_mem _ _ hmem.1 hmem.2]
    have hne : (⟨s - 1, by omega⟩ : Fin cfg.rounds) ≠ r := by
      intro heq
      have := congrArg Fin.val heq
      dsimp at this; omega
    simp [spliceRoundOn, hne]
  · rw [randVal_eq_zero_of_not_mem _ _ hmem, randVal_eq_zero_of_not_mem _ _ hmem]

theorem randVal_spliceRoundOn_eq {V : Type*} [DecidableEq V] {cfg : LocalConfig}
    (ρ : RandTape V cfg) (S : Finset V) (r : Fin cfg.rounds) (slice : RoundSlice V cfg)
    (u : V) :
    randVal (spliceRoundOn ρ S r slice) u (r.val + 1) =
      if u ∈ S then (slice u).val else randVal ρ u (r.val + 1) := by
  have h1 : 1 ≤ r.val + 1 := Nat.succ_pos _
  have h2 : r.val + 1 ≤ cfg.rounds := r.isLt
  rw [randVal_eq_of_mem _ _ h1 h2, randVal_eq_of_mem _ _ h1 h2]
  have hr : (⟨r.val + 1 - 1, by omega⟩ : Fin cfg.rounds) = r := Fin.ext (by simp)
  rw [hr]
  simp only [spliceRoundOn, and_true]
  split_ifs <;> rfl

theorem roundSlicePMF_eq_pi (V : Type*) [Fintype V] [DecidableEq V] (cfg : LocalConfig) :
    roundSlicePMF V cfg =
      Cslib.Probability.PMF.pi
        (fun _ : V => Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) := by
  change Cslib.Probability.PMF.uniformOfFintype (V → Fin (2 ^ cfg.precBits)) = _
  exact Cslib.Probability.PMF.pi_uniformOfFintype.symm

/-- Exact uniform probability on `Fin (2 ^ B)` of landing below `2 ^ k` (for `k ≤ B`). -/
theorem prob_fin_lt_pow {B k : ℕ} (hk : k ≤ B) :
    prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ B))) {x : Fin (2 ^ B) | x.val < 2 ^ k} =
      (2 : ℝ) ^ k / (2 : ℝ) ^ B := by
  classical
  rw [prob_eq_expect_ite, expect_eq_sum]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun x : Fin (2 ^ B) => x.val < 2 ^ k).card = 2 ^ k := by
    have hle : 2 ^ k ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hk
    refine Finset.card_eq_of_bijective (fun i hi => ⟨i, hi.trans_le hle⟩) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact ⟨x.val, hx.2, Fin.ext rfl⟩
    · intro i hi
      simp [hi]
    · intro i j _ _ h
      exact Fin.mk.inj h
  rw [show (Finset.univ.filter fun x : Fin (2 ^ B) => x ∈ {x : Fin (2 ^ B) | x.val < 2 ^ k}) =
      Finset.univ.filter (fun x : Fin (2 ^ B) => x.val < 2 ^ k) from rfl, hcard, div_eq_mul_inv]
  push_cast
  ring

/-- Exact dyadic threshold probability: `Pr[x < 2 ^ (B - e)] = 2 ^ (-e)` for `e ≤ B`. -/
theorem prob_fin_lt_pow_sub {B e : ℕ} (he : e ≤ B) :
    prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ B)))
      {x : Fin (2 ^ B) | x.val < 2 ^ (B - e)} = dyadicProb e := by
  rw [prob_fin_lt_pow (Nat.sub_le B e), dyadicProb_eq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  rw [inv_pow, div_eq_iff hpos.ne']
  have hmul : (2 : ℝ) ^ (B - e) * (2 : ℝ) ^ e = (2 : ℝ) ^ B := by
    rw [← pow_add, Nat.sub_add_cancel he]
  have hpos_e : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  field_simp
  linarith

/-- Upper bound for shifted dyadic threshold: `Pr[x < 2 ^ (B - e + delta)] ≤ 2^(-e) * 2^delta`
for `e ≤ B`. -/
theorem prob_fin_lt_pow_sub_add_le {B e delta : ℕ} (he : e ≤ B) :
    prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ B)))
      {x : Fin (2 ^ B) | x.val < 2 ^ (B - e + delta)} ≤
      dyadicProb e * (2 : ℝ) ^ delta := by
  by_cases hle : B - e + delta ≤ B
  · rw [prob_fin_lt_pow hle, dyadicProb_eq]
    have hposB : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
    have hpose : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    have hpow : (2 : ℝ) ^ (B - e + delta) = (2 : ℝ) ^ (B - e) * (2 : ℝ) ^ delta := pow_add 2 _ _
    have hcancel : (2 : ℝ) ^ (B - e) * (2 : ℝ) ^ e = (2 : ℝ) ^ B := by
      rw [← pow_add, Nat.sub_add_cancel he]
    rw [hpow, inv_pow]
    field_simp
    nlinarith
  · have hge : e ≤ delta := by omega
    have h1 : (1 : ℝ) ≤ dyadicProb e * (2 : ℝ) ^ delta := by
      rw [dyadicProb_eq, inv_pow, inv_mul_eq_div, one_le_div (by positivity)]
      exact_mod_cast Nat.pow_le_pow_right (by decide) hge
    exact (prob_le_one _ _).trans h1

/-- `tapeOnSubsetPMF V cfg Finset.univ ρ₀ = tapePMF V cfg`. -/
theorem tapeOnSubsetPMF_univ (V : Type*) [Fintype V] [DecidableEq V] (cfg : LocalConfig)
    (ρ₀ : RandTape V cfg) :
    tapeOnSubsetPMF V cfg Finset.univ ρ₀ = tapePMF V cfg := by
  unfold tapeOnSubsetPMF tapePMF
  let eqU : ({u : V // u ∈ (Finset.univ : Finset V)} → Fin cfg.rounds → Fin (2 ^ cfg.precBits)) ≃
      RandTape V cfg :=
    { toFun := fun sub u s => sub ⟨u, Finset.mem_univ u⟩ s
      invFun := fun ρ u s => ρ u.1 s
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfun : (fun (sub : {u : V // u ∈ (Finset.univ : Finset V)} → Fin cfg.rounds →
      Fin (2 ^ cfg.precBits)) (u : V) (s : Fin cfg.rounds) =>
        if h : u ∈ (Finset.univ : Finset V) then sub ⟨u, h⟩ s else ρ₀ u s) = eqU := by
    funext sub u s
    simp [eqU]
  rw [hfun]
  ext ρ
  rw [PMF.map_apply, tsum_eq_single (eqU.symm ρ)]
  · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  · intro x hx
    refine ite_eq_right fun heq => ?_
    exact hx (eqU.injective (heq.symm.trans (eqU.apply_symm_apply ρ).symm))

/-- Two-factor independence on `roundSlicePMF`: if `f` depends only on coordinates in `S` and `g`
depends only on coordinates outside `S`, then `𝔼[f * g] = 𝔼[f] * 𝔼[g]`. -/
theorem expect_roundSlicePMF_mul_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {cfg : LocalConfig} (S : Finset V) {f g : RoundSlice V cfg → ℝ}
    (hf : ∀ s₁ s₂, (∀ u ∈ S, s₁ u = s₂ u) → f s₁ = f s₂)
    (hg : ∀ s₁ s₂, (∀ u ∉ S, s₁ u = s₂ u) → g s₁ = g s₂) :
    expect (roundSlicePMF V cfg) (fun s => f s * g s) =
      expect (roundSlicePMF V cfg) f * expect (roundSlicePMF V cfg) g := by
  let A := {u : V // u ∈ S} → Fin (2 ^ cfg.precBits)
  let B := {u : V // u ∉ S} → Fin (2 ^ cfg.precBits)
  let combine : A × B → RoundSlice V cfg := fun ⟨a, b⟩ u =>
    if h : u ∈ S then a ⟨u, h⟩ else b ⟨u, h⟩
  let eqAB : A × B ≃ RoundSlice V cfg :=
    { toFun := combine
      invFun := fun s => (fun u => s u.1, fun u => s u.1)
      left_inv := fun ⟨a, b⟩ => by
        apply Prod.ext
        · funext ⟨u, hu⟩; simp [combine, hu]
        · funext ⟨u, hu⟩; simp [combine, hu]
      right_inv := fun s => by
        funext u; by_cases hu : u ∈ S <;> simp [combine, hu] }
  let z : Fin (2 ^ cfg.precBits) := ⟨0, by positivity⟩
  let fA : A → ℝ := fun a => f (combine (a, fun _ => z))
  let gB : B → ℝ := fun b => g (combine (fun _ => z, b))
  have hf_eq : ∀ a b, f (combine (a, b)) = fA a := fun a b =>
    hf _ _ fun u hu => by simp [combine, hu]
  have hg_eq : ∀ a b, g (combine (a, b)) = gB b := fun a b =>
    hg _ _ fun u hu => by simp [combine, hu]
  have hsum : ∀ h : RoundSlice V cfg → ℝ,
      expect (roundSlicePMF V cfg) h =
        ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))⁻¹ *
          ∑ a : A, ∑ b : B, h (combine (a, b)) := fun h => by
    unfold expect roundSlicePMF
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Finset.mul_sum]
    rw [← Fintype.card_congr eqAB, Fintype.card_prod, Nat.cast_mul,
      ← Fintype.sum_equiv eqAB _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rfl
  have hcardA : (Fintype.card A : ℝ) ≠ 0 := by positivity
  have hcardB : (Fintype.card B : ℝ) ≠ 0 := by positivity
  rw [hsum (fun s => f s * g s), hsum f, hsum g]
  simp_rw [hf_eq, hg_eq]
  have hfg : ∑ a : A, ∑ b : B, fA a * gB b = (∑ a : A, fA a) * (∑ b : B, gB b) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hf_sum : ∑ a : A, ∑ _b : B, fA a = (Fintype.card B : ℝ) * ∑ a : A, fA a := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hg_sum : ∑ _a : A, ∑ b : B, gB b = (Fintype.card A : ℝ) * ∑ b : B, gB b := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hfg, hf_sum, hg_sum]
  field_simp

/-- Disjoint-block product expectation on `roundSlicePMF`: if `B i` (`i ∈ I`) are pairwise disjoint
subsets of `V` and each `g i` depends only on `slice|_{B i}`, then
`𝔼[∏ i ∈ I, g i] = ∏ i ∈ I, 𝔼[g i]`. -/
theorem expect_roundSlicePMF_prod_of_disjoint {V ι : Type*} [Fintype V] [DecidableEq V]
    {cfg : LocalConfig} (I : Finset ι) (B : ι → Finset V)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (g : ι → RoundSlice V cfg → ℝ)
    (hloc : ∀ i ∈ I, ∀ s₁ s₂, (∀ u ∈ B i, s₁ u = s₂ u) → g i s₁ = g i s₂) :
    expect (roundSlicePMF V cfg) (fun s => ∏ i ∈ I, g i s) =
      ∏ i ∈ I, expect (roundSlicePMF V cfg) (g i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp [expect_const]
  | insert i I hi ih =>
    simp_rw [Finset.prod_insert hi]
    have hmul := expect_roundSlicePMF_mul_of_disjoint (B i)
      (f := g i) (g := fun s => ∏ j ∈ I, g j s)
      (hloc i (Finset.mem_insert_self i I))
      (fun s₁ s₂ hout => by
        refine Finset.prod_congr rfl fun j hj => ?_
        refine hloc j (Finset.mem_insert_of_mem hj) s₁ s₂ fun u hu => hout u ?_
        have hdj := hdisj i (Finset.mem_insert_self i I) j (Finset.mem_insert_of_mem hj)
          (fun heq => hi (heq ▸ hj))
        exact Finset.disjoint_right.mp hdj hu)
    rw [hmul, ih]
    · intro j hj k hk hjk
      exact hdisj j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk
    · intro j hj
      exact hloc j (Finset.mem_insert_of_mem hj)

/-- Coordinate-product probability for independent events on `U : Finset V` under `roundSlicePMF`.
-/
theorem prob_roundSlicePMF_forall_mem {V : Type*} [Fintype V] [DecidableEq V]
    {cfg : LocalConfig} (U : Finset V) (P : V → Fin (2 ^ cfg.precBits) → Prop) :
    prob (roundSlicePMF V cfg) {s : RoundSlice V cfg | ∀ u ∈ U, P u (s u)} =
      ∏ u ∈ U,
        prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | P u x} := by
  classical
  have hind : (fun s : RoundSlice V cfg =>
      if s ∈ {s : RoundSlice V cfg | ∀ u ∈ U, P u (s u)} then (1 : ℝ) else 0) =
      (fun s => ∏ u ∈ U, if P u (s u) then (1 : ℝ) else 0) := by
    funext s
    dsimp only [Set.mem_ofPred_eq]
    split_ifs with h
    · exact (Finset.prod_eq_one fun u hu => by simp [h u hu]).symm
    · push Not at h
      obtain ⟨u, hu, hnot⟩ := h
      exact (Finset.prod_eq_zero hu (by simp [hnot])).symm
  rw [prob_eq_expect_ite, hind,
    expect_roundSlicePMF_prod_of_disjoint U (fun u => {u})
      (fun u _ v _ huv => Finset.disjoint_singleton.mpr huv)
      (fun u s => if P u (s u) then (1 : ℝ) else 0)
      (fun u _ s₁ s₂ h => by rw [h u (Finset.mem_singleton_self u)])]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [roundSlicePMF_eq_pi, expect_eq_sum]
  exact (Cslib.Probability.PMF.sum_pi_mul_eval
    (fun _ : V => Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) u
    (fun x => if P u x then (1 : ℝ) else 0)).trans (by rw [prob_eq_expect_ite, expect_eq_sum]; rfl)

/-- Single-coordinate marginal probability on `roundSlicePMF`. -/
theorem prob_roundSlicePMF_eval {V : Type*} [Fintype V] [DecidableEq V] {cfg : LocalConfig}
    (u : V) (E : Set (Fin (2 ^ cfg.precBits))) :
    prob (roundSlicePMF V cfg) {s : RoundSlice V cfg | s u ∈ E} =
      prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) E := by
  have h := prob_roundSlicePMF_forall_mem (cfg := cfg) {u} (fun _ x => x ∈ E)
  simpa using h

/-- Chernoff upper tail on `roundSlicePMF` for counting coordinates `u ∈ U` satisfying `P u (s u)`,
directly reusing `Cslib.Probability.PMF.pi_sum_ge_le_exp`. -/
theorem chernoff_roundSlicePMF_card_ge {V : Type*} [Fintype V] [DecidableEq V]
    {cfg : LocalConfig} (U : Finset V) (P : V → Fin (2 ^ cfg.precBits) → Prop)
    [∀ u, DecidablePred (P u)] {t : ℝ} (ht : 0 ≤ t) (M : ℝ) :
    prob (roundSlicePMF V cfg)
      {s : RoundSlice V cfg | M ≤ ((U.filter fun u => P u (s u)).card : ℝ)} ≤
    Real.exp (-t * M +
      (∑ u ∈ U,
        prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | P u x}) *
        (Real.exp t - 1)) := by
  classical
  let score : V → Fin (2 ^ cfg.precBits) → ℝ := fun u x =>
    if u ∈ U ∧ P u x then 1 else 0
  have hscore : ∀ u x,
      x ∈ (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))).support →
      score u x ∈ Set.Icc 0 1 := fun u x _ => by
    dsimp [score]; split_ifs <;> simp
  have hsum_eq : ∀ s : RoundSlice V cfg,
      ∑ u : V, score u (s u) = ((U.filter fun u => P u (s u)).card : ℝ) := fun s => by
    dsimp [score]
    have h1 : ∀ u : V, (if u ∈ U ∧ P u (s u) then (1 : ℝ) else 0) =
        if u ∈ U.filter (fun u => P u (s u)) then (1 : ℝ) else 0 := fun u => by
      simp [Finset.mem_filter]
    simp_rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hmean :
      ∑ u : V, ∑ x : Fin (2 ^ cfg.precBits),
          (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits)) x).toReal * score u x =
      ∑ u ∈ U,
        prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | P u x} := by
    have hterm : ∀ u : V,
        ∑ x : Fin (2 ^ cfg.precBits),
            (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits)) x).toReal *
              score u x =
          if u ∈ U then
            prob (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) {x | P u x}
          else 0 := fun u => by
      by_cases hu : u ∈ U
      · simp only [hu, ↓reduceIte, score, true_and]
        rw [prob_eq_expect_ite, expect_eq_sum]
        rfl
      · simp [hu, score]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  have hch := Cslib.Probability.PMF.pi_sum_ge_le_exp
    (fun _ : V => Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ cfg.precBits))) score hscore ht M
  rw [← roundSlicePMF_eq_pi, hmean] at hch
  simpa only [prob, hsum_eq] using hch

/-! ### 5. Round-by-Round Splicing and Supermartingale Inequalities -/

/-- Replacing round `r` on `S` with a fresh independent `roundSlicePMF V cfg` preserves
`tapeOnSubsetPMF V cfg S ρ₀`. -/
theorem expect_tapeOnSubsetPMF_spliceRoundOn {V : Type*} [Fintype V] [DecidableEq V]
    {cfg : LocalConfig} (S : Finset V) (ρ₀ : RandTape V cfg) (r : Fin cfg.rounds)
    (f : RandTape V cfg → ℝ) :
    expect (tapeOnSubsetPMF V cfg S ρ₀) f =
      expect (tapeOnSubsetPMF V cfg S ρ₀) (fun ρ =>
        expect (roundSlicePMF V cfg) (fun slice => f (spliceRoundOn ρ S r slice))) := by
  let SubTape := {u : V // u ∈ S} → Fin cfg.rounds → Fin (2 ^ cfg.precBits)
  let SubSlice := {u : V // u ∈ S} → Fin (2 ^ cfg.precBits)
  let extTape : SubTape → RandTape V cfg := fun sub u s =>
    if h : u ∈ S then sub ⟨u, h⟩ s else ρ₀ u s
  let swapEq : SubTape ≃ (Fin cfg.rounds → SubSlice) :=
    { toFun := fun sub s u => sub u s
      invFun := fun g u s => g s u
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hinner : ∀ sub : SubTape,
      expect (roundSlicePMF V cfg) (fun slice => f (spliceRoundOn (extTape sub) S r slice)) =
      expect (Cslib.Probability.PMF.uniformOfFintype SubSlice) (fun subSlice =>
        f (extTape (swapEq.symm (Function.update (swapEq sub) r subSlice)))) := by
    intro sub
    let g : RoundSlice V cfg → ℝ := fun slice => f (spliceRoundOn (extTape sub) S r slice)
    let A := SubSlice
    let B := {u : V // u ∉ S} → Fin (2 ^ cfg.precBits)
    let eqAB : A × B ≃ RoundSlice V cfg :=
      { toFun := fun ⟨a, b⟩ u => if h : u ∈ S then a ⟨u, h⟩ else b ⟨u, h⟩
        invFun := fun s => (fun u => s u.1, fun u => s u.1)
        left_inv := fun ⟨a, b⟩ => Prod.ext
          (funext fun ⟨u, hu⟩ => by simp [hu])
          (funext fun ⟨u, hu⟩ => by simp [hu])
        right_inv := fun s => funext fun u => by by_cases hu : u ∈ S <;> simp [hu] }
    have hpt : ∀ a : A, ∀ b : B,
        f (spliceRoundOn (extTape sub) S r (eqAB (a, b))) =
          f (extTape (swapEq.symm (Function.update (swapEq sub) r a))) := by
      intro a b
      congr 1
      funext u s
      by_cases hu : u ∈ S
      · by_cases hs : s = r
        · subst hs; simp [spliceRoundOn, extTape, swapEq, eqAB, hu]
        · simp [spliceRoundOn, extTape, swapEq, hu, hs]
      · simp [spliceRoundOn, extTape, hu]
    unfold expect roundSlicePMF
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Finset.mul_sum]
    rw [← Fintype.card_congr eqAB, Fintype.card_prod, Nat.cast_mul,
      ← Fintype.sum_equiv eqAB _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hcardB : (Fintype.card B : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  unfold tapeOnSubsetPMF
  rw [expect_map, expect_map]
  have hinner_eq :
      expect (Cslib.Probability.PMF.uniformOfFintype SubTape) (fun sub =>
        expect (roundSlicePMF V cfg) (fun slice => f (spliceRoundOn (extTape sub) S r slice))) =
      expect (Cslib.Probability.PMF.uniformOfFintype SubTape) (fun sub =>
        expect (Cslib.Probability.PMF.uniformOfFintype SubSlice) (fun subSlice =>
          f (extTape (swapEq.symm (Function.update (swapEq sub) r subSlice))))) :=
    Finset.sum_congr rfl fun sub _ => congrArg _ (hinner sub)
  rw [show expect (Cslib.Probability.PMF.uniformOfFintype SubTape) (fun sub =>
      expect (roundSlicePMF V cfg)
        (fun slice => f (spliceRoundOn (fun u s => if h : u ∈ S then sub ⟨u, h⟩ s else ρ₀ u s)
          S r slice))) =
      expect (Cslib.Probability.PMF.uniformOfFintype SubTape) (fun sub =>
        expect (Cslib.Probability.PMF.uniformOfFintype SubSlice) (fun subSlice =>
          f (extTape (swapEq.symm (Function.update (swapEq sub) r subSlice))))) from hinner_eq]
  have hlaw : (Cslib.Probability.PMF.uniformOfFintype (Fin cfg.rounds → SubSlice)).bind (fun g =>
      (Cslib.Probability.PMF.uniformOfFintype SubSlice).map (fun a => Function.update g r a)) =
      Cslib.Probability.PMF.uniformOfFintype (Fin cfg.rounds → SubSlice) := by
    conv_rhs =>
      rw [← Cslib.Probability.PMF.uniformOfFintype_update (ι := Fin cfg.rounds) (γ := SubSlice) r]
    simp only [← PMF.bind_pure_comp]
    exact PMF.bind_comm _ _ _
  have hmap_swap :
      (Cslib.Probability.PMF.uniformOfFintype SubTape).map swapEq =
        Cslib.Probability.PMF.uniformOfFintype (Fin cfg.rounds → SubSlice) := by
    ext g
    rw [PMF.map_apply, tsum_eq_single (swapEq.symm g)]
    · simp [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_congr swapEq]
    · intro x hx
      refine ite_eq_right fun heq => ?_
      exact hx (swapEq.injective (heq.symm.trans (swapEq.apply_symm_apply g).symm))
  have h1 : expect (Cslib.Probability.PMF.uniformOfFintype SubTape) (fun sub => f (extTape sub)) =
      expect (Cslib.Probability.PMF.uniformOfFintype (Fin cfg.rounds → SubSlice))
        (fun g => f (extTape (swapEq.symm g))) := by
    rw [← hmap_swap, expect_map]
    refine Finset.sum_congr rfl fun sub _ => by dsimp only; rw [swapEq.symm_apply_apply]
  have h2 : expect (Cslib.Probability.PMF.uniformOfFintype SubTape) (fun sub =>
        expect (Cslib.Probability.PMF.uniformOfFintype SubSlice) (fun a =>
          f (extTape (swapEq.symm (Function.update (swapEq sub) r a))))) =
      expect (Cslib.Probability.PMF.uniformOfFintype (Fin cfg.rounds → SubSlice)) (fun g =>
        expect (Cslib.Probability.PMF.uniformOfFintype SubSlice) (fun a =>
          f (extTape (swapEq.symm (Function.update g r a))))) := by
    rw [← hmap_swap, expect_map]
  rw [h1, h2]
  conv_lhs => rw [← hlaw]
  rw [expect_bind]
  refine Finset.sum_congr rfl fun g _ => ?_
  dsimp only
  rw [expect_map]

/-- Unconditional round-splicing invariance for `tapePMF V cfg`. -/
theorem expect_tapePMF_spliceRound {V : Type*} [Fintype V] [DecidableEq V] {cfg : LocalConfig}
    (r : Fin cfg.rounds) (f : RandTape V cfg → ℝ) :
    expect (tapePMF V cfg) f =
      expect (tapePMF V cfg) (fun ρ =>
        expect (roundSlicePMF V cfg) (fun slice => f (spliceRound ρ r slice))) := by
  let z : Fin (2 ^ cfg.precBits) := ⟨0, by positivity⟩
  let ρ₀ : RandTape V cfg := fun _ _ => z
  rw [← tapeOnSubsetPMF_univ V cfg ρ₀, expect_tapeOnSubsetPMF_spliceRoundOn Finset.univ ρ₀ r f]
  simp_rw [spliceRoundOn_univ]

/-- **Supermartingale Expectation Bound** under `tapeOnSubsetPMF V cfg S ρ₀`:
if `M : ℕ → RandTape V cfg → ℝ` satisfies the 1-step supermartingale inequality at every round
`t < cfg.rounds` (averaging over `slice ← roundSlicePMF V cfg` spliced onto `S` at round `t`),
then `𝔼[M cfg.rounds] ≤ 𝔼[M 0]`. -/
theorem expect_tapeOnSubsetPMF_supermartingale {V : Type*} [Fintype V] [DecidableEq V]
    {cfg : LocalConfig} (S : Finset V) (ρ₀ : RandTape V cfg)
    (M : ℕ → RandTape V cfg → ℝ)
    (hstep : ∀ (t : ℕ) (ht : t < cfg.rounds) (ρ : RandTape V cfg),
      expect (roundSlicePMF V cfg) (fun slice => M (t + 1) (spliceRoundOn ρ S ⟨t, ht⟩ slice)) ≤
        M t ρ) :
    expect (tapeOnSubsetPMF V cfg S ρ₀) (M cfg.rounds) ≤
      expect (tapeOnSubsetPMF V cfg S ρ₀) (M 0) := by
  have hle : ∀ k ≤ cfg.rounds,
      expect (tapeOnSubsetPMF V cfg S ρ₀) (M k) ≤
        expect (tapeOnSubsetPMF V cfg S ρ₀) (M 0) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      have hlt : k < cfg.rounds := by omega
      calc expect (tapeOnSubsetPMF V cfg S ρ₀) (M (k + 1))
          = expect (tapeOnSubsetPMF V cfg S ρ₀) (fun ρ =>
              expect (roundSlicePMF V cfg)
                (fun slice => M (k + 1) (spliceRoundOn ρ S ⟨k, hlt⟩ slice))) :=
            expect_tapeOnSubsetPMF_spliceRoundOn S ρ₀ ⟨k, hlt⟩ (M (k + 1))
        _ ≤ expect (tapeOnSubsetPMF V cfg S ρ₀) (M k) :=
            expect_mono _ (hstep k hlt)
        _ ≤ expect (tapeOnSubsetPMF V cfg S ρ₀) (M 0) := ih (by omega)
  exact hle cfg.rounds le_rfl

/-- **Disjoint-Block Product Supermartingale Bound** under `tapePMF V cfg`:
if `B i` (`i ∈ I`) are pairwise disjoint blocks of vertices, and each `M i : ℕ → RandTape V cfg → ℝ`
is a nonnegative process with `M i 0 ρ ≤ 1` whose round-`(t + 1)` value under `spliceRound` depends
only on `slice|_{B i}` and has conditional expectation at most `M i t ρ`, then
`𝔼[∏ i ∈ I, M i cfg.rounds] ≤ 1`. -/
theorem expect_tapePMF_prod_supermartingale {V ι : Type*} [Fintype V] [DecidableEq V]
    {cfg : LocalConfig} (I : Finset ι) (B : ι → Finset V)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (M : ι → ℕ → RandTape V cfg → ℝ)
    (h0 : ∀ i ∈ I, ∀ ρ, M i 0 ρ ≤ 1)
    (hnonneg : ∀ i ∈ I, ∀ t ρ, 0 ≤ M i t ρ)
    (hloc : ∀ i ∈ I, ∀ (t : ℕ) (ht : t < cfg.rounds) (ρ : RandTape V cfg)
      (s₁ s₂ : RoundSlice V cfg),
      (∀ u ∈ B i, s₁ u = s₂ u) →
        M i (t + 1) (spliceRound ρ ⟨t, ht⟩ s₁) = M i (t + 1) (spliceRound ρ ⟨t, ht⟩ s₂))
    (hstep : ∀ i ∈ I, ∀ (t : ℕ) (ht : t < cfg.rounds) (ρ : RandTape V cfg),
      expect (roundSlicePMF V cfg)
        (fun slice => M i (t + 1) (spliceRound ρ ⟨t, ht⟩ slice)) ≤ M i t ρ) :
    expect (tapePMF V cfg) (fun ρ => ∏ i ∈ I, M i cfg.rounds ρ) ≤ 1 := by
  let z : Fin (2 ^ cfg.precBits) := ⟨0, by positivity⟩
  let ρ₀ : RandTape V cfg := fun _ _ => z
  rw [← tapeOnSubsetPMF_univ V cfg ρ₀]
  have hsuper := expect_tapeOnSubsetPMF_supermartingale Finset.univ ρ₀
    (fun t ρ => ∏ i ∈ I, M i t ρ) (fun t ht ρ => by
      simp_rw [spliceRoundOn_univ]
      rw [expect_roundSlicePMF_prod_of_disjoint I B hdisj
        (fun i slice => M i (t + 1) (spliceRound ρ ⟨t, ht⟩ slice))
        (fun i hi s₁ s₂ h => hloc i hi t ht ρ s₁ s₂ h)]
      exact Finset.prod_le_prod₀
        (fun i hi => expect_nonneg _ fun s => hnonneg i hi (t + 1) _)
        (fun i hi => hstep i hi t ht ρ))
  refine hsuper.trans ?_
  calc expect (tapeOnSubsetPMF V cfg Finset.univ ρ₀) (fun ρ => ∏ i ∈ I, M i 0 ρ)
      ≤ expect (tapeOnSubsetPMF V cfg Finset.univ ρ₀) (fun _ => 1) :=
        expect_mono _ fun ρ =>
          (Finset.prod_le_prod₀ (fun i hi => hnonneg i hi 0 ρ) (fun i hi => h0 i hi ρ)).trans_eq
            (Finset.prod_const_one)
    _ = 1 := expect_const _ 1

/-- Multiplicative step bound for indicator supermartingales: for `0 ≤ p` and `λ = Real.log 2`,
if `Pr[E = true] ≤ p` under `q : PMF α`, then
`𝔼[if E a then 2 * exp (-p) else exp (-p)] ≤ 1`. -/
theorem expect_exp_indicator_step_le_one {α : Type*} [Fintype α] (q : PMF α) (E : α → Bool)
    {p : ℝ} (hp : prob q {a | E a = true} ≤ p) :
    expect q (fun a => (if E a then (2 : ℝ) else 1) * Real.exp (-p)) ≤ 1 := by
  have hsplit : (fun a => (if E a then (2 : ℝ) else 1) * Real.exp (-p)) =
      (fun a => Real.exp (-p) * (1 + if a ∈ {a | E a = true} then (1 : ℝ) else 0)) := by
    funext a
    by_cases hE : E a = true
    · simp [hE]; ring
    · simp [hE]
  rw [hsplit, expect_const_mul, expect_add, expect_const, ← prob_eq_expect_ite]
  have hexp : p + 1 ≤ Real.exp p := Real.add_one_le_exp p
  have hle : 1 + prob q {a | E a = true} ≤ Real.exp p := by linarith
  calc Real.exp (-p) * (1 + prob q {a | E a = true})
      ≤ Real.exp (-p) * Real.exp p :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos (-p)).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Multiplicative step bound for survival supermartingales: if `0 < q_succ < 1` and
`Pr[survive = true] ≤ 1 - q_succ` under `μ : PMF α`, then
`𝔼[if survive a then (1 - q_succ)⁻¹ else 0] ≤ 1`. -/
theorem expect_survival_step_le_one {α : Type*} [Fintype α] (μ : PMF α) (survive : α → Bool)
    {q : ℝ} (hq : q < 1) (hsurv : prob μ {a | survive a = true} ≤ 1 - q) :
    expect μ (fun a => if survive a then (1 - q)⁻¹ else 0) ≤ 1 := by
  have hpos : 0 < 1 - q := sub_pos.mpr hq
  have hsplit : (fun a => if survive a then (1 - q)⁻¹ else 0) =
      (fun a => (1 - q)⁻¹ * if a ∈ {a | survive a = true} then (1 : ℝ) else 0) := by
    funext a
    by_cases hS : survive a = true <;> simp [hS]
  rw [hsplit, expect_const_mul, ← prob_eq_expect_ite]
  calc (1 - q)⁻¹ * prob μ {a | survive a = true}
      ≤ (1 - q)⁻¹ * (1 - q) := mul_le_mul_of_nonneg_left hsurv (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

attribute [nolint defsWithUnderscore]
  prob expect condProb RoundSlice roundSlicePMF tapePMF tapeOnSubsetPMF spliceRoundOn
  spliceRound

end Papers.arxiv_2210_01104
